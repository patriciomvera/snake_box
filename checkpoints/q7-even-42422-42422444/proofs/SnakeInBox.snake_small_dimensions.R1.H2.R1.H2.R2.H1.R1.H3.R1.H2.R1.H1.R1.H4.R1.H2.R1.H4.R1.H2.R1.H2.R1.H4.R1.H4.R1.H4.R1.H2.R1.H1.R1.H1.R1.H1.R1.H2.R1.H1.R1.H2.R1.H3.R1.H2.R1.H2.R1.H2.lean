import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s43996 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3490125) (lf 1125990074983792676) (lf 286731)) (node (lf 26940786663433) (lf 6346391615862070296604) (lf 26940786663433) (lf 26940786663433)) (node (lf 972891882211819656) (lf 9298122885732774887482) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7584178255) (lf 74770146312200) (lf 7584178255) (lf 7584178255))) (node (node (lf 112711552835717) (lf 3342715) (lf 9224480037820018114642) (lf 112711552835717)) (node (lf 7583703085) (lf 9150566931048665137180) (lf 7583703085) (lf 7583703085)) (node (lf 1744981) (lf 747686057956655112) (lf 1744981) (lf 1744981)) (node (lf 9372063017957968363734) (lf 1125976880844029964) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 47830836387863) (lf 963865983540641827) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639529) (lf 9297969753449839362088) (lf 8120639529) (lf 8120639529)) (node (lf 138003676356819) (lf 108862456250390) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445881521099733975230) (lf 6125057700878335901710) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 52231030431771) (lf 9371765723749927010320) (lf 52231030431771) (lf 52231030431771)) (node (lf 516157) (lf 9150548926545760272430) (lf 516157) (lf 516157)) (node (lf 2105553) (lf 141300532297778) (lf 2105553) (lf 2105553)) (node (lf 3277083) (lf 135247849472022) (lf 3277083) (lf 3277083)))) (node (node (node (lf 891803995215036551) (lf 3514795) (lf 945847186716246054) (lf 891803995215036551)) (node (lf 128105521160357) (lf 6862945485923151052828) (lf 128105521160357) (lf 128105521160357)) (node (lf 1679501) (lf 9150548940839411433544) (lf 1679501) (lf 1679501)) (node (lf 16577896691) (lf 7305649318299359805448) (lf 16577896691) (lf 16577896691))) (node (node (lf 43433863667727) (lf 819734300642795536) (lf 43433863667727) (lf 43433863667727)) (node (lf 1378131176279400482) (lf 8855220868584682405918) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 1761367) (lf 725164211797442572) (lf 1761367) (lf 1761367)) (node (lf 136905641238745) (lf 9076536751577721241612) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 972878685320454280) (lf 927853678659469347) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 11584834534455804051482) (lf 9371846801737359360040) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6241755165) (lf 88521021210650) (lf 6241755165) (lf 6241755165)) (node (lf 3227907) (lf 945833992576712718) (lf 3227907) (lf 3227907))) (node (node (lf 1319069) (lf 5829873772398985314328) (lf 1319069) (lf 1319069)) (node (lf 1515697) (lf 8043735278220454035508) (lf 1515697) (lf 1515697)) (node (lf 15638257863) (lf 1157559257941311558) (lf 15638257863) (lf 15638257863)) (node (lf 3211559) (lf 1126035154961088534) (lf 3211559) (lf 3211559)))) (node (node (node (lf 110512261111941) (lf 3260783) (lf 9076897053841562697766) (lf 110512261111941)) (node (lf 1351112876781576228) (lf 7527082315773431414812) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 5436416017) (lf 9372081009808703979598) (lf 5436416017) (lf 5436416017)) (node (lf 139104933028053) (lf 7748524298456525225992) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 927837191354310790) (lf 963853888912646168) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1098981675520925860) (lf 8855274911780210950174) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 999917878962176198) (lf 1125988426924900364) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 67627146502203) (lf 8560181039900245147660) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 87421711769747) (lf 7895891089861657165840) (lf 87421711769747) (lf 87421711769747)) (node (lf 4094009373) (lf 7822230229749414133804) (lf 4094009373) (lf 4094009373)) (node (lf 8523604055) (lf 90170758414372) (lf 8523604055) (lf 8523604055)) (node (lf 3293449) (lf 9224416950041839468558) (lf 3293449) (lf 3293449))) (node (node (lf 125905692598437) (lf 6641584554839210524696) (lf 125905692598437) (lf 125905692598437)) (node (lf 179225630408775) (lf 9371783759039157452854) (lf 179225630408775) (lf 179225630408775)) (node (lf 132506789404841) (lf 1126027460996972648) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309875) (lf 891797393312727066) (lf 3309875) (lf 3309875)))) (node (node (node (lf 24740957888523) (lf 3211639) (lf 1126034055449444402) (lf 24740957888523)) (node (lf 3288719399) (lf 8855274910680699322396) (lf 3288719399) (lf 3288719399)) (node (lf 185823505580115) (lf 9372081028500401651824) (lf 185823505580115) (lf 185823505580115)) (node (lf 1684415537923154006) (lf 639588116256112652) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 6493974569610265067656) (lf 963857187447529502) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 93694038668630720082395158) (lf 9150566932148176764958) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564368585) (lf 1044923633766301710) (lf 14564368585) (lf 14564368585)) (node (lf 14020102025499227619388) (lf 747675606019391502) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 6241361947) (lf 6641584550441164013584) (lf 6241361947) (lf 6241361947)) (node (lf 4228341791) (lf 7822320302841473335342) (lf 4228341791) (lf 4228341791)) (node (lf 761945) (lf 91270270042150) (lf 761945) (lf 761945)) (node (lf 3277077) (lf 945846087204503574) (lf 3277077) (lf 3277077))) (node (node (lf 96218610196615) (lf 8855256894083166552088) (lf 96218610196615) (lf 96218610196615)) (node (lf 1646665) (lf 9298140897932261146678) (lf 1646665) (lf 1646665)) (node (lf 1007723) (lf 9076428662987640897544) (lf 1007723) (lf 1007723)) (node (lf 3178821) (lf 9224416956638909235226) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3227987) (lf 9076689887159191650340) (lf 1204359)) (node (lf 89464347826477860678582280) (lf 7379409283991684235292) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1044953874766045320) (lf 9298140900131284402234) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 7583948847) (lf 1098953083653898248) (lf 7583948847) (lf 7583948847))) (node (node (lf 918828891648401540) (lf 3441021) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879702701) (lf 9372080982320913285148) (lf 11879702701) (lf 11879702701)) (node (lf 7852466261) (lf 1157533965012746248) (lf 7852466261) (lf 7852466261)) (node (lf 9372063017957162926262) (lf 7305604284502109274124) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1252047977422454807) (lf 900819985864507427) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12416639129) (lf 9150404808059149271080) (lf 12416639129) (lf 12416639129)) (node (lf 16846119123) (lf 127554154201110) (lf 16846119123) (lf 16846119123)) (node (lf 1056895) (lf 8560027918612425900046) (lf 1056895) (lf 1056895))) (node (node (lf 86441664369572614550765582) (lf 7527172381168909221904) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 499761) (lf 9298276001523035996206) (lf 499761) (lf 499761)) (node (lf 23757406242) (lf 141302814277682) (lf 23757406242) (lf 23757406242)) (node (lf 3473693) (lf 1098987168514752534) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40134926016521) (lf 3228003) (lf 1125991174495420454) (lf 40134926016521)) (node (lf 8560081976655523119240) (lf 6641602571436743295004) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 6375989263) (lf 9372062992111659581512) (lf 6375989263) (lf 6375989263)) (node (lf 16577880275) (lf 9224110701968642834440) (lf 16577880275) (lf 16577880275))) (node (node (lf 96216999387271) (lf 954842291477176336) (lf 96216999387271) (lf 96216999387271)) (node (lf 33538661834789) (lf 7822230222052832739358) (lf 33538661834789) (lf 33538661834789)) (node (lf 47834326425623) (lf 1157516373094875148) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854497302006923448) (lf 7748380185467472363532) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 50029859676187) (lf 1144027563506122787) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325083) (lf 9371873823335123632168) (lf 12819325083) (lf 12819325083)) (node (lf 16980353243) (lf 945844442769276954) (lf 16980353243) (lf 16980353243)) (node (lf 3293443) (lf 1125977980355887118) (lf 3293443) (lf 3293443))) (node (node (lf 319523) (lf 6862891440528599253016) (lf 319523) (lf 319523)) (node (lf 2105521) (lf 9371909858729212428340) (lf 2105521) (lf 2105521)) (node (lf 15503777959) (lf 1157562556476244038) (lf 15503777959) (lf 15503777959)) (node (lf 3424553) (lf 7748371185964799000602) (lf 3424553) (lf 3424553)))) (node (node (node (lf 6198790635083801870468) (lf 3375473) (lf 1044943972181000242) (lf 6198790635083801870468)) (node (lf 11879686285) (lf 8855247889082935050268) (lf 11879686285) (lf 11879686285)) (node (lf 16174948559) (lf 9372081013107238862932) (lf 16174948559) (lf 16174948559)) (node (lf 134705544077493) (lf 8560235080896750436360) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 26939175854089) (lf 774704900767768604) (lf 26939175854089) (lf 26939175854089)) (node (lf 1098981675520925860) (lf 7600959365160463040542) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1108007568553951430) (lf 725164211931660302) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204713140467) (lf 8560235083095773691916) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 102815008776339) (lf 6715317483540607893520) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685107373) (lf 7822230230848925761582) (lf 12685107373) (lf 12685107373)) (node (lf 14967070935) (lf 1157533966891794468) (lf 14967070935) (lf 14967070935)) (node (lf 3293453) (lf 738675003700232214) (lf 3293453) (lf 3293453))) (node (node (lf 810742502202318980) (lf 7895963151853741735960) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 127007486189767) (lf 9371846809433940754486) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835899561) (lf 1157562559563251828) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359035) (lf 1107970178647736346) (lf 3359035) (lf 3359035)))) (node (node (node (lf 42333143965709) (lf 3342711) (lf 9076743949046417866822) (lf 42333143965709)) (node (lf 11879702695) (lf 7527172387765978988572) (lf 11879702695) (lf 11879702695)) (node (lf 118211795902611) (lf 10805583894) (lf 118211795902611) (lf 118211795902611)) (node (lf 140204444672243) (lf 9002650696090946486284) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 7674638256168252833928) (lf 1144001175226703902) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1107989974287311014) (lf 9372080983420424912926) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564270233) (lf 1107974028549603342) (lf 14564270233) (lf 14564270233)) (node (lf 16980599029) (lf 1098956382188781582) (lf 16980599029) (lf 16980599029))) (node (node (lf 121506572230797) (lf 7379481334988652527632) (lf 121506572230797) (lf 121506572230797)) (node (lf 8523341879) (lf 7822347324439237607470) (lf 8523341879) (lf 8523341879)) (node (lf 1827037) (lf 1157533967026012198) (lf 1827037) (lf 1827037)) (node (lf 3227927) (lf 1125990074983677974) (lf 3227927) (lf 3227927))) (node (node (lf 100617059360903) (lf 7822320290746845429784) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259986953) (lf 9372026953419035902006) (lf 57729259986953) (lf 57729259986953)) (node (lf 16980517037) (lf 6051171642093026263048) (lf 16980517037) (lf 16980517037)) (node (lf 3293509) (lf 747687701452734500) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 11074117765) (lf 3424599) (lf 9076743930354720194596) (lf 11074117765)) (node (lf 128104447402149) (lf 7895918118056491204636) (lf 128104447402149) (lf 128104447402149)) (node (lf 1786060) (lf 9372062984415078187066) (lf 1786060) (lf 1786060)) (node (lf 1648386740367212590) (lf 693629112761401352) (lf 1648386740367212590) (lf 1648386740367212590))) (node (node (lf 17043571204107) (lf 3359103) (lf 17043571204107) (lf 17043571204107)) (node (lf 11879686313) (lf 7895963155152276619294) (lf 11879686313) (lf 11879686313)) (node (lf 134704738771155) (lf 1157552656710696968) (lf 134704738771155) (lf 134704738771155)) (node (lf 66528440393817) (lf 9076491715581447454732) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1677910025) (lf 1080963973643681827) (lf 1677910025) (lf 1677910025)) (node (lf 16711622837) (lf 8043618178033072422952) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029675162) (lf 135250735710230) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105599) (lf 747675606824828942) (lf 2105599) (lf 2105599))) (node (node (lf 8191210140627843104910) (lf 8043681215233716191248) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564857) (lf 7896026217641687826484) (lf 1564857) (lf 1564857)) (node (lf 16242229476) (lf 141303753916466) (lf 16242229476) (lf 16242229476)) (node (lf 3408159) (lf 1098993765584617494) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1188989886728962057) (lf 3178857) (lf 9076689888258703278118) (lf 1188989886728962057)) (node (lf 12550791341) (lf 9297933718055750565916) (lf 12550791341) (lf 12550791341)) (node (lf 13893165199) (lf 8855401038958056620110) (lf 13893165199) (lf 13893165199)) (node (lf 68727597867093) (lf 9002758780282980319240) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 113811198713999) (lf 1143993478645309456) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825639461) (lf 7379517371482252951582) (lf 3825639461) (lf 3825639461)) (node (lf 119311441748167) (lf 141296639819788) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827377979483) (lf 9224119711366920847372) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 32437673615371) (lf 1144031961552699427) (lf 32437673615371) (lf 32437673615371)) (node (lf 1548349) (lf 8855401018067335692328) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 1098966830100152346) (lf 14832803997) (lf 14832803997)) (node (lf 3416479) (lf 9076689875064563744782) (lf 3416479) (lf 3416479))) (node (node (lf 10773132750418941878306) (lf 6198817661073102192664) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 178126521466952) (lf 9298276004821570879540) (lf 178126521466952) (lf 178126521466952)) (node (lf 66528037642281) (lf 1157559258746617938) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440941) (lf 9224110711864247484442) (lf 3440941) (lf 3440941)))) (node (node (node (lf 7379454317793767399558) (lf 3482023) (lf 1044950569250865202) (lf 7379454317793767399558)) (node (lf 1417381) (lf 7896026204447548293148) (lf 1417381) (lf 1417381)) (node (lf 14027432081) (lf 9372026971011221946454) (lf 14027432081) (lf 14027432081)) (node (lf 9150688575524852891828) (lf 9003056017858387312648) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 82208726765350394861289480) (lf 927827290380066844) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 34638307680295) (lf 7896134291938117009438) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973385241) (lf 747686058359308302) (lf 5973385241) (lf 5973385241)) (node (lf 138005018534075) (lf 9003056020057410568204) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 837756402579759250) (lf 8043483056850111528976) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12685058205) (lf 7600878309163263246382) (lf 12685058205) (lf 12685058205)) (node (lf 14967038159) (lf 1157552658589745188) (lf 14967038159) (lf 14967038159)) (node (lf 3293455) (lf 945840589646282774) (lf 3293455) (lf 3293455))) (node (node (lf 1026919682631049348) (lf 7822203197156533583896) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 127008023109831) (lf 9298086854736732602422) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789159081) (lf 630578716099051528) (lf 132506789159081) (lf 132506789159081)) (node (lf 3350935) (lf 9002902905366661087258) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9887797112474236461066) (lf 3473785) (lf 9076897071433748742214) (lf 9887797112474236461066)) (node (lf 12819226767) (lf 7822338307344378200092) (lf 12819226767) (lf 12819226767)) (node (lf 120410953375891) (lf 137449759055994) (lf 120410953375891) (lf 120410953375891)) (node (lf 140204444672183) (lf 738667307118805004) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 5704491033) (lf 963862685005709347) (lf 5704491033) (lf 5704491033)) (node (lf 135252682399910) (lf 7822203205952626606120) (lf 135252682399910) (lf 135252682399910)) (node (lf 67626072694811) (lf 88521021014038) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445872513900345000124) (lf 6125012664882062114830) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8117414157133615939724) (lf 7379508356586416799760) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325103) (lf 9298086850338686091310) (lf 12819325103) (lf 12819325103)) (node (lf 1826977) (lf 1157552658723962918) (lf 1826977) (lf 1826977)) (node (lf 3375385) (lf 1044926379994693654) (lf 3375385) (lf 3375385))) (node (node (lf 1035927981531660455) (lf 7896134288639582126104) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 7047028745) (lf 8043681238323460374586) (lf 7047028745) (lf 7047028745)) (node (lf 15369609389) (lf 7748272096877392019464) (lf 15369609389) (lf 15369609389)) (node (lf 3227975) (lf 9002758795676143108132) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 13355786375) (lf 3408225) (lf 9224416962136467374116) (lf 13355786375)) (node (lf 128104447402121) (lf 9297870667660967264284) (lf 128104447402121) (lf 128104447402121)) (node (lf 1712333) (lf 9298086864632337252424) (lf 1712333) (lf 1712333)) (node (lf 13577380161131920359472) (lf 9002704737087451774984) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 43432789811215) (lf 702640709056036880) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686377) (lf 7379481342685233922078) (lf 16174686377) (lf 16174686377)) (node (lf 1098999269854716114) (lf 1157560353292206088) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905775554793) (lf 7305649320498383061004) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 101165808427144) (lf 927851479636181027) (lf 101165808427144) (lf 101165808427144)) (node (lf 9150418326558640242840) (lf 7600959370658021179432) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8389369947) (lf 738678859909857306) (lf 8389369947) (lf 8389369947)) (node (lf 3162371) (lf 9002758783581515202574) (lf 3162371) (lf 3162371))) (node (node (lf 270365) (lf 9371873810140984098832) (lf 270365) (lf 270365)) (node (lf 1548473) (lf 9297996781644673400884) (lf 1548473) (lf 1548473)) (node (lf 2007269) (lf 1157540566243360838) (lf 2007269) (lf 2007269)) (node (lf 3260709) (lf 1108013059601661974) (lf 3260709) (lf 3260709)))) (node (node (node (lf 92918464454789) (lf 3342697) (lf 9076743931454231822374) (lf 92918464454789)) (node (lf 1523886) (lf 8043564128240474112028) (lf 1523886) (lf 1523886)) (node (lf 5436448841) (lf 9150666037728258162766) (lf 5436448841) (lf 5436448841)) (node (lf 1675405039931916340) (lf 1044909887320375304) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 783713206245908614) (lf 900803493189935128) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 7852171301) (lf 8855256897381701435422) (lf 7852171301) (lf 7852171301)) (node (lf 135804653068499) (lf 1044923633632083980) (lf 135804653068499) (lf 135804653068499)) (node (lf 68727731871803) (lf 1098955282677383180) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10404224882845128286218) (lf 5756068777307456864272) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 8389107771) (lf 9298239969427482083368) (lf 8389107771) (lf 8389107771)) (node (lf 6376087639) (lf 1157562553523453978) (lf 6376087639) (lf 6376087639)) (node (lf 3547567) (lf 9076743918260092289038) (lf 3547567) (lf 3547567))) (node (node (lf 1315079681447600162) (lf 7379409281792660979736) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 21743960140) (lf 8043618185729653817398) (lf 21743960140) (lf 21743960140)) (node (lf 1621361844068098088) (lf 1157562557281550418) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3457327) (lf 8560036932408750424090) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1812062219) (lf 3277173) (lf 1099005860212703282) (lf 1812062219)) (node (lf 11879686309) (lf 7379535384781250838556) (lf 11879686309) (lf 11879686309)) (node (lf 1728595) (lf 9298239996915272777818) (lf 1728595) (lf 1728595)) (node (lf 69827109511255) (lf 9224479997138087886856) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 82209907429036952849055752) (lf 756691601501478942) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 65424633258007) (lf 7896161313535881281566) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564384981) (lf 891801246435426318) (lf 14564384981) (lf 14564384981)) (node (lf 1135045111048782010) (lf 9224470992137856385036) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 981886983952621714) (lf 7895918111459421437968) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16980091037) (lf 9150404811357684154414) (lf 16980091037) (lf 16980091037)) (node (lf 14966972575) (lf 1157560355171254308) (lf 14966972575) (lf 14966972575)) (node (lf 3457297) (lf 1125984577425457174) (lf 3457297) (lf 3457297))) (node (node (lf 1324083581899038754) (lf 7896017195049270280216) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 963883583378350214) (lf 9371900852629469298742) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 8855486620552901755048) (lf 630578717978099720) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3473729) (lf 9002956948562189631514) (lf 3473729) (lf 3473729)))) (node (node (node (lf 112710479126669) (lf 3219847) (lf 9076843034835289964626) (lf 112710479126669)) (node (lf 3288719377) (lf 8043735265026314502172) (lf 3288719377) (lf 3288719377)) (node (lf 981902380739747986) (lf 88519813021704) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 140204310323415) (lf 945832893064855564) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 151738242007064) (lf 1135001672419213347) (lf 151738242007064) (lf 151738242007064)) (node (lf 3825639465) (lf 9297942731852075089960) (lf 3825639465) (lf 3825639465)) (node (lf 121510733439131) (lf 91270269943830) (lf 121510733439131) (lf 121510733439131)) (node (lf 8523800671) (lf 8559982882616152113166) (lf 8523800671) (lf 8523800671))) (node (node (lf 34636696870935) (lf 7379517363785671557136) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325175) (lf 9150539919346505515054) (lf 17114325175) (lf 17114325175)) (node (lf 1810593) (lf 1157560355305472038) (lf 1810593) (lf 1810593)) (node (lf 3490073) (lf 108856349179926) (lf 3490073) (lf 3490073))) (node (node (lf 1384489) (lf 9372026936926361485336) (lf 1384489) (lf 1384489)) (node (lf 119310502125705) (lf 7896134307331279798330) (lf 119310502125705) (lf 119310502125705)) (node (lf 131956697825452) (lf 9224011622776840503304) (lf 131956697825452) (lf 131956697825452)) (node (lf 3490121) (lf 945846087204618276) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 17314365450) (lf 3539277) (lf 7748524313849688014884) (lf 17314365450)) (node (lf 57727112241161) (lf 6641539521041959993372) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044949476249747592) (lf 9371909862027747311674) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7584178223) (lf 891787497707847688) (lf 7584178223) (lf 7584178223))) (node (node (lf 112711552966797) (lf 3375485) (lf 9224471042715391262824) (lf 112711552966797)) (node (lf 3288670225) (lf 9298140883638609985564) (lf 3288670225) (lf 3288670225)) (node (lf 7852433491) (lf 1157516372826439688) (lf 7852433491) (lf 7852433491)) (node (lf 9372063017957968363702) (lf 6051225687487578062860) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 47832447000599) (lf 900818886352863267) (lf 47832447000599) (lf 47832447000599)) (node (lf 8120639513) (lf 7379517376979811090472) (lf 8120639513) (lf 8120639513)) (node (lf 122610245066907) (lf 141300532297750) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153061709118423230) (lf 738668407570071566) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 34636696838159) (lf 8043618164838932889616) (lf 34636696838159) (lf 34636696838159)) (node (lf 516153) (lf 9371909855430677545006) (lf 516153) (lf 516153)) (node (lf 1712289) (lf 115459526115378) (lf 1712289) (lf 1712289)) (node (lf 3293467) (lf 137447141163030) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1122313) (lf 3539297) (lf 1044926379994791974) (lf 1122313)) (node (lf 128104447385737) (lf 7379454319987958022172) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027432077) (lf 9371909869724328706120) (lf 14027432077) (lf 14027432077)) (node (lf 16846332147) (lf 7748371176069194350600) (lf 16846332147) (lf 16846332147))) (node (node (lf 9961593097067841052682) (lf 900799095143424016) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1378133375302656034) (lf 6715425577628246376478) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 48934106587207) (lf 738678858970333196) (lf 48934106587207) (lf 48934106587207)) (node (lf 136904835801273) (lf 9224110704167666089996) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1269787) (lf 963883575726948387) (lf 1269787) (lf 1269787)) (node (lf 11585104751533025091610) (lf 8855364989270316662824) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8389369885) (lf 141297579343898) (lf 8389369885) (lf 8389369885)) (node (lf 3252619) (lf 1044913185855258638) (lf 3252619) (lf 3252619))) (node (node (lf 1319065) (lf 6198808653873847435288) (lf 1319065) (lf 1319065)) (node (lf 1515681) (lf 8855392017465150701620) (lf 1515681) (lf 1515681)) (node (lf 15638257831) (lf 1107994370789785670) (lf 15638257831) (lf 15638257831)) (node (lf 3260711) (lf 6125057707475405668378) (lf 3260711) (lf 3260711)))) (node (node (node (lf 110511187435657) (lf 3285391) (lf 9224471006431507546150) (lf 110511187435657)) (node (lf 1351112876781576204) (lf 7600869292068403839004) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 7583965201) (lf 9150666041026793046100) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028021) (lf 8560181037701221892104) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1187857) (lf 1116976278524944408) (lf 1187857) (lf 1187857)) (node (lf 134153036562613) (lf 9150422816960100646942) (lf 134153036562613) (lf 134153036562613)) (node (lf 1108007568621101266) (lf 1157562552583929868) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 13946306041455445884986) (lf 9002902897670079692812) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 102814874558611) (lf 5829873768000938803216) (lf 102814874558611) (lf 102814874558611)) (node (lf 8389107757) (lf 8043618180232095678508) (lf 8389107757) (lf 8389107757)) (node (lf 6376054815) (lf 90168610930724) (lf 6376054815) (lf 6376054815)) (node (lf 3326217) (lf 9076897040647423164430) (lf 3326217) (lf 3326217))) (node (node (lf 99517145063557) (lf 6715371531134182948888) (lf 99517145063557) (lf 99517145063557)) (node (lf 179226167279687) (lf 7896107283534492270646) (lf 179226167279687) (lf 179226167279687)) (node (lf 136904835915977) (lf 1157562558757945448) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326259) (lf 945840589646479386) (lf 3326259) (lf 3326259)))) (node (node (node (lf 42333143932939) (lf 3252619) (lf 1126035154961088562) (lf 42333143932939)) (node (lf 4228243495) (lf 9150422815860589019164) (lf 4228243495) (lf 4228243495)) (node (lf 185823505596499) (lf 9372081032898448162936) (lf 185823505596499) (lf 185823505596499)) (node (lf 1684415537923153974) (lf 7305550241306580729868) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 7674566190327676371080) (lf 981871586225446942) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 135802102669479) (lf 9298140884738121613342) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885013) (lf 1157552657113350158) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792889672658288700) (lf 78068681195534) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237069837) (lf 7379454313390888255504) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341883) (lf 8855337970971087274030) (lf 8523341883) (lf 8523341883)) (node (lf 761937) (lf 91268122558502) (lf 761937) (lf 761937)) (node (lf 3293461) (lf 1044925280483049494) (lf 3293461) (lf 3293461))) (node (node (lf 127005338443943) (lf 9371765728147973521432) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973286983) (lf 9371927874227233570870) (lf 5973286983) (lf 5973286983)) (node (lf 16980517093) (lf 9224002615577585745928) (lf 16980517093) (lf 16980517093)) (node (lf 3195205) (lf 9076897047244492931098) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 9798992004) (lf 3277139) (lf 9224263839749136498724) (lf 9798992004)) (node (lf 89464347826477860678565896) (lf 7526983236581629083676) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14698537165) (lf 9371927876426256826426) (lf 14698537165) (lf 14698537165)) (node (lf 8523702351) (lf 1107960283042856968) (lf 8523702351) (lf 8523702351))) (node (node (lf 918828892453732493) (lf 3473789) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879702697) (lf 6420223629252828135454) (lf 11879702697) (lf 11879702697)) (node (lf 7852499029) (lf 945844441561317384) (lf 7852499029) (lf 7852499029)) (node (lf 9372058511608756486326) (lf 7748326142271943819276) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1252047979033067543) (lf 918834384642424867) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16711622839) (lf 9371765736944066543656) (lf 16711622839) (lf 16711622839)) (node (lf 14698569883) (lf 141302814277654) (lf 14698569883) (lf 14698569883)) (node (lf 1056893) (lf 9002749776382260445198) (lf 1056893) (lf 1056893))) (node (node (lf 855771900802187406) (lf 7600959357463881646096) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 466993) (lf 9372062977818008420398) (lf 466993) (lf 466993)) (node (lf 1892581) (lf 134151224066098) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 1107994367903711254) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40134926082057) (lf 3260771) (lf 7748524314949199642662) (lf 40134926082057)) (node (lf 8560118005452542083208) (lf 6862963500321660567580) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14027448519) (lf 9372081006510169096264) (lf 14027448519) (lf 14027448519)) (node (lf 16846315731) (lf 747672308289945608) (lf 16846315731) (lf 16846315731))) (node (node (lf 113809185431687) (lf 963849490866135056) (lf 113809185431687) (lf 113809185431687)) (node (lf 3557187621) (lf 7896017198347805163550) (lf 3557187621) (lf 3557187621)) (node (lf 65426781003799) (lf 76969169657868) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445854496202495295672) (lf 8560036924712169029644) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 32437539397643) (lf 1080981565829988387) (lf 32437539397643) (lf 32437539397643)) (node (lf 16845889723) (lf 8855392010868080934952) (lf 16845889723) (lf 16845889723)) (node (lf 14832853149) (lf 1157540563290570778) (lf 14832853149) (lf 14832853149)) (node (lf 3318163) (lf 7748524301755060109326) (lf 3318163) (lf 3318163))) (node (node (lf 417827) (lf 7379400274593406222360) (lf 417827) (lf 417827)) (node (lf 2105505) (lf 9150666023434607001652) (lf 2105505) (lf 2105505)) (node (lf 1108013067185733798) (lf 1044950573076250706) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3506473) (lf 8560027925209495666714) (lf 3506473) (lf 3506473)))) (node (node (node (lf 7379382255801213173892) (lf 3408241) (lf 1098987168514752562) (lf 7379382255801213173892)) (node (lf 1450157) (lf 9371756723147742019612) (lf 1450157) (lf 1450157)) (node (lf 14027448465) (lf 9298140915524447191126) (lf 14027448465) (lf 14027448465)) (node (lf 9298276040563618513108) (lf 9002956938666584981512) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 44533509398543) (lf 810733698323603484) (lf 44533509398543) (lf 44533509398543)) (node (lf 1499191) (lf 7896107270340352737310) (lf 1499191) (lf 1499191)) (node (lf 5973401625) (lf 1157509776159227918) (lf 5973401625) (lf 5973401625)) (node (lf 139105067229371) (lf 9002956940865608237068) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 120407194820755) (lf 6862891436130552741904) (lf 120407194820755) (lf 120407194820755)) (node (lf 12685107357) (lf 8043591159733843034158) (lf 12685107357) (lf 12685107357)) (node (lf 14967070927) (lf 945846092506480676) (lf 14967070927) (lf 14967070927)) (node (lf 3162383) (lf 747682203089190934) (lf 3162383) (lf 3162383))) (node (node (lf 1026919682631073957) (lf 6641602569237720039448) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 113812943986823) (lf 7896134305132256542774) (lf 113812943986823) (lf 113812943986823)) (node (lf 128108474212521) (lf 1126035157578367094) (lf 128108474212521) (lf 128108474212521)) (node (lf 3391803) (lf 1125984577425653786) (lf 3391803) (lf 3391803)))) (node (node (node (lf 42334217707533) (lf 3408249) (lf 9224317901636362715206) (lf 42334217707533)) (node (lf 11879702671) (lf 7896107269240841109532) (lf 11879702671) (lf 11879702671)) (node (lf 133605361361107) (lf 88521021857818) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905775538359) (lf 9076437672385918910476) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 14161240211) (lf 774711497837576227) (lf 14161240211) (lf 14161240211)) (node (lf 135252682408119) (lf 7379472340983537303592) (lf 135252682408119) (lf 135252682408119)) (node (lf 16711884953) (lf 1157560353694859278) (lf 16711884953) (lf 16711884953)) (node (lf 139105067245789) (lf 1107963581577740302) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 846764701413228684) (lf 7600842263873569800208) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4228243487) (lf 7896134300734210031662) (lf 4228243487) (lf 4228243487)) (node (lf 1827033) (lf 945847192018108454) (lf 1827033) (lf 1827033)) (node (lf 3277079) (lf 91262820859926) (lf 3277079) (lf 3277079))) (node (node (lf 127005875364007) (lf 7896107267041817853976) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047094345) (lf 9298276005921082507318) (lf 7047094345) (lf 7047094345)) (node (lf 16174915757) (lf 6124958618387998687240) (lf 16174915757) (lf 16174915757)) (node (lf 3342661) (lf 7305658340891777351716) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 90169349832837) (lf 3359067) (lf 9224317882944665042980) (lf 90169349832837)) (node (lf 97318121824393) (lf 8043492070646436053020) (lf 97318121824393) (lf 97318121824393)) (node (lf 1786062) (lf 9372080998813587701818) (lf 1786062) (lf 1786062)) (node (lf 1648379043382935598) (lf 7305604282303086018568) (lf 1648379043382935598) (lf 1648379043382935598))) (node (node (lf 25839664226315) (lf 3383707) (lf 25839664226315) (lf 25839664226315)) (node (lf 11879686289) (lf 8043537107742221467678) (lf 11879686289) (lf 11879686289)) (node (lf 134705007206611) (lf 1098966828892192776) (lf 134705007206611) (lf 134705007206611)) (node (lf 113643749955258445950812216) (lf 9224065668171392303116) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5972893719) (lf 1116992771199516707) (lf 5972893719) (lf 5972893719)) (node (lf 12416524441) (lf 8855274917277769089064) (lf 12416524441) (lf 12416524441)) (node (lf 1810525) (lf 141303753916438) (lf 1810525) (lf 1810525)) (node (lf 2105597) (lf 7305658328797149446158) (lf 2105597) (lf 2105597))) (node (node (lf 999903581619609742) (lf 9150485859658302554128) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1564849) (lf 8043600170231632674868) (lf 1564849) (lf 1564849)) (node (lf 1908965) (lf 137449758998578) (lf 1908965) (lf 1908965)) (node (lf 3490079) (lf 1108000964973576214) (lf 3490079) (lf 3490079)))) (node (node (node (lf 92918464454791) (lf 3211625) (lf 9224263840848648126502) (lf 92918464454791)) (node (lf 12483674284) (lf 6862972507520915324956) (lf 12483674284) (lf 12483674284)) (node (lf 14966972559) (lf 9150548944137946316878) (lf 14966972559) (lf 14966972559)) (node (lf 68727597867061) (lf 9224119709167897591816) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 113810124955783) (lf 756688302966595608) (lf 113810124955783) (lf 113810124955783)) (node (lf 64325255864357) (lf 7822239229252087496734) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804250415315) (lf 891801246301208588) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827377979451) (lf 891789696731332620) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 50029859659787) (lf 1117024657037197347) (lf 50029859659787) (lf 50029859659787)) (node (lf 4094124085) (lf 9150548923247225389096) (lf 4094124085) (lf 4094124085)) (node (lf 16980353229) (lf 1107974029354909722) (lf 16980353229) (lf 16980353229)) (node (lf 3449251) (lf 9224263827654508593166) (lf 3449251) (lf 3449251))) (node (node (lf 10773132750418941878306) (lf 6641539518842936737816) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 178126521466952) (lf 9372062981116543303732) (lf 178126521466952) (lf 178126521466952)) (node (lf 62129453998121) (lf 1108000967859552338) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457325) (lf 747682203894595610) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7379454317793767399556) (lf 3506545) (lf 1098993765584617522) (lf 7379454317793767399556)) (node (lf 12684992653) (lf 8043600157037493141532) (lf 12684992653) (lf 12684992653)) (node (lf 16174948553) (lf 9298276023513268551766) (lf 16174948553) (lf 16174948553)) (node (lf 9298262528114529304756) (lf 9076842994153359736840) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 82209907356971112272592904) (lf 1116978477548199964) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 65425170161715) (lf 8043708244528061857822) (lf 65425170161715) (lf 65425170161715)) (node (lf 8120901705) (lf 1157516373229092878) (lf 8120901705) (lf 8120901705)) (node (lf 1144052860663513306) (lf 9076842996352382992396) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 981871590655615122) (lf 6715326490739862650896) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16980091061) (lf 7822239238048180518958) (lf 16980091061) (lf 16980091061)) (node (lf 17114587351) (lf 1098968479837356068) (lf 17114587351) (lf 17114587351)) (node (lf 3375377) (lf 1044919782924828694) (lf 3375377) (lf 3375377))) (node (node (lf 1368103) (lf 6715425574329711493144) (lf 1368103) (lf 1368103)) (node (lf 118211393151111) (lf 9371873831031705026614) (lf 118211393151111) (lf 118211393151111)) (node (lf 136904835670185) (lf 5682227753418909384712) (lf 136904835670185) (lf 136904835670185)) (node (lf 3375425) (lf 9076689881661633511450) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9887797121270329483274) (lf 3506553) (lf 9224471024023693590598) (lf 9887797121270329483274)) (node (lf 105015105872015) (lf 8043699236229295472668) (lf 105015105872015) (lf 105015105872015)) (node (lf 133605092909203) (lf 725156514947497992) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905775440055) (lf 747674506507763724) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 5704687641) (lf 1116985074618007587) (lf 5704687641) (lf 5704687641)) (node (lf 1515577) (lf 8043564134837543878696) (lf 1515577) (lf 1515577)) (node (lf 12765696389844770185298) (lf 141297579147286) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 2089087) (lf 693632411296284686) (lf 2089087) (lf 2089087))) (node (node (lf 990895282853224588) (lf 7822230214356251344912) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819325087) (lf 9371873826633658515502) (lf 12819325087) (lf 12819325087)) (node (lf 1810649) (lf 1098969579348983846) (lf 1810649) (lf 1810649)) (node (lf 3408153) (lf 1098969576328445974) (lf 3408153) (lf 3408153))) (node (node (lf 1035923583082487942) (lf 9371873814539030609944) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 99135754527527676485877768) (lf 8855337977568157040698) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16980222125) (lf 8559928836122088685576) (lf 16980222125) (lf 16980222125)) (node (lf 3260743) (lf 9076545771971115532324) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 11208351879) (lf 3440993) (lf 9224471005331995918372) (lf 11208351879)) (node (lf 97318121808009) (lf 9371657643955939688476) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027432077) (lf 9371873840927309676616) (lf 14027432077) (lf 14027432077)) (node (lf 16175145169) (lf 9224065665972369047560) (lf 16175145169) (lf 16175145169))) (node (node (lf 43433863553039) (lf 711647908310794256) (lf 43433863553039) (lf 43433863553039)) (node (lf 16174686353) (lf 7600842271570151194654) (lf 16174686353) (lf 16174686353)) (node (lf 134154915848402) (lf 1125988426656464904) (lf 134154915848402) (lf 134154915848402)) (node (lf 136905775554777) (lf 7748371178268217606156) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 118757994471560) (lf 954873077803057187) (lf 118757994471560) (lf 118757994471560)) (node (lf 1531963) (lf 7896107275837910876200) (lf 1531963) (lf 1531963)) (node (lf 6241869853) (lf 1157515274522755098) (lf 6241869853) (lf 6241869853)) (node (lf 3187075) (lf 9076545759876487626766) (lf 3187075) (lf 3187075))) (node (node (lf 270361) (lf 9371900831738748370960) (lf 270361) (lf 270361)) (node (lf 1548465) (lf 9298059832039456702516) (lf 1548465) (lf 1548465)) (node (lf 1876133) (lf 1044943976006484038) (lf 1876133) (lf 1876133)) (node (lf 3309861) (lf 1126027458379579414) (lf 3309861) (lf 3309861)))) (node (node (node (lf 110510650499205) (lf 3162479) (lf 9224317884044176670758) (lf 110510650499205)) (node (lf 1417261) (lf 6715425576528734748700) (lf 1417261) (lf 1417261)) (node (lf 7583965261) (lf 9298239990318203011150) (lf 7583965261) (lf 7583965261)) (node (lf 1675407238955171892) (lf 1098953083654127624) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 927828394321764486) (lf 918817891967852568) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 134702591025317) (lf 9371765731446508404766) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164807) (lf 1098966829160628236) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827243630683) (lf 1107962482066341900) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 10404368998033204142090) (lf 6641512492847125954576) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4094074925) (lf 9372026945722454507560) (lf 4094074925) (lf 4094074925)) (node (lf 8523604059) (lf 747687708901818404) (lf 8523604059) (lf 8523604059)) (node (lf 3178761) (lf 9224317870850037137422) (lf 3178761) (lf 3178761))) (node (node (lf 1315079681447624741) (lf 7822131139562495524888) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1630279) (lf 8855274924974350483510) (lf 1630279) (lf 1630279)) (node (lf 1621357445551554600) (lf 1157559260223012968) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3162419) (lf 9002758790178584969242) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1155085) (lf 3309941) (lf 1108013059601662002) (lf 1155085)) (node (lf 12684992677) (lf 7527109337371195686940) (lf 12684992677) (lf 12684992677)) (node (lf 50033618231379) (lf 9372081016405773746266) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827109511223) (lf 639588114377064460) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 79724190736521) (lf 819741997224189982) (lf 79724190736521) (lf 79724190736521)) (node (lf 34638307581975) (lf 8043735266125826129950) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384969) (lf 1157533965415399438) (lf 14564384969) (lf 14564384969)) (node (lf 1144052310303523002) (lf 9224479999337111142412) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 1286173) (lf 8043492064049366286352) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 9297978763947629002798) (lf 1564735) (lf 1564735)) (node (lf 17114587295) (lf 1125990077601628196) (lf 17114587295) (lf 17114587295)) (node (lf 3490065) (lf 747687700647411734) (lf 3490065) (lf 3490065))) (node (node (lf 1324087979945549858) (lf 7379517368183718068248) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1035941177416278150) (lf 8855401025763917086774) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9150634525732254580904) (lf 7305541231908302716936) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3506497) (lf 9076743924857162055706) (lf 3506497) (lf 3506497)))) (node (node (node (lf 112711552868493) (lf 3244411) (lf 9224416987425234813010) (lf 112711552868493)) (node (lf 7583703087) (lf 9150539909450900865052) (lf 7583703087) (lf 7583703087)) (node (lf 1089988771796639890) (lf 141296371154952) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 140204310323383) (lf 1044912086343401484) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 151738242203672) (lf 1144008871808172067) (lf 151738242203672) (lf 151738242203672)) (node (lf 3825639449) (lf 9371729708147047514152) (lf 3825639449) (lf 3825639449)) (node (lf 16846135515) (lf 141298384551958) (lf 16846135515) (lf 16846135515)) (node (lf 115457138711704186634616894) (lf 9002704740385986658318) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 52228882915351) (lf 7527091316375616405520) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819226783) (lf 9298113871936450363438) (lf 12819226783) (lf 12819226783)) (node (lf 1777873) (lf 1125991177113255974) (lf 1777873) (lf 1777873)) (node (lf 3162395) (lf 115454224252950) (lf 3162395) (lf 3162395))) (node (node (lf 26940786663461) (lf 9372062965723380514840) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595147913) (lf 9150512904345811009594) (lf 128106595147913) (lf 128106595147913)) (node (lf 138554572898476) (lf 693629111150755848) (lf 138554572898476) (lf 138554572898476)) (node (lf 3539273) (lf 1044925280483164196) (lf 3539273) (lf 3539273)))))) (node (node (node (node (node (lf 1106053) (lf 3162451) (lf 8560181053094384680996) (lf 1106053)) (node (lf 57727112224777) (lf 6715326497336932417564) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044953874296258696) (lf 8855419042361449857082) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8523751503) (lf 945830694041600008) (lf 8523751503) (lf 8523751503))) (node (node (lf 774704907479523460) (lf 3391869) (lf 9224480056511715786868) (lf 774704907479523460)) (node (lf 7583703081) (lf 9371927859933582409756) (lf 7583703081) (lf 7583703081)) (node (lf 696403) (lf 88519813251080) (lf 696403) (lf 696403)) (node (lf 9372063017957968232630) (lf 6125012663782550487052) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 47832447049751) (lf 927840484519739427) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639157) (lf 7896026211044618059816) (lf 12416639157) (lf 12416639157)) (node (lf 16846151899) (lf 115459526115350) (lf 16846151899) (lf 16846151899)) (node (lf 1153061708849987774) (lf 7305649321597894688782) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 52228882882575) (lf 9297996761853464100880) (lf 52228882882575) (lf 52228882882575)) (node (lf 516145) (lf 9150666020136072118318) (lf 516145) (lf 516145)) (node (lf 9445732885817342951584) (lf 141301337702450) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3391773) (lf 945864778902454294) (lf 3391773) (lf 3391773)))) (node (node (node (lf 22541666230281) (lf 3162467) (lf 1098969576328544294) (lf 22541666230281)) (node (lf 6789194545579406164104) (lf 7822176177757792567324) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1695823) (lf 9298239987019668127816) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 9002749773083725561864) (lf 16443662547) (lf 16443662547))) (node (node (lf 9961593105863934074890) (lf 918813493921341456) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 1378133375436873762) (lf 6862999530218191224862) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 52232641470487) (lf 1157515273583230988) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445854497302812360920) (lf 747674507313201164) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 17044376608779) (lf 1080977167783411747) (lf 17044376608779) (lf 17044376608779)) (node (lf 12685107355) (lf 9150512894450206359592) (lf 12685107355) (lf 12685107355)) (node (lf 14832853205) (lf 891801247240732698) (lf 14832853205) (lf 14832853205)) (node (lf 3260675) (lf 1098956382189010958) (lf 3260675) (lf 3260675))) (node (node (lf 1319057) (lf 6641530511643681980440) (lf 1319057) (lf 1319057)) (node (lf 2105529) (lf 9150539922645040398388) (lf 2105529) (lf 2105529)) (node (lf 16577781959) (lf 1157560357452955718) (lf 16577781959) (lf 16577781959)) (node (lf 3309863) (lf 738675004639838234) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110512261177481) (lf 3309935) (lf 9224480013630762303526) (lf 110512261177481)) (node (lf 1351112876580175884) (lf 7822230220953321111580) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 14027448525) (lf 9298239993616737894484) (lf 14027448525) (lf 14027448525)) (node (lf 136905641074869) (lf 9002902895471056437256) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 9346855575561) (lf 1143997876691820568) (lf 9346855575561) (lf 9346855575561)) (node (lf 134152768102564) (lf 9297996769550045495326) (lf 134152768102564) (lf 134152768102564)) (node (lf 1108004270019068102) (lf 88520215674894) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 13946297033705294348346) (lf 9076689873965052117004) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 120407060603027) (lf 6346382602065745772560) (lf 120407060603027) (lf 120407060603027)) (node (lf 8389107741) (lf 9372026947921477763116) (lf 8389107741) (lf 8389107741)) (node (lf 8523604047) (lf 141298250432548) (lf 8523604047) (lf 8523604047)) (node (lf 3178765) (lf 9224470993237368012814) (lf 3178765) (lf 3178765))) (node (node (lf 125905424130181) (lf 7379454317788934766616) (lf 125905424130181) (lf 125905424130181)) (node (lf 179226167328839) (lf 8855337975369133785142) (lf 179226167328839) (lf 179226167328839)) (node (lf 136904835915945) (lf 1108019659557224564) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359031) (lf 1044919782925025306) (lf 3359031) (lf 3359031)))) (node (node (node (lf 42334217674763) (lf 3277175) (lf 8560235114981610897478) (lf 42334217674763)) (node (lf 3154436111) (lf 9297996768450533867548) (lf 3154436111) (lf 3154436111)) (node (lf 120410953392339) (lf 88519813898248) (lf 120410953392339) (lf 120410953392339)) (node (lf 1684412239320891446) (lf 7748272099076415275020) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 7674638256168252850316) (lf 1116979577059827742) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 135802505322663) (lf 9371927861033094037534) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368537) (lf 1098966829294845966) (lf 14564368537) (lf 14564368537)) (node (lf 14020102025499227422780) (lf 891790796242731022) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 85837127663781805736280076) (lf 7822176171160722800656) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228309039) (lf 9150485876150976970798) (lf 4228309039) (lf 4228309039)) (node (lf 1056849) (lf 141298384650278) (lf 1056849) (lf 1056849)) (node (lf 3326229) (lf 1098968476816801814) (lf 3326229) (lf 3326229))) (node (node (lf 127005875314855) (lf 8043618169236979400728) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047028807) (lf 9150666024534118629430) (lf 7047028807) (lf 7047028807)) (node (lf 16175112365) (lf 639585915353808904) (lf 16175112365) (lf 16175112365)) (node (lf 3227973) (lf 9224470999834437779482) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 9463472261) (lf 3293523) (lf 8560235096289913225252) (lf 9463472261)) (node (lf 101716168335525) (lf 7600770212876601507868) (lf 101716168335525) (lf 101716168335525)) (node (lf 14631420108) (lf 9150666026733141884986) (lf 14631420108) (lf 14631420108)) (node (lf 8523702319) (lf 1125974681820774408) (lf 8523702319) (lf 8523702319))) (node (node (lf 918828892453707908) (lf 3506557) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11879702673) (lf 6715371534432717832222) (lf 11879702673) (lf 11879702673)) (node (lf 761941) (lf 1157540562082611208) (lf 761941) (lf 761941)) (node (lf 2039929) (lf 8559982881516640485388) (lf 2039929) (lf 2039929))) (node (node (lf 1252047979033116695) (lf 927841584031383587) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416622761) (lf 7379535391378320605224) (lf 12416622761) (lf 12416622761)) (node (lf 138003407855771) (lf 134151224066070) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056889) (lf 9076536752677232869390) (lf 1056889) (lf 1056889))) (node (node (lf 999887088878043278) (lf 7822320286348798918672) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 96718788214909369626001440) (lf 9372080992216517935150) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1990885) (lf 141303619682354) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 1126008766681628694) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1188989885655154697) (lf 3309923) (lf 8560181054193896308774) (lf 1188989885655154697)) (node (lf 8560118009301034123400) (lf 7822194192156302082076) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14027448463) (lf 9372081008709192351820) (lf 14027448463) (lf 14027448463)) (node (lf 1126035163149394130) (lf 7748380183268449107976) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 96217938927759) (lf 1116971880478433296) (lf 96217938927759) (lf 96217938927759)) (node (lf 64324987412517) (lf 8043591150937750011934) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426780905495) (lf 88520081686540) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056315) (lf 9002758782482003574796) (lf 2056315) (lf 2056315))) (node (node (lf 50029725442059) (lf 1117010363385823267) (lf 50029725442059) (lf 50029725442059)) (node (lf 16845856923) (lf 9150539916047970631720) (lf 16845856923) (lf 16845856923)) (node (lf 14832804045) (lf 1044923634571608090) (lf 14832804045) (lf 14832804045)) (node (lf 3326211) (lf 8560181040999756775438) (lf 3326211) (lf 3326211))) (node (node (lf 1351717) (lf 7895909108658213191704) (lf 1351717) (lf 1351717)) (node (lf 9445588753034933305504) (lf 9298239976024551850036) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1908841) (lf 1157552661676752978) (lf 1908841) (lf 1908841)) (node (lf 3522857) (lf 9002749782979330211866) (lf 3522857) (lf 3522857)))) (node (node (node (lf 7379454313395251101828) (lf 3441009) (lf 1107994367903711282) (lf 7379454313395251101828)) (node (lf 12684992677) (lf 6863008536317934354460) (lf 12684992677) (lf 12684992677)) (node (lf 14027432137) (lf 9371927891819419615318) (lf 14027432137) (lf 14027432137)) (node (lf 9298276040563618513076) (lf 9076743914961557405704) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 26939175837705) (lf 819740897712562204) (lf 26939175837705) (lf 26939175837705)) (node (lf 65424767508531) (lf 8043681222930297585694) (lf 65424767508531) (lf 65424767508531)) (node (lf 5973385289) (lf 738678859104550926) (lf 5973385289) (lf 5973385289)) (node (lf 139105067032763) (lf 9076743917160580661260) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 120409073901723) (lf 7379400270195359711248) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091067) (lf 9297969756748374245422) (lf 16980091067) (lf 16980091067)) (node (lf 17114587355) (lf 1157540563961659428) (lf 17114587355) (lf 17114587355)) (node (lf 3211535) (lf 84665750994966) (lf 3211535) (lf 3211535))) (node (node (lf 1026915284316102788) (lf 7379472332187444281368) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 127008023060679) (lf 8855364996966898057270) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803273) (lf 1157562559697469558) (lf 136905372803273) (lf 136905372803273)) (node (lf 3440955) (lf 7748524308352129875994) (lf 3440955) (lf 3440955)))) (node (node (node (lf 42334217805837) (lf 3424633) (lf 9003056051943247773766) (lf 42334217805837)) (node (lf 12819226791) (lf 8043681221830785957916) (lf 12819226791) (lf 12819226791)) (node (lf 120410819158163) (lf 141300532297761) (lf 120410819158163) (lf 120410819158163)) (node (lf 140204444672231) (lf 9224011624975863758860) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 14094123155) (lf 837761893560287267) (lf 14094123155) (lf 14094123155)) (node (lf 135252279746726) (lf 7379481348182792060968) (lf 135252279746726) (lf 135252279746726)) (node (lf 9150562459341049888920) (lf 1125988427059118094) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 16980549853) (lf 1125977980355657742) (lf 16980549853) (lf 16980549853))) (node (node (lf 990879889489084556) (lf 7822203192758487072784) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8523341855) (lf 8855364992568851546158) (lf 8523341855) (lf 8523341855)) (node (lf 1827025) (lf 1157540564095877158) (lf 1827025) (lf 1827025)) (node (lf 3293463) (lf 891803990382395414) (lf 3293463) (lf 3293463))) (node (node (lf 127005338427527) (lf 8043681219631762702360) (lf 127005338427527) (lf 127005338427527)) (node (lf 7047159881) (lf 9372062982216054931510) (lf 7047159881) (lf 7047159881)) (node (lf 16980418765) (lf 639585917232857096) (lf 16980418765) (lf 16980418765)) (node (lf 3162439) (lf 7748380198661611896868) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 9597689991) (lf 3318163) (lf 9003056033251550101540) (lf 9597689991)) (node (lf 101716168335497) (lf 8855148809891132719132) (lf 101716168335497) (lf 101716168335497)) (node (lf 1679437) (lf 8855365006862502707272) (lf 1679437) (lf 1679437)) (node (lf 1648386739964330030) (lf 7748326140072920563720) (lf 1648386739964330030) (lf 1648386739964330030))) (node (node (lf 43431850270731) (lf 3539327) (lf 43431850270731) (lf 43431850270731)) (node (lf 16174686381) (lf 6862963501421172195358) (lf 16174686381) (lf 16174686381)) (node (lf 1098999269854716114) (lf 1157559253780561928) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 113643749955258445145505848) (lf 6125057699778824273932) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 84628054252200188107210760) (lf 1144014369366392867) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16711622825) (lf 9150422822457658785832) (lf 16711622825) (lf 16711622825)) (node (lf 6241869909) (lf 137449758998550) (lf 6241869909) (lf 6241869909)) (node (lf 2105593) (lf 7748380186566983991310) (lf 2105593) (lf 2105593))) (node (node (lf 1318945) (lf 9298059812248247402512) (lf 1318945) (lf 1318945)) (node (lf 1564833) (lf 9371765743541136310324) (lf 1564833) (lf 1564833)) (node (lf 16443580645) (lf 141304022384690) (lf 16443580645) (lf 16443580645)) (node (lf 3178789) (lf 1126015363751493654) (lf 3178789) (lf 3178789)))) (node (node (node (lf 110510650499207) (lf 3260777) (lf 8560235097389424853030) (lf 110510650499207)) (node (lf 1425580) (lf 7379481341585722294300) (lf 1425580) (lf 1425580)) (node (lf 999913480378695822) (lf 9298122896727891165262) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 66528305913909) (lf 891787497708077064) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 113811198697607) (lf 774702701744513048) (lf 113811198697607) (lf 113811198697607)) (node (lf 4094074917) (lf 7896026205547059920926) (lf 4094074917) (lf 4094074917)) (node (lf 135804250415303) (lf 945844441829752844) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727732002907) (lf 945832893065084940) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 50031738740763) (lf 1144046255204073507) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124077) (lf 9371909852132142661672) (lf 4094124077) (lf 4094124077)) (node (lf 14832738461) (lf 1157560354500165658) (lf 14832738461) (lf 14832738461)) (node (lf 3482023) (lf 8560235084195285319694) (lf 3482023) (lf 3482023))) (node (node (lf 1315075283132653602) (lf 6715326495137909162008) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 21743894600) (lf 9372080995515052818484) (lf 21743894600) (lf 21743894600)) (node (lf 66527500509225) (lf 1157560358258262098) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506477) (lf 7305658335394219212826) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1006739467) (lf 3539313) (lf 1108000964973576242) (lf 1006739467)) (node (lf 1548461) (lf 8855256896282189807644) (lf 1548461) (lf 1548461)) (node (lf 14027399313) (lf 9372062999808240975958) (lf 14027399313) (lf 14027399313)) (node (lf 9298276040562678857908) (lf 9224416946743304585224) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 82209907429036952849072140) (lf 1134992876326117404) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 30239992635415) (lf 8855364983772758523934) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973286937) (lf 88520215904270) (lf 5973286937) (lf 5973286937)) (node (lf 1144052860663513274) (lf 9224416948942327840780) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 981886983952629915) (lf 6862900443329807499280) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12684992669) (lf 7896026214343152943150) (lf 12684992669) (lf 12684992669)) (node (lf 14967038111) (lf 1157559255659610148) (lf 14967038111) (lf 14967038111)) (node (lf 3408145) (lf 1098962979258581014) (lf 3408145) (lf 3408145))) (node (node (lf 30239724216359) (lf 7379508360984463310872) (lf 30239724216359) (lf 30239724216359)) (node (lf 127007486173319) (lf 7896161326730020814902) (lf 127007486173319) (lf 127007486173319)) (node (lf 9150666052579048063176) (lf 6051162634893771505672) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3408193) (lf 9224263834251578359834) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9887797121271134789642) (lf 3539321) (lf 9224480031222948347974) (lf 9887797121271134789642)) (node (lf 855780697969049742) (lf 8043708243428550230044) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 133605361344659) (lf 725157614459142152) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905775308983) (lf 76969169567756) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 5704687645) (lf 927836086473162787) (lf 5704687645) (lf 5704687645)) (node (lf 3825655861) (lf 8855220874082240544808) (lf 3825655861) (lf 3825655861)) (node (lf 14832853203) (lf 90170758299670) (lf 14832853203) (lf 14832853203)) (node (lf 8523833463) (lf 7305604285601620901902) (lf 8523833463) (lf 8523833463))) (node (node (lf 1302559) (lf 8855247882485865283600) (lf 1302559) (lf 1302559)) (node (lf 17114325179) (lf 8043735274921919152174) (lf 17114325179) (lf 17114325179)) (node (lf 1810641) (lf 1157559255793827878) (lf 1810641) (lf 1810641)) (node (lf 3424537) (lf 1107976775717404694) (lf 3424537) (lf 3424537))) (node (node (lf 1035927981128999046) (lf 7896161310237346398232) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 128107132035271) (lf 9150485882748046737466) (lf 128107132035271) (lf 128107132035271)) (node (lf 138554573095116) (lf 9002650693891923230728) (lf 138554573095116) (lf 138554573095116)) (node (lf 3293511) (lf 9224119724561060380708) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 13355835527) (lf 3473761) (lf 9224480012531250675748) (lf 13355835527)) (node (lf 128104984289445) (lf 6641584557038233780252) (lf 128104984289445) (lf 128104984289445)) (node (lf 1810637) (lf 8855392028460266979400) (lf 1810637) (lf 1810637)) (node (lf 16175145137) (lf 6125057697579801018376) (lf 16175145137) (lf 16175145137))) (node (node (lf 25840603750411) (lf 756683904920084496) (lf 25840603750411) (lf 25840603750411)) (node (lf 32439284441139) (lf 7822203200455068467230) (lf 32439284441139) (lf 32439284441139)) (node (lf 134155184283858) (lf 725157614727577612) (lf 134155184283858) (lf 134155184283858)) (node (lf 136905775554745) (lf 8560027917512914272268) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 118759605141657) (lf 1117002666804314147) (lf 118759605141657) (lf 118759605141657)) (node (lf 67624193450011) (lf 8043681228427855724584) (lf 67624193450011) (lf 67624193450011)) (node (lf 8389369941) (lf 747686059164614682) (lf 8389369941) (lf 8389369941)) (node (lf 3195139) (lf 9224119712466432475150) (lf 3195139) (lf 3195139))) (node (node (lf 270353) (lf 9372026932528314974224) (lf 270353) (lf 270353)) (node (lf 1548449) (lf 7822338320538517733428) (lf 1548449) (lf 1548449)) (node (lf 16443547813) (lf 1157552660871446598) (lf 16443547813) (lf 16443547813)) (node (lf 3326245) (lf 1108019656671526934) (lf 3326245) (lf 3326245)))) (node (node (node (lf 92919001325701) (lf 3211631) (lf 9003056034351061729318) (lf 92919001325701)) (node (lf 26941055082509) (lf 6862999529118679597084) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436448785) (lf 9372026966613175435342) (lf 5436448785) (lf 5436448785)) (node (lf 139104664576213) (lf 1107960283043086344) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 927837190414786694) (lf 927825091356811288) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 134702859460773) (lf 7822257243650597011486) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804653068487) (lf 1157559254048997388) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827243630651) (lf 1125976880844259340) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 10404369013426366930954) (lf 7379382255796850196496) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4094074909) (lf 9372062974519473537064) (lf 4094074909) (lf 4094074909)) (node (lf 6376087583) (lf 1157516374705487908) (lf 6376087583) (lf 6376087583)) (node (lf 3211529) (lf 9003056021156922195982) (lf 3211529) (lf 3211529))) (node (node (lf 99517413531813) (lf 7895918115857467949080) (lf 99517413531813) (lf 99517413531813)) (node (lf 47834058006599) (lf 9150422830154240180278) (lf 47834058006599) (lf 47834058006599)) (node (lf 1621361843598065704) (lf 1108013062487457896) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3195187) (lf 9076545766473557393434) (lf 3195187) (lf 3195187)))) (node (node (node (lf 15944059559947) (lf 3342709) (lf 1126027458379579442) (lf 15944059559947)) (node (lf 11611185293) (lf 7822257242551085383708) (lf 11611185293) (lf 11611185293)) (node (lf 1522266157846528083) (lf 9298276037806919712880) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 66528440148023) (lf 6051171644292049518604) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 97316511015049) (lf 918821190502735902) (lf 97316511015049) (lf 97316511015049)) (node (lf 65425170161687) (lf 8043744273325080887326) (lf 65425170161687) (lf 65425170161687)) (node (lf 16711885015) (lf 945844441963970574) (lf 16711885015) (lf 16711885015)) (node (lf 2072701) (lf 693632409685639182) (lf 2072701) (lf 2072701))) (node (node (lf 1946378253) (lf 9371657637358869921808) (lf 1946378253) (lf 1946378253)) (node (lf 4228341815) (lf 8043618181331607306286) (lf 4228341815) (lf 4228341815)) (node (lf 778333) (lf 1157562554194542628) (lf 778333) (lf 778333)) (node (lf 3522833) (lf 90163309215766) (lf 3522833) (lf 3522833))) (node (node (lf 1324087980348203042) (lf 7822239225953552613400) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1035945575462789254) (lf 9298122883533751631926) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9150666052579047833768) (lf 7748263089678137262088) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3522881) (lf 9224317877447106904090) (lf 3522881) (lf 3522881)))) (node (node (node (lf 95118293049477) (lf 3277179) (lf 9076897078030818508882) (lf 95118293049477)) (node (lf 3288703017) (lf 8043744272225569259548) (lf 3288703017) (lf 3288703017)) (node (lf 1089990970819895442) (lf 725164211529007112) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 140204310192311) (lf 1098955282677153804) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 151738242203676) (lf 810743593928343587) (lf 151738242203676) (lf 151738242203676)) (node (lf 8120639541) (lf 7822230227550390878248) (lf 8120639541) (lf 8120639541)) (node (lf 14832853147) (lf 10804936726) (lf 14832853147) (lf 14832853147)) (node (lf 1153061709118619870) (lf 9076491716680959082510) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 34636696870927) (lf 7822239221555506102288) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325167) (lf 9371900848231422787630) (lf 17114325167) (lf 17114325167)) (node (lf 2105561) (lf 1157562554328760358) (lf 2105561) (lf 2105561)) (node (lf 3195163) (lf 127550328553494) (lf 3195163) (lf 3195163))) (node (node (lf 22542605918217) (lf 9372080980121890029592) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906121) (lf 8043735281518988918842) (lf 128107668906121) (lf 128107668906121)) (node (lf 138553767592108) (lf 738665108095549448) (lf 138553767592108) (lf 138553767592108)) (node (lf 3391821) (lf 1098968476816916516) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 1204357) (lf 3195219) (lf 9002902910864219226148) (lf 1204357)) (node (lf 89462576903014139050622984) (lf 6862900449926877265948) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 8560262142083443769480) (lf 9150566947541339553850) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8523751471) (lf 1044909887320145928) (lf 8523751471) (lf 8523751471))) (node (node (lf 918820095555379332) (lf 3416479) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7583703057) (lf 9372026939125384740892) (lf 7583703057) (lf 7583703057)) (node (lf 7852433491) (lf 891801246032773128) (lf 7852433491) (lf 7852433491)) (node (lf 9150697582724241866934) (lf 693631311784656908) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1252030385236410391) (lf 963869282075574307) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12416639145) (lf 8855256902879259574312) (lf 12416639145) (lf 12416639145)) (node (lf 14967070875) (lf 141301337702422) (lf 14967070875) (lf 14967070875)) (node (lf 2105473) (lf 7748371179367729233934) (lf 2105473) (lf 2105473))) (node (node (lf 86441664369572614550798350) (lf 9371783738148436525072) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 499769) (lf 9372026949020989390894) (lf 499769) (lf 499769)) (node (lf 876579) (lf 127554154201138) (lf 876579) (lf 876579)) (node (lf 3440925) (lf 1044943972181000214) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40133852274697) (lf 3195235) (lf 1107976775717503014) (lf 40133852274697)) (node (lf 8560118009301034123428) (lf 8043537106642709839900) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5302181903) (lf 9372026963314640552008) (lf 5302181903) (lf 5302181903)) (node (lf 16846348531) (lf 9076536749378697986056) (lf 16846348531) (lf 16846348531))) (node (node (lf 9961593105864873598986) (lf 927820693310300176) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1482805) (lf 7379508364282998194206) (lf 1482805) (lf 1482805)) (node (lf 65426781003847) (lf 747686058225090572) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854497302812229816) (lf 7305658327697637818380) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 32437673631771) (lf 1117005965339246627) (lf 32437673631771) (lf 32437673631771)) (node (lf 16845873339) (lf 9298086847040151207976) (lf 16845873339) (lf 16845873339)) (node (lf 14832853197) (lf 1157533966220705818) (lf 14832853197) (lf 14832853197)) (node (lf 3285391) (lf 1107963581577969678) (lf 3285391) (lf 3285391))) (node (node (lf 303139) (lf 6715317487938654404632) (lf 303139) (lf 303139)) (node (lf 1450145) (lf 9371900851529957670964) (lf 1450145) (lf 1450145)) (node (lf 16577781927) (lf 1126008769299300422) (lf 16577781927) (lf 16577781927)) (node (lf 3326247) (lf 7305649328194964455450) (lf 3326247) (lf 3326247)))) (node (node (node (lf 110512261243017) (lf 3342703) (lf 945864778902454322) (lf 110512261243017)) (node (lf 11879686309) (lf 8043591149838238384156) (lf 11879686309) (lf 11879686309)) (node (lf 14027448521) (lf 9372026969911710318676) (lf 14027448521) (lf 14027448521)) (node (lf 139104664330421) (lf 9224263824355973709832) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 26939175854093) (lf 711654505380560924) (lf 26939175854093) (lf 26939175854093)) (node (lf 134153036538020) (lf 9371783745845017919518) (lf 134153036538020) (lf 134153036538020)) (node (lf 1108007568621101254) (lf 141296773808142) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 13946306040904549089338) (lf 9224263826554996965388) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 120409073885339) (lf 6641530507245635469328) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107381) (lf 9372080991117006307372) (lf 12685107381) (lf 12685107381)) (node (lf 8523603999) (lf 891802896977936420) (lf 8523603999) (lf 8523603999)) (node (lf 3244301) (lf 9224480000436622770190) (lf 3244301) (lf 3244301))) (node (node (lf 125906229502117) (lf 7822176175558769311768) (lf 125906229502117) (lf 125906229502117)) (node (lf 118211393167559) (lf 9150485880549023481910) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108608430249) (lf 1157560360539963508) (lf 128108608430249) (lf 128108608430249)) (node (lf 3473719) (lf 1098962979258777626) (lf 3473719) (lf 3473719)))) (node (node (node (lf 24740957921293) (lf 3309943) (lf 9002956972751445442630) (lf 24740957921293)) (node (lf 11142112670088899641358) (lf 9371783744745506291740) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 133605092925651) (lf 88520082333708) (lf 133605092925651) (lf 133605092925651)) (node (lf 1684415537855774774) (lf 8559928838321111941132) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 7674638256168252850312) (lf 1134993975837745182) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 104465954168998) (lf 9372026940224896368670) (lf 104465954168998) (lf 104465954168998)) (node (lf 16711885001) (lf 1157559254183215118) (lf 16711885001) (lf 16711885001)) (node (lf 14020102025498824769596) (lf 1044913185855029262) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 103914386186381) (lf 7822194185559232315408) (lf 103914386186381) (lf 103914386186381)) (node (lf 4228309023) (lf 9371846805035894243374) (lf 4228309023) (lf 4228309023)) (node (lf 106390194915959185433296928) (lf 891803996489564198) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3211543) (lf 1107975676205760534) (lf 3211543) (lf 3211543))) (node (node (lf 127004935774343) (lf 7527172385566955733016) (lf 127004935774343) (lf 127004935774343)) (node (lf 4899528713) (lf 9298239977124063477814) (lf 4899528713) (lf 4899528713)) (node (lf 16980517069) (lf 5682236760618164142088) (lf 16980517069) (lf 16980517069)) (node (lf 3260741) (lf 9224480007033692536858) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 11074084997) (lf 3342675) (lf 9002956954059747770404) (lf 11074084997)) (node (lf 92919941079177) (lf 7822131141761518780444) (lf 92919941079177) (lf 92919941079177)) (node (lf 1687756) (lf 9298239979323086733370) (lf 1687756) (lf 1687756)) (node (lf 8523472943) (lf 6051225685288554807304) (lf 8523472943) (lf 8523472943))) (node (node (lf 1171471) (lf 3539325) (lf 1171471) (lf 1171471)) (node (lf 16174686383) (lf 7379454321087469649950) (lf 16174686383) (lf 16174686383)) (node (lf 958549) (lf 1044923633363648520) (lf 958549) (lf 958549)) (node (lf 66528440393833) (lf 9002704739286475030540) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1253401) (lf 963870381587218467) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 7600896320263237877800) (lf 12416622745) (lf 12416622745)) (node (lf 16846119067) (lf 141303619682326) (lf 16846119067) (lf 16846119067)) (node (lf 1056881) (lf 9224110705267177717774) (lf 1056881) (lf 1056881))) (node (node (lf 999903581619609754) (lf 7896107262643771342864) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1564861) (lf 7822239241346715402292) (lf 1564861) (lf 1564861)) (node (lf 1990887) (lf 135250735710258) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 1044950569250865174) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1188989886728896521) (lf 3342691) (lf 9002902911963730853926) (lf 1188989886728896521)) (node (lf 8560118009301034107016) (lf 8043555121041219354652) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14966972615) (lf 9150539936938691559502) (lf 14966972615) (lf 14966972615)) (node (lf 2007157) (lf 8560036922513145774088) (lf 2007157) (lf 2007157))) (node (node (lf 113810124972175) (lf 1134986279256350736) (lf 113810124972175) (lf 113810124972175)) (node (lf 7852171315) (lf 6863008537417445982238) (lf 7852171315) (lf 7852171315)) (node (lf 103367511432038939215151126) (lf 76974471397388) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827377979499) (lf 9076545758776975998988) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 50031738724379) (lf 1135024762163740707) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004373065261210) (lf 9298113868637915480104) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16980353237) (lf 1157552657918656538) (lf 16980353237) (lf 16980353237)) (node (lf 3350935) (lf 9002902898769591320590) (lf 3350935) (lf 3350935))) (node (node (lf 29140078370853) (lf 8043483061248158040088) (lf 29140078370853) (lf 29140078370853)) (node (lf 5704884297) (lf 9372026952319524274228) (lf 5704884297) (lf 5704884297)) (node (lf 66528037642313) (lf 1098993768604794962) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391789) (lf 9076536759274302636058) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7379454317793297612932) (lf 3457393) (lf 1126008766681628722) (lf 7379454317793297612932)) (node (lf 11611185293) (lf 7379517370382741323804) (lf 11611185293) (lf 11611185293)) (node (lf 16174948557) (lf 9150666042126304673878) (lf 16174948557) (lf 16174948557)) (node (lf 9298276040563618382004) (lf 9224317867551502254088) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 44533509398537) (lf 900805692213190684) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339772698647) (lf 8043699237328807100446) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120901717) (lf 1157515273717448718) (lf 8120901717) (lf 8120901717)) (node (lf 140204578857179) (lf 9224317869750525509644) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 120409073868947) (lf 7822122127965194256400) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685058221) (lf 9371756733043346669614) (lf 12685058221) (lf 12685058221)) (node (lf 14967070879) (lf 1044925284308811812) (lf 14967070879) (lf 14967070879)) (node (lf 3244303) (lf 891797393312530454) (lf 3244303) (lf 3244303))) (node (node (lf 1026919682362613892) (lf 7379481339386699038744) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 118210990497927) (lf 9150512902146787754038) (lf 118210990497927) (lf 118210990497927)) (node (lf 136905372803241) (lf 5239505895649074839560) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506491) (lf 8560181047596826542106) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9887652997286160605194) (lf 3449251) (lf 9076843028238220197958) (lf 9887652997286160605194)) (node (lf 11745419407) (lf 9371846795140289593372) (lf 11745419407) (lf 11745419407)) (node (lf 133605361377491) (lf 134151224172660) (lf 133605361377491) (lf 133605361377491)) (node (lf 140204444672215) (lf 693631310174011404) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 3557007385) (lf 954855485616750627) (lf 3557007385) (lf 3557007385)) (node (lf 1107989974287311014) (lf 7600842277067709333544) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1794139) (lf 1157562552718147598) (lf 1794139) (lf 1794139)) (node (lf 16980549821) (lf 6051225688587089690638) (lf 16980549821) (lf 16980549821))) (node (node (lf 990895282853224602) (lf 8855220860888101011472) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819325111) (lf 9150512897748741242926) (lf 12819325111) (lf 12819325111)) (node (lf 2105567) (lf 1044926383820439590) (lf 2105567) (lf 2105567)) (node (lf 3326231) (lf 945847186716147734) (lf 3326231) (lf 3326231))) (node (node (lf 819750800968704134) (lf 7822338305145354944536) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 5973286921) (lf 9372080996614564446262) (lf 5973286921) (lf 5973286921)) (node (lf 16980418733) (lf 7305550239107557474312) (lf 16980418733) (lf 16980418733)) (node (lf 3211591) (lf 8560036937906308562980) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 11208302727) (lf 3375457) (lf 9076843009546522525732) (lf 11208302727)) (node (lf 128105521160359) (lf 9150296715071022415900) (lf 128105521160359) (lf 128105521160359)) (node (lf 1495245659191222284) (lf 9150512912042392404040) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 1974385) (lf 8559982879317617229832) (lf 1974385) (lf 1974385))) (node (node (lf 25840603766799) (lf 684626310546522128) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879653521) (lf 8043555122140730982430) (lf 11879653521) (lf 11879653521)) (node (lf 120960776315090) (lf 1107974028146950152) (lf 120960776315090) (lf 120960776315090)) (node (lf 113643749955257345633878072) (lf 738667308058443788) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 119309428007049) (lf 963872580610506787) (lf 119309428007049) (lf 119309428007049)) (node (lf 16711622809) (lf 9371783751342576058408) (lf 16711622809) (lf 16711622809)) (node (lf 6241869901) (lf 141304022384662) (lf 6241869901) (lf 6241869901)) (node (lf 2105585) (lf 8560036925811680657422) (lf 2105585) (lf 2105585))) (node (node (lf 270367) (lf 7896134284241535614992) (lf 270367) (lf 270367)) (node (lf 2105535) (lf 8043618184630142189620) (lf 2105535) (lf 2105535)) (node (lf 15638241445) (lf 945864784204152902) (lf 15638241445) (lf 15638241445)) (node (lf 3195173) (lf 1099005860212703254) (lf 3195173) (lf 3195173)))) (node (node (node (lf 110512261111943) (lf 3309929) (lf 9002956955159259398182) (lf 110512261111943)) (node (lf 1523884) (lf 7600842270470639566876) (lf 1523884) (lf 1523884)) (node (lf 5436465169) (lf 9371909873022863589454) (lf 5436465169) (lf 5436465169)) (node (lf 68727329169461) (lf 945830694041829384) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 113811198828687) (lf 783709901133471768) (lf 113811198828687) (lf 113811198828687)) (node (lf 64325524299813) (lf 8043600158137004769310) (lf 64325524299813) (lf 64325524299813)) (node (lf 122609976631495) (lf 1157540562351046668) (lf 122609976631495) (lf 122609976631495)) (node (lf 68727732002875) (lf 1044912086343630860) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 50031738707979) (lf 1144050653250650147) (lf 50031738707979) (lf 50031738707979)) (node (lf 4094124061) (lf 8855419032465845207080) (lf 4094124061) (lf 4094124061)) (node (lf 16980353181) (lf 1125988427864424474) (lf 16980353181) (lf 16980353181)) (node (lf 3514795) (lf 9002956941965119864846) (lf 3514795) (lf 3514795))) (node (node (lf 1315079681179164706) (lf 6862900447727854010392) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 21743960136) (lf 7896044233139708969014) (lf 21743960136) (lf 21743960136)) (node (lf 1621361844068098120) (lf 1126015366369067090) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3522861) (lf 7748380193164053757978) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1812045835) (lf 3178869) (lf 1126015363751493682) (lf 1812045835)) (node (lf 1417357) (lf 9371765730346996776988) (lf 1417357) (lf 1417357)) (node (lf 16174948497) (lf 9372081014206750490710) (lf 16174948497) (lf 16174948497)) (node (lf 2023543) (lf 9224470989938833129480) (lf 2023543) (lf 2023543))) (node (node (lf 82209907429036952849072136) (lf 1144000075715076124) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 65424633258023) (lf 9371873817837565493278) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120901657) (lf 141296774037518) (lf 8120901657) (lf 8120901657)) (node (lf 1144052860663316666) (lf 9076897039547911536652) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 981886983818403986) (lf 7379409277394614468624) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16980091053) (lf 8043600166933097791534) (lf 16980091053) (lf 16980091053)) (node (lf 17114587343) (lf 1107975679092113444) (lf 17114587343) (lf 17114587343)) (node (lf 3440913) (lf 1107970178647539734) (lf 3440913) (lf 3440913))) (node (node (lf 10846928735012546469922) (lf 7822230218754297856024) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1035945575865450695) (lf 8855392018564662329398) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 9150666052579048063144) (lf 6124949611188743929864) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3440961) (lf 8560235090792355086362) (lf 3440961) (lf 3440961)))) (node (node (node (lf 95117487743109) (lf 3187075) (lf 9003056058540317540434) (lf 95117487743109)) (node (lf 3288719405) (lf 9371873816738053865500) (lf 3288719405) (lf 3288719405)) (node (lf 1089990970954121427) (lf 1157503178686709768) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 135805995245751) (lf 891789696731103244) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 151736094523416) (lf 963864884028997667) (lf 151736094523416) (lf 151736094523416)) (node (lf 3825655833) (lf 9150368779262130241576) (lf 3825655833) (lf 3825655833)) (node (lf 138003542139091) (lf 141298250317846) (lf 138003542139091) (lf 138003542139091)) (node (lf 69827243728991) (lf 7748326143371455447054) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 17044242358287) (lf 9371756716550672252944) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819292335) (lf 8855392014166615818286) (lf 12819292335) (lf 12819292335)) (node (lf 2105565) (lf 1107976778603741222) (lf 2105565) (lf 2105565)) (node (lf 3473689) (lf 1125991174495322134) (lf 3473689) (lf 3473689))) (node (node (lf 1035927981531652230) (lf 9371909843336049639448) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107668906183) (lf 8043699252721969889338) (lf 128107668906183) (lf 128107668906183)) (node (lf 138554573095084) (lf 9076437670186895654920) (lf 138554573095084) (lf 138554573095084)) (node (lf 3342663) (lf 891802890870865956) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 13356032135) (lf 3490145) (lf 891803990382493734) (lf 13356032135)) (node (lf 101716168319113) (lf 6715371533333206204444) (lf 101716168319113) (lf 101716168319113)) (node (lf 14832738445) (lf 8855401035659521736776) (lf 14832738445) (lf 14832738445)) (node (lf 1153054011328954544) (lf 738665109035188232) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 43432789794827) (lf 810727101253836816) (lf 43432789794827) (lf 43432789794827)) (node (lf 11289668611578937106466) (lf 8043564129339985739806) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 134155184308437) (lf 88520081457164) (lf 134155184308437) (lf 134155184308437)) (node (lf 136905775456473) (lf 9002749775282748817420) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 972878685320454280) (lf 1144024264971190307) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 67623924949019) (lf 8855337967672552390696) (lf 67623924949019) (lf 67623924949019)) (node (lf 8389369933) (lf 1157516374034399258) (lf 8389369933) (lf 8389369933)) (node (lf 3219847) (lf 891790796242960398) (lf 3219847) (lf 3219847))) (node (node (lf 1319071) (lf 9372080975723843518480) (lf 1319071) (lf 1319071)) (node (lf 2105533) (lf 8855364995867386429492) (lf 2105533) (lf 2105533)) (node (lf 16577798375) (lf 1098987171535028294) (lf 16577798375) (lf 16577798375)) (node (lf 3162407) (lf 1126034055449444374) (lf 3162407) (lf 3162407)))) (node (node (node (lf 110511187370117) (lf 3244399) (lf 9224416963235979001894) (lf 110511187370117)) (node (lf 11068316686594672459788) (lf 7379508363183486566428) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7583965257) (lf 9372062995410194464846) (lf 7583965257) (lf 7583965257)) (node (lf 139104664576181) (lf 1125974681821003784) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 927837191354318991) (lf 954846689523687448) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 103366442524836) (lf 8043618172535514284062) (lf 103366442524836) (lf 103366442524836)) (node (lf 9076798002144061571270) (lf 1107974028415385612) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827243499579) (lf 7748524300655548481548) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10404369013426501148682) (lf 7822104113566684741648) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8389107765) (lf 9372080988917983051816) (lf 8389107765) (lf 8389107765)) (node (lf 6376054863) (lf 90163309215777) (lf 6376054863) (lf 6376054863)) (node (lf 3260681) (lf 9076842997451894620174) (lf 3260681) (lf 3260681))) (node (node (lf 95119098552453) (lf 8043492068447412797464) (lf 95119098552453) (lf 95119098552453)) (node (lf 1468220762757857351) (lf 9297996782744185028662) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 136905372803303) (lf 1157560359734657128) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277107) (lf 9224119719063502241818) (lf 3277107) (lf 3277107)))) (node (node (node (lf 42332338626571) (lf 3162487) (lf 1108019656671526962) (lf 42332338626571)) (node (lf 1433647) (lf 8043618171436002656284) (lf 1433647) (lf 1433647)) (node (lf 185823237144659) (lf 9372063014101892137072) (lf 185823237144659) (lf 185823237144659)) (node (lf 69826975031351) (lf 6124958620587021942796) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 114908697059465) (lf 927828389891694622) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424633159703) (lf 8855419026968287068190) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384921) (lf 1157540562485264398) (lf 14564384921) (lf 14564384921)) (node (lf 14020102025499227619420) (lf 738668406630432782) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 4093878299) (lf 6420223621556246741008) (lf 4093878299) (lf 4093878299)) (node (lf 4228341807) (lf 7600959373956556062766) (lf 4228341807) (lf 4228341807)) (node (lf 778329) (lf 91262820859937) (lf 778329) (lf 778329)) (node (lf 3178773) (lf 891802890870751254) (lf 3178773) (lf 3178773))) (node (node (lf 100617059377319) (lf 7896026202248525037592) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035945575865442438) (lf 9371909859828724056118) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9150666052578913616040) (lf 9002641686692668473352) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3547567) (lf 9003056027753991962650) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112710479093893) (lf 3309947) (lf 9224471030620763357266) (lf 112710479093893)) (node (lf 3288702993) (lf 8855419025868775440412) (lf 3288702993) (lf 3288702993)) (node (lf 1089990970954113170) (lf 738678858701897736) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 135805189939383) (lf 1107962482066112524) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 30238650343447) (lf 927837185984806947) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825541145) (lf 8855247895680004816936) (lf 3825541145) (lf 3825541145)) (node (lf 14967070931) (lf 17247387670) (lf 14967070931) (lf 14967070931)) (node (lf 1153061709118619838) (lf 9224065669270903930894) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 52228882915343) (lf 7896026197850478526480) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325151) (lf 8855401021365870575662) (lf 17114325151) (lf 17114325151)) (node (lf 1777825) (lf 108862456250418) (lf 1777825) (lf 1777825)) (node (lf 3244315) (lf 134148203626518) (lf 3244315) (lf 3244315))) (node (node (lf 57727112241189) (lf 6198817663272125448220) (lf 57727112241189) (lf 57727112241189)) (node (lf 1044953874766045382) (lf 8043744288718243676218) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 8523751531) (lf 747672307484508168) (lf 8523751531) (lf 8523751531)) (node (lf 3457357) (lf 1107975676205875236) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p43996 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cbe0d490ce965b06a48688d8c8e8b12645ec429f8a120a7c59687448f3b1cbc3ce4b2d8b3236140e987150e2615f42bb83a9074a0e7c24a8d8d0906166c2c98d450582362411381ff15fa2cbc3198b2c8e8b1d1414f850909de1c5c38985910c4636146c6848308c2201438d87e10bea442620a83b8971342bc4024745853e14242778b891b0a348c6c6858b0e2e1c4c2438461100a1c6c3a285f50bee108420a823b1962015c8505101874a0e7c16150df8e2e1c4c8804b898a122e22851c003214606e25c4c58b0b1e1c4c38a864b0afa15dc24b475f90ee1d7a14fc50909de1c54389871121be162c2c786d506362e245e98db10c9a0a7c16582d71b6a16942cf86851b3236b4250910b22121e9439587f521fd443602b815d0279442e1d2839f04be08d412882bea21306a40ec81f903fe080c6a68c8d001e439e12881cc853f162c2c787130e2a1934153864b1a56074c0d487170afa15bc1d28397053e1eec3de871b0e3e1d7c3f087a10fde218488582e91b6a442487384a1097e36b4333866507a20f345e681d70b6216d45e24bcd8c1e181c5e6510b8b16163c38987150c9a0a9c32584810352167c6d681dd03b6097c0ff82351a9a093c86d8cb6a21343a466f848103a60e941cb82e921ce16ac00e8431081e0f6420a83e107612f4e2c7858b03521c5438983a5073e4424231846109421204325910b054a1ef43df871f0e4e1e8441590e919ce2f4c2cf8dbb03b607e48598203192a003c16181ce97a7074c0d487170e220e941cb82e91b8e129c6d0843121ee19645f48bd30c021622874c1a921d1442e38a871105960b5c3428dc6a213163c2c581a90e2a1c4c3888807101a1c7c39587ef0f820a9415182cb05ae0a9c3268dc70b4a167c3428da11b76128487f50ef8c6618c4151909da1d611825d6c81510192e2618d90ef0b1613bc38b87150e261c445c487bf0f821c9c395882b101a118484e8bad2212317c30090fd187d44265d6862f0e261c441d2839f0c6a18c4622c2c317692eb631787170e260e941cf85ff0c16311431a863105862eb2622c7170e2a1c4c87e8c3897130c6c27781a90e2e1c54389871105463114884910b18ba318c30390f11711442e31a9106a20b44142c451098c6e441e2c48461220b20ac881c8431015311638b87150e261c4462291030c0644148788b8aa20b18bc38987110afa15dc31a863309323122881c7170e2a1c4c3888c5f0c663182622c62f0e2e1c4c2be85770bfe183488186350c66126462251038e2e1c543898b8521e308c42fb50ef8b1e162c0d487170e2a1c4c38890ef0b4a167c6cc8dad21e20b2c34284a121fe1fbc38f87bd218a3534880c2510bed43fe1f283c2a1e306a438b8713054a1ef438f87a10bee09440ed81ff1a9943be0e981a90e2e1c541d2839705d236d416b82a50f7a1efc38f87270f421fbc430882b21ce36b4347866321e22f92873c58b03521c5c38a87110b4236640ed81dd03f2177c1f083c10c12183c5f450df8a12074c0d487170e2a1c4c38883a5072e439c2c686230c4e1b4417490df1b6a36c416b90ef1b3243fc87b868f1b5a17542eb83e103f2076c3d087a50e3e1cac3de87f505420f0c319865917dd43fe38b871321fb102c2fa50ef83a60e5c1d490ef086243ee13a8238a1df36d416b81d3072e0e9417481a90e2e1c5487783e121ee1a3c6d685d703f2076c3cf87a110ee1c7c3f087bd076e18d415050f78e2e1c543888bed17ca18145e750ef8afa15bc26183d6a1bf074c1cb83a505d2163427787170e2643bc86f8dc70bea105420590f71b8e1c5c388857d0ade12fc6d084a717b62f7c87cc605179543de0e983a9072e43dc23188050e3608e43f08275076a00741f083daa1ef12ac68750dfa1de074c1cb83a505d2437a87ac4830771437e0d484ef21be1c9c3d1823904be077286fc7150e261efc40582a121be1182879c5890f4221e441350ef89de06a416b8dc721de0a7411b90f30e4e202c2438460a1e708ec3cc825103723562877c2d71b8e13bc0d487170e2a1c44243846110162034393872b10561f0415190ef18223034878c5ff0b1143be38b87130e2218cc2c48c130bfe303a873c7130e221b5418d90e6a1db118c15290eb901a20543e050e984ca0772873c1d303521c5438883a5072e0b9c34190e721d20a943de871f0f4206a438b871103ba18343018be8a1d306a485f50e785ae434a872c1ff03b5438e0d482d7217f162485f82a4a1c31c5438883a5072e0b9c34150df8c6a18dc5f550dd8f421c7c3de82a4a1b7057407e50d983520a7c86bc1dd21ab42343de50d385aa344a868cdc7219f0b5c15250cd90561622865c7bb219321dc3ca50c78e2a1c4c1d2839f057e1932862c2ad0545430e43b8744a1830abc2c482a3217f20ac85ec8430f7d1c864318720a177036c00a80bca173197c5c550b78cba30fa85ac01d001542ce6aa81ff1b7542c63908002a15f21dc3f050ad8e2a1c4425d8680a157077484cd0990f4142a62c4882d214f1cac3948002a14b000c851c79510ee1c62850c15d00e9427e00a800aa13b06a42c4509b878a1fbc84cc71f0e3b1c7400150978b120f1484ac827212721e43f747238e4642464148588a11f218c414508d90f21e825d5c7170e2a16d42d98baaa11706a40ee508983560a7a843c1ab0541) (q (ReplayFast.packedGroup 6 0x35e28e1c7170e2a16042be83a9074a089420085a30ba947061978238a37f0e941cf82bea37b0ee48c581b6a3771c5c38a85a3237308642eb51b785aa18c239cc7390eb946d684a8588a3671c54389857d0aee19343278625092d2c2e0088b0aa36316041d583a9008a03a28d7c7130e220b5c6e691ad8daa46a6196829ea347165c38b87150b4608442eb51a185ae18c28c6c8250b11451639a884e8bbf1c5c38a8dbb1aaa088c2eec5df0b16177232acc8907ca3242327c6550b1a193a5f6c01100152fa61d483a5044e08b45ecc00f213d2f2639c87ac972b088c0e64b0b849e022252bc6250b21213685787ec8e8b12b45ef46318e221c545f6871317de15f42bb91a10e8a164c2cc8dbb0c62127c5ec47458e221c545f6857d0aee21343a284cf092e2f624f1c28708861862442c33f0dcd1d1642687170e2617d42fb87110aee0eac1cf8745110a295c0418172910b4684388871517da1c5c5f4871317de1c1c2be83ab074a148c1a286e710d622141c5830106061cc458589e31096048430c8047087e2f223a2c7110e2a2fb43898bef0afa15dc31786310e8921ae1a285230d2e1b9c4358981910e2212426c7170e2617d42fb91a10e221c545f68be917de1c1c2bb83ab073e45145858301050a2e548d1869710d621b43988733110a213430c856308861b9c4c0834500f646328d1c7110e2a2fb426b919113c52e5638987110e2a2fb45f783a5073e18bc3198b9521be0b228cfc58107560ea403d80e887630ec43f5879d0371451638b87130bee1c541d2839f228a18948cf864ca3171e6c3f4c8150fd1451638891450e2e1c4c2fb83a5073e462c8d38b94a3171c4438a8bed1792134c38b87130bea17dc8d08bef0e0e18cc19f82fd0d2e21ac39888850dce148c52b80832315451638b87130bee1c4438a8bed17de0e948a285810afa18942c885c723454686388871517da1c5c5f487130b0215f42d685b10b5e2c2c5e491a12352166431285f72347468c1ff51a98e221c545f6871317de1c5c5f485b116160e948d685f7228b45145ca86331b1a437c388871517da1c4c5f78b950c6646a28d6c7110e2a2fb43898bef074a0e7c2cd82c1172a46ae3198d8d23530aac6aa51a7837a0b228d0d1a10e221c545f6871317de15f42bb849517b218c48d2c4851b61468638b87130b3246842fb51a38e2a1c4c1d483a50b2219342d481bd044d46862be8577092e1c4438a8bed0e2e2fa42d88b0b0e260e941cf8655233f06f415f519d8082002a8cdc78510d546661da91978b121f848cac8771049464e2cd85f6a32315f41d583a50239462e388918f2316295a8c7c57707560e7c0b9518d82e6295a8c5c7110afa0eac1d2839f058604745ca80ef13c546261cf8397053e0cba8c3c62b22f546160ff8b3a8e4b118c001880b10861c928c1c5810afa00342045181805e45fe3cf873b90ee1cea8bed0f303b945ee3898711222b142436947a78f4e44541e1517985aa43728bbc0eb001545d615c81b8a2e71c442ab8584a2e3173c355516f852206f41124a31a2de0ce419a8a30a2df28ac1a18a6497c711342004bc18cba196452b8bc1025e2f8a8b6c3970ade06428b5c143001545a60d0816ea2cf188c2c8516589c212628b1c56f0ae20eb23eac7d507192a668b1809b01322a628b1cac9012e2d7a8b0c225045e168c0fb51398d0a44e4341862900160f3c260515f8796002a342c6850b1e1a228aec7391045456e0ef82e6a2b31ccc4365157871a08fc8aac7d522a7221c3d74171834214d40418170903f1cdc40f85669003208440047b38f6621444454891912622423b3c8790ecd454627386a8a29f04fc404c8090eff218c3bf514d88b203b2652c5d30d55328e6528ca30759452e6ad8d5d075945260d1913d0afa0eb28a3c6270b2145160de834f0581450e2d18590a283164c2c8513f869e0a441d64119834604620c5c19f031544f60d1811ea277067c1b9818aa273169c2d28021001544de89987f0a26b0b2c083513390c61d3a3e4c8930f911e164438784a2630e3442788510fb144be404912d90c621ea895c24f010944a62ce8590a24f43cc0ec5125904e16223b5c8430ed52c5638b87130e2231043038c3a962715bc1d583970296063a360c58107560ea403d80e48d6b1c4c38886b50d6e1af43608c5a961b1c5c38a8b15161a16bc58946bb8c52438235ac7130e221aec60586b518251aee35d86af1811444e88983c0a24720543fa472f8f4e118c397880ea243005405d511fa1921e7a88ec7210efd442e38b87152215446e39787a6a2331e9c88bc3c5222b1cbc3fb471f8e3e1fbc1e2477d82ee04fc053877d0e9b21e43a650dd835243740ee50d783520b5c86b8b2ea2271fd440a87a48e4f1efc39391118e4a000a887c7170e2a16cc2da8be4a21716cc2da8c4e9a47129c658c3c508c62cb63f78879100d0a7e0d487170e261c4414f86d70da616342c786230c4e18ac5968d8d1b0a348c24185f50bee105412b8cb100ae43461dc90cf8fc21c6c38cc71900052cb618d90d1063606a438b87150e2617d42fb90df082a08ec8678b2d1aaa1eec38d8795036a07e42eb90b2a19f06a488590c52196433a885cd5921ea2cbc3f088770f75433e0d490cea1a306a46d88db5165e1eec38d87950e2e1c4c2fb90df04763534867c2ad0371) (ReplayFast.packedGroup 6 0xd43888717232227e438a80370b4e1a0c310862901531c4438b857d0aee0e941cf82c3093202a201bc631006a00cc38887150e2e317c8c889f90e2631841d2839f047e002c008800d006e0afc32e8baf18a218cc13042638fae0e32130c57d0ade0eac1d483a5072e064c26385a903ea07dc11780b707b6172c8d982459a1e044464a423f8e221c5438b8c5f0afa15bc1d58397047e197462884c301d6063a11fc7110e2e46444fc857d0ade08fc0758d130986098211fc56f07560e5c0c741418aee0eac1cf814102dd00de6c887170e220e941cf8011057e35641558bae806b08fc01987110e2e46444fc83a5073e00d40058037048a0b0c38b87150e261c442be856f074a0e5c2ce826305ce192c318810318a211a426091d30985091638b87150e261c445d782450b3a098c32642458e261c4438b8c610e2a317c31991b6806f1c4438b871318c21c5462f91bf175e18cc8db9191006a1c4438b89f9006e00cc11f800b237e091438a8c5f0e2615f42bb83ab07520e941cf83970c9e098c326858b0b2a089c24b804908da03ac23490e101b61b4c0b7832f18a20b9c6658bc119d5091638987110e2e318438a8c5f175e18cc4fc85810afa0ea41d282251676471412282630c9a165420442638e2e1c442be856f074a0e5c310862505de130c8f4426182063142122cd751aaa07f464a423f8e221c5c8c889f90e2a16042be857707520e941cf8011001a08948e29183080216842eb85950157127c16480a9988e03cc5d74037806a1c4438b919113f215bc1d583a5072e023c0c991f315cd00d61d48397015209d401980370e221c5438b8c5f232227e418184d70336016c1d483a5011e00d4011800d01b604544ce804900961dd41fd8733044e1d5c12780d104fe2d1201ac035047e31ec67d87170e220ea41d28d0b045a02aa054ccfb0e221c5438b8c5f232227e4181819b00b61c4c6308707170e09941318261198e02a401a81ad049e2d141a1915681a745541c640ab84062cea01bc7110e2a1c5c62f919113f20c0c26b819b0e26318438383a5073e00dc01181150ef21cdc43980ab0b5a1a5c317863305862eba055c7110e2a1c5c62f919113f20c0c26b819b006e008c08a87730e621ebc67d83a9074a342c0558227230a33da055c7110e2e016c3898c61035a093c5a28343048900de1cb80ab075209d401b40ab99f6340c8c880ab04be034c8f68035047f165c86f40d3811e00cc38887150e2e317c8c889f90606135c0cd805b126a008c00680db022a2674024804b0eea07e41f0873303b21d5c3d280d30e5610dc3fa83c081571c4438b8b87006e02a604787110e2a1c5c62f919113f20c0c26b819b00b6008c06d8115133a1dd413c87330eae034201bc035049e08d201acc7b19f61c5c38883a9074a089467b81fd167500ce3888717232227e401b8033015202ac11a807b081d00ce38887150e2e317c2c0856f07560ea41d2839701ce005c01a8033032627ec2ee8ae723e6342a01bc7110e2e0ea41cb899d23ce0f3c01180150032005c01b8c27088208fc2d68c3d04ea2e1a61ec7110e2e15bc1cb83ab03262b9c38a8c5f232227e418184d70336016c3838279012e0364663875723d61ccc32b886d0d2908fe3888717133a479c1e78037184e110400b802307520e9411381ad0e221c5c8c889f90336016c3898c61049e2d141a1827f047e03643d788870ea90f3e8f387110e2e26748c889f9079e47c4613802723ea31dc64487170e2216042b78435084e30f28fac0090e2e1c541d483a500362fa463d822523d6165c2cf85d4a3e31c4438b919113f226748f383cf22bf15f42c0840083c3078413a43cf8012001438b87110e2a15bc1d583a9074a0e5c00e801f032608b41128ae70b42165c1e785d518a2457c0808c3d0132331a8f3c7110e2e26740048005232227e40cd805b1676009414191f1238a47d4399875701b2034421b808f187a457c8f351f58506009438887150e2e317c18184d703361c1c2c0857d0eea1ea4436811523ea101c2d682090d2a074c32b91eaa3eb002400287170e2215bc1d5839722be007461e8c770326026457351f18e221c5c4ce8b3b050646444fc80250e2a317c18184d70336016c2b783ab074a0e5c00a8019002e064c57391f101b21d5c3998775022a47ce07f82e70c6147c638887170b0215bc21b8435187947be3ba886f0ead47b62c0857d07520e941168407238947ae38b87110afa15bc1d28397098e0bbc8f4cc51020618c21e7c7170e2216041d583a907a600641e78c3d01ce309c4ce8027013231da8f3c7110e2e16041d483ab01ce26742be84410802309a3e2c8930f8947964108778a3c70f9c64a51e18036002a442c63311090bf617e8696a36f36346ba83a5072e343c17391b6a39f0f9c53749fb8e2e1c444fd85af239d27ee38b871113f6309a8efc5670eea21bc40d47358e6a1d628eec7bd10c321e443051db863e42fa8ecc1a7035635128ebc20f2399475616c8630a3a71c5438885a50d05471e2ce864c8cab19541f891c6836306c48e8d18b076d473e2da8b3aa39b16740e749fb8b622c824fbc9fb0cba27da8e5c4c10d01472638a87130e22318c32e8c56a2930ea41d2839f072e005c8a451c787ce36728e2c7170e2a17743888c5f13f22cec61385b500563242869cd9121a6))) (q (ReplayFast.packedGroup 6 0x10fc5da85b1167e08bc023849f087727f40798c4885fb10ec17e443f8f5e36ec6a887130e220e941cf8c7685fb00cc3898711185610fc38a8c6309a6010c1dd85af07e61fe44108873023e1ebc38383a5073e0b245c682fd176910ee389871118560eac2c083a90046039c21d899e83c3166c86f411f835a010c3d787130e221c546318033075616041d4811f133e039c0f08c2b0b5e31042ef4209858607420f0c7af0e261c4438a8c6300660fec0228c41167e16c46dd411f80861ebc38987110e2a318c01983ab0afa15dc1cf81e1041205cc544811f07f6127c6208c491b7632f407a85b100ce2ed459f81bd168d047e1d581e1001e030c08f857d074a04740254209804600cc2218287033a010c1dd87130e221c54631805b01b21d743ac87df10a2208c3fd8777041230ac2d784d307e5082601180430f5e1c4c388871518c600cc38383ab0afa15dc2b7839707f6127c62484cf1882339c6dd85b1091a2cfc2b3804713fa0c0c62f811483c3082400881e08cab18d4622445b8c5242b20f0c7130e2210ec61583ab074a15f409089fd023e1ebc2bb81e1191110ee388871307560e942be812113fa1ebc0138c4119290826388871307560e942be812113fa1ebc2bb839f02e63222021c7af0e261c441d5857d0aee0e941cf8043041204840b989fd151203bc62242098e261c441048a8900861c4438983ab074a15f409089fd0f5e15dc32a4209823e1c4c3888209001601fc03e843b168d08263898711041230ac2c083a90756010c073899f0f5e1c4c38883ab0afa15dc2b783a5073e04840b789fd01d6051401384990982316c6468c4908b6315a104c04322bd07863d787130e220eac2be8577074a0e7c090816f13fa002c0759165058631240798bb480871c4c388871518c600cc2c0857d008616b42d783ff1855010e38987110e2a318c5f78c1117de318454380430e221c4c011820910aa1f7c3d6884f10a221c438a8c630e0e078459f8047044627f426b8b8d0d2d082601987070c31078610481d303c10c06180820888771c4c38b823b0bf5010e3d787130e2200cc1d585810afa15dc1d484430876267c61680e5008601e44fe8c8995121956078865498ef0b2415c8bb498c300cc3898711050a0a1c59f8045133d2fbe5f78a8799c6367438987110b0215bc2138a8698831ebc38987110afa15dc247865497df1c5438b85dd043207862c0856f07520e5c0f04b8d8f5e1c4c388871518c615f42bb83a5073e0b2424f8bb50c6a3122543c4351881195624f8c48823f15bc1cb811f002e00642c083a903c310d413a8bee823f1c4c3888a8718560eac2c0857d0ade0ea41d2839701ce267c0f0801f023e064c4fe8ae9004e31dc04b82751719078632a858107522a1c38b87150ade0e5c2ee843503c22fbe38987111882318401946558e221c4c543865518552a1e64487110e262a1c620475b90421d6a543c009000a1c4c38880330e2a15f42b783a9072e18245c68275229207a400b801f13fa2fbc89c8a86991316042b783cb086931ee143844301a931863048b8c98bf064c0c28ae898a30eac2c083a901d200540724a87898e2a1a623cd0b095236b261ec5810afa0ffa613c00d001530461808303167e011c4fe4c0b847602325e0c625218d2ebe3108595170f167c2c84a858b8e16423d7ca850f5d2a1e389871123922a1c62b478b90421e2a5a2cd9121da36d259dc3df07b216842044b178e2e1c5458b4a8584a22a1258bc5a10bad27de38a871113ed2b9e3108590950f040c6894a858b3209861d2839f04c1299e2d48a1b8b32164239bc737150a299c09a8a1a8e6f1cdc5638129181527e638987110c461b524cec431082521b638987110dad1ebe38b87130ef316642fb4775a26218623abc0330e2a1c4460885b1162d1cde097812715c91cce6b88dbf01530b5c6c440338e2e1c442bb83ab073e00cc0548173150d1cc6230871b900a1c6c3f083b284ef118411fc80501571c6c3f083b881531c5c388857d07560e941cf811d13f203bc5d782bf0586167486f4037874a0e5c17385a705d500d6232849680671c4438b8035175e02ac019919113f203bc5438037001603ac05440378aee0eac1cf816e806b00d405583a5073e440415f859d049e073201ac035074a0e7c15f82c32346083c0de862f0e261c4438b8c61168a0d0c01b8ae7006a00cc38a8c5f232227e418184d703361c1c2c0857d074a0e5c2048c270caa16a41ed823f03be2e1c1b58277071a1f5c399886d0d26195c175423f8e261c4438b8c61068600dc573803500661c5462f919113f20c0c26b819b0e0e18c40fb80ff06ce08fc4ce827f004e1cae1c681150fae0f3e4378774847f16041d583a90162039a055c7110e2e46444fc83a9074a0e7c008800d015608fc117859504c30afc8d940ab8e221c5c2be8577074a0e7c055423f801a464438b87150b0215f48e29183080216842ca85d6806f0e941cb803705d600d401987110e2e46444fc871318c21c5462f85810afa0e941cf85a7047e002c008800d057e2ebc31980a90c5242b42008c27238a19548e1859523c63682054c7150e2615f42bb80a9092e193a11fc7110e2e0e5c2b783ab031e048c32b871518be46444fc830309ae066c02d871318c21c1c0a080eb150e02a429183450c5e05948cd8692806f) (q (ReplayFast.packedGroup 6 0x1c4c0dd8d8913f62eec57990f113f61c5c38a823518ae2bd2579c9fb046e315c59c41bb81d630f45f4858b0e2e1c4c16a8d0b13f62eec0dd90f10e2e1c542858b6315e506ee5f48c3d05aa342c4fd8237161a2ce411d829d0c0a0f143f681e110ee33dc3ca81ff03752eee2858b368feb12845838d711b1206a43fa831b21ba0a943fd8b99a22e1f0a5a3cd7d1b862eec5834a8981d6313a0b7c7150e2205bc01b86848eaf06a48be467f863e34ba0b7c39f072e0cbc2cf858f0b161c543898711075615dc2b783a50cfe063c5a387571afa35c46b28d1f063e2c34238846902de192c39b8d7505862e623abc39709420e7c19782370e2e1c4c5dd87571b122fd462b8a89181e2c34358847118092a2638b871313fa1acc62c847117d230f45444c57835208ec30283c50fda078443b8d450f2a07fc0da4bf59b120ea41d281e1044e30f44fd47578b1e162c38a8713074a0e7c16a8d0b19e60c7c3ab8b0d08e211a432582c31a1e2e661578b990d622e5a586c71517d230f45868b390b6616c45fa47579a160ea41d28757185b07841134bbb9b2a0b5468b4b47873e0e5c19787f51afa359468f8b3d8bc206ac8ed47f58c62128411c825f0e2e1c4c0d481dd0f4a20543fa83c50786109430283e117762f9c3598dc3160e104c2388be885431c5c389857d0ade0e941cb82e914aa0a8425f8b85167a18c45ee8bdb185a243c37a86050c0e2d1c6be4c2d872e0e9417486311b9a35e46c88db5185a18c40d487170e2a1c4c12f860704722f9c5f2831b17a71ac45e942a18afa15bc62b82a0985b1acc86e42a198b6097c1cb83a505d230b45c2858f0b161c5438983a9074a0e7c1cb86310dea35f46ca81a903ba1e8443c87bd05420a9c3268dc9055a07848a54c2d970a317252ac397074a0ba46d48da51ad230b46c047298fe2178437a8863107e185203ec397074a0ba438b863118ba1bd46be8d39035207745c687a5102a1fd439483c50006181402b812b198601f452a4c5d9b9a35e46c88d35063e437262dc3970afa15bc1cf8239065e315e0758c45898e31125f9cb3d17e6369259ecbb51679312e38a87110b0215bc1d4839f072e33bc6698cd7035230c413a84350472178418d832f1896337c62a8c570942304e609868498af06a45e24c5589de104a624c7171891312e11c831b19ae03ac6258c4f8cfe3112626c60718712d5638b871116aa2daa625c717198e0b54624d0dd179a18c2618cc3119dd30ce12f90dc985300dc2608684983f1c54388803318aa16bc6114c0d9796196c6194ad98e2e1c54627865b17b512662be857709320eac1d2811d0ade12fc6d28db51a26371c24384a915b22f5407f89f497e736642558d02976b129c2568d0696631c5c5984b85976a33ec86982d91ac92ce64fd87170e2a2a243598b0d181a16d45f94a898e2e1c543898a88966f1c5c38981d50c0e2ce43588b36967b36d42548d128fc315bc2be84c70e2e36a46e18dcd1a2e27ec25687e116632cc48858c1e93f71c54388803313f62cf42d98c2896cb1b1c897846296c72be45b18b8495f316c42d98b6495e71c4c3888afb15f21ac45794af5970a2bd45b1c5b516c531162c78c418a1611fa618c397074a0ba46698ceb19ae30b637a91a098572d646df4b358e2a1c440198c550b622cd2612cdcd1b521c5c2be856f098e345c25682d917b52f4e8778bd28fc3162c38b87130c0a0f143f685f510ee10543f0887098270b2c85f4bc78942426a5e2d10508c52c1e38b8715160e443c5e285b1178d3046406846297df37346ca8db905ae129c39781dc977f35640078c98976b434c16b82df19fd2e366e690d71b292c266b8873321ba3622583c7170e2a2c1c58485af16052c9687981da96472c8c59285af16312cf638a871113f62cf25c0c6f50c29177e38a87110bbd2d7e38b871516de2db42d78b5e96b3342c6c486f523a92d5661b86071861177e2ef8b590cb619645aa4b598e221c542ef86310cba2e0a41ec87910792d1e88c81dc966716bc5994b3f85ae3612574cc4b0d66313256ac82f0b112a6e007800a9513317459c85b518492a1e389863117721ac45df49fd8d7e1ae4021498b8c0a25bc04c8aa090e30f941da47fb8c1e182401947ad8352449a3d3c7170e222b5c56a860715351e3e2c4909507811d761f2874f96be306c3038c148e432a644c5405382ee029c00187210e9d0146029800500a11d6614980e48cab153438245df96b242e45c0440588ae0a6c0734403880615ec202444d889a149c2c244d388aa039222dc7130622190c3534173834205ca21dc3450dc909163138b868283136c2a884470b090486001911d0271010e388871309a610ec021808f0e261c4401983ab0aee0e7c0908023002a036c005899f08b60674143844301ae2a243a9816f22d605040a288930246304c5748c5b0f1e0d8429e818682431ebc1d2839f0e221c4c2be8577093e312438a8c630caa1c4438983ab074a15f409089fd0f5e091221dc00d002210ea269d18f08b62a22267c6270da9116e3d787130e2215f42bb83a5073e127c62480f5188910fe3d381da85fb09bc11c411f8b4a116a021c11f00860bf421f83fb08771ebc3898711075615f42bb83a5073e0b24090849f08762ed221fc2fd023e1ebc38987110e2a318c019857d0aee0ea41d2839f0592) (ReplayFast.packedGroup 6 0x1fec57b474f81361d3c1d485a90b422a223a7c043011e026c2d48397075209d411c85a50b421c440d88b55079a1d3c6b88dbf04ca2dcc37a91a91b851d3e3a787170e2a265c4fd41b18086023c2d48397075209d42d285a1074a0f241e881b11ae236fc13287e185d2177a0ddc3a5073e0afc38b87150e2630e461d91ab173d026e2b78043011e06ec388858f0e261f8436a832d0b4e15f425f83ab22da2fcc04d499796462ba45af409b8ade1604021808f086a103c2c587170e2643c4021808f046a2be4360809b15a2025c4cb47e18376169c5f987e0961f2ce44fd8605161d1f860dd8ba90472078c0f5857d0ade169c25f85a30fc12efe2138d9c8fc330f43f04bb5981a30da5d4c1bb0b4e2fcc2c587170e2643c45d447e18fc206c46154ba9873e0e5c197857d0ade06ec2d384bf0b02010c0478435046a2d5420784130d820534593caf90137026c0508958837706ec5934af58e2a2bd25bfc08f072e0ea413a856f0b0210d438b87151ae22dac3a789fb16462ba63038ae896471c5c38a8b22964f010c0478397075209d42b78581086a0e94174857d097e1c54389871104720c6c5bf8a55164e1f1c5988427035209942ef8b7316de2dc46c88bd31b692dfe021808f072e0ea413a8239065a2dfc8c48b6a964f023c1cb83a904ea15bc2c084350afa12fc52a842716a92c3e59c87150e262c9c3598b0f0b622fea598cda9166237323e3c7c71af12e0e8d78d9496ff163c38987110da60cb427791891ad22ea46bc4b6b884e35a257cc7170e222dac57bcb7f0c0a2e0a57acaf515f22bdc2d78aec8f8f35a42538d6c83631c540d887c69753348c6b64b3392fe025c55a4b31894e36e20d8c7151662442c599416f875615f41d2811d00a1010e2c787130e22010c369850900861c442c787130daa06c466b816f0b4e33ac0d585a919b61b4c277831b0b161c5466f84a708c6203440a87c105460a9c32682af19cd27de1d2839705d512660d582a483631c442c7871300861b54196856f07560e5c0c787110b1e1c4c02186d3181e1b52021c16f073e0e5c24c826f036208e419780430b4e16a42be856f1889010e1cb816f0b4e0e94175816f093209bc11a81b10036002c2d485a3187a0e7c2d3857d0ade12fc11d81d30b1e162c38b87150e260ea41d281ef03f206fc11791d9004600f415f864d0bea10544fb85e1008636445df82ab0f71010e02185de93ef47641d483a5073e0e5c6dc8dc9229636541558487237912662c7858b0e2e1c543898cef19ae17840d585f703c208ec66787b9054e0ab43268ce6836300240b785a70b52168c0e9858f0b161c5438983ab0afa15bc1d483a5073e0e5c1378235047208ec197814f01d6052408e84bf006e02e40f781f9082201ec8cf91b1041e476415f864d0932177c0218da91b8636e46e4914b1b2a0aac24383e50361010e5ac86f5183e18c40218bb505b2340a3e3cb31184216c458d47b983720d962c491950f29099e0d391bc80871c443838043006618c44fb827b06ca066c17b82670f7221443ec87c7071a0b8419f8103175105be2c787130e2205bc36a86d3065a0a7c1d88509162713bc60c8d6c876335940d5831b0b1e162c38a8713189505be0b785a507622c4c6184b47872e0e941748b85168e2c1c6154b138b422fa42d28397074a0ba438b871308622c4c6288dcd1af236445c28c490d662f9c3028bd098a316941cb83a505d2168438b86f51afa370c6ca82d7160e43dc1e6865921f22f6a589c5a5072e0e941748b850c6102a637a863113f602a46b843b182de16942c7858b0e2a1c4c1d2839f072e001c00482e9186226745898431081e02ec20a8c5101d611c4236832f170a0f6432582370c620f84161823b00f646c40e790f70762196487c8ad8876347646c88dc707623562628c40f082a16941cb83a505d200242d0858f0b161c54389857d0aee15bc5c284c307b20f8424b864b03c243dc6288dc31b9a1a3c6e44c51a3b22f862f091988763123c15783b0950f2a1c4fe87130c622a1c3598be0989f1bd439b416f8b1e162c38a87130e2205bc36a86d306360cb4277829f1aca06ac2848d6d1832312e15182a70c9a0abc6ba4c198b1e162c38a87130f82205440684610902192c2418d74964f2c9c2d98c1898530f143098bf50fe1303e2c587170e2617d42fb8257081608c40608c51017d2cde4fd8b37160d300e303860518034464845474f8e2e1c443a74bffa226422a391c7130e221c8c4fe8c030d6230025fac863107d2f060ff8b1c977718c43028bda973742343f14b639a7244346614b0d818602ea574c5b518711c8e389871115d22ffa150c6c70e4621ea0b7cc4b054205bc0dd4b01835642fa417c82f15e717842c44a89874a30b23fac425082506ee38a87110afa15bc614416f8b3e05bc6b48d9d1b0206ec0758a8917d230f458382d51a0506ee6d48d811ad20e7c1cb832f1a4e08e418f825f22f2340a0b7c59f0b161c5c38a87130e2205bc0758be9187a2a2434284a1168e1fd40dd8d711aca27ec5798b0106362c348788af58e2e1c5457a4b0d9aca06ac2c58605078a1fbc0f08879178234f43de90c51ae92c065f48c3d1ae227ec6b2858b0e260e941cf8b0d053a1acc0f08bc105822e6c5d58b0095e706ac2f084a10ff6425a0ddc4a101d630f45f4858b0e2e)))) (q (q (ReplayFast.packedGroup 6 0x36545c18ae98c62373468b8c25095a300a4fecaf7053d1e862be856f097e074c1cb83a505d21c5c5c28bf316122ba23c8c32d047102ae1e6858d03a606a401b87150e2202ac59185e10d061a0416584a11b021aec6cc8589105a42fc40a89fd18211ad613a823481570f342c680370e2a1c443c880aa83bb06a40ee40ab815608e412f85e115dd02ae8c486b501d6142c05541dd8fde1e841e287fb03b91e46341868109420b2c0d485e1164e1e441e24b278bc206a48da42a18bc21bd415040ab879a1634209841108fa11fc2128415090212841e280ab0fd92c8e6ce81d30b0215f41d483a51b4a2c4e37a81e1044e0ffc4fd47918ff645f235ac79116250f360e98037079a1aec34444cf853e0cb43898711099d0f3635a83cd01d6074c2c0856f230e2bcc21a8be9187a2d1a1e6d18903a60a7c1cb83a505d21ad401b87170e2a1644312823904be0f3457785e11b2a37346e482d70d1e18c42ff8be495df074c0d48589104e21e43d08b8521151e4612f8ae88d6b15f42b784bf03a606a438983a9074a0e5c59182e90d6a048c11c825f04ea023c5c28bf30c6207745db8bdd0f4a0d8c3598339102a0c8c3b687cb110e1e445748da518da340c37c818702192ba60e98b85072e0e94174857d0ade12fc5f9871715d11ad60e98397074a0ba42be856f097e06a42bb839f053e144452a823904be0f3411b86b51b2a34e46e68b8d16622fbc20882d7025e05c452846b58ade15dc14f851103a60e5c1d282e90e2e1c5435a8723150e2bbc69a8db51b220c7c2788c07180a16c43d64b238afa15bc25f81d30e2e0e941cb82e923120cb452a8b1304be2e145f98ae997762ba2589c1d323120cb42be856f097e29541cb83a505d20c6c5898b230ff6177c6c88b8518912c8e0e98a550afa15bc25f8b1317e62d52589c1d3072e0e94174857d0ade12fc38b8425170a2fcc5748b098c62181c5ed47b983561ee2583cb9905492bee84987bc8d1300dc38a87110afa15bc1d2839705ce130434446379af206ac6b487130e2215f42b784bf1ada1f1c1e287ef10f21ef4403846308be13bc31b82a3063627f436b8d7c8c6f120438a8713054e193c6ba868f0c6e314a57cc31b21b92bde3898711065a1ccc36b4aef894e2cfa574cb8517e6300256bc1e1036a352254dc03722811ee615681b2879b370c1e68d888ea30e5c1d282e9170a18c48c4829f0e2a1c4c62e8ad70cb212b45f586b31a2d1d3e40a87508137069c3dc4043895a0f1201bc043074a16a401b83a90b4230b2021c56f0b02010c0478a9b086a00dc0f1809b04722bcc3a74ad7872e0e9417487150afa15bc5c284c70c622edc32c8bbc9537010c047856f0b0210d404d8af3072e010c04783a904ea1d3c11c4a89956a02644bf499780322a6a33fcad7012e2662029c05900a502a638a8711015242dc31840a98cb2197c5e740378136010c04785810ade02a42d185a9086a19fc5df8d89006e097c57981ab008634bc02c80531a1500de05485a30cfe169c6df82390e9e0cb46e1803716b119fe05485a90ade1604021808f086a169c4cb8da5084e19fc0a44997815216a42b785810086023c21a899713f6052454484270dea36a24cbc0a90cff16a42d18c3c8153010c04783a9072e09d405443cd8cfe2c220d8c68f0cc9052638b8b23029216d42d88c1482931c5c38a8c390b66305a054c09b0086023c38b87150e220eac11a80a9036216842d28d791b7e099457a83c90762103c57986c122da262c0a441b18152010c04785810ade06c457b8d790b3e10d45b583b11ae106c6054823900862bbc6b48d790b3e2dac5bf83e1132d02a604d81b115d20f348c380a8879b195c1d2839705d102a62d085df079a2bd40548dc295d306c432b8043011e16042b783a5072e2bdc21a8b6b05d22ba257bc2390136010c04785810ade462421a8af38a16104a574cb510e2a1c445b9865b16dd06c611c80430e2e1c540d885a10bba0f845778d6916d6265e6b283c103561fbc43c88270e9e0cb45798d7c8e9f0e7c1cb8a89065d06c632b82390086023c1d58ae915de1fec0d88997065a45b468f87a702ee33ea0d8c3c90e9e06c2577c26500852ba632b85aa9513026c2c7917a90fb0f1433287f310cb210c43241b9834e06e23f0c84310f90ec638b871515de2dbc2d88b6c829300cc5c585b115f5026e04d85a9075216841d28c2d0086023c04d85a9072e0ea413a82390b1e1c4c38881490da60cb48c483b08293026c2d283970b520e9417487e10086023c1d4827504720c6c0a484a10b42265c2ef8d791b222e1486e49978e2a1c443fd82651ae235e46be86f5006630fc2d88b288fc3010c047809b0b520e5c1d48275046a16841d58581074a0f241ea87e1044e08b412781bf01ca464402543b196260ec23f0c043011e026c2d48397075209d40a484a10b4a16841d2874f04ca2bd43f08dbe8e9f0e941cb8d711af227ec32f82e9160d1cce287829e8293010c047809b0b520e5c1d482750b4a16841d585810afa15bc1d2823504721d3c3998227045a093c0df801901ca002c0a484c3084a2c9a0a4c3ab0ade0e5c0a481908e671d3c2128043011e026c2d48397075209d411c831b0b4a16844cb83cd0ff62bd46b88dad082606a42778d890e6643b24cbc74f0086023c04d85a9072e0ea413a87170e22) (q (ReplayFast.packedGroup 6 0x1f2054c5e1170101f652a81490b0215bc1d4839f072e01f421a827515e6470203ec149015600dc03e84130ea2052403e8af3073e0e5c197823904be2e141cb83a505d218c487b8c5d0cb202a43028ad880fb0e5c0a480ab073e1ccc285832f047208dc12f80b50f4201f4005475188de450203ecb8500fa3174256875119f51e8601b847522811cce0a48411015600dc38b87150afa0e7c1cb8733065e03ac2c985d50bae2f8c00a919c8e670e5c1d282e9170a2a1c6ca8ae91af90a7e12f8238829302ac0a4829f0c4e2a6a14fc7a1053d1a268498796853f052414f89fd1ad10a7e0a48397074a0ba42be856f097e1c5c5f98b850c62243c5ed829f09de1ccc6bc8d6d0c0a348a14fc7130e221b5c18d832d053e35942ff90be829302ac152868901560a940a48a54887f06a421f414982921e8615280aa82931a2405582a502911e562218567103a214442789e2854b00dc38b87150b0215f42c985d5237610020a4c57d0ade12fc38b83a5072e0ba40a48d7d1b2a373459882d70c62300c5ed4149872e0e94174857d0ade12fc3898b8517e618c44878bdd0dea1acc3588b4481571c4c38882a5101605246d485e1054a00dc38a87110b0215bc05584350f2a18a46c0868303560b2c57991db1a4d1e560a480ab0ade160421a8da90bc236742be8da50dea07846a481a7082613bc1ff89fb0b1207e4414882510c621dc43d87950d8e06d435dc31b099f08ec11b40ab815605246b48037003609bc0f981f9046a08ec6d485e103c235240d3836503690a9601b87150e2215f42b784cf0fde133c0a482a519b615bc2c084351b3236040d5857d1b4a12fc20987c709de143c69380590c021624416882b102a210c3c1880d0f7e11843d0831b13f21aea3d0c1ab054603d409e46018c16180401946bb890e3682267c1491b3236040d58da90bc216244168815101a0a942b78581086a104c27783ab890a1182152c0ab029235a401b826f003607cc0fc81dd059636040d582fd046a0c6c11d82a50f7e210c3cc8ad68293133c1d587110c521c4c88a8148838309bc00d80c0829300dc1d584cf0c521c54388868109421aec0e081491b86362467185e10356109c84b41498ade160426783ab0c5200dc35d81c1086a1c543888683073e0e5c579832f187a08e40ef8b0f0f4205220e0c0370b2215f42bb83a9074a0e7c1cb826f00360bf411a81f3065e0704075822f001600e405c8a1b093e053423e44cf875600dc38a87110afa15bc26787ef8c4e472a31bc1ab21d9133e31b84cf094215bc2c084350fde36e46778427160d1fbe2b78581086a178420984ef125e06ac2c48827105a21e440a87ef101a0f14213846319bd24be6c28af719ad133e2b785810c6e10d41d580370e2a1c44340858d125e370c6238ce3084e133c584492f959215bc2c08637086a104c277892f1b72345c67784a915ed24be1d587150e2215bc2c084350d0a0b2c2be85e1125e06ac85f831b0472077c1ff8b0e925f1784497842719ad2b262b785810c6e10d41d580ab07520e5c6be8d651ada09d466985e1084e08e418d8ac909422c1e62a8cb0959306ac38a8711182518de01b857d0ade0e7c1cb863704de006c0ee823906360cbc2608aef084a2b22577c413029a0302564c2cb159236e46ca8d17035612a45834ac985961784580892f8e261c446c28cff095232c41e287ef10f2209c2c4892f0d6224c231bc68907571c4c38886370756202e3159114875718dc1d580ab0b0215f42b7839f072e37346e18d7d1b2a2bbc0d58d39065e08e4137843519de109c02c83ff178e2b2231bcb13082613bc31b880b1b7e36b467184271a45202e589841309de18dc2be856f097e2c8c2138cd719be33ac0d584a710152c8e589841309de15bc2be84bf0f8e36d45f98cb08f8f0e941cb82eb01511e862138cee8c6f1e84589841309de15f42b784bf015635c46b287c71ada18dc0d5880b88c6202c421882b187a16243058c1e8f7336146d881ab054a1efc421879903c21ee46a64b138ade160421a84250f4218de0558d710c6e3592564c0a90e2e1c540a48b3903be2d545af86591899133e38b871321e22d52054c0a90e2a1c445da43ab8b0215bc1cf83970d5a133c5898aef065e08e413784350ade15f4263858107fe1c4456483ab084e33ac59386f507ca308a564cdbf1a161bd42568b22875715bc1cb83ab03222ce437a8ceb1a6a344c0bb83e515912ce638a8711006630fc2d78c1a962702ac2c0857d07520e946b88b131af12cd60b98b2984ae08da593cceb095a331a584c7130e2230d45fc86b3186d2bbe2c0856f15e61e8421a4723845e00e405c44cf97e6133c2be856f097e16045778723047213bc137843516122c8e38885810afa30dc2138ce307fe307a577c57d0ade12fc2c0831b0f4210d420984ef15de2c2637a8db519d62bde2138cb095df17843888c37084e2d9466f47a1806e0e941cb82eb03b9133e2be856f097e02ac1d483a51ae235e43e386f5185a2cd21e6c08100150776137801b03ed02ae3898711079a163405581dd235a36a20eec7a1006e074c0d483cd0156133c38a858d0e221a0c16586810942077443c87bd100e1aec2c687150e2200dc34084a10d060b2c6ca8db9054a118c18d84ef082217c411b47a181560f342c681d3074a0e5c17487a1230e) (ReplayFast.packedGroup 6 0x1a3c2418431185d19fe2bb857d092a1c541d2839f04ca09446b28d3d1ae235e46ba8d6d058205be156868f09062e9201fc03703e601f458b858d0e261c5c2fa842104c217dc11d8415073e0e5c5d981e104720cbc01f840b08621b048ec87150e2219fc1658685078e05bc38382651952320c039c05500e51c1e6778cd3166e338a33fc1bb04ca09ee66b8ccf1126339a0ddcd651a7a224c6ba403f84721fec01b87110b0215f41ed87dd08262bbc204814d029e1b0401187a700160dac01f81bb0c0e09ec33f8706976701f431681e10e2a1c441d2839f072e0b0411c832f15e610c461882651aca34f46b88d7d1af235d4156868f0dea2eca665c037194a1c5c38a83a9074a089c8b083fb0ba92d265bc8b7b0c662d22627c3970ade06443888cef19d6313c66542618b1a07841304d0f8bfe162261fc1b514ef1e5c84681da93e7208c2de4999841e340a383c7150e221c1c2bb839f006630fc4cc89f3033a110c06b83030eb60e341a2817314ed341e210840e9a07005c0f94cff87ca2f3a679c84d07812f3e1e08bcf0fd9337e1f291989923337c64881ff1905337e0fe82051ae1336e0d681f9216635d401b801f03ea0b2c38b8713082a17ec11d8cc793c6363258bc593162d32de18586a8993308e420780b71931329600f81f699330dec0c84047808e0c4c89e4c9589c213641eb45b98d1e16e2646c3e10bb1322606080bb18f70a340744c778aa21322636c4a70789318e1088c1b03ea073c182837705d531863d281d898bf342c68483ac98bb137c89e4c5b859607d262cc15d00ea1d1c8584c5785be076a629c4a118a3120423d4c4d8942120423b4c4b839231261cd83a10585311e16c849890570c544154c45831e030261ec34f05120eb261dccb7196a0eb261ccd2b1a520eb261bc4830c7530d616b9086985b139408e4c1b8b46306a615c3e71bcd30961f38dec98470f9c70b4ba989562ea2610c4a70785307e22483da983708440f94c198576473260bc4ef08c13056250845e9827165c11183fb0bb1304622f8c0f87c212841ee4c0d803e00747804c0389420f125fdc7e907712fe685281b497e71b6436a83790ca92fbe28a83b897d70c2c3534be9876a0bc68c581b485db0bc41c882ec97cf0c6c5974be584be422a5f1c48107712f7610181da8a030b7c16b8ee289ef13dc280858497a743245cf4bd18c5611fa5e7d0af07692f1e86783b4977f1bcc3334bbd8d4e17725ddc623176f16542c84bb585b22d7a5d4c2df02192e7e0fe81b497330b7c8454b8d8ece04325c5d10308c51e4e3c9838c970710940ba80c090d721ac4334b818f261f3a5bfd1b507852dbe27784628f971f2c3ea4b6b855a06e25afc2ad210d2d660fc81f496ab0fc47094b45841e072259fc68f0c712ce64358588965b2cb422f4b3182161dac8884b27a14e2c8e3e09086962b0c1c1754b13857608348e64b0f855e421a584c6c90b212c1e29b835902e52bde40e87ba95d30f9c1e14ad9894e12ac7af4ad7890a0ee2564c20503692a6e0fc81b4950f128421283de94ab07e40f949f9975a1e6a4f1c2ab110d262e24382af08be43ac843492f890a218a039c0c521621d1c0394893855a221e8438885a19606e243dc2ab214521e6430866490ef120c22f486f85b206c2435cbad08bd218e11f845e90b3188c89448578032012a428c1ab2181213e307898a908700dc50d48338e1621aa21dc70b087520c6386888490431c548b84815861a44fa3fcc30722b51f7e38a8ca48d2f1c3434b46958e1a1a520b2c19902c91bee38486fa81a3067406846938e1a1a4a370c70b0dc106d60d381b4836f069c0db41b3834e06ca06cc19d01b103560ce80d48c331c3c30c411583360452371c70b0dc51b9e38586e68dbf1c2c36f46e58e161b923dbc7df0f6d1e363ef878c8fa320843fc479390421e4a001c7d100051f0e3e887c28edf1f443b747658fa21d923a1c7d10e851e0e40a87828edb20543b64763902a1d8a3a4c8150e911d0640a87408fff21443ff481190de20423fec8870ff91f2e44387ca9027224c409482d908621623c0c8430f011d8642187608e8f218c3a3482390f220ca39ec8790e79207643b8856903721dc4184589905a16222b3c8230acd206640e8566902f206c2b347db9032159a3ecc8170acd0e363ed838c8e5b1f641c640038e5a000a0c3c197030d035e0ce80d6907f06ac86242a383560a8a0edc1a903b5075e0d481d683b306a40ec4189832e062232ac7110ca920ae38a91508eb306943ac44d3834a134a414c19d18f5209e38789e2904b003c8eb480d834e45d2405c30d22dd1fbe008912a8fbb1fec58a40e9834a03a2071c1a501c503860d280e081cf069407340e5834a03920b6c1a102d905ae0d0816a8327067c0c9418f833e063a30fc7170c3d046e0d1811a823b068c08e46ab8e2a1aaa382c7110e091aa638a86a88d4f1c5435346a58e2a1a920c6c19f031906460cf81908e071c4438147018e221c0237fc7110dfd1bf638886fc8de31c4c3784405834a10120b8c35502e11f5e1c687d70f5321bc3d447d3871a159c8ae87dc8f8f1f4c1c647bf871a1f7c3ee47a1803a0f7a3a8c0db01111cce0d490e482931624847883e81570994213805280fb01f405581490c522a6a03ec149015600dc03e82a58c56450203ec0ab054a))) (q (ReplayFast.packedGroup 6 0x15bc1cb811f108a2fd441e874f13c2064c59949e193c2346c69c85e1034e44924f0c9e10002069c67b8ccf02ee029a4f0d0910bc22cda08fc431084a45ec08f856f072e2c5c0d38193166627840548b379a2e34e40298cee93c327846754b338aee0e7c28580eb165705cc0a94b179ab202a46ae467783c216348bd811f0b3600cc4fb80371a0e0f6c207841315e60f8420a85f109de0ed411b87e50fd20c6c3bf912d16c6178436385890dea069c6ac41e183c200fc33b87170e2617dc11d85f5082a00cc4fb8037162e2cac1da83b907c2120c1ed8db90816177a595cb2b007e1c4c38b85f704761fac3ce880c965700fc38987170bea10542fb823b0cee00dc1cf83a9162e00cc4fb83a5072e35348a584830bbe0ee420587e707be440c60a4b178bc247642c4918d0fd243241dc848313fb35345b58d848cef1c5c38985f7047617d420a803f006627dc12f803707520e5c0f082310b2218ac8ec87af084a10c420582750cee0f741f08be11aba365415683b510db462c0dc4677a3b218ac08f823b006e15bc1cb84730cee064c0ac81f502e207e4627886d0bc2463489290c9107a06d40548d588f5f0f7c237841284f710c4683403f807e1ebc01989fd00fa07846aa81a70bc227dc212825f006e4334848910317ea02a46e3811f1b622c5c1f083dd094209ec22f4b17807e1ebc03e81e11aaa17840d3918d219216243f487170e26210c1da85fb0bea08ec2c98cdb036927f601989fd13ee01f24fec03f0f5e178401b89fd081d2bd611d81b493fb105403e83db07c207846aa81a7233127de1d48397003a007c13a49e19a6a014c689403f8f5e00fa436cd3900a6345a01fc03f1b91213e18d86d4908710541da403f806e01f44fe8d75003e177c3ee840b07b60f8401f47dd80661c5c38987110bf617d4118858d0da9177e01987170e261c44369886d0b1a43c201fc07d13fa35d400f8037081e104c1ef841509de142425083b51b622e2c3f34033807e01f401b87150e2207842c88239046a210c2c9831b0be2104427780331aaa35442ef8d59023e474c3408d4d0596128431b8d448bbf13bc11c831b0e2a1c4434785df1aba1bd449b82a08bbf13bc11c831b006e27f42848d451a7a353400f8ca50f4e0b2c3e08498806701f401f80370b2208d42f88411081e10c411d85930c02210c0f087150e22069c0198ce7197a01543ee86811b8e177c1658cc68bbf00dc65285df04ca35d23eecdbb0862339c01b83a9074a12841e3884f0fba0b2c65282271aea099457a484f8a1237243fdc5e121511f762778239063636c431b8d8c8f7309940ec4033807e00dc2c882350be2104411c839f072e00cc33fc5090a160cba2c0c059214d00ce03e803f006e164411a85f1082208ec2c988430afa15dc24a80330032007c64881b50b02120c33f4581875207841d2822500fa00fc01b8591046a17c420784310b022bc2019c1a709de08d411d80370f72120c3d3879b03720a9c3ee85890c1a180c01947dd8e2a1c4c5a447b99b5a08d411d80370cfe06d40fc81ff03e635b23d3cbad0fd2120c22e86c1981e0eda33fc799217a08e418d8631907e361222ec48308b9180612b823488d7465c1db44678b3616421d8c9810fb50986397908a83770ab4844403f8e2e1c4c2c685f70bea01f42be856f074a0e5c01f8009003a006400f86c1032644f40dd862b023e0bac5c28c310c62213c13083b116a2102c1e98478876318c42be83a5003244f400e856f072e064c00f871704ca2f343038cfb07a60ec45ed4261872e0e941758b850c6218ac38b846708d6098459982650c0e33ec1d8c9e102022ae2130c6310e262d6c5ab85df0d6237320ddc07d007e007c00c801d04c21c5c389858d0bee17d401b87150e2215f42bb8495076218042c08b7716f22dec0dd8b7d08160f2c5ba85d516c21ac42d78dc28b0316042be83a9074a09441128b17081219fc6b8826519c519fe38b871513f6181c6218b2b0b6a3072300c26104f50ec62bb857d04c2125403e803f074a007c38b83970c4e0bac5c2863104f62f5c3038b52807f078401f427b891e46920ddc7170e222df45bb860516d100fe01f858d0e261c5c2fa8261082a01f401b87150e220e7c1cb91d904720c6c0dd8ca519962c5c13d832f0cfe1a143d38af507c20f1c1d8860123311e9e6b88dc31b12342c2f0870785aa2c0233fc62d0a1603ac5798b470afa15dc1e3849f08f109ee01b8ca50472189c4fe86d11af235c420985df078e2bd20ddc037074a0e5c0dd86270f4e07cc17441bb8596163438987170bea17dc11c831b007e098411d841500fa00dc33b83df07ba102c21883e10cfe07cc13d81bb21d21e943f483b48cff00dc33b83dd07c20b2c1d2839f05821c4c38881f913ee1c1c08f867f1b0a36e46a682ad169e2d2c3588b4c807f163438987170bea09842fb823b082a01f401b803f03f2094411c8ccb06360b2c33b83dd07c21c1c33f89f7023e36144498d4c8cef19dc4fb47a785960984315858d0e261c5c2fa85f700fa07e411d8415006e094411c831b0f4e0f841ee84a1125e36144f18d4c8f4f1c1c33f87b88e0f2fa46aa467f89060ecc3f5879d0f8606d424c8d44807f1fec13087170e2616342fb807d006e2c5c0f9803f0c56189c33f89fd0aee15f424a87151ae235e46ba8d6d19a6) (q (ReplayFast.packedGroup 6 0x6ac0d380010e9a35c605381771eb935762d4801f1ab935b611a836f060e35526aec1f3060e08e41b78d599ab208e26a8c6f5200135366ae8d510356069c6a681a91fd208e413681929ad31bd44944d6586e6064a6a8cd511abb15642a784129aa30dcc0c98d4d8356069c0d48fe905fa069c0d581a91fd235440fc826f0036161c18d8d5d042e085418a830d060e3fec70f81f70b16163c2d485a71fee3ffc1f48d65106e21fc6a64d65a2461d041e0802f084a030c05e4d5d86e6069c0d58cef03523fa46a8826f1ab308d46aac29106920b1a6a8c1ab034e06a47f4826f003607cc0f785a90b4e0b2c17e8ff71ffe05d40d381ab19223d7425687f5198d35362de868f1ffa193436e86e920021bd43614d49891e0eda6a2c2111a7b168c2ed4d3983de34d61b782389a57091c11a4cef835606a40d0819f034a358467787ef1a3e32b46428d2b018a3354697c01b1a1534ae0d581a91ac233bc68f8c85034a068c44b811119f9349e67a8c791a3f06940d180171a3d348e0ae8d1c9a3f003c10780489a2f06940cf8d0b84de02e267bccf719aa01546854cfb87c2014267bc1a5033e068467d80b9017e33dc004801d084a33f43f78d7f195a015c690815309de142c68d8d8299f706940cf81a10462345c05d840f001210540a88cfb1a421fbc02b8cac9a2f08c40d2819f0342109468b8cfb0fde32b402b8d2102aa142c21884ef1b0635fc67e8d1b895232c268bc26f1ac2097c2bf8571074606940cf81a1072a068c20a84311afe345c656805700c6017c690893912861e9c6c18cfd05ce130425480ff14a1345e11d81a50342093c0438d41001a345a67bc23b034a067c05f842519ed33ee11d8d41034a067c67d8425038202fc05d8d6104be005468bcc8503fa07645e9cbd30f3d33ee11d8d41034a068c67b825f04de358467d8797212642340ec856f03f207f46c38c8500a20f841fd83c11afd33ee11d81a5033e33ec6bf8d13803a10c405d4d0b84ae32b267dcd61034a068c0da81f903fa321402883e1179d33de6a083a3034a067c1d380b9003a005400d8cfd1afe32141128d6103fa33dc3cb8b9e99ef067c0d19093211a0f140ed8103020a26c2677c1ab034e35024f8c1a5033e068c4f88941013226f2675c5f70bf20d4c673c5330de1338e224828f0c3d336e891883699af16a41ed4cd38b1617f4667c5f71997113c30f45558aaa0632663c10d078a330e3b787f6997b1364654c551075932461b9854f029a063a3a8c0db001a1d44641c08706aa45a2627c0e918870a3411a467386162fac355866b0ce6450261ec67517d530c626e86a8985f136423284c28fbf0c543ef4c1da2a6090a60ac29b01d106ee10185bd0376076a542c4eb0239172e2e58a84943b270457e80f11439303e2cb81ca97ef14242084be1846a0dc411b4bdb8a4e14b423e4bd7811a021c14980e6979b1d343b380a7150e043240ac21705c607d2019c033187913de01984f6889b00cc2264141806605022c2c03310290eb60198584858f00cc1d642c5858e0e6416243bf894e0efa5e2c61f051e2ece12582349757097c11886130c2e17da5c5d0cf076d2e1627787f496fb10545bdc425081d2de618d823895072a0c5714a65825229925bbc0ff15512dd602a90a696df1fa442d4b6b8c7611845d6885a93f306e44fc846096d31f0c1514b65876e462c0db4b63884a0f025b0c48310c52d465a883b8935b284407f89ac952f281408089a6952b29cc567812717ed1436075850d02a528065008a97025e2a525adc0db00952d5e19682368f131cd43c44b5383f216f25a8c1a7232d2c960d48b24969f080c0ec4b4d975a11825a5c00d22ed2d2616a9086968f0f841e04b37a14a2e7a541cc09024e2a0a599c74d01491d46006875086cb069c3198365036d205e8ac8816829305240544b1789060eda57fc01f03e92bb68668ac7a17a421a4fec7e9076d0bc617883b693f7097c11a49f7835243cc87449e18dea2d923f2c4ab17891f7600b800a8efb01643be47a78a16104238bc6b1158d1c5658f8b210c0e2bb2389c4a1077d1c4600f83dc8cef093c00881cc8c63195c37d45df802e003c107804e8753003c1d4457d8c5616422bbc6f50cc115be0ff81d88753083c0e643a5857206da1cfd09d05450e5e0ff81b503c3447c0ec41bba23620e20b7c019184d01f685783b6806700cc03e411f965a0f1201fcb6f082500de3478660806700cc4fb803f006e07842cd811f02de0f6c1ef840f08260f8425084150be213bc1da82370fd61f9c18d87c3220611743188d4c82df00fc08f81e10b3600cc4fb803702de08ec2f887dd082213bc8ec81bb0cee1e9c3cd880d0bc235720ddc0370b1246343d390c913f905be01984310aee15f401f862f023e12540f0859b0ade16342c987170e2617ec11b841508160c6c2ef84250c5e097c01b87170e2a1c441d483a5073e0e5c8ec82c102de1a0434183c705961fe40dd85e12296330c6e18cef1b2a27ec02a82ad0bfe2f1c5d58afe837747648668589217a1fa41dc84831a9a06ec6c2416fa3b21f945fa83a50c5e0e7c1608b1713c21c546dc8dc31b9a05bc6ca49e1815217846da858909062fea3f2c7e521220ee424186778bc236e208fc56f03c2166c2c6803304be047c33b456f8e2e1c4c12b84210bf5047e218842522f6) (ReplayFast.packedGroup 6 0x356418d832906ea0cac7d290010dea23a436384ef025210440b888d6840f069c0d58fff03523fa40f2889b1fee21f4303820690fb06ac0d384ad1eb9181e0d381ab03523fa40f2889b1fee353421281c11b49081e0d381ab03523fa40f2889b1fee0f143f99103040e3fe4303845e840f069c0d581a91fd2079444d8ff71ffe0f1443e85a31ff622dc70f83e90b1e1fb485788a7040e002400d847b08fa1524263857b09b610d448c48b7802e08540f748a7890206ac0d38ffb07d20eda43ec7ed0e76069c0d581a91fd2079444d8ff703ee07c400b81f9042e3d7443e8e1e913716a46524607834e06ac7ff81e503523fa42408207003e005c7ae8ff71c3e010c3f6873b0c0e07c40fc821710fb3fec1f48661822200c2303c1a7035606a47f48fff0902081c00f8ff71eba010c3f988650fda206c00b8e1f0b463fec1f4887d0d1a0c5c18886610b6e181c47e80f3116d21f60d381ab03523fa42d18ffb0b1e162c7ae8fff10fa1a3c7fe8651061e04444608c77117921f64938c771259081e0f281ab034e06a47f481ef03ee07e410b8315061a08542c5858f0b523fec3288e1f1fee3ff41f483c50d1e336c2de41e5834e06ac67781a91fd2081c1378d5d03c9011e274804683cb33bc0d581a703523fa4103826f0036079417285a705c636820f2c1a703563fdc67781a91fd2081c6a6826f0036342c7ff887d03ca07cc6ac836f05f907960f28235049234e414982c690fb35340d581a703523fa4103826f0036030421282cb060e0c1418581f31eba162c2c785a3008612b47fd87ed10fa1a3c8578ffd0ca212041f283b68ed3168c5dd4207834e06ac1038f5c8643069c0d58fff20021bfc6b4429b8a122f42124c239069208d2103c29b034e06ac3b48ff71e0635340d48fe919de081c47084ad1ffe0b942d382e306420b1c13482351ab20a4c1248d0311363a5c0628e1e8faf09a414a8234864306ac0d38ff71e06109c6a688df034e06ac7fb88e109523fe478183211f4a1f5c18d8327069a0d2480088e7114e1ac447488c78aae1c0a453c9fb0ef91f5e6a681ab034e08dc12983551d2e057446343219a9a03ac142c3250cfe0542103c1a703561da47fb8f0302ee3e941428321040d19fe1aa8236864306ac0d383251a9a08dc1aa815509de142c68d8ff8850b06ac0d38da4840f06ac0d38f0302ee3e9414d87691fee0b2c1038285095212b47fc8fff01d618a46204285878a330c08542078356069c781818305361da47fb82cb03523fa4677810112460f143f98865040e097c04b88ab0896361449586071262199c1bc8fff05c60b1c1498234840f069c0d587691fee0f143f8913305363c0c6a18d3f03523fa467780010b0e2404052826904da077c16388f1060a30a41428207120e0cec19988f70462245a14dc1a703561da47fb8f03059606a47f48cef0002161c2508da9078a1fc43f9913317ea1dac4328dad0536097c134826d03be029c0528c290c2a0a1c1b6867f1f4a229c0858321064a0cb4163900105c63602190c1a703563e946a681a91fd233bc19082c705c63ffc37a90010a1e1b5c3e5cb350a6e0552190c1a70356350c69f833107320bac33a820711da23cc19083030f95081e0d381a9004a0bfc3eb8206914f069c0d58f5c8cff00040d581a71e061da47fb84a11b520f143f891330536097c6b8429b8596069c0d587691fee12846d483c50fe621946d6829b0aa2440c21a8239088a08d41b78411069213bc231867f1ff10a6e0d581a71e0635340d48fe911be23fc4948097114e36543038fff124a169c22b84050536187c6d8c2191a0536b625082cb034e06ac379867d0cce3ffa6d4c1a703561da47fb8da5884e3c0a6d0cd5903e536560d581a71e06353421383c511fe237c3f9809710ca229c3338607124a115c6c2c29b0c0203926bac551086a15ec2228bf7097d1da60d581a71e060b2c0d48fe919de35d42508d7d1b0a3e946ae825f1b2210947ae800102ee043405391330ed136466c884129b0b12840d581a71b0a13bc6ca84631b3b142c7fc4d998dea199a6cac807107a06ac0d38d850a1e40046be81a91fd233bc6ae825f09fa3644212842b01520eb425a8ffe9b23007c2078cd71b1b136c2264d858356069c6be8d4d03523fa46778d8520021e44196826904da08dc0aa815906aa03ac16382e30e0a130c2b98b349b0b06ac0d38d7d1a9a06a47f48cef1b0a15cc2088d5d0a6a09a4136815502a60c9407582c705c6130a6c2cd7d1b0936263128a1a9b0b128416581ab034e06a47f48cef082610ac6ae8425075a097c25a8fff0dea02a433388651081360637a8ffe9afb15242a88412966b0cb436b823702aa0d5c59a48e382ee238a6bac1ab034e35d40d48fe9003e16a421783de9af3095419382369aeb35e427781ab034e06a47f4801f0b520f7c21283dd088e3c0c677840b1aba097c13481df1afa0eb427e84f51f4a3fe46ba8807075535f60d381ab03523fa400f85a907be10941ee84471e0600042b984e707ee0fe47fd8e1f01ce35f4422874f014a03140a38e969afb06ac0d385870c26051c74b80c5113a16c4456414784ae2ca4045834b028e45a26bcc1ab034e06a47f4801f0b520f7c21283dd088e0f847818cef0002104420a8d5d04be0ed43f1874d014a10741d683f91c3e03142108e969aeb))))) (q (q (q (ReplayFast.packedGroup 6 0xda43e9487d87ce4122420c8f911aa019c457483b8b36034a3f8c1cd069e073a3a7c2110b4607343a5c00503e90d4600f83de86430e6c1c780d3035606a4126859b06a21cfc1a58325068e0d340e881cb0bfa17dc007841504920c8410885d104ea3a947d98e2b02ba2344467843107ce407a39fc24d046d0d462cd824d00220d44594472983a21a0e1a3823686a30d1c0e84281849a08d2103c3a9041e079e2c581f483cb0e6c07080e7002211440e88351011905c60078b4482cf06ac0d490290dea409a069c2070356069c0d48fe903ca05c42d381e703ee09a4677826d03ea059c70f8215058e0cc410c88bd1a9a350c69f8d7904aa08dc1a3834d064217dc2c6859901a6231c120c6830d16137435540d3834e243446f88f5124a24141b3828104820bd4069432199c62f142278920840f069c0d582071d2e06a47f481710b4e07940f381f502ce387c10c81f704d233bc1368215058e22f420a8255046e0d2c1a685fb19c623d403688d0840f06ac0d381a91fd207940b885a703ce07dc1348cef04da07d40b38e1f042a0b1c129800d16520d2c210808c82cf069c0d581a91fd207940b885a703ce07dc0fa81f9117a097c0ee8f0302ce081c0628e9708420c82303c3b5075f1d0c3f54321834e06ac0d48fe903ca05c42d381dd1e06079c0fb825f117a07d40fc8167040e031474b80c30b0e0ebc3f6883b0782185412b8ff70de6022c190815b00621cfc3b080f9090a3fe431484bb0d150ebe0d381ab03523fa40f281710b4e079c0fa81f902ce1cec0188321834e06ac0888f5c840f0004052802f0e761d2a0b3c3e1004606ac0d381a91fd207940b885a703ce07dc13481dd1e0633bc1f383f11fee3fec66b83dd097612d42a88ff902ce111407383ad083e14b45d78e971ffa031424188a882cf06ac0d3817107ce3fdc1f081a91fd2169c0f383dd1eba0fc47fd8815004612d489e84bb1ff207940fb826919de09b416384a1117a097c0ee8f031a9a000410383af08be201c3a680a5014e030c0bb8fa502ce031474b416784a6059c045420791ba242c07f88ba83cf069c0d581a91fd2007c7fb81e70c0e081c1e287ed215e005c70f832109de104420a85c987ce0ed2190c1e50356069c0d48fe902e2169c0f381f1046a0a4411c831b003e3fdc3038207078a1fc48968f5d002e07747818d4d0b0e32c47fc86290b220c8434186f30d8e40043c8850911c63e92190c3150b9208ba103c1e703ca06ac0d381a91fd205c42d381f1003e3fdc7ae8cef094212a47fc86290d161a1c18a823906ea35620f3c1a7035606a47f4801f1fee3d7400481710b4e079413681e7094212a47fc86290d1611fc2a685090e05079e0d381ab03523fa445e825f002e387c00f8ff71eba002400281e502e2169c0ee8f031a9a00041e287f12266029405380c3018a05dc74b8fa503ce056411884210111079e0d381ab09de32c46ce41719a9a06ac0d381a91fd23ffc0b8825f04de3c0c45e820703ce002400f8f5d1fee010c0bb87f11f4a2fd40549001065a143c0ac41e782e206ac0d381a91fd209bc781826d04d23ffc0f28cef0642079c415874f0e521bd42d1900103ea086410b8e1f058e0c9c11b82531d2e038406288a10cbe22aa415c5570e091ca60f381a703563ffc0f2874f10561ca432d8659121d20ae0d381ab03ce3ffc0f281a91fd22104487887d1fee16a41ee882b03e921060d581a71ffe06a47f481710dea400445e820704da09a4677865f1af20b1c18b88c101fe3d723a7c1e702e222f410381a70356079448a8931020a3d72394c913125a197c49b41e7864205c40d381ab03523fa4137826d04d23ffc0f28cef0aa21c1439485a9078e07d43a7900103ce21047fd8ce3118a35e41638313042a387c46c891d1186009c456844b01cd23662d7891f0cb62422462c911126a196c4994841842e35e4163474f8356069c0d48fe903ca0c8439485a903ea0f1c0b8826d0aa21c1425088bd04de3c0c12f8fff00021bd4054891f108a21043a78865014a15dc46c8219042e387c0138c5d118923660d381ab1ff6338c2d789348e5312840b888bd034e06ac0d48fe904de097c7ff8ff71aea0f143949000864305c445e81a7035606a47f4826d04be3ffc0f28587121a0c8446c8ff710fa0f1449187f117ea1854379865b124e13740f3858b0b1e168c35286e917561b520f3c4dd03cd23660b888bd03ca24340d581a703523fa41368fff0b52335c0fa83df1afa1c14494865b124e174c18a8c30917b06ac0d381a91fd209bc7818cef084a109c7fb88a7803e16a41ef8d7d1b21081e6a681e511b606ac0d381a91fd205c41378f0304be3ffc000858711be029c3a788450c2a02a432d865f2002239447084dd1aea007c2d481e783ea0c546188bbb0d4d05c60f281ab034e06a47f4817103e2081c7ff8d4d19de08e46ac88a706ea0cac6a888e882e3069c0d581a91fd23ffc1038171002e387c7ae801b1e06079444d8ff710fa181c1e287f30ed61fc48998d4d0002079c45380a30212009446c48a78356069c1248235047206a47f48fff040e05c47ae801b1e06079444d8ff710fa181c1e287f117ea33bc0bb8fa50f220ca480086ff058e1bd40548293012e22c20b8c1a7035606a47f481e511363fdc43e8607078a1fc48968d4d19de161c0f78239046a) (q (ReplayFast.packedGroup 6 0x45e10a811700a12376186830503e922661f8868f076e22642de48db802209740e848d982a2235e295817291ab0fec00c83da91a7256407f894091a3109c1f283c089930c0c26b811523de035a262c4c90ad61312467c3070516077c11648cd8ab6064a465c4f108c1096e27084d907b9096612d8259058d228e22f889d97120eda44cc7e9106d225e218840e88a7114c60f861e907716a400f88ad07be136c20447d7851e338c22988ac8ef7168c2ec45df8b4e451a29bc4a908bd134e3b287ea83e3152c21a41e78a6e45a20f2c20f001e005c2cb85a31836073c1d480e183ea0ddc182803281a7034c07088b082e3005c0078171061e0c240f381ce8393093c11b41718092134c2ef416788120f72070c16701a633bc44c826904da09bc11880e1058e07941a381df0b36072a070c16701a608340e481710cee03820b8c01702e20c1410341c981a6059c0e4820d03e2005c007804883e3034c0b3820d03e219de2cd86768e970f9c5e741f181a607c4677874b0d8f166c363474b81a6059c0e4820d035620ec0e5830506220aec0fa85a90b4e100c3bd8e391d6e1d2c791477b83561f5c44b8e351c7a38ec1f2877a912f06ac3a588968faf06ac6ec8eb31d761f5c75c41c9841a0c3c18481c9039600140f348979e3e3c9c79287d787d21dee347891c8e97031444b88a3005622720f8c16701a633bc2cb82110b461dec2eb874b049a0c4c11a824703e10c4e13482310625093611b8239049a091c13682c68ef7034c0b38cef0fae0944189474b8b4608442cb831106161d2c0e741f1849a168c10885970462306c0f8800506de073c18282c6862708442cb8235046e1d3c607826d060a1dea17ac24f05e9059e0698167082a103c46586330b2e33bc128861d046a08dc2fe831306e20d3416348cb82ce1054465463399c61e0a0b3c167081e18cc4668449178923360b388cb81a62296128859b0bf118ce0b3840f0822152c0698cef0b2e18cc218842b0b0e229446583f7075a14a42fa45878b2e161a452c1ab03523c440b380d31c56101445248cb835606a40b3840f0c6610c478885a10856034c2cb85d91826087471580e7114b22940628b0b1d4918ce0698597035606a40b3840f084a407c5e783e71c56161e007822321cd059e31985870aae10940d581a9117e059c0698703118a408c46585a519fe407a465c0d302ce18cc2c38557117e1c0c464c62708cd23162cb8244918722fc38148418b3a2b9a319c16701a6161c222884104a2179c319823685eb08d411b8be105e921fe2cf8bc49083102c42080d304a2166c20e887f0bed230614680b101c921fe11b823506e2111420580d319de0d34378832f0b36108431083130b2214c416387290b4a09ac0e68435000e15640a9484181a6189c36986db069a0cac12888c28b0f034c458816701a6106412888c10b0e18ce0d581a9046a0dc40698cef0b3610842fb83131d4a0a3c163834706960c940e581d11f66003c074822d02ba21045d785cf1196409431988d28b0f06a40d59029046a0dc418d841309de161c36e834d0d8a0cbc43f8af30fd22b5c81048c181a6094411a8371118922a6241827682cf034c0b388a906e21e0a454c8a9046d059e06981671163094411b4167883a232446081ab0352034c6778251046a23342ce831305ea0ba475281e5058e14c40b3828d11ae23ec03388b0919b034c2cd80d304a208d44648cef06260ba40f286f1058e0a3c2fb48c99152231619388c3846a034c677859b06260b1c394828f039617dc37482c2918322fc4158655082522fe1be8375047122f61bb8d3491770df441548b9881e104c1ed83df116b15246c648b388a203a2189c0d306260c1418381ca91530944069489f84a2166c2fe489981a61e0e12882348c0f2f8413a42f58022093c33b82f50c0e07423bdc347058d1b1e0028369846e08d40e681d106d20d1c3634607868e181a394c237046a1b1e1b8860785160b1a298c53502e50fbe3f183b68627079406981ab03520e8417a833106d23a9471586c703f2070c110831320460fc439483ef0a6222d4018806b0c0d1ca6074857508aa05cc48188b901de233a363c1a90356034c1988e2b05ea3a941d081cb054e0c3c15d9025091e1ca436380e90aea15ec22a849f11de22fc015891a8e531ca445a88b301f601ac01487610fce0ed2394c025004e23ac1db80670fd61d9407e46c7835606a444b853182223daa28ed0db1f650fbe0e18313113e225c07780f3113222a4298817286d3074418681cc8663003c10f81cc86430fc41da42f5849e004433b830d03a10a060048bd108fa136426341e5835606a40f28d5f1ac6034c126883b0642109419880010b0e08dc207841306360d2c1928347069a0c9c20a84ef1f6607448148011001e3a94715815d221a233446488cb11aa1dec3c182f5218642bc43f8071076a0ee4363843704fe0fbc28e836883cb034c126883b0e52034c41d88bb05020774126874f0642034c126854503ca0044212839b035608dc1a58325069a22f445688c1118a230c45184271c6a0fc482448c583563c8c7798ded1e3e0fa40ae88ce918703142138e3491833acc2138e60917b114c2fb428183c60a0245dc24d115f1a0c0e548ad803e335a455c0c5005d2286667840e88a7114c30f4545801e083c3f843698a8a) (ReplayFast.packedGroup 6 0x6842c183a718e608b4203820307d2288c0928a8e8e2b329c6598cb90afe0e8c2c183a7002a02d4639822d080e080c1f48714922f329c6598cb90afe0e8c0d2819f0b060e9c05d801518e608b4203820307d21d165908b190c0a2c7a174c7890ae20e8c0d2819f073a0e9c1ca82e900b2015c64e8c3b123634bc2848cc10e02329c6598cbf0afe15c41d183950dea327c17784c705be1d12174c789034a067c48380551226246c69782e90a1634746928d330afe15c41d181a503420e5417784c719e20b7c48b42e99b2e360c6d983a3072a35ac17482d71231246e0d2819f1a2524666d9857f0ae206940d083bb097e341448bc4ad122b25fc02e8a50922733742858cc892232a245e5407d803215fc0d2858303460ffc03e8050921f142c692490d9b2e242e1f3890983fa2fa2483c3a3073a0e9c1ca8c3b0a163282482c9030a16365c1f38c8a920734941f38c7c91ff06940cf81a1010a022c002840b017523f644282a291f70f9c01a48ef98f207f467a48e98d3219323c3c31b034a068412f8231010a1e1a473c6290b211e1e64f8ca722f232b2324c48519b90d061d1839d074e0e542428c3a80fb0e8c1d3822f002e089a01ac57f034a067c0d085790346001c03e8011001a0d044a6893d12ae03c4077898d12e2127c32286470c9218bc4c989950606135c1a2852311ce00d40a989910252059463e8d190f0e23d48ac82050d2d239e0d2819f12ae068c49e81a1129a0e8c1ce83a7072a263c0808cf518f223d40fc820503fa317c69e8cf88f1306942bc8421028d0fbe0cf81a10a16054a1a0c1a3033e0d044dc81a1135601f41f7812501220044003800507460e743c48d19199a23a467a819f0342054c0d189b907460e5401a89eb020a276c68b82e68f130d0403e800d00221e2447383b70fd61d9407d82ab1909239e0d181a111de26aa3c4c1a3033e0d044dc81a1135601f41f78125012200441d1839d11ce0edc3f187eb0e7a1d9401880fb05060cf40d789cd0102279c290843d02ca1e2406a48ef87460e7447343ef8022068c0d089ab19de0fbc07a8b8a87df0e8c1ce81a307dd23b62d18bb691d327a4473c0f507df0afc4ea4341800a01f4008800d11d2009463c807d000a004400683ef11ce03bc47480250682320447681a5033e23bc1d1819f073a23f21a0c8e7000a01f4008800d07de03bc07883b70fd61e740dc83410fc642344748283004a0bfc1d1819f073a23b447c88fb11fb024415f8aa691f731940ca80d10eb60e3416d908a91f306940cf825f012602e463a48e7800a01f4008800d11d200941f783a303420e744738c8491df342c63a48ed99de06940d080030e322f1c3f590c9082a0edc04580f311d708ec0dc48e987de33bc1d1819f03420e9c47a88fd1412288c112822f0b4623a40ef8a4f01fe1c6404881dd198923a60d0819f14120fbc1d181a5073a02e451a809719aa239e15f82ab147d0fbe63f811119e901f61d181a5033e06841ce83a7072a01f41f78957141207ac54780ef11ea2a9c0e18ca287df01f40038cef074606940cf81a1073a0e9c1ca83ef063623e40a8894d11da32840f58c730262003c47d871887df01f40d281a111ce25341f780f1195a23cc4fe87c091cf01f41d1839d074e0e5447781eb11ce329c47488eb11da0b2c63981d7001e1e7c47dc8fd1945239e03e81eb074606941ce83a7072a068c47d8c731a3e014465188f511ce077c47548fb80fa33bc47683ef11fe23ec3e049018e4e126247fc8f3195923f685790c9076e03cc0db48f381de42220f5c1a5034607e4012805118e501f60038005034a067c0d081a3127a26ac4dc88e907de23bc4ed89cf03d623f464f88f309420f7465984a9196a18a423d848111fe01f43f648ff878200140d2819f084a026405d8c9c91e733bc4798b3091fb068c0d089ab07de276c1d1839505d523e6003819f03420c6c093815119410fbe47480050afe15c40d2819f03460b2c64f83ef03f201440fa8c730b4e16a465f84c7196612b4469802513d50fbe0d18c9f11e223a447c820f038631cc088803113aa1cf407a83ee91f3068c0cf8c9f11d233bc1d181a5073a0e9c1ca8ca311ea24f44dc88f9020a27ac01a89e901ea06dc3cd88fba14e23ce04888f3193923d607880ef16c923ce0028d1691e3067c0d18a8f01fe2712477c005034a067c47948e9834a068c477805118e6329c2bf83a30af20e5400988f111ee23a44e282031972165c177859f0bb61a6447a40358afe15e401a48f98346067c4dc80070342054c4f68129194123a647781a50346014447448f7834a068c58189db004a25e247ac49f1976123c4f448ef994e23bc478cc9f05aa32b2477c1f9000a06940cf81a311de24f44dc88f111e7097c04b80b9193923c61d1839d074e0e544788c73001e328c0eb87a50f3e1fa486483b701ea06da478c03122fe075a477c1f907460e741d3839501e203bc5b28ca3001e23a64748c7291db008c1d181a503420e9c0d1894d1356009451188e704be23ac16581df044a329c0e181d7147e1e9407989fc91d7068c0d089ab033e282452780ff193d239e0d0819f141206944a680050172239c51a48e98222327a473c097193923960d281a100be018c4a648e387e20f9464348e1884217ec366841091bf005c10a8051061207d2460c44b1181))) (q (ReplayFast.packedGroup 6 0xc6c3c38907193a3314173890b85aa43b454b806300ba25ea483c05504ca437416a8c9e91ff23fc02a8059194123fe64e805719911e3e2d6857f074606940cf81a10b060e9c02d808700220034494822f0812099401a878f0b66257c0488a8a8f1f06940cf896f01222a82397c3a7072a359c44b8cd104ea01543008ca68e2b24ac0d2819f0176006c487891b081e105417481a112161e3c38a87ef11fe08ec47183b50fc6424c1e184a919f223bc48347158f1e242c2bf82e908b224ac48d8571034a067c05d84c1074e243c38a83a3003608b42c18407123224d43978c81126633e249acc7d19e224ce1f484a912651cbe495890f0e2a06940cf80bb0036246c3c7890b0afe0ba422c857109820e9c1d1822d0012001405f825f0b06101c0d0839509de143c0a8870305ce0c6c118872f0d0a1aac310868b0b16073449a8d1511de17843d6493589521e2449983e919091e3e485892b034a067c05d801b001202fc12f890f1236103c20a87150342359c6808935123234940a8878f1afd24d648d8c87034a06843f788ff1a8e08ec4718908926706940d081a3131e27ac5358b1b00ba07aa485c92b034a067c05d83a30e2a0e741ca83a718be006c6b7890f191e246c6cd8009081e105417481a109de24cc69689190fde23fc6a7823b121524ce0cf81a102a2361c18d878892571c544958ce100aa341c65c4931a1161264496c25f16f124ae20784150e2a0ba422c84ef1a0e24ac02a892d076a1f9c881834108c124b61d181a5074e068c1f083e507e232cc63988ad00320144025800f044d24ae207841508b224ac32483b8925711643f391030c921182494c5830afe016c006840918ea0fc401a49158bc216223a2c8e500691c5638a8d070e89244625586368e8b0ba40d2819f09de1d1417484590afe15c41d181a5033e0e5448a8055197e32b426182eb193e12ac16c8910924f17844f0491585d2327466a8ce908b215fc2b883a3034a06841ca84c3198a0bac25582d912291d16697891b121e02fc12f872f924a248c1ca83a305de11642bf8571097e1cbc2318807212642344938d77197e34443a2908a924f06940d183c3124e31e4014802b1281249e0d28b99194e32043a2802912fd24961ca83a305de11642bf8571097e06940d08cb31b4634046b384ab05be2452397c4590afe15c425f89251b4634046b384ab0e5e0762492c39507460bbc0d2892308c6201c8498767211a07646538cf919021d141e1897f004e042a491c4a70952344238acbaf0b3e1c548a04921890a09da38ac4ef05d215e42b884590c4e14446838714922734046b38d4705aa278a483cbe919e91c5620784150e2a167c0cf81a112361e1c4838cbb193e244c490800902a20c6c31b849909421f041eb87e907c20ed2490c3df0942262a489c3a3073a0e9c1ca82cb05aa329c00f88ad03ea0f840fc82110906244c651490780aa3394662890705960b54668801f115a07d41f081f90422120c6668913855a2d92483c055198a339422c857f074606940cf81a10af20e540d1898b09420f7c00f82e7092a2a5c241805d12f91c5622c857f0ae2067c38a81c10f0e2414260890700aa339466284a913161d160d2819f0342068c3a24907920a327465d8c9f08b215fc2b881a5033e068c25484c113e2262c46980ff012a2b42482ccb300aa336238ac1a5033e068438a8cb31ace35fc02a8cd9017e02ec12f800902a234043c7c31b22f11c5622c857f0ae206940cf81a103461c546538d6100aa334405d800902a2130467c831b09521d1431b47158c4e163438a8787120a015465d878f193d24166728cc50f1f12a416a898a8f1312a416a86368f0f32b402a8cd48e2b11642bf8571074606940cf81a1072a068c48780bf01761c0c12f80050012054426082e704621e1c34287150952118c403908d21161d164d6805d11a51c561ce85790de234542f085f70b9e073447787ac85d315c40d2819f034215e417487150b3e241c6978745017e02ec12f80092282189c3148d831ad6144468282d515f205423a2c745120e246c3c483a3073a0e9c1ca8001084a241461d8cb318e6142466085e107ce1e3a482c40b00ae1d14483891b0afe160c200890511c91d16483891b121e102c3a24907920e015c02a8912920f1e2464e8059120d243e0d2819f22411d1617487150b3e1e241d1839d074e0e543a28057123e30ea3a2c71505d2167c4878745123f18a48a047458f12241c02a8913034a067c00a80b904be34bc2078425034600046948d6b0a1e36dc2f085890f5a448c0fc8cfb07811c563c4857f074606940cf8583074e068c38a890700aa244c48d8d2f123e1c543c4890700aa244c48d890f034a067c697857f0ae20e8c2c183a7034608b4203892111ca102c3a28d6b191636ac2608d0504062c6c4e28101151d1d161d383a3045a160c30f8571072a142428587031a5a347463e82030e892486490850b1a5a0fa463e490f921e365a472c1a5034223944c4805d14d1248664583e91b55247e00a8917923a089c00783ff00951c563c48571074606940cf839d0b060e9c1ca81a300b2015c64e8c3b123634bc2848cb3194e1c0c30f8917084a1c5405c825f123224740fc822703b2003c3d2804b22462d1a48ec57f034a160c0d183ff00a1246602b8ca7196632e42bf83a3033e) (q (ReplayFast.packedGroup 6 0x1c5c35c86b315c91c5e38b8abe958b06840cf81a31342132c26b8a110cde285a535c73914d506060c08443050e05860b087d283030a1c0c04829850e0c0c1a28ac5030306040bf838d0eb620a2562c3450a46110c14384d706061f4c2b3817d0e7220a2553c19f157e06841b683670e6e19c45dc4a818eb62a02550c57f033e0bfc17d8a93155a19143ef4a898afe0e8c0cf8895111e1bec32b86a70c5e1904544466f8ae20e543378704953b067c0d0835d06c62adc33887368dc7067c0d081270ce21cdc0d2895b08860cdc2bf819508b62fac40b8ae30dae18bc6e586e3111a1be440f46718ae20e543388704951715c41ca8a698e0a29a43814a898dc62b8a540c027088229ae0ae80d894d3189c36c4a658c8a29e2527c1a5033e25541438ac0946b067c0d08ac30252298a4fcc19f034227e24d4c19f0342068c4d48129136d20a60ae8828937f2a040938ae0902f049c2918ae28f27067c0d081a3137e049c4d746958e1a0c0c26b88170d29062607f82f70f260622514c19f03421afc3598a82944b067c0d086b113f3299456249f193121fdc1e049ed8012001c10c85a313d307d402785db06122a124f3c0090a122fdc23b852d13c3096c1d649d181ea0ee24e7c7e30fce424c88183c1170a11824e6c37d04ea169c38249cb80120f6c1ef83e10942228a0b3c97b02cd271e2a484c093571dfc09d499587ca2dfa4c9c26f03e5263e041853085270a4c074498d80b2000a4c4c1a9000525f6215841292f70f7422383de92f30d3c15f49718c42286a4b7c6270db525b620884450825259620c87a692b3188c37486d8929b0fc41028ac90b7625064118796927b112430f49378c4a119a49ad1110ec242f4499c0fd025e0a8a495c3b70fce440c1d5492589062cfa48ac27104d60b1a485c64b0622194a0a1c007028602322b6c56b0ada2cea482c2ab11f306e4472c6bb054522c618d82368e8b08e436d82710e091cbe222862b17b618ac5e88cbd08f91c7e3b087988e2b003484f42e988c244bc36241eb8c461ba436c86d506fa19520c3c36106462e040c341c5800e021a000c2e90af215fc22c8497000100d638f8806800313bc17487150816000401a81c5084a016c1d1839d196212a467e81eb19e9071621283a3034a06841ce83a7072a32c425481c5010e328c65681eb857e12140f541c5877615fc2c18c9f001a100463c83e70e8900d600087150816109417484ef036600d40e2872f196212a464f472f80021c5402b842505d213bc3978d1b19e11cbe0008715081610941748571072a13bc2878703196215fc22c83bb0ae213041d181a5033e160c1ca81a30952248c69782e70d0a1cbc00a804b0092174c1ff472f877615fc2c1840118f20f9c47241c583660eec2bf8583000e003c2008745038a015c1dd81a5033e06841f3890302a234bc642831b19021e2463c41c587ce31ca0d9c1a50342004404340358b0615c438a8001077610d2000c2e908b215fc2b8819f0342160c27780350e5e23e448288ff003e16a428787870366347c4858461101e2eb43e188b102a2002c18d839f09320abc16581f504220714204859107ba000426180550c423392458c0350e5e23e447f81b3029e22c2000c001122a330248cc25f015106ce397803511f21e3c1748787120a16a400f845909de0aac0d9890b8c9201541a049078342068c4e580f1145106ce230839f100a203c18d90c90f8608dc843823b05962d640d9478f87460e741d383951946015466641eb88c2201485790c9034a068c15583b90f1e0edc4eb8973036e01941f081ea91f306940cf8d2e8e5f00d438a840b034a068404380051a2e06940d082e908b21c5420580870022022c11d84ef0e5e1924666878f19a91cbe01a8715081606840d2808b19ee160c2b88715086a016420581a1034a021c0088007011608ec174819f09de1cbc11881511a3212143c7c2ab13f11cbe44d8b79059612643e08bad075500d638a840b05d206940d083a7072a13bc01a889704ea1cbc6688055194e1fbc11c8d611a760c6c1558485073d1cbe38a840b112e0e9c1ca827505d20e8c0d2819f0342068c00084ef120e0e9c1ca827508b215fc1d181a5034215e40438005002200341128497034a068c3978ccd18fe09942428af113a200944b6472f834a1cbc242896512da07f41328c748e5f12140d081a30f1e07f451289c70e5e23d23c7c19f18ea23e40488a9c8e5f068c4e38af1004e23e201ac71508160ba43978d6708b215fc1d181a50342160c2bc83a70346016c0438011001a08946a38497190e10040fe8485006a259401389c68e5f359c3978d9b0e2a102c17483a3034a067c0d08395034600042778cb300ae34946bf878f02a20c6c173890b1a011e3e6bf89051ace06940cf800901723404492825f05aa2ebc8458d9f0f4a121c5a6472f8e2a102c17483a3034a067c0d08395034613bc397878f1256246402b8d25126635fc00480b905ce340412f82d521161e943d18bad217a118c230908701ea2a5a48cc5ad0afe06940d08583123232ca499c71508161cbc3c78d7f033e068428781511b4e0c6c2f087071a0124ae2d6857f034a06842c18cd9120a015448cc08707fe003447180348f1f1c542058897074e0e5413a85ad0b06187c17483a3034a067c0d081a3000213bc3c789078472) (ReplayFast.packedGroup 6 0x2934518815f0dca223c3df82ff0606289c3fa85cf1279057e0aa8571033e06841ca86ad01ab1acc068c7030e6d00ae0aa8cef034a067c0af8793024e256c06a816300560e0c18e835f153a1fd426b8181149a205c21d88891116223c1e78735099629ac08a815d086e014c06844cb82aa057c093819f034a256c3c980d502c600ac18e8181102e293421d888d15022b34445914506be2a7c1ae8ab70046009454988cf0b5a17444138700830305540af8793024e03540b1802b033e06841b1873706be2a7c1ae8ab7034a256c19b81810e02132c50085ef0ae20e542a0c7030e0a19ec8a344cb8886019c12187b522a61d6c42580d90c32008c01285ad119e2a4a0c0c5710b060e9c1ca85e30c3e1c0c122870482c706940cf815502be049c4ad81a10e1e1c2c3808ae30bce17a4567808b00d2319a06ac1a5033e05540af812712b615c40d0839504fe0a1c50087010bd229a40d2819f02aa057c093895b050e1c040d0827f140217ac56780690bd2293436b871716523302015c19f02aa057c09383370f2606540d0839d0af200ac2af85610996134426b84d515ba2b6c3fa8acd0cde2a8439b87bf15121ab451486410de100ae0cf815502be049c3c981a101aa0bdc18182fb156e1fd455686710e6e058452688170dae28a421d888d110622440b1854115ba19d401586e30e01058e0d2819f02aa057c093895b032a207c22186fb0e02195c01541618afe0e742bc845b0c8625bc37840d5834a067c0aa815f024e256c19b8793032a1cb43ea838d0ffe2a040c080d502c205540af8127033e058c56644298ba2187a0b1c55d011e067c0aa815f024e06944ad85710342160c1ca842915a610d41e383c915ba150439b87030e0a189c36c85ed159e01a420b40d5832a057c19b87d503021efc447872d0e6a06940cf8155024e256c2b881a1072a058c06a855d00ce01a45008a950be6293437286ad15c106060d2819f02aa057c093895b066e068421e8443152a1c042f58a0100ce30720afc155034a067c0ca81a10b060e9c0d18abf13ca260c0af8b0b0ce62a9c3fa870d09ae20a44ac8af90e6e0db40c088331809058e39687d30e6a058c06a48298346279455387f509ae1c34339815f034a260c0cf8abf02aa06540d0839d0af22c646028829050e110c0c08c0906da05f40bc836b06ce1bc439b84c916ba1ae43648023004a009c5888bf10b96233a58cc19f157e05542b881a10b060e9c1ca8b1906da1cdc30f87030e0a2cc62cf8b218c4e450258cc1a313ca2a9c3fa84d70ce62c2c0af81a5130606542c183a7106720cc2d6861e90671c344198697181221d42f487bf04fe2d0a553c6731616057c0d28983034627940aa857f074606545538b1918de1aac2d68775180a20842e68b1100a200946494b1982aa2a9c3398b0b02be06944c181a313ca067c55f81950342256457c87370e122c64602828703021efc2b084d1111e2ff4373864118112c660cf81a102aa256457c8b190e6d19ce0d189e506060bec3fa8b970ce619140788bfc8ce7068c4f283030fea0bdc35c857f0ce52c2e1ce862f034627941d180ef05862e5a584c57f0af2127a56fc7ff082d057e0af815487631b9c21e83b08eeb0a1c2218774950706840d2895114be055413f8287145e17a4380463d834606844d7863d0c7e29fe53c80f3148d28962f38a24941f10f403487db0ffa105a36fc155132226a44ac862f033e068454187370dbe19043218a5d01e628f236fc19f0342281c1b6853d034a252c4d4857f0746068c4fc8a250a321b7c441888b1122451437d86570d5216b44138a610b9e17345858a209323256431781550afe0e8c0d2819f0342068c09781351286268454187370d7e14ec1b1899114320ce43708883111622448a286fb0cae1aa42d68827142a173c2e68b0b13fd26460cf81a3034226843208643141e03cc5014701833e068453f812715bd00ae0cf81a102aa15c41ca87010e6e15fc1d186a90f2606940d185cf0b9a014458d8b09004a00ac4c84b1b833e0684513812715252c66557857f07461aa40d28983034627942e785cd16222c2e02880251613326c37a8c96955f160c1d386990c3d2a0e2b883950e0219b44b847f582aa1fd46034a4d82aa067c0d08a82937f0d8c37d482ba1b61d7c38c47f5833e06844df46b982aa067c0d08bb9155e04a452645ed8bda2c22160c5a70b210a7e36c86d70c4e20aa0aac155046e10442f98a8b0dad055614f87f5033e06840aa82c11a6634dc2f08cef02910b060cf81a102aa15fc1d18583074e1ae411b82511a3210442f882c10b4e167c2d28d1d1a5a0ffc1138d2507ca2f02160c19f0342055468c857f07460e742bc83a7072a25c42c88d310c5230e424a8d210582120c1568ba08d73067c0d081550472097c35c8cc9033e06840aa823704a2346417e8d1d1a6e17842098431084a349467781a5034644943d6909303f207f41e08cfb18f91ae60cf81a102aa34dc2b883950e0608e45948ca1074606941ce8579074e023c13a85a712e234843788d310d72031463e8d1f1a320ab411b8411047610542f881b90b221e6c31487e921ea30e24cfc629097611fa4c3c4210821261615f82ab14791ae64c286b90d62261a4c2c9850d7e267a57cc571072a1c0a578c5950d32175a572c3a3073a0b0a570c7030e2f)))) (q (q (ReplayFast.packedGroup 6 0x356015815501aa04a40cf812f1586068c4db816101e22af432280ef154905860aa802b01aa04bc094819f0afe068c4db857902bf03c424f8abc81ab00ac0aa857f074606940d081610dbe1aac06a815f1352252c0c0817f0886110453085cd14b105fe0d281a112962884012828302fe035a0c0c1a50342252c510802505060bfc0cf8a07074615fc35585ad032a0e740bb817d0302298438788270eea21545e4820b035a0ad41648a3c830306940d185cd00a231e20bfc1a50342252c51080250506067c503853d074615fc35585ad032a15e40d1875b0e72214c30c8a610b9a014452c8c6509aa159c28a849f14b9057e1d1857f00561b7c35585ad02be195c0aa81a5033e06841ce81a3026a250c4d0817f13fe0bfc1418025030228542e680511412324c0d787ab041606b415c82c9140506be0d081a5033e250c22081a3134213542b885830eb61f4406b83f3011e0eec2138435141906060cf81a3034205540158135134206944a1802505060bfc09b8cef032a1c3c22188271092214c42a88910eb62f2406c820b222242c43b0874703022b1439b86bf137d060640f85170a2a436c0d7807481ab05540158161074615fc36f86ab0b5a03543ef818119de06940cf8195034226a44a58a0714c22964099853d0e1e110c41384d510a6207c28b851521a106061d1857f00561b7c35585ad02aa33bc0d2819f032a06840d18137026a250c4d08a1514121c3c221882709aa451400187eb02fe206428b8bee82ff00ac0aa819f034214ec29c87370cde28420b0c19f034228d409a8a1682bf00ac2bf83a30dbe1a9a06ac02b0afe0e8c0d080d514c61b7c41040d5805605542bf83a3033e068409a8a1713222082015c1550afe0e8c0d281a10056297c4a8815f05060a1c513870101aa1fd441085cf155e1aa206ac02b02be05540d08a5f034a2544143870102c20a0c513827914720e2c0cf8a13034626bc1ca84d701aa045407f87f914a50356015815f150629340d081a512a209fc517815514be0a1c38085eb14e6147c1c4877313020354372416382ee05fc8ef811482c306840d289510506289c0d189af0b060e9c013842914d9057e0cf81a10056284c0d189af034a254452f815507460e741d3816305f6023c0bb80971472116c0c08387066a0ccc5178a4702c21fd426b815f022a008c0128027144e29b40de822f059218f42e5415f834200ac0b182fb011e067c50981a512a2025c51c845b14be06041998a4702c21fd40aa8335145e17a43808737063a05fc0af83610ee21ddc448914503be18642d88b1a8303067c0d081550056058c17d808f142606944a880971472116c39b8709063a05fc0bb8a5f06c2068c4d7857f074606541af84c90fea06043e3826311220f3c37d81150cae1344353864114f1132626b83030e55116e2b883a7072a273438185ed08210d7e18e81a10056067c50981a512a20bec04b8a3902aa05fc047816314be04c41b081a3135e33bc2b883a3032a0e9c0118025004e289c53690a706be1fd438683030f8e098c448915908b6077c39b86c9139a172c233822e83bf06841d383950df6196c52981df04e90c760d0802b033e284c0aa8a5f026233bc18e42fb834200ac52f8155033e284c0988cef05f60c763568af90e6e1af485442fb834200ac52f8155033e284c09881a3135e06944a88cef05f6008c0128a27214e1e6c18e8335066628bc0da8a47101606f417e8ccc863b068c0d0802b135e058c0d2895105f60094513802714da0d7c3fa83030e1a297c0aa819f142633bc09890a700460d842bf83a3032a160c1d3826322b2116c18e86c90b96101c116822f0b52119a18ec1a10056297c0cf8a1306c2068c4d78155074606541ca873712de151c0c4831c88b7068c0d0802b135e289c536835f0fea0c0c26b8837033e0554677839d0af21bc43178af90d2e1cdc1c1cd0f0b750d7e0d181a1005626bc2bf87df0c86190453f42fb82c6057c0d0802b14be067c5098361034a25442bf83a3032a035c3ad82fb06be1fd4353818108b625645238c7106660e321afc1a1034a00ac4a8815f033e284c0d189af07460e5426480ff063b0bac52942fb83420694015895102be035c3a988910eb6297c0cf8a1306c2068c4d781550cae0bec3fa84c901fe04040bd8a5314fa1bec33e873685f7058c0d0802b14be067c5098361032a060418e838d066a0ccc5178a470bde058433482fa863b06840158a5f02aa067c387870918e21c0439b86c90bc60bee33685908303068c0d0802b135e0bdc17d8a53148e19c40b0416382be06840158a5f02aa067c509813106c206944a88a4d02c6157428f80d515161cdc0c0835f01ae1d4c18e88910c610d7e0d181a1135e06944a88cef004e2f1a18ec0d5034200ac52f8a4d06721c2c0cf8a1306c2068c4d7857f074606543aa875b13020e3437083030c5e1a9c3fa418195161b5c0cf81a102aa03540158a1302ee34520b1ca4d02c603563568571072a067c0d08155149a00ac06a8a5e82c706840158a5f06721c2c0af819f14260d840d189af02aa15fc1d181950dca220c446888f11221efc17b830305f6294c3fa8a470ce21cdc2a386fb103e195c2688a650d4d057e0d0802b14be067c5098361034626bc0d2895102aa06541d385650ac610f42218437152a1c0453a85eb0bce) (q (ReplayFast.packedGroup 6 0x15c40ca839502be0e041ae8a0502c2035c50c86e5111a207c21b8a0d053e1c0a06bc0d50e1a055401580cf025e04d40cf81a30342268426b815f0702034439b835d140a058406c87b7070a06944a18571072a035c5058163140217bc2a0416380d6090a0b0c19f0342146428b8a19141615c41ca87030e0a19ec2f6415f833e06840aa80d10e6e035401580cf025e068c09a89a10606135c0d289430e1a15fc2b881950b060e540af816114020cd406c85190a2e286450585e7142a1dd42d685af14121c0c38285ed0b4a0ffa06cc88f033e06540d085670dca036450c4161834206940cf8943032a05842b3843d0886282c2f58a1482c3067c0d0816282bf03540aa802b019e04bc0cf81a3034204d44d08303034a250c386819502c228040af81638a32145c50c85f31415057e0aa81a1033e00ac0678135032a0354386812f034a250c0d189a10606058450080d10e6e135c2b883a3074e0e540af8a1901b220648a285e90bde28541438795035e1f4c2d689ff06661c0c3828a030d9206f42c885a7044d058619a827f0f7d057e06a81550056033c097819f0346068409a89a10606135c0d289430e1a065419c86e50f7e2234143827f103e2854500843d0bd6282a068c0d502aa00ac067812f033e068c0d0813513420c0c26b81a512861c340ca86bf0a760d8c0688a190a320ce4372888d111e207c3df843d088609fc5058a150bd62802068c0cf06c600ac29d86bf01aa0554097819f0346068409a89a1060606944a1870d0afe06542c180d10a2e282c2f385f3142a280414383350eea1efc2d685af112a282437d86050cb20ffc50683c7142103460aa802b019e04bc09a80d906c614ec35f80d5033e068c0d089a109ae04dc386819501a228243ec889110261bec32b86591422057c22c84f282bf067c0d08cef0afe15c425f83c7141a182c85440d9834206940cf8943087a110c50585e7142903460678363005614ec35f80d502aa04bc0cf81a3034204d44d084d7034a250c38683a3032a0e5422087d911221bec32b865b05d62812067c0d50e1a00ac0aa81a5033e06540d089a909ae03443178959019e04a428d895515f21cdc29d80d9004e11040c0815f103e0e2413f888d0dce28042f489f881b300ac0cf81a102aa03444ac80cf02522be439b853b034a255428d80d51352135c3868195141e00ac0aa80cf025a03620afc19f034a25540ca8ac1149e110c0bf40d999de2f1a067c155005626a467781a5033e06844a58a070266036401380cf0a2e2f1a067c02b02aa067c0d08a0719de06944a589a901b204cc8538027004a03444ac8af90e6e0db429e862f01aa0c0c26b870d032a033c0af887310ea207c3df843d0886296c53085eb0bce28c20afc8370606135c67783830d2d033e0d081a51296055401589a901b2009c52c80251442067c50380d112b22be439b836d0a7a035426b870d032a0a1c13f8279019e29845158a330fb2207c2e885e90f8a22344fc883102c103660cf81a102aa03444ac8af90e6e00ac503853d034a252c31780d513520c0c26b870d032a03640af8a6102c60e2413f8a2b0bd617a452d83b113f1058e0d08195135206944a5819f140e14f40af8a6106da098c21e820b144a296a0afc2870886098a06cc1a102aa00ac28c851713f2296c06bc5f3046d034606a8155005626a418184d70e1a06940ca81a102be14f4094894b01a22984143844301ae28ac06c82630a32145c4fc85f314b503660d0802b02aa057c09480d7145606944a580d114c214f406a89a909ae1c342bf81950b06008c0138a5901b227e42f98a5b0a2e1e542d6840881b300ac0aa815f025206844d481a512960094510802301ae28ac0688a6108860a1c29e80d50606135c38683a3032a0e9c28c87950ace03642d687bf045e0cfc0de8a3c81af055401580d702be04a40d085151612297206bc1a5034200ac0aa815f0252252c0688a6108860a1c29e813301aa26a418184d70e1a33bc0ca82b50f2a1f642b3881f144216b43e2873901b20e3419d80d702c228cc30190a881af058c06b41618056055409980d513520c0c67783a3074e008c11688cf214e074c35c87c101fe0a8c17040d981aa055401589a909ae06940d0815f0252252c0688a6108861c3429e81950ace1ce43ca85ad06060ad4510828702fa0dac1b380d714661ae401188ce81a30684015815502be04a429e80d51352135c3868571033e06541ca82fb02f228840b08567103e1ce4446831d1456036452d85e7050603444fc431d85f606841d1839d0bd227e441891a7147903660d281a1129615fc2c1827f00d60364011802714b21744204428385f606842f585e714621b944fc4161805605540af8129034205e451081a51296110452c85d102c105e60aa802b02520bec0d281a1129614f406a89a90606135c3868571033e06541ca82b5087a296c2f389f902f2034635686b101a105e609481a1034a252c0ca89a90a7a0bec15a843d14b6179c4fc85eb14620094141820b0dca05e444483cf02290bee0d085190a2e27e42f38a5a856b0094141826382c6159c39c80d6841706940d0894b032a158c21e8a5b0bd6179c51889f90f7e223c372415f82aa00ac4d4857f033e06842bc815f140d077e2cf8704835f16c44134181804e11040bfca6b0acd05862c183a70c3d) (ReplayFast.packedGroup 6 0xf94426c3b7109a224625483c2911b45a4041888c911f12141f94079a2d201e4446c52b0821222608c811d09d20132441c4d9092d21d616391630afe1302439c4a10569106e20d83ad0856103a436cb6f0c71101620280e707ea177242ac413081e1524293851090a710bc20d484b8012001c1fd804e90930fc41028b64810b06840d2808488af0f9422b483388fa11fc26c849e90631d043cd4829881e152c28848278e6a4632410c34f0d05207e29b83e71139202e16a86ca88d70f9423546898d120f02365d087110e1ef411d908d17ca08d2180c2c506011ae6875845e86b321b41dc43018d720c0434a86cb0cfa007c2c9858b0842341c4c3850b09ea10ac217880b075a001c238820b07f22f5c8b4835906aa0e6c22985fa90331fdc1e146cb8d9619f240bcf2f09063caa40acf2109063c9228ac36f058d106e20d85148d8f106c207844b0d8d1fe61b787f8902716342c588128ff30dc444d47958f3a097c52a81b68e9f1b343fc41e78bf602341a681e686031ae43ca83010b2610844c38bf709ea1d3a405c58d0b16002c40583ad102712c412d847a901724a4670474f84ae2ca4300874f0ff30d3437847f5840a22623efc41312da32a23ecd087020603ea3dbc2c705c61eda3e8c5690ad6127a3e2c5750af6127a3dfc01703e91ede10a81f48f6b1fac1db47af97222a8c08089d28f57153c0c647278e4e0a8a3d4c01716951e5618086cb88421b2a3bac775155603fc4ec47939e621a3c7964775820a040c4d947738236275a3b8c37b03251d6e14680e68ea70ae41558f248e7312c41fb820a86930d240454703836e2b1c3cc46ab86fa1c0a29ec15b0119115e1f38df286031ae429e830108ae3cdc0d386ab0b26341c21585e10ea63cea22bc53d0e72164c67281a7130e115c2f08f4506da095c59486cd0e9d1d563ce87c30e011d4e12b8b29178a238239cc01f0a7a162c15c85930e721fac3f3879d105a06dc0dc863b03f208ec36e81f30e9f10843eb85fa8e730ae400f858b07720edc20a83e104160f6c2508739100a117a39cc58b219220740db81b90c7607e411d86dd03e6338c2fd4737855a1c02180c3011e56164c6838f35084a19c2180c3011e5e164c79e898707ca13bc495430189361ae429e85930842261c27783011e5a0ae41d588050e6b4324857881d036e1cbe1db85b50c710c060d381d305722e74397839f08ae11845b586b70672201428f86e5219242bc40e8889036e06e41db86390f5209f41f383e506011cbe79183ab07ca2272396c7c10e571fa45d687258772110c230471795ee18ea388c79b0f821c060db81f918b6421a37dc805101e4324373c7c3120914f637386fb1e0e3c2c069853c8df7074c606858b0bc23c3c2c9825716521804134845311c11b9e7838f0507e63b7a29ec5890fd214f40af46e39e16120c78346df834e2b543ce86de8dc3123c78546df83fa2e7c32087ac8d97104420784f509fe10d422586c9828e1042363cc8301111afe2538b388d570ae4866858915aa20b43f4879d0c720edc35583a48d7b1e6c0db46b98d721ac2355c5b50d551ae62c98d070856261c2108b2904ae18045e28be104ea17ec470839b025d1ac62108d07130e152c21a85750896051a355c5931e691aa62c487e9220e14f6277853c8d2f149429684108d2b123c672467d891e121479b467b89de1042339c3c5007f109401f418187ca0602338c3e50cdf33cc1db4669846a097c0ec4659876e21341e1464583fa2e7c0ec8641847627ea31ec1a708ad18d62848bf70e5e104a318c5250759186600c83fb07b917be25d847a8bdb08ec4589088893b0ab45a4449b893a15cc24d45e3865a1b6a2e6c25f0c01159e0db86350b7915964c48ad48ac72b5416a8561a2362c042afc92d2115157686490bd11f1153625082cb0d1a1a1a2a3c2a3073e1f042a0c4ef0fd214f688484108a770f9c0fe8b648a730f9c28dc9cf076d146618f84f10c6d145e2108b2904ae050a28ac41f075913ce288802a89ab0ab4268c31f09e20e7a265c8b50825132620784bf88261054277827688b714244c34457a20e2d44221c4ef08771054208443781fa20340ad8c0a8853120c1e343f389520f1e22f8807100a424c85783b916fa0f120c4c19b03110ec60d58aec871b1c3c3ca438b83561c92140c01d05010e260cd8694870f06ac4c64171841e05c21c2c58f0f5d0e0e0d390a6870309b469c42938526313a1b6cd5d11350dae1348d2a86c700345ad43618b3e2bc2115c01b132508a611583a104510d7e12886c686a31524617433f8b3e2052103c017040d0cd62cb874e863b165c6a242fb8a4610ea170c355131d0ad62d483508507168446a42798b36236a131c37f1199082e2d4871083cb347c0f241df89ba30f20dec457182906be18b8a84830330842538b2c82ff0fc41db417d889603920bcc5a90b21058e2ce82bd0395058621382651801057e243910682ab12b41e1412f8a521bc206cc34d0d961bc206bc3a107360afa06ac54d0e0503462b8839503bd033e2cf9140805715c40cf81a1072a0554068873714d2067c0d0815501a21cdc01580cf026a04bc06b80d50a72284406c8af90d9216442f7823681b315c41ca86790e09035e3568af881ab067c0d0815501a21cdc06a802b019e04bc0d181351342135c0d289430e1a))) (q (q (ReplayFast.packedGroup 6 0x29da1f9cadb10160fcc7fc4adb8b362b6c5ac8aed149e1f043d2805510160fcc5a5893105aa3d825acc1ab16862bb25a5cfed148e3c1a5a1c00314a52bb62cd880b07e6164c8064adb90160fcc470859b1d352b1602c8e8a952b16642cd900e951726245294a89891e1cd252cc5990b263b42405ca591512202c0758a8b1e9a015c0d390a7152a202c54585991efd2a2e5a18a8901d6296440581a71516293c529800300ae015476e8a3515b52a2e54480eb14b2202c0d38aed1eaa16547a94a8994b22a2c5628a88963340845238f2095132a2c5448b1895172a2c15589ff14a52a2e5458b4394da1fa43b18a59034e2d0a545c3f310162a2a571c2ab034e2b8a545cf910b2a3e3a52cc80b11c239d452c880b034e23845a58b5901d639bc5368581151607fc53287970f32423485e856f125a20fa5a5c80b11c2164c73d4a5991c2202c5a581a716b203ac7378a59169a2a2a5acc8e107e6202c73c4b4d949e28d25a5ce7d0b2a39ea5a4c559031d2d1e8538a6c968b284c0ff879f2192299258dc5e120752a260d383f3149e294c0018a8900aa3c8451a8a4720412a261f988e115e201645444b1987e62c22585c5930b323f7a535cfd70b2a3f62405c1a7101629ac58c8b45152b2cb456280eb034e164c7e28a53152a2c2a562c1a707e62d1c3cd8b1b14a61d94001848f15892d1e0d38b458ec61fa45a1d0a716770ae45634b2d891e20aa58dc59320a12c66535880b14da0ab40d387630fd2429c563c48f01fa018c1dc4a6b90160fcc4708a6b149e29b45634a6b91c229ac588c5931d6d2bc674380eb1d6929ae40581a707e623841568af10b263a3452e8e67148e29ac7554af181d6164c764480b834e0fcc4058af1149e294c001805700aa1b9c58580eb0b32414a585ca3515a52bc65788af8961316642c9907695f316642c9905895e3202c1f985990b26069c83b80eb1fbe2bb602b82ab15c7429c47c4a89946a39945238ea89017069c1f988e115da2b8c2ca8ecb1d7203ac74782ab14ba202c5444aed87e623845278aed158f3ad456380eb1d0d2bb60d38a4f0f4a0fcc4708a130b323b2c54480eb14b23a3a571c8e10b323b42570c0551ddd2b1e47080d3146a296456343f38b260fca56ecf25148e4092415c057034e0ae44154adb948e3d2a569cfb3148e3bca1f9c3f3111e2b362428acd1ef92b3e02b8002959b0f9428d4ac79d4a291c7304ac58572203403080fc95870574522467f82d60d2c33f43f38b260fca560c3e5109905f6025804f052e05f255fc05700aa2aba513ca27157b0b5455bc7a50f8224c2557cfa3148e3bba1f9c59b07e52ab615790da87e7274c50883f295573c2c5238ff087e712141f98f62954f39745238e94954b06ac550d0d100062a7e20a880f182e104254ec59b1ec52a5602a8002952716647aa4a8b9cb6291c7394a899d5a291c7344a85824603b2541c057214d27f64fe8a6c95031f041514a7f8a12104a527c3e522461fa45274a7d895a0b646634a799f463d241578b4894ef104c53ac25f084a014a52eca5d00b205dc21290b12146104c3bf823b09de08dc18d813e94e729dc53248e1811a03ac0f3414384ca014a046c5930842341c4c38257165218040a1854b19c6023447085108ac3158456a41e7800e164c2108d0704ae2ca43008ce303cd29b615688f894d70ab44054a698a1e104a52ec05914b9299615581b694c716342c5869b0d01298616a81fd14bf29dc0db4a5da14619040294a5b80b242a24e6c415139929661f28059131a2f1c3fb8a55882a2dec1e048f98f361f0447c4a5387ca1fdc3f58a4f87822df44384a4d85aa1b2e15586ca939f124423b441f97ee142420a89ce811b001c20f84110a560232523c009140928f68538a34947307fc0db4a3583fe1e6c3d28a33836a19042b74a31931a282a517c2ab0b1628ae004871094531f043cd8904942707fc5094a278952448c5d6803f11b528965c687bc944313bc1cf4a1987ca120c28d4a17901e0eaa50ac1f914270b540ed4a1187ca121428d4a0f85c607da506c00314171fdc407867294131f8c8498a07884e0f02502cd171403162c13781dd045635b417e49ff8f3a1f0c47c49fb99e617224fccffb04063fa22b3c2050acd2796137823493b3012c02483e103f22fa24e9c4850df71bec1d584ef082210541dc87eb0dcf1e743734637900e18dc446c7670d8f04c408641458b321b1c03cc421000e1044207888d0896039c5eb839b028a01e24e7c413139b109467f455da19a15748c64951a19a463486490bd1209223600389510112021c1aa888c8d8f1b1c18080db084225424dfc2af01f5052e004840b029602ea4a8c0070822051404346c78ea2001c0768d070842104427f84f50d8e10d249ac003126a203c23047518842036c003841112a21d424dbc205135f0e0c35e471f81f61c7c1d249a98b2641b24c9c75f219242bc884843693230f9c6a4498f8f3a0e924c1c3e7109b120c426498187ce1214426496f87ce0f02269c2b9091e03ec26983b891132224024495b87ce39224aac3e70cdd25462958086929713c42f0910692871214495c205075f04441f8817f075e00c2494c3e90cc3081433048db89520f1221bc007057210da46ac41517f500d625480350a6d233e867817e919b02ec1bd818e913b12142644895890a) (ReplayFast.packedGroup 6 0x1eda660cb4700aa18bc0d688170b260b14317849b170a2174156808d196a3b24754836d13fa123c3eb86390f6f16bc5d14145945e0ab43db8add1686048c5368763055a06b424790db07e6079c0a28a471d4d1ede5178a6d0ec62e1442e82ad102e0fcc2c58009000e33040758d250b2627f42478fcf07c20fc439a8b3f01f62d1470987bb1fa6043c7da82a3009e0c6c1098237047209543db4cc1970a2174156862f035a0fcc2c982c5093641944fe848f0e6a18e43dd85af05462e8c18d85e5046d32fe1808e64968701645a34add85aa224c11d8237046a0c6c12f90d894bb16647924a2f945e2d0c09181a715ba32fc52e8af9146a429c02b8c771a552b765178cbf0b322b7265fca3d1685297651783f3198128f602c81a714ba329407a8a76945f2d0c5178a3d197e01645a28c771a1d32fe16a85ed834e429c15585ec947b0fcc5a289a8828b0fcc0a28e62945f2d0c51e8cbf145e31dc69cc5991e3128be5a18cbf0246291c51780571a5716640f38e689a1f16642c98f3c9a170eb427b849308ed19861f8866092f3162c0048c408d070afc4bc86828317067c0c5826d06d9310641088dd057d14f620a853c97e300240fa81f30596310251ecb4302462fc42d68cbf0b32079c51e4d038b3240ba517c1a7214e28ba5f8ccbf17e126a62cc89a8997f0aac0d38a5c978342643dc4bb7834e296a5a1cbc1102e2d0c5a28bb693cf00242c583df12f616344f34bb78b322eda4f3c42f13cd2f065e08cbf01d616647dd4cbf902e166481b4bc1834e340c65f8599178231dc77d8a2f214e01540f38e8e997f0fcc65f4d03902e03ac6818d2b1a16343a69ac41516ed34ae075881700aa16640468eca9a1f03ac1f9859920cd342e2cc8c771e6d340e07581a7102e429c2cc8a2f20a533ce6058a2899df0c047344cdb834e42a240bc59b102d2dde2878410954b09a43db4817902e2ddc55246c196721fa43604a3383fe28ca552ccdb18ee3c0c22c85990dc630bc3b28f0b011a397415787d901fa018c5524ce58572436a66dc4850b26166461787650e561e6c0d38c7713a63c946328f230ea606e439a80fd00c21c625e0c5991f8d2dde40b8bc108b202342cc8485011e034c2648c2f085610bc3b2911b0f86000c02a878f1d3e3a5c5e48bfd058a3a54157836d04da421c07d819316ed178e45d85e29783205c2428459011a164c2cc8cdb034e1164264872b185e10ac3cd885b00062f1402a89d317820b1475c82b9074a18e42d88ba299b7069c61789d30006015475b45e38a1e178a66bc5e10291205e66d8816947b069c1f98f2f1d8632fc8368a4700ae28f4817481787e6205c2c98cd71e3e33947fb4cd787e6166466b845901da205c4e982af1e0a1f6452384151fd610442b1850f0bc2402a672ca472092407c3958a34902f0fcc2418cc1090611641f985990b26205c803906d148e2d148174cdb81a611641f984850b32164c0468cd719b63fdc8248eb30572015439a871899b712141f989d3154a015474c4cd7a00e274c8254cc38e5629b2660c599209532fe2cc8fd08f6f09b43db4cbd8f4a076a658c007195a33dc0424ca998161622652c05902ee44448688781082a104420784ef084a04fc49680529937121454f4c8380aa42a263bc58b18e300246084a9f80b2263454f90d098df034c8544c67983a141427d841a98cb0c047304c5d80b22f1a62dc13f020a1262627c781027d310612f8bcc987b1fa453647d9925e0ee43f587650f861f6261dc23518630c6c619486b89560b6443581b08ac706ac2b14c2f8b1630a60048c0c983b104c4298410982f12d41fc83dc982b05dc8a784609827246c2654c118862246c45c4a75917229d41b64c0d901e1fac6034c0b890a162c604c0090fd22eb4603cc11076d30162558b3897fb0b548744bfb8266118a5fad0050b2a401a5f8c3f317e2291c79785951e592fc68178595205916d62da81b49793162c0048bc88d771aec24c4bef8d0e2f5e1bc88c6916b102c45688b505692f3e16c8d9897970fdc25a83dc97931a5c4f04bc18b16002434b825b092d132e44b8431115a132c15a4a63896a298a58cc373031d2b4e56980eb16312ee67e280eb20a12ede7e380eb20a52eae7bd80eb1e992d862548b60972f0b548538ab697233d840758f48971b3eac075900c97170cac11c4b4783562d1a5c4ca1321aa12625c2c2ad13fd2e06091914c96ff06ac4a842638f5644ec13186da953b164c54e4b7b8b3616642c9901496df120c59c4b6b8b32164c7cb4b639f1e03ac7a94b5d8332066c07b4b598b32164c81e4b43961203ac5854aed827e13bc23b4adb8b3616647b24aad952a03ac2cd85991f592a4e7c880eb152527f624789fc94f303f409582a29253164c7a948e19252081439e879714c9202e5b190ba8bdb1e6c3e085ed03710fce470880b07e603ac5568a79154e015c55fc59b1d2d2a9e2cd8fa494f3166c556880b11c229e402b80591ce22a9c2c982d515b63a7253ccaad07e603ac40588e11d062afc2cc859303a63eb47d58a790f86294a56dca4f156d24c688d87c312612ab62cd8aad01a6202c5a185931ff52ab62cd83f301a61c643af8b4301d6202c56d85990b2640547d5848f15592b6e40588e10b263a72466c8cd01790fce2cd83f294ef05dc88881210f020c6c09d823909de)) (q (ReplayFast.packedGroup 6 0x8644f449758a8a266410783a903ea073c144837711ba0b1a070cc1b0422073c07081cc926b1a1c3408bd707bd23e6369837586ea1c12463c00917223fb47fc8bfd18223c1a413c2f5049e021215ec2bd03a1132e0048d170995205e16b8ab6900706a452d47ff8d2e11da3fec4730b211f6e1328b988f1b3d5c16a8fbc8f171b743bbc2a70ca51c9e16a90aa8dc340440758fae82273ec40759012811b120c661404787e6023402381131ef216342c584671ebe274c359cf4f01d63e12089c3f3022602340238f788bcb2fd42ce859720d90fb61579006838f1eec40e8b3e8227023402383f30226164c7c34113811a011c1f9858d0b16119c2cc8f5f07da3e22046c113011a011c5d581c7034e3d342cc8f7f19521b842f0879d1f06203429ec23b16ad0d7624288ce8607069c0ff8bc08227048c0e381a7011a011c07685991efe123c63b81131dc5071e023808d0b363d72046c1c719e60c0c0e3848f05560234023859316c61cd43dd883f063606b431782c50b16002400389fd14da1b9c2348239046e0f841f887630fd221742f283db01fa03ec1dc86391182043c2d7804b12ea01a46e84303811a011c2cc8a92838f0234023858b0a7a116424286e11816272c3b287c310b61c9c31782af161e30dc24d80fd01f62d74151863906060d7426b831b0a460ce43858239046e071c06683230d5a1acc5d3875186fa231a066c7cf0f9247943c587c7022a0594066805b118225ca0e3c1c705891c9e0238ada8a7b0234023859b172111a60038b2904ae0c6c15187c10ec61fa407e853d0771079e0d582af0e4d023604681e7090a06ac157875083cf162c63b86e10dce16342338599070e3c2a046c123008e1ddc247808d153a2e143f5846901d902361f682af091e31dc09181ab008e16342c5846703ce3b7c02c8719011a1d7c86d8e9a8eef31dc0d5804715b60aac47c85810b323ba21f6c2af091e011c3738a6d13fa1fac42e876307d60fb41f883b90c72436c07d80fd0a420c0c08a84170ffe1dda234c58b001211a41dc4751926a302c37087c10eca29e2370c485185d044e02c808d8e3242bc37040478b36011a036c0d3172d011e1f9806d011a205c8018ff701a603ac7d3804703ce3a6402b8b96811b011c2cd808d01d601b4089878d1f49044e2cd80d300da205c16a8113155a31dc41387508f1b034c2c580091a8222e463b842502863c0a0bdc2d5164d029e13280a68227034c2c58009091e0abc58787bd0f821eec3b387630fd2429c40e80fd01f62d741dc83b7158e18ec290811307c210e43858345082e0f7440187fd09421e343ed810d02f60592480c24f18760722413c05902ee32948888a770ed603c4083472f8c0230c4594408d811a209c16a806d102e166c54a8593091e0abc587900d0f7a1f043dd908d0fd2207439781da904f01b440b859b1ff11ede16a89008ea31664785471f87e22f1a370c58b00124344234c3b7082a0f84208847107b9011e2cd8047011a034c075806d07e616342c580091fd63e8c69d8c7711723c04212842f0856329402c817700a62f24858871d14ee097c3bf876701e208e4084831b09422bb2023c59b08d20234075806d0b1600245238047155e3c0c666859903ce25e445c8aab0dc2397433f842f08560abc0ae8bc91489011e023848f0c5e0b1406980eb00da162c0048ca5154e34640f382af11720db4741867f085e10ac4608055179225cc868818b80d22912023c06d148e034c07588170b160024556805902ee062c4bc8ca514ee1c7407a80f10ece2fc408489b30942011c1ee4469811a166c06980eb00da0fcc6a38fa7140216647829007091e329221bc25f0596226a0a2c2af076102360a2806d102e1c7c2cd8055011a3a6a0a2c06d102e05142cd8fec828b10dc0a2806d102e11a438fc59b169511a62cd80d30e321d7c8589133214e1f0403688170b1600247fc8d4b11720db4212825f014e123c157908701fe03ea21bc81700da2a520a2c3f3102e01b42cd9002825b1664765406d835a28bc096806d028a10dc247882b18ee18bc6324437947a01b20a2c06d024604b451783f30572123c41581451d66016478f8a470ea2407c71a81fd02221c7a0a2c48f034e0fcc41590d1214e1c6475984150f361d7c21b406d825a28bc31781ad102e0fcc2c582b9091e0b140a287b703a601b40758827097611a47e482ed05be2e3a413c00907ba0f845b281fd03fe384430c8bb880db01b41f98145104e31dc79047b7902e04b43db8add01d62b4c02a81e715e12b7640b812d0f6e2b4c413c055011a2bc23dbc817025a01b45174301891e0ae40d3882680db123c15c81a7214e1c6485190d10f361d7c20a80fd086e01b457841459f8203ac823412d945e0ab456e8a2f0f6e2d0c0a28b3b168e18bc0d682c5024629b43b182ad0b16002463b830111fe27f424788b907c203f4217842b07ba04b45e4847117412d6e24790da967728bc3db8b4316751ede51782ad15ba05145178b850fd6162c00487b7167627f424783e107720f7420a847108212cee5178a6d0ec62e143f582ad0c5e06b440b8009000e27f424783e101f6043c0888b47167632fc5238e2d16b63aa23dbcb4700aa330431781ad058a03ac5c2885d055a162c004859303ce32847468e8506da22e44fe848f0fae10bc21586391792) (ReplayFast.packedGroup 6 0x446c3e1855f8abe2cba5d3c79d17711af639586bc8f9f1f3c5cc4b5d89561db45d68bc89443016418f87b6940317842b147cf8c1a199a063cd4d00f2031c3e789d3090a3fcc16c84ab08be262c403880f1fe221843e18c47063607ac6cc8ff48f9f274c3e74801901e1fac5fa47cf818e35347ad4777808e1ba40f5831b0cbe0a9c51088f88d8344242fe46b98956120c35c8bb483d707ac11c465f8ca6193434b8c288c9f12043bb451793fe3032063c0c700f235342d48d2b01da132c28b84850956117c40787c3188e0c6c11c826d05b22014857880710c21d9c0d58009000e272c1db88bb07c20f742a884c309be064c3e58b291182012c3278003021601540888dd48c9f36647874517835600247868d5100aa145c750413589560b640d5911107161dac85e810d026a311a234c257084217e2065c5a9001235b406581f519820eb418588dd0d2e1bb432740cb914e10bc21585a90195105e16c84ab0a310bde3eb85f6818f031c2d48d2b1a9a06ac3608f68819735b435083f70bb5031e2d48d4d00f2011c35685910c46132c24d80c701960b142d484850012272c52d87c31812216c17b82af161e18e4165865b03ee22ec5d342f78b52132c69584850012280478540cb899616a469584850012280478640c7858a16a4695848500123d9c7b28edf055e272c52d84690eca1f0c5ae80fb01fa2c3c15182f7066e0b2c16981f7064622ec46087cf0f922e9c4b988010e12197c3e3892f018e032c29084169adb0db413682690b52002410b8cc1058e1a8412d88211ad31bbc3274adb8bc22b6a6b1c6170c2530262428c089ab716a44acc04712b135360238d5b0b5225661b4891b1a992026404910c91f31ba447c8958897f121421884bf112d357637486529ab700246088bcd80f2011c004800706d235342b88bcc98c7356c6314bcd8afe25d41d78bcc9ab70024608804703a635361b4825118e30e541d386b498c7011c6318cf906d1318e03c80470012001c4ba83af06d215c42bf8bcd8986059a553cd1106d129de16b90e892a34264874492b82ee2f32463c111021518fe09b90a88abb18fc2fb43af8012001c6314301872a0e74197823680f3011c00485a501da451c1d7807906022f2c25e85e11b6d0c062ae80ed075e01e46b185a5008e164431082c5228e353415783010bc2404c83d8b4520750c0602385a5228e16443108d4d091e126c004800706022f2c4bc84bd0ee6322a180c0470b4a451c2c886211a9a123c2f08db7202641ec552892b1c9d01e61d785a500f2358c0d580ed024625444638fec80f3358c1d7855d01da16940238009000e25c424d82c500f22f2c4bc84bd0236322c6a58daf02220aac24789d680f30ebc6b181ab0b4a25c40238c7106022b54854805500f20aac5a540798b4a31c46a58e9b154a01e2180cf071e6a0c0479b43af808e16948a3855d00120ebc5538a5b0b221e743e186211ad224142f08a76875f121402385a5228e157407680091a562a9c52d859118e21d0c3b2876f0c4235a46ad84bd182e233c08883af01f60abc5e590149ab717846ad48cf8bc238a21d7c1ab0012044446783f1075e03ec01681f91aba024489a81f49ad3011c1044a2b855628aa6b1c5a5008e16443108209800e082253bd01b14ee3fd26afc2ab210e1f0c52d4773804604443b94d5d85560abc785420986d209441ce83a3041134ae0048d2a9aa3000c52d4aa78b4a2a9a6a6c5e120fd2a9600485a5182e22e4217842b154904fe0bb813e954b0db4660839915491ede0d587b69a8b040c0184c5b835642c4888838b0efe42f462d4d438bc23a4a69fc5e11dfd34f62f08fe498ef178470d4c07855a2d2a25ec5a5001233cc1ed83df0826103c25e844c97e3120c60349358b4a24d22aecc7717e21694023914712e23e441568f95035617842ae44d5890613525f8c5a518ee00245f84d2b85562d2c52d44d1855612142684c77808e31dc7b08d0506d3001c128836898ef313c2d280470b2218840d586c100123da463b8f9e8d8317843604cf3885610bc65483ac89e70e542bc839d065e13ca660c3ad06da1074134826d08220b1c29482550bf932fe12881d09953107427e8410994b1b742fb4c838bc2320a63bca5b055e1f0c1518251116131963f4817e989f011c618c5a5228d30be02c8fc49853138c24b4c1b8e0a1b4a605d11b0f3a28ca5fdc4850d512fd6242872497e31b9c52d478d85b21e323e5c32d0a1e1f2c14f4bef85aa0b6481c4703855608ac0ee81f905961c0a5ebc31f188d2f265fd8ba8978301640bb8add22212bd611b81ff15e92ee626781b49743229c1b68919884a24625cbc4f1063e2e3e02c8177189e44425a5c7c30f3a00243804b4397de1a0259dc45f175a2ada593cba9173202740014aed8a1e12ac2088415125d2b763b5810c95b74334569c8651b312abe66882f51cbd21ae241886a955b12146144aab89561ae462349759a3e25d2517c485145d2a9e0d586c0952b188454a4a9d81a61b024e5c48513952a5634c865095273bcc3ed8fc894ef002416a8a5b14db1f0c5874a5b890a3032523c1a90d8115860d48560947b1a643404a2f855e1f62360c48500121b042c44a01870e30324fed133014927a6328864d0dd6125a119c2c7122a0ca411948c781a6074c87988c69333132c783497987f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x412451a901e8fb3066c0638459185a121444e80ed0e56143c2088415145e1f6449782a70956285483886230bc528563d28047000e189c2ef8d2b200e40bc50a81ce9ab7120c6a8d11b179930b60cd8459090a0aac0768d350fb1289602b8e968c6f034c506413789520b6409a8637026e04cc5128c468c6f12a431b8462911b22344034ba181a62b3a1b4c0471afe0da47fb4aa78ca6192c153868d210e4774332493d9fd6359c17a8ea68fe340c42d1906e8ce306ac817907109560b645558bc106360bf479742959a0e108437485f50bfa0a5449e4223a00e367c17a8ec2835f3024762419b818e10e40cd8f8d090a22742128671018e10e40cd8f8d008e2a9c7b48485084a19bc1f083e70012001c7cd8e0d0446013c0e781cd0fe206bc1878c2d0bb61774161858f0bd2192a553c4390336274c7c1419b911e066a305c60b0ccd256634685da833710e4063819b2016369c252419b88722e820ccc199033603e21d7c3af12b22cec5534bfb81a62fea672cf5f1a020da2139c2e504e607da0cbc1970336041a290cd071d2d129602383688873034c2f08bfa87131214157898b145e2c3c25287c10f761d8c3f4881d01fa03ec1db86390a4210e41c44cb187020b1a593c76f22362c9a61dc4a708bd2cee25382d7167530a63bb879a92ef25dc4c34aa5954a180459486ef04e20cba5e6c7eb101e1c925e4c2f51d8d2ee6069882e96bb048c06987c3131a2d747994ba1818e274c8274b5da09e25e417e85a70636311c83a49778a9625dc5524927894e249a556caa51652261c29480d8954b095c61440e18b46038254ec4810d892a1e17a8ec48fc3120486686c5a17a1f8436282a2875f168c1d7478b83f207ba362c78b0d89291e7c58b8f1e6128ae31082c092f309bc12489789397077411588bd162926668048ad905b21462488c2d9122125e617e81dd06de0cba180c36904a20c023dac9890f69256667c83691eb524962428aa0917f22fc32a48458352326a3edc5e120e9032e2f09032818f116406380cb0b1e16a42d285a112b212140698bfb097e211442588eb0e561e6c3d287db124a22ea4bbc5290a21250e550882f00b239aa492ca3305be43a479148eb8bc2400245dc5e11f05212e2f09028908b22742f180ec8fb728cc82d45e38bc61e42368c7a50f711aa647c86e921f9197e37485f4880b2d7485340cb8da201e40238591080a03b4422862d0012304424280d3155a446c06586a90cbe17846028a47204d197e83187db2051032e4e5842b085e2ab40048c11090a034c023865f0006015465880cb178a2a7423485e11d7921163c8832d16ae272c45d850f082217cc36b45d79e4a203478144058da201e420285d70012304424280d3108a2a7c354cf290d523c42422c009182212140698a9f0cbf3ca47938cd50e5621145d045d7890a034c03c80470012459c1048aad0eca3044604898d1e4a3c0c6728e60880b197c004807918221b447c08485008e459c604849b04123dfc7ae82c505722ab439587650f3a216c07d83a5101a249431c810f03f208ec7be868d1096175c5ab861d080a38447798e87018a25ca417c05715411b460238971228e01e41048aad0f3a446c36880ed153a17840048d932052400425e8a331796417232fc0790cbe3e0a368c07901da197c368470384aa0c9411b46d1808e25c410491470012364c7c19001097a2a945e58e3f12864172354c5e1148d197e2f08a9c852f201c84688610f9d039e14b80e68cb7188434c893480f3044c03c82d50d9601e4076811305aa074c06381ab156e429c39789591d3601542b18f070bc210c45349012899708d41358cd280f31aa4089814f00f2031c7c9414f85ae1b2a0a4cc3b046d044e0638079008e196c07681130b522f245f782ab13c6053c1d841138cb603b403c80c70356044c155814917de27fc4f18ad5029f08ec2f08b572075052615580ed035628ac3818b4b029208dc5ab814f0996429c02a8ad50bc2261c76744cb835620bc79d4149835608ec12b89e305b23ce45ba8ecc822701e432d8047018e2f245dc82d901da048c0d5800909962f346a5899906da097c32f81130bc22b6c54381488cbf06ac023916716ae403c12b8b0f1d362dd43e0465b808e01e406381ab0d5206b4155865b0b1e16a42d089ff15aa40e481a885d0bc22d0481d90371af207ac374831b0cbe0a8c15f87bb074243244758cd28cb71aa4063865b1edd1b3e2478ac28cb72a140d582ab13fe2b54515876310ba1fac0238591035a031c03c80091f2617846208f9522ce30247c8848f16820ee407d83b70c7618e45b184150dba25e436884110bea381432d86cf037a009c4bb46a9818e1aa47b04d4d869a17da695c6e90cbd330624090da991b07e464649798b52002400389789683123c59f4907920e2d02631c48f0f6930a621085fc9813095c594898708421b342fe4c0784be435a5e4cd6b06d23fb25dcd0111b660da2368cc070fd60ab431780470b220024449908704761eec11b90c90da206dc20881f9082a07d41da83e107ba077c2ed46a99ab6318a063c0c70d522bde16a8ab70eef1fa45d68bf48d53274c06380791a9a2ee42d08f6705ae3d8c3548f65055e2c3c57b89248d5335345dc80790b1e12140d586a9113a178421787771ed12ee60638d4d00f23d9c16b800914b6) (q (ReplayFast.packedGroup 6 0x23a616a891109320c6c11b82390476097c61f839703fa23a2488c2d50f7a1cac8468a1311d33b0438a8e428fc33024761453b8a7618843f0888d8b4a16423f0c53b0c4206ac446903309e20c7c2f087e105fd223616a806d00ae2cf43978ec68a7722342d2817b0246116404683370d7214ec03680591cd225dc683453b835614ec541831f146a420a446c17b011a40bc839906d05aa0c7c5c448278022209a443c3fb0bb521160d584f1063e244452346b9a0861ae478c47f19fd606bc80447db803628123dfc6e714151dbe5be83b48d8f12a40d582d514161dbc3e180030d8e12623afc2d50e5d05ee447817a844712a40d581c9959e282a070c59701c105ee0e484ab05b214640d58bc102f6088c00f85a302461164609875f0b2a459c676813500ae39b44bb88b88ebf05ec1118c130392168c396c1ab09560b645e0801f018e002c09a80570a2e120c5558c0d02621dbc086451788b239a40088f0b0cfa1d4c28b42cd8b26168c141861907f608642a885db09ba130a0e4c2cd02f6168c1118c13039216548b3801f0356031c00584d10d72372c53a46b983562e5a268cf4709e20c7c62d80571cd600442688f0c8393088c0bd801f0b460b340d581c9075e120c6e28a748393168c19b81ab1e8633a4241869106da250c7868313039117962d182190f7d088e0bd82cd024606ac11184ab05b22f0428c85e50d711c2e00d85a3126117962d18bbb0bc91ae625582d9026a19c42418aab111a117a338c1d3090a19c22f2c9791e65088e0bd85a3059a088c8388595024606ac8b3907512f213c418f8a468447120c0bd85a3059a330c1d790090e163cc20bdc223059a05ec2d085950356459c2f284ab05b214645e081af066e3c722f2c5950b42459c0d585e5208a13c418f8b8f066e3c6a2f2c2d50b2a16848b383370bca128430c86b90e5a12143af47a18f6e14ec02c8ce91e1a0bd4735472d83561cac24c831b063e08dc7a3823b00b22cda395c1fd0f7a1eec84690c903ae19045cf46b99cb228846fb45e5835614645e08f4682f70b34111817b09560b6428c81af05b212ac2ca862f2066188c39584178dd2120455341af85b206ac20287a50f821794845417b84460b348188595059a105c0d784170c4606ac02b882f02f612041538d5c882f048c0d5907509e20c7c523853b154a3b121b4c4830e5a1272111c3690446120c16681ab0f4212ac16c86b91556117c5e0831b100e1d9c20b85a1066e08dc1288f008f43120c046875f8b4206ac1d783371e1a33a42cb82f51285105e3af8ba886d30da41668223011a1164262848305da048c20b84ab05b22aac431831b082a10442828c99156a1d7e0988134882f0b340d58da32012165c4178a8684470b3411185a103560cdc20b84ab05b22f0478c84050f4a1f04316cb990bcb24b46234417a08221147a14223859a16b4838902f082e179409a80570445105e16c84ab0356031c09a84051782015c3d28f2f1d86076c38a81fd1c890da61b485a108b20b34316914086d30b342d6841709061d7c1b487f120660c7c555436985aa0da43ed84ab13151d7e1668417011a1c6c2cb84590c5a164238dc9992015105e838841720e51c2e108822a82f706ac0bd42cd96620b32360c00f039d1a4600f8483055a1d54606454d89060ab431c845f0a9a421a139c22b04de09cc6ac463fa10e221c3e0823b0fd21b0226ac4590826103c42a84ef082a0f5c23083e10e350e2618f88cb0712203c3e1849905aa3c0426a8f188a77015c3db44a384a208dc2fc85f7083a0362166c59305990e2618f84f100b23052166c48505fe0e242cf8123100225e41d78b5d0f3a1f0c4828f0f19da007c1b6833f05990e262cf85ad07110f3e21887a08713195c0d588010b220ebc3ce87c30c42227448283c705aa2b3c1c48223066e3d121e3cf1d086240ca1d7c1ab153d0da60d591070c7e2c0219bc01d18210bfe0d5894a859b0c4c12642098c4223a208acd6315d9033637485fc818f03341b481151f02031c7bc819b894e12141e34115819a0da40638f790336011c1228acc819b066c08a8047019a121444e8369035a082412283ae822b03340d68369018e011c67240cd808e066c08a85df090a2e041b486ad0012116465889d31ece129c0c0845f1ec6201440785a30ebe20743e19167188206647b2849b055e262c61b8639113a24bc07e80fb05460b2c16682d30e16147c348833703ee03341914115822a0da44e98f5a822b32c40cd8a11090a0da402381151ec6091459d8f66822b12140cd8b8106d21ab41558bcd113a14ec3b2879d0f86109407e80fb14ca421c151811f066e0bfc16884a3064604541e787cc99630da406389d31ebd29568918a54991b1e745e64c2d8dd2334a104c63304122efe12886e90bed2ce63118d2a8fb31d843b187990fb12bb6849908d078232340ec478ba1920b2c3c581b49263345c13782fd045608d419582171aa919b636e866c909f129c16b893114151c9640787eb09061c92336c23b0bf91516329864b054e19b442782a28753151468f820f0752091c6584a2f81a62ce21b4c88f06d1285606985888fb31f04482472ba06240bc25582d91556188c374845f0636201c36a8861177d0da606387d906d2031c3ec848503361cac50a80c71702066c7e08aed2099285602382450bbe) (ReplayFast.packedGroup 6 0x1c943dc819912e2416418182031ffa265c71d4199a0b60c0c1018fff132e38f207cc33715ee11647918f2712e220545e684c90f3a446c2158a33178a03e478140fb95ee3aec57b80e31d6e25c475c8483179a13243ce911b085628cc5e28e9701f3166c251859081c7168419b80e305be06a407c80fb02cb01544a841438f4a43a207dc2df0956195c57b845903522b6c7948bbb102a2f34431882f223610545bb8a9281f30b7c2558af70352398456d8b271d7a2f345dd84831d71038e24285a1066e2bdc063845903521ae444e8bcd093610ac3b2879d000603ec02a8f2702861aec07181110d9203e4002805d082e046c49f414380aa12141b785870942175c032886281f72bdc2d08337035212145e680030f0e1d940cc911b113a10bc2158425018e3aec6578e61028643a43dc8e87059e0b6c37186bb02221b2410080fb01f2001419e84170faa0eb43c2851302c91b8e00c841719e51b260d480030f0e446c3ce800b0d920154322835f1e051b260d480030f0e446c1af8e611d2e07f43dc46bb9bb201546f646b9975e2eec7938ebb1906418a348c5590869178e2f18a688ce316944204665854e18662cc8b388b6b0bd480d454584a2052229dc5a10a33169480b45178f9629a21b3c62b1a1506261b381888753005c1d443018b360c021aec1a906b913564f3829a815706a4055438d833a0e32140c62b050113462c68aac8997005c4ba4171874205c2104c5950411106e2d28c16882f16845e54363802a0d8a1b7c5a10c3108ae00680db002a0132111c4210d91075e0ac837b04e904de09b85071839072616a81ab83fa1cac24c831b047208dc12f823b17a6075a0bdc4ef02b104de60e84fd083504d609a88950456072400d8017026a04dc1b7817b0356016479f8df30b4e260c4208f3c835704d425481ab141907261b780c70016004409a8137045612a40bd81ab0392326c09a817b0446399a0e4c1ab04e60724769436f845604d409b84a902f606ac1b78a3113a63c221b7c2730f7e405a115c135112a04d4363817b04560dbc25481ab082e38bc00a8a311e2d105e4c0813486df04d4363817b018e002c00882231d5508ae09a8895026a12a40bd86c70f7e3fba0eec1dd04560bf4139836f16290e263118a6686d3097c0d742ff80b201b217ac5a512e10a5637486d2835f06ac3934135835e0a5409a82f5070e007c2d48a5a85eb007c2d480c7066e002c17a82ff06d20e241e3c59922cd0e2616c84ab0a32031c00581ab1e1e00444008acf1cd90da6786885909a10bd62d4801f0d220bd41b48389090a0b642558c0d1556117c451879d0636201c11b8861047616d4332438985b212ac28c85a9066e05ec7a08d0f22cd0da62d483370e590bd62d48691066e05ec6748f4306da1f5c2cc84690fb239aa09ac135037f01642a2413593a60da41c4858f0b160a540d781bf1e62336478282f5026a015c73141bf818e006c8f0826f05fa092411a831b037e0f1c25582d9082e2aaa1e3c1ab201200442658ec486d30a540d7817b06d20f1c06391e105fa0c6c26a8485155513560d590712012120c008882f1d8906fe091871b065e06fc1c043c7835e0a54046867087130a540d789d30712272c4228f0510b23cca1c4c295035e05ec4e583699e623cb44358f2e852b06bc14a8369003e169c1c38a5a86d3007c60985a712e20bfe063800b05fe015c28b8483181a1d943e182af14f10bfe0d584590cfa2a8214ac1af04e6151402c80570d62398a139c5a7003609bc68b8a0f04e506be14a81af05fe05ec1b484bf0a8a016402b8f171e023c6c557886b0b3a3c621b4c2ed02f6031c0d684bf0a8a016402b8cd11e2e3c6c72f84ab05b2146478e8c6702de37ac11483f1040a2c0c26d8b0485ff06bc14a817b205a40c443584ab05b240bc28c90330c4616ac2c888590a761fc20d7c29502f6031c0d782ff035e0b541c4858b066e0da403683c702910e260d780c706d20e243d0831b046e01b41e3c05900ae3c341278e6a87130b5400e8897001601b40a48057010209447504369835e0b540bd80c7071201b40a4805904760da479f438985aa0e241d7c05700d90e2600e889700160524040823b1da60da60ff8c3e85ff0b54036814900b2015c7988ec511d2093c804429586d2169417f833707120a542cd8f01075e120c2cc8ff085ff0e241b485a502460cdc2c891470c421ae424184d5075e0bfc1e3438986d20a5416a85a5066e0e24036805900ae166c3978e5c8713169419b82d5228e1644310806d0292016412884591e1e1b8c1c44369852a0da435d859b1fd51aee16a8369052a01b402b859b0c9f1cbc74c4369852a0da40d5893d0997015c492436985aa0a541b4806d00ae052460482511d310da616a829500da015c59e900b1b4e2f2214ac29509960da42c58337011a151402c8d388a8b06ac49244cf8636133c564436986d2162c0d6833700da016402b859919dd132e26582950a77023468144cb82f6031c16a84cb00da01647968a1303fe1e8c61f90bd0d75132e036805711d10a5629d8627111a14ec14a86270356451c046902f09963c4c02c83af214e12043e086e90a89132e265805718123a9a265c08d205e05ec0d586e9099608ec550864f21451f6624282ab0fb2436a14ac17b018e0da4036805900ae1f8447482951cc5))) (q (ReplayFast.packedGroup 6 0x123c3c3407d80e608ec20a800100fa23a60d281a30f661c641f090c915360142069c0d316e91afe06986be91c7034c5b7487b81a62a82435c0d3124921160698ada880b034c202482f81a62a0a2b2c0d30ac91c7e069871e902b034c602415f81a6057a3fdc0d317811fc60698c5c8fcb034c66f47af81a6428a2c0c0d30b011e3e069898c8f0b034c4ca475d81a6441a3a4c0d319ad0a8606982a08e3b034c38e471981a61c6232ac0d32161171e06991108a47034c56a438d81a643321c2c0d323190da6069909083cf034c892400381a6000a029c0d300a50486069909a81c7034c09040a1884e0f1203ec40b01c601cc12883a3074e02840f3807d044e24741c287ae83cf09440718d3b081601cc1418d47014215fc67a8369071a34640f383e3895a12a46ab86291a950e365798d4b15ee35021b4c46f138d079e67a890f199a05dc1418d47033e109c56840a18be21644071807304a20e8c1d380a10b3e1694113891c81a30b7c2568160814309446ab80730816243c0718415034a068c2f985eb0142014406983e10f0902866668d3b074606940d083a7072a089c2e385ad01a2168413a8d4704ca02842138b7316e22db44b58a3707c61be4291838c81c701cc2c182510afe06940cf83951a5e17c42f580e3199a079c2c8817906d2169c2d18d4707fe24742098d4f0caa109c0f1875c83cf163c12880730fba038c0d2819f1a5e00343c78395073a0e9c1d18ca30be208ec20a81e708161d2468c8af30f5f22746a5474981a631620f3cd4107460e7415f819f03420e54015815306360cbc2be861903ce354a071c25100e61f7400685eb0be2005c0d2819f1a5e08ec20a81a101c6102c0158153063608c447f83690b1e07cc0fb81f9059606d43cd87990e9242f424c8cad214234821b4c1a5033e34bc2b8858302f210d2071c0d3082600041ce823b07460afc1b480e315e621ec69040e381a6104c000823b0f5e034c2098001002e067c11d81a10b1e1f940a8823101c607ca3f2c89d1a510da6209800109de15fc2b883a30af2048c1b485110bbe186435387e50b1e46e400b81a503461fc4028891d03ea0f8415a82cb076a12843f3910308c6360c4498dae8fe3034c07147e581a600043d7c59102f2168c071891c86d3048c209839d072a1424197823906d216440bc85a303c624721b4c0d30002005c1d183950b1e18a417581f501c707e45fc407381a6094411d8415034a067c07180010816095c1b487af0fca34bc656807319a91f966a0823b01a6000459b8d608fc30fc41ae8be88fb3034c3fd47af8476094407180010816095c642836986d21aa463f4369882a1aa406983a3034a067c1ce83a7072a328c0398ccd1a5e02fc69d836919e91aa6069887a853b034c85390a30f4a0a7484545c9941217221eaccd91a020d860698b8e82530f9c3d940e384ae034c2098425033e06840a9858304a208ec20a857f074606941d385f10bd6038c48d8d2f080208940948c7318fa31e464387d900ae426c2ec87af06c212b464b4129874e0e8c11285830afe10040158571073a0e5409485d90f5e0d842c786a9065d04a61d383a3044a160c2bf8401033e068439083d506ba2fa45478a23163a04a468c43d59a9e24246b7435d840a080c69d40e38f9e104c212841501c60f543e5835d0fb20f2c6708cff19b11f666478cff190d0f2e069807286bb32e467f8cb281c7034c015819f0342054c20987d911fe0c6c2bf85710746160c1d387e10afa459c3538435003e0f2c11280e30bb60d7485380730f8231e46428c47192d1f861ce8395065d038e64f8cb501c6329a3ecc39d072a1f648a3832e8fb315c42c183d508691f3e009800a8f9715c42c185a108691f1e20985710b060e542c886d30e0a169421a47af8afe0e8c2c187ae86bb334463a8ce106ba33723dfc4150f6502860d2819f01411ece0698bc68f5f16842cf840117791e8606990a68f0f034c868478580022f1a390c8e3191e0f9c6cd40a195321c844b480a112ad1c860d2819f0e411dd6277831b00551cb60d281a313b1162606987eb0fce1fa43e1882d0b120a8c35b863a8e4f139408d465987ca196238dc1f5051607da297c5971729136626c852f07591b8e1c8838f057d1b6e1a986f08d93166c0e646bb8b1617d235cc2e704e60baa28ac24704360732265c5a909950d0e28486da85f70c1428a427d890e0e9440690db01fa18ec13e834304861ecc17d45d78b4216422eac7750f5d07860fe81e1036d04fe02c813e8b0f09a45d9451393c210d214bc697052d128e2478485206d11ae2888527081d02f605c8b4901790be619982f888cb006c0f742f985f21f1a19ec62508f90c3e84387bd2126055216dc377051e0b1a0d3c1a708d50b3e2c7841108fa11fc296829789b21f7a100c52508ca220a0ebc52509b215241d641a992da45cc2094199860a0c2c3264165861e0afa07dc3f5183e175207cc1a902c9038e07182df09562bdc06381a901f210c420984ef0fca0a5c23140f983520b7c56d81d301f606640b28f2901f23bca0ccc2df03522b3c541886915aa1e943e740fb83a606a47308ebd17823a1c07cc79116ae0cb4287828903ad038e0718af7018e03e42d28ebb01f612fc79340fb8352015413290a70332318207cc0e315ee031c0d480fb01f2015485380030f4a) (q (ReplayFast.packedGroup 6 0x8ec5ff8912831306241304049834a068c02585cb00910a1e0c38bbb034a067c013890f084a34bc143833399f2359c25180351ad50a1e0c38027177606940cf8d2f002a02e412f890f084a164c122828184c2134c57b849484c334043168789180106262698148830f168459085a10afe009c1b78571054a130a013c91b004d019e84681e680530b540a4402784c206940cf8d2f074606841ce83a7072a1014014818719f2009c1168c5f07d2080c4b18a23031233d43f78251193e019c575418984c210141d3839507460e740c3802718be0fa40d28029033e34bc1168cf90406258c2c1861f163e0a1c0d189c5151e31a40478a3522460b9c1e183c1080e150c304818903c20cec1cb4187880a09841f38029080a09840d2819f1a5e0e8c1ca8027030e0b9c3f04187805215fc2b883a3033e06841ca84a10982143417383a3074e08b40d281a1080e23c41ae87ef030e0b541018d86830f347465380571031009e5988026805315fc2c18400804f098420281a5033e34bc2bf8571098e009c3d287c110ce00a40c384d31ac20b646bb418780521ab40d2819f1a5e0e8c1ca82ef011e0684140831b0472097c8458d611aee12b43339087156a294437c8333024e061a140c3a3072a0bbc14084991b1d0a060d281a3095a311c4bf89df1ac200940ed4029834a067c6978d1119f200a4845825f04722f9c67e4029834a067c697862c804f06940cf8d2f04c2448c14083e3078a0f0c21280bb001218b41d181a5033e06841d381a311a626b40138029137a272411287a10fde000402e8125127a32821f1c62d095a0f8c6bb462d9a2233e416b8cfc8503448c0d2819f1a5e0e8c1ca82ef050206940d1897f13be009c1e14281a24606940cf8d2f07460e54177857103421e24286872b0c5a0f0421280bb12760a023c4c9230e5a3412395ccf1095a34ca316c19f0342068c31689a7136a04943d0462d834a067c0d080270f4225240928952880b09840d2819f1a5e15c41d183951ace34041738d7f05aa18b4015831b065a34943958da3188e43743e0825f01720a042028d968e5734046b382d50e561c84203462d84c200044ab80011a0206940cf8d2f1ace35fc16a8bdd1b361cac6d1862d0f421f02395cd0105aa23143c4872b1a8d1e2668088c5175e351c24e8d9e84c309842848c79034a067c6978c81190a0b54130802b063612643de9093211a1e24643801d186602e23c4c1a5033e422c12f80b9017e00242128c0317a1098663c81a5033e34bc6408c8b04c200ac18d8c8505aa12643e1891b190e12a4505426189de322c0d2819f1a5e320463c891b190e098418d87891909098663c891b190e12a40d2819f1a5e3204277823904be098463c82d51909263686483a4914712144514983847601ba4bcc78f0fee281a4bbc42701491c4e21287128c830294320806e92eb255c0ec496b818e360a4b4c1a503420034043496182ba32ca1aec96106ba35ba4b0c1fd0406353a4abc7a10f49254684981e691ef15fc2c183bb11ed252e48e846291f744343bf865491ef100447d44078afe0e8c2c183a7080e08b447b49438f422c8a49ec19f0342054a49dc0010f4124c61d181a1074e068c0e981fd044a2872497d14709e50e2e250838a92131654484492596f20a8a0a1c7a102852476001880e90b3216427944958afe0e8c0d281a1073a15e40d18daf092a0b0c58782af091e1f04522897313ae1fa41dc83b700d20f840138cb519160034025490d8b52459a484d16709e715c4279481980062062477cc7307ce32ca3f0c19f03461f844ed89b9020a27aa3f0c7e11786040455847e1820603fc565472d895212b46d946a9895a0482269c2d505be363a0ddc68f037510fe432838c87c70b546c741c58782000c3fb411387c227c203ec1a503420712039c41504a201cc11d807d0afe0e8c2c183a7072a044c11282e7087e31fc67a8d4107c634ec16a891b0802351c1f388f6887f0e9c1d18225034a0e7415f843f18f233e44778cfd12121cb4155802712c110fe1d1839d057e0e8c1ca82e7018e067c0d0843f1916321464080eb05560b5463e87af1546049451d443f87460e5417383a7044a15fc2b8819f03461f8408884d3087e03ac3968d611ade35cc35482ab175e246c26385d48e5b06840d181fd173e268c4e0879b0fd2274221fc0c71ad6360c03c890c822706940cf8d2f018e08ec1f18113198a341467e80eb087e33c2089c1a5033e34bc0e9823b0342068c0898cf7190a0e0c3cd80030f661ebc3c381b50fd6274407980291271044e063857f07460e742c181a30d5203ac15f8c8b0226365c08882ab08020f9c4ea46a98746067c0d0839d03461aa463a8cc9057e044415587af136604944d246a9874606940cf839d03460afc21f8c7d02220aac49d87af012226ca21fc0590d510f8e06383a3033e06841ce81a318fe352c67a8ccd1a8203ac15f8d1902220e1c0bb89b30fd627444d0407d818e002400381a5033e068c02580490e5a0f846a580eb1a82346467a807d1a5e1fc4666407d83f20f841d183a7044e34ec1fd85cb05aa351c1f1843e80e7094411d8415033e0684039807d0056104c0a98231063606940cf891d000a003405c88ff11d223fc1d1839d074e0e546668d1919ea328c0bb815d01c524762b885830016427c00c84349223) (ReplayFast.packedGroup 6 0x10540d281a30766243c1e48219012201421e4c02700e631c21d9c33312060e2a1aec027081600ac2b8858306ba10d21d2c0d90bed0d761ce839506b90cce199800100560e741ca835d11fd0e2e3df802686671084013402d804a171c3c08332804f00b45bb80250822103c01384ef00021424212838b19ba332409a8cd4871700941c58003101e0e541ce83a3074e0eac61c4397895204821c5c361125a014a199c17702721dd404240cd8b320332180c4810f0d09e66cb83e31a4909de2c985da83131094354408582ee26ac32a402d833e06840168189063600ac0428150831300b41f18411000213bc0c581888367000c392418b923a0eaa0c4c411022700946c180010f6e35ac3d087c1188e0a8c6d985a701330abc1558daf1082352a042c00101d6031c3ec8db680fb1bd45ef402d872a0e74197802b0472097c2078425000200940d2819f034600b4690805319aa34bc48d8d611afe27c44ba83e107ce07e40288c84805b0e541ce832f005608e412f80010fb200942078425034a067c69b805319da34bc0d78d7a804b00b420a802500fa327c1d181a1073a0e5467e808519e203b40ae8bf71a2a0cbc180831f130a33d2042c02501d60212012c0251a1a00b42cc8415082213bc0898cc50312164448d8d01005a10542078425013206940cf81a300061fdc1e083e107ca0f9c6848c790b4600540288cf9017207e40c3c25f12e9044e0168415081e15c42c1808f086a023c016841502261044277840f030e06260128d0d033e068431086250c4634442798d1502a20c6c1504187804a34342cc81790b221f2c1e48188822702640168415034a06840d9808b19ea08ec3d782ab19f90266000843b005b067c0d08187193e00b4000805719e20f8c0a98085818e3412016c099198a00b412f826519f208d411d8187193e0f2c63c88e91a4d00b60c38c9f013233140898d010caa44cc38c90af21861cec0428c79018a01c4052842504ee062c1f083b301e200b20c5c187193e009468688ad19f2062c07c42778afe160c41d84090313047c0c44085834a068c00c80850122012a089c3a3034a0e741d383950346109c3d080030caa1e943fb9133078202941f080c518f201440fc81d919f208644688c5e813306940cf8d2f123634040428cf9034a068c04c8015121e044c02540998f421e9467c80251a1a06940cf8c790132109405f825f12ea422c1018d0903172ebc316409987ce27c2042c0251a1a06940cf8005013233140138d2f0172246c05d8d1519f2097c6808425131225d44f885e1108e02a43098d110b66021204cc007030e327c0128d0d0746067c0d0839d031631e40078cf519fa0afc155809919e20fbc0a98d0509de248204cc08f034a067c0d0839d072a048c0ae89471482280c0398099046e1664521832f0816188c37487c68317061c64f80c50046023c1d181a5073a0e9c1ca818b04ee34042d485a119f2317c116827504ca080c4af4277830e327c06282768317061c64f80c50316340413bc3cb0e3a08ec3a6823504be25da0c5c187193e03140038005033e06840c58d0507961c6438e823b21861d3411a807104be05740528cf1084a054c1ef8cfd09de0e2a0c5c0251b1234320c3c0251a1a016c0c58087080a3404003891b198a09dc3d98787030e12142ca8d050c4a175a13bc00100b224f46784087834a0684043418b801a101c4b4409187c21eca042cbaf1a1101a61f383b2804b00943178ae4804b18bc2478069198a021464f80250b3632fc2bf8579001e127c63c80c50665009667a8085193e0094247862f0afe06842bc849f0572062c1994085804a10540348cc5091e18bc2bf81a5033e06842bc808b093e0e5c11d833319ea0ae44068aa90f3602443d04025891e18bc2bf85790346127c1998277077201cc3f5879d04f2327c0428397001a33d463c82b9074a00944eb427980d2331402a800280d309e41f1806884ef06840d18b9d14e203bc4f7406980d2123c68280c704ee13bc49e427984f201a4678806b80ae2442034c62f091e09e42bf8579093e0ccc0d0806900d6291451682b904a233d213ccc9f072e33d415c8278810f021c203c0730109101664f800d11ee31e213cc62f0afe15e424f827919ea06940cf8d2f04ae33e4042800d126231e21f1c0eb07dd0e5e0d081a50fdd0d76013832e822710940894333834a06840d18973129e03bc49f4287847623f2140c6270d0d098612886c8831306940d1805107460e741d3839518f233e462f8c9f198a061c10180c512c5061e1d1839d074e0e5463c83f118bd047e1d181a5074e068c11682270032003c0254027923606940cf8027002a160c1d3811f1a5e15fc1d181a3122d047e1408b21030e0a045dd82610312009c48784251afe362c6c189230906047a140c2610312009c00a8187034a067c69783a3073a0e542c7859f00920bbc00782bf074e0e8c1ca839d10ea18641d1819f073a068c1648cfd1b16350415c85d484c3009c00a81870afe15c431582a50092167c00384c7053506261d181a5033e34bc0138015030e02e412f890f084a15fc1ce81a3050e162c2c7859f0092003c15f818900a217144f48281066506260138015030e0a1c2c7804907460e7400782bf0b3e162c0d2819f0172097c48784251a5e15fc1f085c313d20ccc130818905aa)))) (q (q (ReplayFast.packedGroup 6 0x59e2d282b50416007c0fb8aff001601041b681670ba60a043a8868486db15ac27382810d561a121b3c31d0015085616b90d88427084c10a811e86bf0d7c70f82af1c490d7e15582b91c75000600084d885b7000416d429780020a5a0d4c00103510d7600087de859f000416742fb80020bea1a0c0010a2504de000813681c30004070433b800233ca199c00109790c7600084a4846700041194313800222d2177c001114d0b1e00083668563000426a4279800218d212cc00110a50936000824c847b000412c422580020d7a0ebc001122907360008312834b000439441a3800222e20d0c00106d900ce0008032833f000427b4195800211320a0c001028106160009172830700042c2415180020eb208fc001058d044e000858b07be152c4bd847b102618c207bc5a910ce20dc34780f70bfe16e42db81f907c22bfc10582cb094206c207bc68f003e16a44338837006e198c25082cb07ba2bfc1f08b5281cb000400e83d903ae104a05fc3b9013342bc1c2408781ca1d6462140738f421f046234049935a2942016c62b08ed00ae4a888da804f18a4446402589760ad2000c0270b1e00ac1f18123004a15fc2b883a30b060e5407b80070012031c05f8279098200042cf804905d6100464583e70fc1009e013802d00e6102c000889d033e0684015815106360f8c089400180e6000401583e30246009c20a80c7017e09e41d98daa80e700ac1f18123004e10540cf81a102a6104c06380bf084a09e467f8daa805b03dc2b8802b07c615fc01684c1024600941d181a10af20e540d180c712d609e424b807305d61cb46d982d914a2277c0788bd480e700ac06383e3000e021c65a85790afe125c4b5802700e610541d181a1073a2ebc04c82c31b5e241c488848f00c2291207bc02b07c6067c0d0815302a20c6c089819f034200ac0a9800109de062a016c02b004e067c0d080bf02a6102c01683e1004e067c0d0802b02a600043df40bf80560f8c03c896a805b00ac1f1819f03420f6c1eb841300121284277800102a20c6c4a581128057009c1ce8395017e00b42d083cb228203dc315832f0056102c23783d681ef02fc01685a1121203dc0d683cb005a164c05f82ef0b4215fc2b883a3074e1a9c26185db06de082c11240f7879600b405f891b004e01cc2bf83a3074e0e5407b811f05de1a9c18e86b4823f03dc0138333082a354c6a584830f0d03de05f802d0b4203dc01288591a9604d46a0402d81ee009c21080bf12360ccc08f8cb9005a338208fc0f7004e108405f891b0666105438f818307c2047c0c281a50346215a08fc0f7004e1054199871f084202fc48d811f030b31cc63a802d82ba00b208fc00703060f8401280f7017e06940d18051001e07e408f88ad04161094250818500a610dc3fd4185804e102c05f891b082a33340c2879b0fd20ee42408695067a19220c2ca6519a9060e01383330f7d03de01384211942009405f891b199231ac1998415034a067c0ca81a10346000c3d087eb0f3603dc63e80190796014402581f9001e34641da83b9036e23a4266848d06760ac407989d1047a268449c8185030611043e940f7817e009c20a83330e3e34b42d089111a6245045dd862509e502fe012835d0666009c0398421017e0e2c2cd8341039a072c00782a7190e258408885c70ec203da1a0c38b004e108405f8cb306ba0ccc20a81f90792321c38f8d9b05de08441a08da28793009c039857f034a160c0d18127001e0ffc025801519b22584016438b817e0d7419983a3074e351c1e483d505de0e2c11343d587960ccc1ae80bf0792009c20a81a503460144643871f05de366a1e5c333004e105404843c9804e108420a81a50346368c1e481f90716359c3d981fd19f6321a1e4ccb306820e2e01380730ae206940cf8583046e34bc18d83d5086a31521a0c0251ace20bc16f8cbc817f0d7419981a503460f2400187eb068202fc177838b07c2014410c81a50346009419980030fee1fac1c583e100a207e438e908d0796010c212890f18ae3344691802c8797009c03986691aed0e2e4218026824f003c29740bf86660d741e480bf175e15fc01287a10f8215c41d1819f03420e54263838b07ce325c25682eb190a0b646238ab5024e294205fc0bf004a0ccc3d087c107960e2c1f38c97192631fc5da8c8487970ccc1ae83c905df164c1e540bf86660d741a083c90b260bbc05f83cb8b3e4504314892e817f160c2bf8401004a1c7484680030fee0e8c0d2819f0d4e0e2c18e83e71902325c5cc82df095a010c12f87fb084a02fc63a42ef8afe009400187f70ae20e8c0d2819f03420e540d18baf098e0e2c1f38c9702ba12b4021802d135a109463a8a510176006c1774341804e108420a834111de1eca1a0c02708420f243d0879b00061fac20a857f0ae20f2c0038911077232ec2408341175e1894263847a8797009c0398415074606941ce83a7072a068c2978ca3076a0f84028804b03f200540db8c9d13a200b21e4c027082a000c3f588710f661e843e086550efe009c20a87210f0e12041e484851b550f262c1857f07fe0f240138073004a15c41e584c70c5211f4277840b121e3384458813e8797009423d829b1b0e18a46e08bd71b790f260d281a3000e0024025435d8666009c20a8d2506ba34b41d9c3e50f650d76013835d0666) (q (ReplayFast.packedGroup 6 0x3fa47ae80d11e060b7c256800701123a5c5d08057105e21a435487a50cce183c5cc408980b614843008257084202c4044407b80f63d6c16b8ab7105e1cbc738407b85b2163c03d8feb095a1fec78080c10f82219c24c8d990cce0c6c0868ff4818312b4891876d105e0554574810b1d2a0f841b18e1c80f70b640048007026212b40b080c1157a0524891876d105e010c0aa8ae9086e397421283e11bd2043c207807b009504c655e882f0c9d04363798342818312b416c8009157a01b4891876d0086043421281750262301c0604363821e0d8a483c491096611da481c4731ec63fec48190170b4e3fbc16a8abd105e1cbc74e49039ec6401432b84ad05b216ac3fd8f090c5b1a6417e84250a770c6c3164473808e031c239900d01d63fec7d58f630a7616a47f78abd08d220bc74e453b8a76031c239900d1ff63d8c16c80eb1f56011c2be8b3d203111ce2d08047120600242c8847508e6104c4b6841107ba10bc1fb87f1883a054229dc0c70a761fc4481c0791ff11fc6023800901d6164419b847508e618a4786841107ba3ebc20a83e10fe11ca60bb805902221ca2479c2d505b23fca2aac059070506362aa818d0ab20f7a3bfcf5501d63e4209cc2d50f4219542e381af0f821dfc3b5825f020e08e418d88f3027123be0ff88ee91ff10ec11b48fd80aa171a477c8ef14c923ee3de908691f3097c0d048f785562da2478c1fd15f923be1c1879a8d33104c0e08c9105f918d6260823686f313d40a840d58d3218d4343837901a91496326865309c632da1cac52504b60e52474c21115fd19a610281b6810b016404244e78f1a19a2266c4e709990b0e18282c281cb10c407248d389c2127a1cac01f072918d6310863489ab18ac26a44cb801e132a28ac00f0a2923262ca8a948d5b18a435644d981d613623a7c5290e9d23162d18db08837006420d43538c4623e2073c6990c42165432583531529011622a804501cd22e63eb884086cf08941b348b5a3020762453c4a90f09228e7e282d51f71223626e81508c0f0a3430346bf890a1afa1f6c3ed20960ae47fb48859cfe0b5475d477590e21f1c15c8e968dab3e4c16b8f7a8cd33d2c16b8f5687db0aac1f6455386fa0dc436a41918a9e0dcc0a6819086eb154c1ba4185888a19a40c282948b7f0dc4019434f8a0a104a188c15d1d6904164ee89f5020a26ea066c775019a188c2cc86e90c960c441a7824b023e0cac36a823906fa00ca293c5270a920542024c049152e041408189a0819b16643118591019a188c2cc86e90c9617dc2df844f889e2f122a5c54b09f610ac0a8487d8b4a12ec1eb47178e2e0a8a172c885107d0b8e17282e3023d15c640c87eb0ae121d61568717107d21c615787c690db016449547ff8b4a18a425d859105622d0c20284f50ffd101625d842f085616940a8840509c60f74004861290bb1fa45d68bf090b318a423f480989e22024465485787ca1f9452a8a1490a7166c4134843803e01e40054841803e16a40f947798dd21de241dd00f055e3fe2418c48f090a3e423fccf65055e3d72080c10102062aca3f7c2ab05723dfa3f0c95102a91f7e7f783e51fd51f2e62481ca8f8f3a7c1558eb88f7f0ae459f81ff131e21723dbc3e51a911e261f288a28eeb188c2cc8d5c8e3707fc52f42958c460a52089c58d02250d1e1a3801f0b521fe438d877489d713ac59f477591ba047a211c25d0846033206bc0d705f51dbe15589328ecf162c2c786508eb7011c2c683e50ae243fa3acc559016e1dc2396c74700e11cae28584788a5b14b40a845d38896174a394c71d0ece0422390c5a711910f2e1f283ca8df337c46f28ded026a379a187c2d9061d1b261f28c2085870bac1c782c2871701541c546b580ae23ea356c007000a1aae2d284bb0d2b11fc23d83df12f6152c292825b02a11a262f08a1485f70d1c17d46698a9611140a846498b2e450a31ac59f147918c61558700838f0abc0e38c3488d318042348ce31a0d18b60218afb188d184e314847d08f613d425981508c131564579434b82b2054c1a585308ba702c43ad45cb8d1e27cc0f345c38b522bfa2dcc3e90d122b222dbc831005d16ce2d983e5184516ce5aa8fce8b0b0b5c52f458382a635940ab457f87e208140db89410b7906ee16b81ba8af321b41dc4571894231441db44f7846e08d4194832509ed15b653489cd16ed156e89187e90a871dbc1e0452fa0060ab4833451390e20ed41f88e4089b3163428584d908fd143662981b089ef09a408f44f38c7213ae40e83848227044c23f44d98b1a142c14b847c89ab142423e44d3808612b43f98865179d13362bd84dd041610d2260c32f06e208d225ec2ab055e3eb2252c2d714e512567a78fa71f9e3f045a28fb4891b136c0a8446f869a047a226c315023d1106195811e86930d2c1a4431789d60c5c35340ff888203fc4e48105138503fe07f81011609110654889b102062a3221dc34706e2047a14fca690a1e0cb414f443785be12b4085440780ae2b82202c4e7088e05421ffcf811ece0ab47ce43f393f207f4102902287df0fc443e43e383fe38e21eacf8707e2380a1e5c95107810f268e881b8875b1214247900e874f120c82b43a385563f1a1cec54b0ad90e562d482b512f6152c0a8438b82ba02121bfc3f30b210db62ad837f04e61c12140c5e113ed) (ReplayFast.packedGroup 6 0x3b0c2c58593027604e40d88ead059607540fa81f903ee011c005858d08ce00f402087c7058a0f6c5328b6513aa338c3cd8481090a23d43f4812d147e0ed423e88d7160e10541aa85fa853b162c0b085990b2601c409d813903623ab416581d503ea07e41f28a650ab61e6a0eac1bb0b2601c40b081390b3206c4756801f003639f47618e6900b23a3c26c856d1d963b642f088a6837705842cc859300e204ec09c81b11d5a000c38c87f70e7606ec00f80171cfa3b0c6ef90ff07ca08146a241bb8e32432409d8161027216640d88ead0596162c2c6846703ea07e443881b683630b5473e41398b2601c40b0859902723ab409d858b0b1a119c438871a827305842c980710b3204e40dd81b11d8506ee26c8e8f008e007c0898c131cfa12843fd8e688363136474783e503621f6c73441b1808e163402c878f0ae104e60b0813b0b2601c42c5858d08ce16640dd8ec307ca06c408680170ab61f1c09c41b187ca1f6c7348427038a16e40d88059047617847478b571db106ee0b085991d9604ec2c5801f1abd06c62918b010f3a133a0b0c13b0b2601c4156816116be2a243dd41618b2601c409d82ad151205842c98071027606c40ff858b03f2081416581bb1d4e375c00c858d0f7620140ea82d91d5e03c4754885d10b615320eac1610b2601c409d81b103fe162c0fc82051ce606ee0fa85c3002e376a0d8c48f0b2601c409d81b107d60ab40db8799217a20fc416879b0fd20ee431c863b06720d9435b851f0dca2b7c44541b1855a06dc0dd879a82c3164c03887b7187a04ee2c980710b1616342338599008e3a7c09d83e50f6e1f8c84990ff07821284212840f0826105427788a91d3611ec53f848106c504ee2c5858d08ce164c0388e9902c2162c2c68467008e04ec6ea801902263a6c2cc8e9f09060f741f08b170fce440c2308c0d10ba28540ea800282c3162c2c684670b2601c409d8dd51d3200642cc8e9f09420a7474a81610686217474d80f11d4206c4536886886871f0474f8161161d0a762c5858d08ce164c0388e990b323a7c1a1885b10ce0a7474d848310ee20148578b1707c222b4162849b10e2262c31c82cb0b5e226c6718ba28687162c2c684670276375474c80190b323a7c42e8e711d360a7407888691d421f0c16c8871210d04ee2cc858b0b1a119c74f83f1027606ee3f48d488277162c2c684670b323a7c09d8e95008e219c0dd829d1d320d0c250847b090205fc20f83639d4621c42c4434387e2206426c8e8300b21f6c72e429d808e007c08980f11ce212844378ea083770fc42cc858b0b1a119c74f8e9b162e120c3f390af220621dc23084a103763a6438c838503ab13bc2c5858d08ce10441e785f11cba01642f08e8316ae3a8a0ddc3f10a3504ee1f8820303763a8409d87a503b6058616a8e7082770fc4023858d22461fa40bf8b1709023a6c3ad847b09763a6209cc58b0e2104c6023800f0fb903c602380f0821b16646ef410781d609e2051c4a7141501c608380a300e21f0c023808d1d9209e476a81098bc2148a083c0a300e20ab415180a300e2011c0468ec909b209e4746831f1da903c625d8112814716342c5859308ce3a7204bc3e703890216023816e80e311b41b180470b162c2c098807113520cdc00c816f1a1e068c52c842502ba1c6438e90c30e9a190404b805316d501c6585813106c604343f587f7008e16340428d0f0e2a005452c815d0b8e1c643c090c300e210941e284a101461ad4277841108fe105456b8b0881471f6c5ac836316f60c6c11c823715f2097c11d829c80e3104c20784ef082a04ec0388175161902165858139021a1fac3fb854307c204c41b1846f010a2dac38e874d0b8e1dac0fc817700a6028c0ea80c3020e043c028408586c6171c3b5810d0fd610941de8413081e13bc20a83b916d605dc04280f1021104e61b18b7b02622d6438c90c90b8e42f400b858b0c622be204bc25f012e08e418d80e2826304343f5813108e62d640b08b0902720d0c4d441398fb604e468741618fb6343c1b1810d0fd61fdc0b080470b1a0f9c09483b7082a1204207871308f511ce0988b7b06c61c6438e90c9211a1912238c79b0f4a1912237c36316f61c648648a6515f10d8e08687eb0fee011c2c5846d1616016402b8d0f14b20cdc38a89a906c604c2236c10d09b22004584436387ce0ed45be896e86870f9c24283b682c326a409cc01f021a162c09c8a5b161104e602384d902262c2c5b584a10e5104c62cc85931ca104365bd879d021a08ec0dc82ab15f104365bd8237063623dc57c410b86e211ba06fc3f111550346347843f0cc50306213804281730f940e240b192da1fc4208407b88660542037c2d70abd012e2c78473018e01bc5c88b8d0b3e168c370804b20063fb47d484c5095a0b7c7fc82ed0bc6404c26986f5084a2f7c45f84128097167c2d180eb1f4e3e947d184e7156e03ac0638b910b3e1b842d18fa301a23bbc2568009000e448c3b6804302aa2ba421b842507c2383c0878413009e012c238846d09ea13fc2e280df09da0542037c4730012240c2cf85a300f640247f98fff1ece02ac78680b11d42015c0ae81af0e3204e412f90c302ea08d405c823b018601ba058c59f1ece168c7f9875f1ffd01ee063807b1fda022416b8ab7105e1cbc74d4089818e3fe203dc07b1fee))) (q (ReplayFast.packedGroup 6 0x9e41f68009000e05040e985ab0a12104c5fb858f097215bc23b84b3068515be20a84810d2e234c22284e504ce07e40ff81fd009e390a25cc4b9098f1f4423b414188b6167c284858f03a615bc20882ed058a104c4b683ed0866067c2b984c708ee050426e858500ae39dc7628eb305be1b2a2c2c59f0b1e0d942f386d90bb9131e20984330246120414b84e50e8a0c6c1958b190e0a17543698f791f121b7443a419f888a131c0cf456f8a12104c4b684350ad61f442a8819e83b7255c0ed4085810a2eec3ee856f0b22451c2c2906720d2411c15682d716be1f043b184d116b63afa2e6c2d701f1161619b9147177630240f085851e6e3ce473282ad05ae2d7c3e087630cfa436a2c2c0590f421e9453b8ecd165a41f22b7c593010915562aa81fd0da1078675a8b2d20a502163ee808520ca07fc0f08591228e188c83490470a5e16120f0c7dd010a419402390470fc63cac4098ebf0e2a39042e681e1078e14ba042c337010a451c2b78f351e720d74790456fa28e164431182650fe215bc2c087a48fe341e4828907705ae29dc86a8b5e810b0cdc3f88f351e42204c73280851be2173415581e09027015c3e247f180b209943f88085102615bc1c187a49027016472487fd83fa255c3dc47f184ca01643f8856f0f4a034c4778eb48fe3099402c9051035e3e3a3f1c0590f891f762be87d3808e09e23e3cfa70b523e8a3e2c7a114691d7e1c6875f01351efe16c86a48f2b05147d6475fa17a23923adc26d04251d5616c8b008e7b12b442247378dfa3f8a39ac2ad0e530e0c388471b94b60aac3aa471385561c061c68523217a1e7438046fd8a461e741c690bd0e6d1bde89180428dcb0864443451b8c4a146a370c87903cd196e16c894281ab12ec31480d50012196a36cc1f9135d1ade11d87ae8d5f1e8454046a585560ec206ac4bb01aa267a343c481090603347d645719f8a3f7c7a985711c2d045641e81148c9f07e44ac464185ae0b7c7a6461380f23f0a2fdc1ff164917c60fe8b248bdf120406645e3803e002a255c4ab06e916fe56987f286eb0dd46cc45af9082170c12f82cb0e92211421288728aff129c5744571855a29822b6c1e10f32097c85e89248abf07e401844378c52157a087c10f086d159e28a811e8abf165c5c3454d813226422a5c62511d9039e07382bf1191081e1078017040e16fc0f74111822210da2a1c59514ad14b60bf8b9b169d149e2f087490f2a148a28fc59d104d0b7631482dc8a3716542eb4445888a14b20c8c191046d143626a84790a161302270c549111912362a4848c899f07f470544bd91b20562245c5570df9122688c81da88fb18a423e829710b111ce1f49113169d0d4e14a855706a511762fe845d0bf511be1cd827488db18a430984ff08f9117e27786c488bb164c671444d863e0a8a03dc42d00f50d5e2fc85f506ae04ba21ec15d1f99102e18d823705c2055a0cfc19f0059101600e83d88323064420943f380320f621f5c47f08f218943e843db8b4a18a42028b4282fb0064218842f0816108411f83f907ba163c1678477000e13940be43cf847208d419587050be61b4a1e2c0470b210ade07582b6877b054434b8612872b011c3fe43798a6a160a1bac8670eda231a1b2c6d906ea1b4a074c8cd01d231ec1c98c4486c716845dd435d83fe12921aac40f0a9610421a8c33b081d0d0e20e84190a4e0d7219cc23f05e3103c208842b04fd0a962d082a4807b16a423d803d08fd0b762d3899f097600f423d42b78a160b3a159c7a5169d0a7625e83f284ff13fc1bc423f883a10640a841d5891e02fa0ddc483047e117209dc2910899044e34b84e102a100ce1358271006623fa086c03b0525040e02c8e5e81bb047c0eb801501ba02f2020c4ad0f0900f600f8394806f00f455f803d0b323ae401b8041025a00f408681031bb2006420d80f11d6a00642c5811308be118425084ef07be10bc0584113900a0ae439a4103821a0fc4102817f05e2044c75a8e7507e205fc3f188230b7a1a343f39103211a1cf411d858d0b16117c01884a102061a1c5ee8ea505de08dc2c38b43064e0b8a089c7eb01e2007c6058ea4821b011c2c68481090617bc75a40378b320104096803d008e16346578cab1d723aec34781bb1d6a39d40898dd907e2081409d857f0fea04342de885f056e0acc240848b09120b7441b883908fa11ec3a087e90f3a1424250802f06422b2475e8037087a09fc37b87d2822700f42cc8eb9091e00f475d80410b323ae409681bb1d6a011c00c8113094212dc2d688130d4a1a3c0d6858d058a0ae45448ba510be0e141a887c5000200dc5d886f30d5e1b4c75e41bb9d72162c24187f51bb2006442e8eb90906216c15c8b3e8363123c3df413b903643241f882050ace2262086c68f021a16f2096c041007a166475c813b025a00f40b0ceb507ca213473a413b807a3aca096c03d008e16340968b111d660f941db87e3212643fc250847f0a123af42f081a68273399c4248dce825b1204096858d008e11ec250803d16223acc75e85e10f0904b602384d4821b011c2c68837106a1fa4432850d076d01c64c48bcc80832c4401ec1610b32164c038813903623ab4165858b037607540fb81f50fb639a402c8e8f007a09b438183f10426043201ec1d50b16011c005858d08ce004c2cc8161053a) (q (ReplayFast.packedGroup 6 0x1545a68141168e3f5c7ed8a6b0489143e264808500ea3a1c7e1867900aa3bca264c08500ea132428785090c5609e42098411008e105429e85d70afa0f44163847709020ee40be87eb181615c2287ce8b1dee1dc47a8414385aa050a264c08500ea3a1c7e18f4d0a12104c7e08ef30ffe034c3d28a9281bb2d347eb8593048a053c7ed40cf876a0ee41f0848109d901d63f8829f01ba01d42878fa5109e3ebc31386870992109433783e5019e3eaa287c29f01ba01d42878fa708621a1c264450f853e037403a84591dde3a0c02a851880eb0a7c03a432d8f3a294a03ac07501ba0cb44e98b4d1f890cb603a80dd166212140cd8bcd0dce3f2203ac07501ba12fc4e98fc080eb0a7c06e807513a63a1a03ac9d300ea0a7e2878b77065a1e445ab85f3053e0df436b407580ea03747798b4d00aa3f1400187251f8e2ebc0518fc88a7b3a2477a805502822d1c3e28fd31fa22ebc7e740758d8e14f457b807514d2143c06386d080eb3b9403a8e768ee30b5407c46c78a7a03740e98af71dba3d3c737805501f20c0c2738929186114f636380c714d2143c29e86d1885e0cb43c8877102b114f678f8eb300eb01540638b77082a29a428786550e8e1b442c1815b0a7a01d2368c5690aae156459a46c781ba3f0474380dd1de6015406e80030e4a1f147e383631f89141602a886a81bb1fc406e44c385ae1582244cd79023e075c5d940dd81ba11641a186c7010a39c45d0880081bb11643688343010a074c0918835109a12244ce8505109a10c444b8849080a03742614835826a3d7a244c08510be0cdc44b8819082a21bc7508e27106a1222437c897082a2064042814100ae3a746ea88170fd20c8242fce9910464022426c5a5066d21261fc8194907f2df40e246d18fe21b4206fc20301bd20e602b80591cb91b4604288391cba01643684839810a048c20386d1810a146600186d11799122628c900486871fc40428ff909123a5c02b834315163fea339cbad2246129c339483787ce156a244c489010a3fe425f8ff6906b015c38f48198b420cda244c7f109111be606288b48da3120406683ac86872e840518fff175e0d0a35ec04b06fd12260428f031d2e021402c8ff91742171c39287610d7a3ff21a1cffd03c32e84392413385be12b4244412d8006294a042c7f1010a0784099812d149a2d3473d412d829e0eec09688850d9504ce36881e1010a04cc75a841f1d6d04ce0f086d10df2011c1228ebb03c21b4437c8047048a39d404281d305be12b475a82ed0a1215f433c8413068610943ba82c5198e04cc5c946f984f23ad2368c9d303c202145a6819b1d6e3aec588824483c3021402b86d10f8a078440c867900ae1be240cc67920a1078604280570da207840a08057168e171c3b08593048a19e483e80cd055633020f0c0570cf2015c2e3876103c2186406682a719811b4604280570b8e1d843d087c10f36000c3e28819120a116439286d09033015c3d087c10f3624142c9824500ae171c3b0800301461164242872521b6199482f48138f1e028a096c12d04891be62e387610556436c240848f019a41da368ceb720b21af6242866521b519e6284862b17ee104c20a84250f0e313409044df8a12189c1dd837f17ee25b42098185097210d2042c7f10cf21af426f8085018e20fa35ec4df010a1164091867d0df21af441784708d7b398409a8e5a8cfb016443544df8cf20d3c042845903a6048c33e889701cb08fc06ec3370b4a10c400c834f0af60fe407283d91af2033426f84dd119a0bb406e80ed058a42d401c83188cfb021433c834f0cfa0d542bd808708361af4242887b00ae3984735835d1ccd1af61fc801900b21f8c13287a10f361e943e081d903f2014426f83d9084a24140298f7c8cfb0d3c2d08bbb050610ac043867d06ab08fc1aa467d850610941fd836f09be01440fc86d108b21d4c33e86bc8da3016413280530fde26ba33cc0850cf21b441e387f1102602341f6883490273b0c409906c8fe3261c2108d071652180412b86cd08b919e63688679177613448a046798da22c843688bbb010a1fc402b86788fe33b0c0468eb28da31b4404287f100ae3acc0468ec3019a120437d47f1810a20642cf87f0906b41246148a388fe3000c39287f0903319e404247f180061f145e685ef20d919e63d080030e4a2f3424080cd2096205c838413980b20502042c085027219e42d085a50da2206444b87f1107220d240cc819106a20dc41c884180f220fe00990b490731f8c4098e64906f20d43f18123094b00640ff834f03a601e40058419083a35e411f83f9094a10c44ce80e5080a033426f84e1058a0bb446680390632037606e81d7171512962528f38869f10bc1a748359d9241e4411c0570281206682888131d691fc682887e31e411bae0ff86eb094a3932375c3210fd228d233cc1390cf2411a36cc059028519e609c80850db23afc02b867911de419236cc0850da3162c604467980ae167c83481418f42205a09cc085028204e45fb429b853615be25b84b1047d04e620a858f058e116c284899d0b42104c1e88477090205f43c3856f00ae1d4c09c42c78b1e14242c2841312da0f4421782c68b0b12c44e7456f80b21e1a0a0c1410a12074c5fb841312da0d0c2d581858b1e241c0c285690dd60b1c33c86d28687104c2cf83528283) (ReplayFast.packedGroup 6 0x35607581c901aa3d640a787e31f4205ec7cd40d581d6011c5fe82d50f461b6407c90bd1d2612740a784691fca03547f341c99f7e3ddc02c82ab0cb62d1c82282f5208506ae0bc80ff035607242f0800b00320b841c281e70a46432484681950c8a01bc6fb43958a161e9c20a8b51090211e41e98af285c3178477081950f7e3c6a0e4cf1d0016006477681c91bf106ae0bc81ab05c20e5400543d78bc2099414087ad05ae133a1cac7a7082a142c2f0841307a60b96172847885c31784005801905c20e545db8f4a872b09943d6852303fa0e1c6fd42e185c206562d284bb0c52267c3ff847b09fe103c1eb8c9503290b862f08bb70f1a1a92163c5e119b506be02c81ae835705e407f82c705c2142c005899f00323e847bb8e0d05ae06aa170c00b00323ddc7ac85551c190b1e163850b0f4e0adc26c800b133e006417684130b220f4c217862508f2160c39382ab058a0b842ea8d65046d0b1e0058019058e01647df81c91c350b1e00c87190e3a2d1c39d908d17fa410c28d850f207d0a9615b84d90b2105e607f85a9054a0b1c78185e3008e03ac7d2878f0fd60e540bc820b0c4a0f846a48ffc858f007c2d485e3008e0b1c79482ef02f2109431486251e4e1d4c29342c7808e007c2d482c7081a0bbc0bc84250c5218947c087ef0a4d1036075801f0b5206840d187ff04be109402987491f910b1e07580470b523f2c3c787eb072a05e4105862507c2352483042a5854a0b1c76f82c7054a007c2d480ff02fa3bb2163c2c7054a03fc2f180471ed217841778179085e18a431283391ece3d943fc8739091e13ac7b142c7854a007c2d480ff0bc605f40758047003e16a47ac805902f218941a142a58b5203fc15282c71e1e178c023839502f2082c31283e11e160abc6a4848f0b110b1e07f82a50bc60b1c1b0c5e1003e16a438942c7808e16a4155839502f2082c31283e11696318c7a242a581fe0a9416385a90bc6011c47380eb008e17840718faf05b205e4312879481c701640bb831f06c201cc07184ef02ba261c75043658bc21d5216ec2ab00b20c7c35742c781fe0a942d485e3008e239c0758047003e16a42c881a103460e54312847504be1094105841100a61d241f084151fc60ed43f482dc854b178c07582a51f620bbc158c1a1084a1252152c0470b52239c0758047003e16a41528fe70556196c380817908ea01544c38d42854b007c2d4829d80b21c642e390c9217a18c214dc2df0501098e16a828082fb1784389416d8bc21e3c29140ff8c56116c0278509054a000413c804701d6104c4be8bf70afa30c4131842f01ca0b1c176802d058a120434b844502da13940be80ff1ce63d6c7a5882b1ee503fe11480ff0baa01241af877502ba0a72000c5090c56007c0bc80f1008e0ac426a84b706ca000414d842b0819154e1578ff08a93003c1b343b781320eda0a1c1431ffd14f616f88450be21ccc2508ded06de3c8a299cc651429146613287488a1f3fd471986611eed140e12f8748892b097c02943778fa200b2175c93706d6007c2d4859b04a2164422985f70bf214cc06c873f0de107ce00f84950b4208440f9837705d60c141288c0e81ab167c06a44b98c5212e222ac0c71721043622a810c899b15ac266439d8a920e7227cc599177d0ea609883a889bf011c4f644c98c521aaa252c6250b0912562d188e888ef011c8a343d1835a013a16ec2ad0e21085e16c85ec82d3168437240fb81d60b7439c801f0b421634312821701f61b94075800b02d212dc28183ea82d305440b48012842f1a9c5f582170b850d0e39a8f9e85cb12045a8416981d615a40b484f90b0506c60fe82ab0ada29920cfc2d711090616247848520a505ee2cf891e82671054336412d855a0b9208ac4850eb9043e0ba817a81bb188c3748552814f3b9c77581b11dd101be88d87c300dd02168578be280eb05dc53e406b884e099408a404f810a116c0428509009e01d413c899d01d601ac06f8fa680d702142848075082609e4023857d082225b44ce81d3009e012c2d685ab030a105406f8e9900d6401a03ac0a7010a013c03a80dd01d62e447d28e830ee23bba053c0a7010a013c06f80dc814f013c04285090c56029c41c8719215e03740238bf7082615f420a83b9090211dc25083d11e0a3d7c16a87fa81cb15441e8843481bf18ac20f86bc814f013c41c804f010a14247ae84130e3a3c0c0bb84250e9a029a06ec279010b1fc403a804f010a403414f8fa91d36015c087804f00ea03747838e9b010a403414f8fa900ae074c44b834f082a1c7c0728e2281bb01d40278e9b010a403414f8fa90686015c09c871920221cec06f8e2301ba043e096900281bb0d3c20d8354810b013c03a829f1f520d0c74d805702822cc4808404f853e132406e8509133a021413c804f00ea074c0878495083e29345b1410f808e074c12284e70d95037602784c9010a01d406e8fcd109a206444b8613021e3f5c20a816f0dd5043e02784c9011e021403a884d1032225c7eb84a51081013e14f84c9010a01d426f850904f22fdc209896d133a001c0048047175610cc7e08425082a1d2c67f8e111f8a09147e4819f008604cc1fe87f303f2013c3b5810e89bf021403a8fc289931fc414f808500ea1324287851904f219e426f853d00aa053c77e453d829e3a4228cce8b1dee))))) (q (q (q (ReplayFast.packedGroup 6 0x16a47b5409d813a1ab40028f6b01fe3e0204ec00704f23e0a022c03d004e001c0028279013a40040d58fe9008a024c7d2409d804e001c13c803d0d5a0274132809f0a161e9c05380d98bc21e9c20a82b70a16001c00281a312da10bc2c18b510a6a12040c640a7882a09e48318b990f4a1fa41dc84810ade11e204fc09f0536102c7e4409f81c63f2a04ec00704f2001404e850b0f4e1054022884b16a2120423c84b1096e25b41bc8150808b0adc022409d800e09e4356809d07a616a400280ff01263f2204ed0291f96024e2d480050562068a022c50b0f4e0bbc4b6842f071500f60138045007a3b7c00382791e1e280478085a90d5a3c3400382791e1e1784002875506360c7c77781a10346142c3ac8158807b0114013803d01261ab4775800705ae02742f088450be2128404f85a1056e0b3c27782a1063e0d7477c409f8d5a001c00286951bca18941b780a6812702740498ee0813b001c13c8eec807b011401386ad000e09e401e82d50ac2178424a403d808a009c356800704f200f478d8f47012717842d480050e2500f616c803d0bc221141d88b0109420ab418f80930b520adc7784093800e00141ee83df0d2a25ec217862502261cac77d403d800e09e40028f1d0b5206840d1842b085e00f42c686251e8a224c11d8339046e15cc39c80d905ed0116013809f008a024c3568f67000e09e416b82811ed1024e04986ad1ecd024e04985e103ce20f47ad80050b52068448c81a28127001c13c8f68808b001c13c804505aa03e416a82630e5e3a8a022c0070d5a001413c8179008a3fcc2d481a10346097c3ac8425085610bc029803d01f63eba022c5e105b206bc422875518de128418d8055008a3e8c74a8237079a1e9a022c6f504f216a42d7820b056a25ec0228425085e122c3a48113013a024c23c895d0a161eaa0bcc2791fea16a40d081a304be1d64212842b085e014c01e8fb101f7163431280fb0a161e9c14287d70605027e013809f009e065c356817905020b5c2f08a15000e00141eb8c2701a639fa0bcc6ad1f42001c00281391eb2142c15b8af302f20cea0cbc09f004e013c5fe87a3217a127416a87a50eda065c432826501f21b64356826303923f9c76d90850a160bc20e4c1d321ae421c0a4831b055208ec11c8c3f051207ec13a835b06461f2417c87090e1a198a04fc027013e07243568f75068617841c290c9072a097c3a4842515e6104c7a584ef063e0a821cac23504760df615581b88687001c13c8f768393009c003809f0d5a00142d481c90bc2096c0d1842b085e00f431283ff0b520014380425b8b5203fe0d080ff0345072601385a9000e09e404f80050342068c3ac842b085e00f42c68625072a001c13c80050b52068c215842f007a18947ac8059068503fe12f84250e91027e01386ad000e001407f82ed04f2027c82285e118de015402c8eaf1f7a04dc28582b702f312c412d8478813f0b640bc86f50bc22c04637831b046e08e412f82890e9209d404f837b06fa2aea0bcc00704f205e415b81c882f3001c13c86ad000a068c212842b085e122c0bc8fbf0a161e9c1c5c5830a6a0d040c6c151096211e20bcc2d9000a048c0bb8053031a1efc3068aba81ff009c00380050b5203540bc85e101fe06840d18759085610bc01e858d0c4a0e2c1cac50b0f4e0a1407d815919ce2f14878438b800e00142d481a3085610bc01e86250342097c21280530d5a1cda0bcc5a90d5a001c00281790342068c12f8425085610bc029803d1fce189428587a7210a160c5a3807f00aa3b6a178c4a5026d05e62d48007000a05e40d081a304d21d64215842f007a163431282f101f6142c3d3828508a60c0e0ac8ce721e10bc67f28b4700aa1344749403d807a12c41788bdb02a105e616c85a9000a016438e88f910d903fe2f087550b5e148c18d81f9174d03560038278804f03540bc80ff004e3ca47818f111dc6019e0338f27032b169431483c50329019e2f080670a79009e06a817901fe009c8008fe91eba09940d580eb1f4a014c2128521082613bc1c541ab832a0a6c7ff402781aa05e407f8459035617841ca80270606200c5d543038bc20fd41818f4c804f0a6c1ed804701d60fd40138fc887eb178440143db853609942f0840b06063f242d284bb0c5213244cf847b003213d42408e1107b614b443e8c951f8a0fd413f440b84ca01643f180530ffa10940ca905b050638f21cac1ab072a03ac1e9c16d1f650e562f0816d1f660c0e1ca800a835740a47c1826501c63f2c07587a7082a142c005899f20c62e643d287e90772120423c83d30825038e132805900a61ff418184251c7e0a0c82e40d582f203fc06a80e31e023c3c5008ede81c706ac2f080e30816098c401845488170994131840b1e92142c4cf8f6705ae0a02205c31f21ba0b5c0ca8f6681c7102c02380eb1f463d6c01380e288173d6c2f081951fe60b640d78fa3056e13642c88625028a3fc20d7c059063e01ca0d5cff504ca06ac0758fb1035e3da20d5cf6917fa1e8c85e82ff1f62142c3d3899f203a102c62340d582f203fc0d5804701d6035426785e109aa148c3e18a011dba13ae155844c89ab17847708ef1063e1d540138f1a899f3c747768b451e8205ec24ac14f1e8d03560d5817901fe0b8406a445b863e1116151840da17a0e32170c5e116fd) (q (ReplayFast.packedGroup 6 0x3c3a1bcc0eb0a162bcc4b684350aa20faa1b2caf31eba098e212846e83033a7c02b8fac821f14ec087402b8056031c7fc804703020de480985e104c60ffc01580c7008e0de480985e1077609cc78386b10785098e063804706f2404c22a82630c42215c35e42639ff220ec22d4181818e3fe4808826320263d840c0845c84c7031c1eb8ff880fb109c3a4402b80fa00ac783842704c6013c14f8fed1f5201647b080b912f2014c80683e704be0d921ebc29f009e0f62131cff91e0e109c80985e1142a448c4b78e230786309c7b0801704c50f0e0228e9a805701f401587f1053e101c43541bb880e31ba015c07d037623ac781842700563d720ddc07d07760f0c0dd85e11e1e1ac41788ea2837706ec204802a83772bdc0dd8ff307ae3fd20ddc1bb00550f0e03e83c308860f742f0847f04ae261c1e984fd013d11fe78785051d450f7676f8f5b07ba079c2b0842704ca128441e82cb079618547b186f30b3e01ac2c6868a88e72854241854102bd110e03e8442880f20e42038e828887110c2f08f6888873b7c50a847f002e309c2214409884a109c2078413082a13bc3f2815f1e122ebc78543d3930e095c21086010c0e051a0ddc425084e103c2098f0f1e1a105427785e1094e1f940dd8463124e3c2478588070636168c2ca909310c208dc2bf85770bd637a434691b880fb01f47fc83d3009e0a7c7f6827307b30f647b043d380fa404c2f08ff91ec20604204901083033d84256862d179e0f4c7f6407d87760604254807d08e63ffc1398fe903f6013c5d788eb11c63ff2239c673092a1a24800407d830212a409a8af700fa09cc7d1829f1fea17843c288e308e501f60c081350776131403e829f060618b47d7407d80fa18b434c901d084a17840154495853e3e942538a0b17421fc474b418183023d6c02784391ed111fe41b8dfc87bb1e1447183dc88e73fbc5d78ff0877f11ac209418184e63d9c0ee85a304e6129c34c8f63084a0f940c083bf09061fcc8918f6522061a242318f6909de0d4a237c4ad05be16fc02140d9895a03621ebc4a907ad1176783842709a501f617688f30952282c88d87c309320c6c11c825f04e2422c37f8ff300fa3fd2221c0451ce1098e1318fec885b0e1c7d1440b809e3fb2204c27307ff158c7f6438f871e0e6c13a824887eb38a47878ea31fea099417cc05505f10f7e34f868487bb3d945d78f6287b7230c342410f9a36043c53e43d9a0223fb47d4862d1e0e01d6213807487af2f3c339886687a701bc434438b885a0e2a1e6c0551d410f1678080551d290f0e7b38f69072b19cc344438b852634ba1bcc04f0bbe3fb21bac42514d10d964628e2286b70f941ad435d87ce0d6e0f390930786314c1db43438b120ee214bc29708fd0d0624084ef06790ce669a83b486073d247d28af71f450bfe5348b77084a10543a540a5a26e029217cc0c516661c72090c4a702410bde16c837485e3109c02a83968513109c63641fb851207ea12dc25b16510bae3c78724856b015c2e342b19a0e1804210825708b90a267f4804f11d50a162f0901a84ff110c05f425b9a0e1084300898704ae093e3a7845c807f28545d684a9007e00aa105c485076d07ee7fb88571ff507ce03d823f081d07262138518835f109c132847283570f9c2ad8a14832f0b6425541958cba13ca0c6c325165505e6009884282ef404416b884482d316a438d415b86de179433a80048273178408a4113890a0c7c40440fb985a459a078c00314b503a65f786d51edd038e56e85c681b30b7c42240d184061eb2053c52322360b7c62b864f0dc1009e59285f107c50036613800d01b603ac0538888800300042188af3004d029e1c880bc813b0aac2a9402780020074218899d081e13fc466845104fe12c41ec83f91a0e03a2002c59302d100060ca8005004e029c7798edd00023bc404e8a011dfd00160138001000a03647938f110a02027479485e101a23c8c2cb88271cc2015c63740d18dea178406886891e4a20bc28f8e6081b3009c00080d9063e17840718eeb21c63b82071c31f06ca280478d40d9804e0004002809d1e3a3d1c2808817120220bc7364027804e029c04e8001032a03647ab8fe71f92098c7de40d9804e029c04e800101b23d2c7ac86410501036601380a7013a000406c8fcb05363eca06cc027014e0274000800505b203642f0826301c5029e053800481c7027c12780451d0903660028545013a00147df850b0f4e03ac26c899715e610544138e33085e3ac42c18055018a056c3968654814f0adc0758af312ca32a4112825106761c0c2178341046e12c42864027832a05b4013409f846a08dc1b8846f0981009e00082ed013a027c7c19063004e40a204fc09d013e411417f8fa0813f027404f81391eed027e16c817700b2048c04e809f04be014c03984250636104c207823709fe1eac2f588c31572181455d409f84720c6c039409d800a009618e8278800300142d48001004a07cc17540258d5a18a425d85a5000a007c0708025041603c449a897b09961334204406780aa1f62022c05518dd00f627782a0804f0b7c36c4005804e001400386ad007a01147818ee304f23ca4793806704b63c42022c045007a3d74013800704f2011401e809d01b23e0a04ec03d013a009c0038279008a3e0c1fa8f4c813b011401e8027013a) (ReplayFast.packedGroup 6 0xf42f0800107ae130c8044045807a00ec000900b008a3c14037816d1f4d01be0008378808b00f401d826f03a600047fb82390c020774139831b1d320adc3e3900900ae01cc7af403b808a0224037801900763fe48008fa509e2031c1d584bf184e440c78188fd1d2d00ee044806f011600ec06f85e101ea03e40738f0681f313c407c801900f2044c6138e5c81eb022c06f803b011201bc00c85a90342068c12f842501ea3c1c082c0531ec103d618f801909e203d43be8079184e044c73840df8076022c809867d1e1d00ee044806f008a10c4209885508d610142a78d13007601e484f408b811201bc0228fb10bc2022c03c816f0375022e7d885e11f5210c442a840507c2082a037c04501be01bc7fc90011e063e9402c84f1031501be06f8089008a01bc8098f071f52178404580e790063fb2045cfa91e0e210c0498f6080df037c02280e700de022a07cc387142d01be07a8059063e13c41c387a10b8e203c3e0878100de232a07ac1351dbd022e022808901be039c18184851c1e007c0d082ef1086097c13682690ba610942178013130e13bc1898511075614ac4038805011620f48578253015205fc08f8faf067e3eaa073cfb1037e3c3a06fc089008a0074218899d073a11aa037c06f027902e641a8fa680df03d4226404580de022405c85e101be039c7fc8f03018e05bc02240e780de022405c80df0bc2039c783807902de0f0a073c4390171037e21888971826267442684ef0a0e21241f980df097e3fe206fc4a101be118c0bb8fec817301bc0449013200201e40b78ea3097e3c3c02a80971fea03e416b8003203a1c942da40978e060684177858704da230419d811f07f2045a044c03d201600f421c900280df01bc04480971ff240044758e1f1fd2121425f8f0304ca14b47fd80b9026e15ac4618f5d102a28bc1408fff09420b2c1ef40b9897e3c0c022c0451d2d025e0448105012e04dc2b983d2812f022408280e7012e3c1c74d8fed0ee23d8204bc089020a0e3c08d8425085e10ac1fa88c30bc2025c05c8079028613bc27e815102960eb42308807101e423400183c500aa04e20a5c5a514c62b9a0a1c4110a62160a08dc089020a104c277811b0bc2025c17a83ad0eb904e65fe8e7082373c3c75183ab220623f2082c4311a0e267444b8013216a052c22882928113007c0d082ef0ba6040400981790112002a080c1370ae6088a073ce1d1bd2375402a806d1bf902e678085631dbd025e04b8ff31e1a3d9c1e68142812f025c0cb8f5b0b9a39c204bc1971dbd020e0c6815880ff097c21282f880df00f47fb900b200638842f08485012e3c1403f8feb04ca14b4802808309de0eac0af880f200e01bc05c4083807a3fac80180c71fee1044209896d086a15a42b58559092e054c0ac834b01060c6c1948235029209d416b885107424024073900680ff00f4801807f09de04e206fcbad0d1101fe01e9003090a031c208841312da105421a85690ad615442ac849702a60d2c041807f046a002c0f488631ebe046c0808104812f00f48018ff71c42025c7f58af71ebd02e65d79008812f400c8058ff704e640247af8ad905ed0216271868080eb109437b881680970eec1bc403d807a00ac06f802b04f200f6015803d01d601d480088eb1f4a02140258f03084e01644bc80b907c20f9c7fd84df1c3d02167ae83bb03f63fa42d686bd0c520ebc1318ffe80971a640ee84250796012a03ac08506ca00ac01e808501d6101c38e90930fb203ac787807511a218a435e4085805600f40428097030217841d784250796095a0c0c02b012e0f643978ff4812f03ac04b85e10fb20ebc21283cb0d7a189423a81810822123c157841506850ebe2078413082a11d43f286bc812f3a8c7fa8fb1075e3da2042c26f0c0203ac34c8425012e17841e58084812f3a8c7d880570172021602581dc807b00f41b2803d010a3c0c213900100560eec04b81fb1fd205ec13287491ffd025e0428e97007a3c0c213900100560eec04b8e1f07163e944bc83e51ff605ec46285031ffd021601e808506cb0eec3584085807a00ac1b283dd0bc200f40dd85e100560eec579850b0f4e259420a84350aa20e14042847887bb3c3c7518ff500aa0504545901d02f640621b2c03d00560d942f0802b077628541c584070f410e2e3818af30a161e9c4b2853102a6182421a43659e1e3a8c2138055012e38a43d081c50f820f9480c85a30bca36241658b0f2035025e02a809684af2ca418d860104be095c1b2838b02f63fbc0148f6287173d9c0148ff286cb134c86b8f5a850b0f9c0a2c55b0d1100f60a29001005623ac1dd803d03f605ec7ff8fe906ca3e941ee825b144a31ba01ec2fd03ba169c18d82cf007a3ffa0a2c02b07760e2c0a285e11fea0f647b483dd156e1cbc03682850ec61fa475182af158d05161c5802b07760f741dd8145142a148c2b0855b00de0b541f28f6702f63d8a0a2cf5b1fe2123c0a283b711e605ec3ef43dd8c4a36242cc82cf056e13d427f81f30af6124423d846d091a13842d587670c96208415f830d0722177419785e9046d0e2e015803984de478417e81dd0c02092400991e100360b3c15b8c91065e34bc01c838083830e2c0e0429185fa0ca4137823507420a4435c846487b33fd416a8f6887af03ac285847c80eb40747d88f6900ea))) (q (ReplayFast.packedGroup 6 0x334a043c0590366412a040c279208d00160248001053e00147908ef301021da479287251742096c73040818b52007c0d1842b010237b40b78086810302043178a5d1219020679180011e423c0c04c8f25026e3c9a002c01f00160a7c000808101ce1da400285a9003e068c21281a104be024c70882f90fe23a1a049c059012606cc7bf4081853e007c00580010102039e7e180931ef5020600c83890b52007c0d1842b053e026406b808081330684134834f1af2039c1aa4081810241641758fc4810302047e38e11026e3f22040c5a9003e068c21281a104be1fc402c808101320be41c18c6f01ee3aea04cc01f0b5238f442e80f71429020675c82f91c75012600c80490132011c08480470bbe026407c80090d62161c6bc829f0102188c3b481eb0dd203ec19582310426047c0cc81ee8103031c8338ebf0cfe020207cc04701f20426284857d082625b40728435005a155c14a87d081f303e40638f2a81f303e43b486b1053e031c83380bd168d03e602385df00121ac42c38d79053e03e431181eb0dd203ec1958231023e06640f7830d0276193207cc0c71c82419429780bd136d03c602a80e380b23a2206bc25b010f021c06b4099808e177c0d0826d069e1c1400080ed0326145a024c0190092007c2d481a3034202640b788c101af0684134826d069e16a46bc811f11be0fe41aa40bd80aa2b1204cc01f00161fc4009408b800238540498e0480b701545a3404984f20a7c02482ab13a63cac7208fcd00b22d1c4db90670ed24192024c017009209e461389d31d7d0126045805b04f20a7c33f8099053e274c21e8623053e016c33f8599019a1ba430c8d790d2e125c44182bf02ca3e142b583910332063c024409987da0b14833849b1fa21214561408b802e09e414f8c270cfe02040468ebe810318bc1628081011a3f32040c62f09360ab4367403984e6006e015801b0c5614245fb8413086609bc1e7401b803200ac000801b007203ac040826f03ba08e411a86990492168c11d8425065e0e040fc81b50f2e1e74849808b209a294c82d408b8212413c0218f82810300ac01c80eb0032006c1378239046a092418d823b065e0e040fc81b50f3242f415582a2807300e4015404181320c82015cc13005603c4020826f05fa0cac3c8824904e61c2c30084890116020405e905520a2414c3478fc302d6061424d831114f502f61378273046a08ec17e831b025a41f4833862d1f2100ae015826f008208d411d82fd063609cc04580bd209a40240969070817b09bc0458235047609cc385803d01f2417c82d8ac11f01022e06b808a80570104137879101da09bc02082fd0656122404086010f2209cc00d91e1028600ac45b849b0d32131405e83090866043427680b109f601ea015c26f0082050c3c8814b0c021c2c071802b209238d409b904a81c7100c137823504760bf418d801b02a204b4071906d1c8a0fc44a686030bfe07041b68b6682a33e9c74c81e1200d052e0a5826f00821e4407640d784de07742c782fd0656092413987db0e161ba406b408b84de0bf41958489010207742c782490fb61c2c37481990c9a022c232414b8082129c0a1814b0f121c2c253842920b1052e137803d046a08ec07c41438e161f6c17e826f23c218040ee858f0656092413986e90026035e00d821303de035c292413d9742294a09cc43f0ccd04de24187f4826b2fcc0f7402b80563fda094c32d1591046e24080cd030903e61558485191a06e203bc3e7107e04a2020cc1301f203c403b8a8503ba168c139811b20ae411c5d5905520a21784020411b84de08d411d82390636006c07185e104e641ac840862d1f29041618d8287046903e6063807681e300ac80140e3870a1e2c5804081862a0c2c23240779826020407191e1003209bc11c823500ee09cc1248291065208ec009811f116e0b2c4f1904720ae415439e8f7a81c702045fd81dd23c209bc11a823b0b46092417e85e100320ca4148811f04de01dc00988b70596278c8278f83112a4172040c26f0036478411c81dd0492168c197839107260e041b9872280ef09bc11a823900ee0204697814d0821037e25686a91706038a05cc4611a3620c2045c30d045e060c16482990ef1011600b8c268077105405f40198032011401d8001007a3c140838fa700b209e42848411008e104c4b684150afa01ce07283010059011601e8019000200ec0228019007618ac17e826f04e60cac11a850917ee104c2f984331835006601d808b00e6013c00c8fe91fda0a7c7d181351eb5006602780b903420bbc12f842500323c1c14f81051f51006617784250342097c02780b900323c0c14f8fa500a63d7200cc04f017201e40b7829f080e16a400c80f0800b00141b7876903be179205cc431182622747f6408b807601cc04580b91ff2387c7818485053e3e9402c8003101e1fac0bf8ffb0b42013c1b18fe91ffa007c5f840b9811601cc01d80df01f202e208bc4850a5903e6205804f090a2f3414f842c81eb0a7c7d140e7896a313c171816681bf1fc40bc40b9809e3c0205bc01f0b5222e414c8452811701cc01d8c130816013c40c899d112e38747f7848509de10541f88730811302dc1a54073807600f47fb9003007a0a7c05c4045809e3faa01dc03d007600047fb900b008a3fac0398fa7063e17843838f5e80e7) (q (ReplayFast.packedGroup 6 0x164073406785c23cea01fc05900aa0b84749402f800a00bc01f80671bda309408080fe807f019c01f8005005e038c03380eb000a0eec4b2850b01922bcc3d38435082a154417240a3895218da01fc02f00ce001401f80a3000a0f9c0838599021220dc3cd80f9082a172207cc3e70776103c2088507086a111c22485f9047604a40da81f90ef603e2084c0cd06ea1204337410787ce0bfc21385e10cde0e9c830410186ea25bc3f690af067100fe03380051c6e032401f8e0081930a7c04040958242418a040c5e11c7d012e82d828920a100be083802f000a2dfc2f08df9106e28a2017c04b005e019c018c625054900be0838b7f00ce00140258ae300aa00bc1dd80310d62178476740318776109c2f086b1175e3b6c74080c7021d00be002806700962b8c02a862f010201541dd84270bc200bc3588ed4805f015410283e9012a0f0411d87ed0fe613dc11b873b2192206c85e82f3063600bc01886690b7616f424c819d0192135c154870f04861ec48a991590faa0b4c34940818bc2020204ac5b9159208141f480950b6d028e4a880988097019c002804b0145038e1f38af30f4e109420a89fa8147019c00280a3053e038c5c287251be20a1479d40e393a63cda051c0050146096c0808b8501c50406046810081470014083825b014604241428ed88213015403b40a39bbe01540518cda820f0a7c033410180b63772051c5e11bc6016c72b406780ce028c0028ef30776040402a86b11d0d040603380a3000a01dc70840e780aa3a1a051c0a3000a019c07340ff850a3ca2073cded077601dc02b80b98d623982051c00500ce0eec05180b90a9603fc07340f9828a4172073c06701f2001205cc00500ce02e407340ff87de25e2073c0e7175e03e63c78a531c71039e71e88131c6d028e0028067014602e63c780e281470eec71d86b1165a3762033c0a3000a019c00480b91bce3b7461582ab13a60c3c77b8efd04f218a469f835c8173001400483bb01ce09e457180570d62373c05c8e6c81ef1d4c3af40e787762b8c02b86b113a6399205cc8370f8213aa051c005084e019c00483bb014602e413c86b101ce152c6c480f70b4e01547488e6f09a63a4a073c3bb01f201540738d430a9a3a3a07ccb47038a0f9c70c40f7884e0eec2d981c481730eec57180550d62274c74540a3801201641c389790b8e2d1c3c080a304f203dc049854b1b1213bc0f68239063604fc05c40f787ce03e205cc3e714a6381a051c0590b8e1d842c087c1070e203c4bc84270172166451580f70ed20b7405140b981fe0e5c05c88310edd03fe1f38e4a81f301645a382dd1cad028e3fb896f1c9e395c0518a2b1cb103de3fb8a5312de39240518e5280cf0b8403340e78d62374a071c7f70133109c4b7406780ce00141dd8ae301323bfc02b86b11cd9026615580591c36109c4e9883707ce19bc2478fdd0f363f94334854b1fc1019e033800513a6038c1dd8ae30132163c07340e385561ca406b809986ca025e77b80571cc9019e0338005012e038c2d1858f07760264073c509082625b421a80e50aae00b436986e90fa1038e04b8067000a035c1dd82ab0e5201543588e8a81af18ac1bf8278813338547eb88e11ea1025e2c08a2880cf001422c80ed07761ac43e74005800a0062024c4ef0b05001604b806f0092019c78f8fc100b200143ec904e812f019c0248005208e413c2f0809709de045204bc04900ce001482790470bc2104420a848516a1019e002804900ce0b8479940938c4a0a5c19e406780921ac404989d30092019c75f85e106f2038c637406780ce024e02480051d8e01fe02a8ae280a708dc669834d09810126024800500a63ca400084391e41014e02980930092007c2d4800101ce01fc71b80ff20aa105c5d78f7b1882414c0c2849b05721dca03fc053012601fc0738049003e16a40d081a30ba6040404c80ff012d02665d7825a812f19f47e4407f80a6039c00f80c70f9d014e04980490872178403f85a9003e068c21281a104be000475a80991c6e3dec02980971f85026602a80c513fa0da2049c049000a024c0009057003e16a407381a1034638fc12f84250ba60be475e81010cfa3f2a049c005009201fc75e80010a0a415a024c0050092007c2d4800101323cec2f080ff1e7225c437e8f3681170fc43a087e9005e017c1904049800a024c04c800100f2039c00f85a90342068c134800b04da174c02480ff002604040458417067e096406b811e8117007c2d48001053a3f6a024c01f001616a40d180e70342174c00080491d9e040414e8fdc8093012407385a9003e068c0d085d30116040400940e78002056c16640d784a60d2411b40b78bc2015466d4093800a024c04c8001003e16a403c816f016e05f476740b7803e16a46208361000201e40b785a9003e068c0d08751016e0aac04b8fdd0cfe05745258a490bfe1c4a04cc01f02d101262d4801f0091024e03f800102f102066f1807f88d2166412d4049834201fc0d140058092001402380811e3e031c82381070afa3f0402c80738a122fdc209896d082a01ca040c005009200040408087818e3c82040c1a104be16a402391670012068c212842b01ae000404082f9018e00043f88eb48103031c71b40058092001404084591fee3c7c14f8fc100b2021c3b486e9078e18642c382a70d6e) (ReplayFast.packedGroup 6 0x20643a78cd280d308d411b837104ea0a2c3e5405d822a094402e8069209600a47c4406984a208dc18d848702b23acc392804b174217847e08b57209d017612881170b2e045422c805d01fa213c513814b1cfa015c052883100d102961228b571fc501a65138251046a074c2cb80a5046e0dc413a8f5504a208dc18d81270b2e32a438180910de2088444f81cb082a0a9c15187c11c121fa403440fd84a2049c71d8485103e3dfa02ec251046a045c2cb82370636045422c849b090e05540a182af02960a8c1cf87c109de1d8c20980fd1182017403089668287121c128823503a6165c052823706e209d40ad824516ae122411081cb054e04040a1415b84a208d42cb823704be056c2608821039607e46ad81d882b7121c65487030de2227c20a804b16c222ea0aac251046e0c6c0938159090e14e46ec414383363f2208bc115028605541288367046a003c12f815b20da045c722415b84a208d412f8367001e08dc2cd815b0296015c0b0874f069a10446738b5714223f7a0b0c251046a166c44f85f7051e332a0aac115090e09441b38235046e003c12f831b02aa056407f415584a208dc18d8367001e0564243889d143210944aa8e38828704540a18ec314223b420a1c11508b2094411b831b02b2050c7594115822a05540b0905304a200a47c841618b2e10dc128831d046a08dc13c825f06e2057c18d832f1042072c0fc81d90f4a1e8c85e8161105e3f1c5978fe282c33ae45978ed682ab04540e9825106ce08d4007825f0256419c83b81551c9504ae1288237046a0c742cd827902be04ac31a86331a99057e044806e82b7416471d8155906e0aca08ac1d3022a165c0528251044a08d411b812706e20c6c13a815b091e056475a90471c6e25544c884250fd6103c209815508320534644415b8b2e0294128823503a608dc1b8827504be0c7413c848f011218d4410834d0396227c0fc841502a70ee4857879f03b1022628587a701122bca08ac11502a641441288237063605620a9c251046e0c6c0ac8153209105662478151855e05420a9c367001e0c7413c905d050a38e208ac159091e04540a9904682b3123c0ac8153091e09441b38235001e097c2968e3482b3123c0e9841f07ca19bc2128af30257104c2cd8251046a08dc04f874f04d62282068c5e101a1045624787b707ca19643f587e70fd219bc3b287c3105a14fc0ac82af038e16243da8abd156e26fc07e82a3022a18e409582d109ae0d1419184af10221f320acc25106ce08d4007825f0a5a38da0aacba11f85054e1578251046e0c6c0a8c71705461b743e088d5113d052e1288145054e072c0fc81870469051612888b10d5d00ee01d8bf682873ae40b08eb6827f000c3f585130f66256c832413b851609d209bcde101a637da099c59b0acd040608082b4825b113c2fb40858402021424f41299e5a14cc6f741218f2613ca08ac48f0c7504461538444821f41540888f7a821b080c0454109975e3962083ced5175e3b6a080c76121b503fe71a852d209103e66f881ab1e55039e19790fa81c733ac30f8ccb0aea1b6c44f409183ae024411a40b99dd2229c79e4045884e011205bc20307d21be2052c247043a1f2a04bc0bd012d028e02b8564812b176c18b8050812308e41238329023d021e000884280fb05c4002407980563fb2017c1ad005d00e601c80048037006c0024073800201e2015c02b0009019e15c827c80a71e945f2404b84fe1d72022c05512de0314052403f96fa1eca01bcf6100023d7a002c005007a00be025803f005e00140228f290bc2014c2d380371429014e79485e11e4e285489180370b463c8c1f281551dc500de0378ef3077602e43b18d891e4a1d4c5ad402f808a014c31485a7009600fc0178017000a0f5c2c8837f184e25c401b87530e021c444178d3e80a7001401f804b008a00bc00b806f00ce168c2c38053047601cc291879d06f901ce2f08f4713c60b64776406780de0eec3898d3f0d6236243a987110ec617847368b5b1e89012e00280e7008b00fc0258f21008a10e4794404b807e01144e98066808b0a7c01f802f000a012c7798f21010e0114730805701463b8a025c03f005e001402589d31dee3cec18f85e1142a2c0416585e5149e3cd2025c03f000a0eec358858713a63bdc7328057168e3cdc3b480cd0dd20f1c79a848119a60f9411d8665079100fe002802f009600fc3d480eb07760e2a01fc04b007e001401783bb0d6201cc06487a10f36216c04888c50b26152c0bd825f00fa203415c848f122204cc31d407da0c201f482f40918192000c52982c720b901fe7c086c91ef9012e017803f009600141dd86b10e060a7c2c3807f01223ad405b90568123109c048805501c60e5475d4091858e0252025c03f000a00bc1dd86b100963f0c74382f11e99012e02c878f009635e412a8237069a294c07c85a712e203fc10c85e50b2645042fe866b082a02442ed40ffa0a21c9482c40f980b2109c163809520ad012e3c787f70b0e01fc4bc83e114a6012c2d182190bca23142c9877b0bb60c2c16d407f8b4e0b8c00b81f50eb607da01fc00507761ac403f80e700de00fc571407f80fe2b8c4e980bd053e0b8476740e7877618ac28480d7082625b42d38353086a0394263407381ae168c06b8073083e30ba071c05900aa3a1c14f8ebc8193)))) (q (q (ReplayFast.packedGroup 6 0x274000806705ea169419b80db09461bec78a903700b63aa204ec0ff00ce036c598809d016240ac04680cd205d02c6598902d035a0a7c7da8ea704f214245fb867f008e11dc4b68415055605740ad887f205e0b142478579149216c4133409d80ce03fc06d80b1035a0a7c33f80cd0936027425182c5018a2914754815d1f6d03360d68d7912e2166437480cd0c32120434b8497054e0afc2bd83a110fe03ec2fa823b082a0d62058c1ad01ae14245fb858b082a056c04e84b9016212cc01684e309ca27fc3f580ce81ff03fc0658b7e81ff019c5bf85e1020216b40bd80ff011a40ea080c5e1207e178408089d32075040606d80d107ae04f406f40ffa0862ebc81f4097895a424c430860b0085019e0d6801b012e019c07f901f00022fec81040ff812e06b400d902700ce1afc8108a1501b63a947b59123008620bc2128af31f65025e5bf8067835a006c07f8097203e409c42585e10fe23a9414f8fb300ae019c81085091ed6062420940678fe23a9414f8fb308b2121461d8bcd100a1d943ce881d21b6019c15386192049025e0d6801b012e036e30082b10842261c6838529028e0f4c06d85d2812f06b400d80ff13a6040c04b81010fba14243158bf70b560bb4209841d06a610cc0f982c5013a1d1418d832b05461c1424487bb0da61a8c86485e7036e07e42ee84e9063104064e981ad0036040c14f867f1d523edc0ae81ad00360aac08082c50936128c5224101835a006c06685990dd21204074863e812f043404b80d70a12104c4b68353086a03941bb4097853e3aa47db809705562d1c08085ef206d043614f90311e2603c410b8f6c820717840d6801b13a603fc06590452076040c38180eb1952142c579817302ae109429d8f7682070aac06880df00ae250c16c8f7681ff06b400d80ff10961fc4752829f1f660004810811b177103fe00081ad0036274c2f0903b00021fc414f903900023aa47db8057042e3dba07ec25b04f60f4c37682b081bf17847df40d18bc23ac2062c4a30df502de05b8ef100aa3a1205bc0570205022e2368491077902060f38b25212642340fc908b0456097c1f0880a80ff07cc27a80b080a70b7c3d0805301bd01761e880190053017428f8028806741448248e3913023df2014c251046e0c6c019805d0b3a08d401481d306e2049c024809900fe09d414581cb054e19c415187bd211a1f0412f80fd042a05140ec813704060312014c05d01022ebc2ce82510296074c019802901160e3c0a481a505ae072c15381451dd601540cf408b83a60174093804901022ebc1288033046a08dc0a5802903ae0c940a482d709ce03a40cf81131f41020602e81d304a208d411b83710b3a020404581f902c6072c15d810f023d022e0198251010201742ce80fd016e052416b823504be07643d287a1026e022c062ced300aa3cfa045c08b106e3b1205bc25100ba167407e81d3024e01240198081005208d411b837104be045c1358703023e0aec0e581f90292076416b819f0f4a3e640868e0a810300cc02e81d3024e01241288235046e0dc418d859d01fa0c740b0809f04ea0a2c14781cb114a0a9c20a8419010212141cf84ef08261a441a5408185461f043f485131e6a034c764403380ba074c09380490066020404cc251046a08dc1b882250b3a168440c814b0346027c1c78275034a0cec30e83f70bb102060e9805d024e0124019867104a208d411b83710dfe097c2ce80fd00fe09d4145828d051e072c2fb864701321214040905b1d6e417471c8f230dea03144cd408183a60174093804904a208d412f859d01fa14b4040804a813338dc82880d120ad01fe2ce825101fa08dc4ce8897022e053420c82931a2500ce02e81d3024e00cc024c251046e08d427c8619051e0aec21d403383a601740938251046a08dc1b8825f0b3a03f418e807f029600cc1c7809f04ea05940d28ca90c3a12140e58173114a17dc20a84190c8617741f084010e6215ac024403384a208d411b805d00fe052c12f859d04d6075c019810b02c6227c2fb81f90b9e10546b4848102a501fe0e9805d024e0264128823504be167407e823701fe01fc05b84851aa207640fc81cb057610ec087c5ab051e157423340b79d6a38dc82880b71e4101fe0e9805d04a208d412f859d01fa045c135870304660aec0e581f903b21e94891876d175a01fa07fd047090a03fa03fc10f090a14dc03f410f83a60174093859d04a203f40878e368133074c02e812704a208d411b837104be167407e8baf02c209d414788a5082a059424280ff02aa059c02a89890fee0ecc04c8e3882cf3ca41428dec82cb411c75a8e37008a3c820b0cbaf0c42049c2ce825101fa08d408b826b19521c0c11982bb0d3a19440e5849711060c1c2b583da824f167412880fd046e0c743128d8904f20584260839b073220843778163238e17141164115801e04542ce812682b70334374850902b6124c0d48294821b04343d04161856e24da0adc6210d3612443254117846a18d4135811682ab3adc73081af1bb1052e2ce82bb0442072a0a1c847110218443618617194904ce2ce86e90cee097421185f70436187a093c23d057a04ca08bc399045a058a08ac21f183103f628a800f046a08dc198843b03a10296242878680bb096c0e9805d00d3166c1288235046e01a41358337133a) (q (ReplayFast.packedGroup 6 0x152c0008f1f0c4a01b479140978c4a000404b8ef5019601b477c40cb8052152c03b4097805201dc2a58015005a00a403b86250002167404b8f33063e0e3485e844d054e2094038848108be0cf204bc0150c4a0d74312802d012e01b47a04097802a00a403b859d063e025c0888032812f00543128df308ae025c1a083b6817318a4160403b802a00ec797800117f63cda01dc03b1e6e032c78c80150172285489180d08173005400281e5017103466fa83e711223ba2065c0150052032a01dc03b01a1037e00a85628077005477480df1e7a0f943f08f4300523c642d386290075037e00a80291e3207946fa83e70fc23d0c314835d000e002407040d784220dac1288237066a0bec0e540d1802a032e00c80f71e49026e00a809a80ef3c44037801500ee3c6c0168f1d0a461f0c778831f188e3b8204bc01507ca0e3454e83b680ef01dc02380fd00023c4c00a88571e2d01de0bd8f1700023c4c314806c80e30054094403b86fe01b2016c5090fa615f401d8481005a25b407284128077005401d406d802a0d6a019c20f0d81008e637801581ae00cc036803906d61c8414f87f101fe166c18e8251041a09e411b823513ca072c024831b039a0b0c1a380830d9a104c2088425082a008c00a874b01e23cbc0ac8f1e806701dc0748251046e08d41b88853012e01c413a80b7074200ca038c251046a0c74429809701ea034402b80df02be2c6c24284bf00e2032a07ac31d10a6025c00a829f04f2012403480f500ae39cc75489811d4d03d604b80151f6a3d2c4c08fb681d3025c06d85e11d2a3fd402b80f480ef040400c80150f421f0403b8251046e0c6c24c8251046e0c6c04b886b02b203a40008127205d03a604b902b01d20bd481b4101802a025c03b901f10d6000481040e39d4a015478840d7812e00ba06ac3710275025e014801901aa025c1e8801508e21fa45d68bf50bc23e5206ac5e1002a11c45d687e9149a025c1e880ab97ea415a04bc0970362005204bc001012e0f44055409780020f4400a8837002a00a423880968157178482740a584a20062011c0150046029409f40978bc20352038c539002900ce42980290b361c0c128809116ae08dc0d280d100de212c18d81cb054e0a8c35787c100aa1fa45d68bf51e290056019801500db023401c401581b60054038806d0066178471940158a920052038c071006602340154095841e04c41d4800f039e01f4182826f08c902361b582510b3608d411b81cd0106042c10681cb0576038a041c59b04a2333c44f407180da020c019831d06ce09442cd800f046a08dc0af837106360cbc410834d0396227c8c98419178a170410885430202212a036c0290029014e1278236806b07e404a401580e2014c02c85e1002a00d2029c0150bc2014a00ac0830bc201c400a8019007200cc000806d1e66036c7368b4d1e8205ec7a388231e5101b600080830bc201c40198059011a02ac036904e811b01c402c80150bc200cc09180390032027c11d87af05563e0a041c019007200cc02d884a80e3178401c803300e2212c03ac03900b60062038c015007200cc0388075010601bc69f408380aa036c0378e9280eb01c400c803300ea014c02a8ecf13a63af2029c033002a00640298f3a80eb00e406d4071802a00640198035000201bc7ea8b4d1fc205ec7f381411f9500d6435803480a7274c7944035803200cc5719056802b00e401985e1002a014c03880db195200d482b800107ae142c579904f20c63e0c21284ad05be331c0ba80eb010500d625f889d090a413c21280351f0501c603a85e1002a014c00c8a4d00e203ac04640718bc2293438a8071011b00cc4e98f9480e30aac04481050471014e01c803300a500562f0803900660054029c02f1fe900562f08075002a00e4019808d20023f2c06d8ebd00ae00cc0299057090a01c2029c057006600048278b4d20ba05ec83180531f05023601c80db0bc2006404685e1012e178401980d71db620bc55e8fa081af178401982d70282015c06b40978066053c7f3408d8066213406a80971faa2d347f0817b175e3f740468d3c81ab00f48054097909a195c0198ae300ae3b1c5a68ed5020e05ec76c808d1d9d01d601c8033119e178471f8e3301b6378c03a8c7700ae1f145a381411caa042472b40758066025c72380d51c9e0f5c5798e5900ea383206ac033012e391c5138e0c812f00cc0008e4f15ee3832019c1030072040c07f820d04c21e0c390822504a2166c06a800f046e072c18d81cd054e23742d48097021a0a8c71a8a11006504363bb87c0812f393471b8e41012e381207fc36b01fd040e02e80cf06ce094406a800f046e38b4024831b1c5612140a88e308203056471840ff849a0c9c22040fd8b3e239a04bc2d9012e23ea07dc2fb040d035e01481490e5e08ec4f18ea2807f00fc0e240cf805e0062066cf6d019a033c0348f770bc200047b780c7132e37fc242853301323dc2067c0cd1eda00040248068819b00bc7ad40c5882207c4207406790521042017c067018a09cc01740c580b6019c05880012042169419b8f11018a3a9402a800305ea1c9481240c581fa02c602d901f013b016c06d8ea500ce027481080b1090a409423987250572212c3b2829f0a3902c65d7902320420334242884b034d0276752817b07ae408c09e8fb280b7) (ReplayFast.packedGroup 6 0x97c00a859d0ce2072c24282a70a8e038c814902700061bd408740098032004411a82370a3e2f8406a8c4b04e9001e3a4892d05410016063812103a6036c00d812100520004023800d003203f401280051d662d3475b40058036048401480010032009407580050f8a015c5a68fc0800b006c0908047001a03f40e980eb000e001405188a2800f0484012801b0002011c0068029003203f40758009000e009c021804f03f207fc8248fc51d6e015c417815d007e19543d283e10e8e0132027c043003603ac013867f024200a4023800d004a03f402e81d30012001c0ed804f047608d404f863504e209ac1cc822711120b9c0568a1f151a01840928af08087006c0908029008e003400c80fd00ba00940e980eb006e013c11d8043013d013e0908029187e0062021c121004a011c00d800d01fa00a400c803703a608a407580270cfe017411a863504e20e6408c82e714be287c07789c2806f07f41f14027808e006c00680fd004a04840148001003203ac0838023004e41247e28081006d0036090805d004a0014014801b01d60004004801900863f04827904d0d120a6c16f801701ca20bc78f806d211a38d475981f9001a2e62021c01b024200940e980eb00863f2405180db1d750136845804d04be030c4c182348087048400282df095a03c400f81092246183c0214037804a04840e9805900ae036c73040258242037c002400d84be003200dc01b004a01c481080291ff10096027801b004a4084039902a804b06b4012804f00360024043904705ea0b1424d9053030a0ae404a841b082e08a44788036812b009419980ec810f29340024025810e013c00d802500e6023e801802920550096002801b010e2fbc0124087809e006c0028047208e408482a802905be3fe40728107006e41441b783fb0b421284053404f863a013c0388ff9010e023c5a69050811f00141e8905701b241543108047170d021e038831d1ff2414c0c282b90046043407a89930136019475a4071800a013c16a80250235013e18e80790036032c810403780e638da019c98d01e9009615580d680370c740154005800a011c0638bab00e61acc00d803701d63d6402e8bf70afa009420a85a3006500de0638bab00e61acc004800701da3e545bb805d082a009401c80e1006703ec5b1401b800a031c5d580730d660024003801b08aa00a401280e116c603ec1f2808300d2105408287430f86123c3bf8b13009e00cc01b82a28067011c00382a701e600cc0e7855f1c09013e0148025000e1dfc58984811756011c31280370cf6040201bc31b049900967a580eb1edd006e06380cb175500160388005018e034406680730052013c01b80971f190016091801b011e02f4002401b80e2048c0238009000e031c06880871f0a3b9405c8f8b003603844138699004a19fc73b809509163e340ae840307aa1bd453740b9818e001c06880871f0a011c05c40d19ef600047bc407182560eec02380f1105e03440388e7281a30024003803901c203c4417804701a2209c73d4071805e209c038412b83a604ac05180db1ce904ae014804f01061f0c09586e71ed104ae01484eb0079025e04b84ea82530c6c57a400f84a2279400740bd811a00942cd8827004602f4025c485009503e62cd88af0c690216042846c817f08dc18d859b090a03e420a80be81f317f420886dd09de03e205fc485017d0486017811b863a006208bc90b0d06194a08ac0590045044e849801681772bbc209826b029a22cc05d4111854e026a00ac05b002a11ca040c0150101043e00a8142809700540254041802a0102086c01503a9042e00a81aa8213005409c406b802a01aa083c0150bf5041600a83b6804f005401340a7802a029a081c01509e502fe00a80be8203005436240ff802a200a07dc0150fc903e600a82e881bb00545a840d7802a0ec2034c0150719016e034805b206d01a600a80d7208601a47f8825b04a2166c18e8ead046a08dc095825f063610dc820815f0dea3eec5d0814281af01a47f8805b004a40da034c0cb2049016e81280691c62152402d4069a04a01a481784590946207c7b940cb802a2dfa034c06900b7016c7f84097802a1032041c0150a4501f60178071807a3faa036c015164900b600a87ac803f00543ab400f803e00ec002859b001e01b41288d89046a13dc0f182bb0395003e038801f00760e24007401f803e00b4038401f803e0eec0078071811a001200fc07d003e16a4002859b06d6094411b823501ae020c038810a80fb01f42d380050b36451c046407d800a166c06b8f311e3e00541c6882d1e5a0abc5a04071841a23740e54017802a079a007c0050b36177c0078f2b002a3cc4242801700e2168c1e38f1f0076238c15781950761005e002859b019600cc00b82a7012e00ea007c0ff001e066c03e83e707ca37dc0658f3e80fb00541054017800a188c32486e90b3604cc08a8017041e00cc03e839301ba03ec09a400f802a001479c8101001e03e2080c01502023cd41f280050b360e1440d810303f2172c2dd803b0c2e1f9420a865e820709840024101800a166c06b40ff8e42001207bd0c901eb00541c240f1802a285203bc0771e2a121400a807700963c52074c0150c79039600a86de81a3005442b40a3802a028a065c1e50009025e00a812080db0c740148077012e))) (q (q (ReplayFast.packedGroup 5 0x174028856b0d36230c027832900ce0e8413a82350be6242c0cc806480cf000c01481d30d060b9c3b3806591061a12028c41d0b32000c014823f092e01442f9811680a3000c0e980db00ba027c0328507005d0086001802903a60474028802080cb15640c840638aea10640334021802600840044061890a03a2021c00300d2440c07a90af1e3e03fc7e0806f17ea411a01bc0030f72302c01b804301a63ada02dc003173202a4212805a80bf000c02e80aa80b70a0c7004059808a13fc00240579f8603fc790400f81ea432401481b9101a0d7c1d1800f01463ae201ec003005200f402e81d3013e08ec0dc880d0ea616041d1404b8006020c065804b1816414202ac00300ba00a401e80cb00a6066c82b80d91ef5014e065804b20a9013e001805d086a0efa026c0f710190016002808a809300140444047800a12f2022c0050125010e002816e80830014236403f800a11f201cc005077900be002834a80570014167400f800a1c52005c00508f50026002800a8007000c0078009005e01e2013c0050c4a124432884dd08f5009620c861b06ae25b200ac0150821007611b841d089e0e9200dc005046e0b3c00a874f0259005620780530469003e0078009000201f2008c0050ae620ca006c00509ea16342c5857b01090026002800f04a2214c11a823700120034093805b02be18d41a6889f082a0432006c00d0006003c2a48e2d206a010420a8011081d003600687030006003c1288237063640840ac805b0a9238b44298ea9001208d412f81ad0132052c0478091008a01da006c003001e094411b831b06ce40840ac805b0a9238b44298ea90012003411a8371035a3edc07c86350cfe057414581c307320d3411682092326026481c86ff0ba2023c37a91ce8013001412882370636000c007827920420124004400f80720234007829f0179000e22c80030056005414f808c802b116401580bd001d000e06780150006407c4478f6a800706b4001401580ea116412882370636056402d8049017e0032008c633114900360028011001a3ac400a84150822006c7fa802300ae0154032806300be3efc03b870317b2094445288d7037a251200dc09d00210036002800d2066007400d8e32803b0034085903280373ddc38a80770226030482280050e2a01dc7bb842711b640ec05084a110b2142c08a8fbe802b0eec00a83b507ce38cc011800500aa01dc5ec80b11fe900563f480f0802340cc006c001207600bc001c00500060074052801917b22fb411a82370862267444b826b01760e7445988cc8013056402d40038032094400c800900062d5c05b8022800708d411b80d50636) (ReplayFast.packedGroup 4 0x2674277884d1032000402980f101061fa45d6879d00be12fc000800320a204a415040078006001c00080cb0042014c078801701061fa45d6908d107a1e7402f8bf50c8a3c84132805b006d0086003800105ea032c0c2800301ca03740748e37082a015c20d8350800f010c01080250196000c2cc81d301b60174014803900de011427f809f09de092c02383910d06009c11f840f084a001c79380ff1f91001e001805d0046001c79440238192008a01cc00300ba00e40cd80528073415c82a81c91e4100960108043010603c43ce803d00de0152010c0390b260084001805d004a031420a859f0086005c086806b0075010e065804280730084025800303a60e3c02e806f007e18a427f817b013e04bc461824b008e0e4445e8241007215ec259804109c61a1201cc03f09fe08fc01c840f08921aea023c00303a60e3c02e80e68043000c0e9838f01b600a43108599175e016411b8239049609d41c886e306f6089c023804f007e13fc0138005047e103c22584470041013e001805d00c6013c062856b00a101662cc800303a60e3c02e80590aea15ec20c840f0896111c22485f90476092c03280630652047c34e8621092e04443284065975e000c0e9838f01b60174014806f065e0e44113802080b30164062841d0c42286c2cc800303a6)) (q (ReplayFast.packedGroup 3 0x2bc0598c0b0476002402681b50026007c82c400d8196000c003800501061e7400b908d0c8a074c06d8029001e08ec11a8237002a097c20a831b001a1074209802b00f602d446080110012163400e8013005a007e1fe8034801b000c27780dd002e123c846800d17323d5435a8e7c801b3b5c35a8fe2800b001c0068baf009600fc27f807f0af6001200dc061208d00360658007001a164c07e859f01e21fa45d6801b17ea414a00dc0f10fd20ae4247810300661a340fc827707c23522006c04b000601741eb803f0c5213fc461807f0af612cc00680410b22138c00d868504aa0b2c45e832f0472097c00f40018196) (ReplayFast.packedGroup 2 0xc0148019000e000406580050012015400d40098006001c000800500ba00a40e980090b3236243128045006216ac27f807f0d421244013864b00162084341830d09b618d42f485dc8013000c00380cb000a074c06d802901061e740068ca909b22bcc3d3850b056e0124017807b046a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43996 : (runProg 6 (evenMask 217) (s43996,get4 s43996 0) p43996).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h34 h37 h50 h51 h55 h57 h69 h74 h75 h85 h89 h101 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u98 := (R u34 Z1712 34)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s43996 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3677,(R Z7521 u89 89),(R u1 Z13 1)⟩,⟨Z995,Z5058,Z995,Z995⟩,⟨(R Z1866 u98 98),Z5741,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u55 Z2790 55),(R (R Z6768 u75 75) u89 89),(R u55 Z2790 55),(R u55 Z2790 55)⟩⟩,⟨⟨Z292,Z3872,Z7832,Z292⟩,⟨(R u32 Z1216 32),Z5184,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2136,Z5978,Z2136,Z2136⟩,⟨Z3046,(R Z6931 u75 75),Z3046,Z3046⟩⟩,⟨⟨Z519,Z4397,Z519,Z519⟩,⟨(R u32 Z1431 32),Z5350,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2333,(R Z6258 u75 75),Z2333,Z2333⟩,⟨Z3260,Z7082,Z3260,Z3260⟩⟩,⟨⟨Z740,Z4848,Z740,Z740⟩,⟨(R u32 Z1627 32),Z5574,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2484 112),(R Z6500 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3446,(R (R Z7351 u75 75) u89 89),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3763,(R Z7581 u89 89),(R Z139 u75 75)⟩,⟨Z1030,Z5077,Z1030,Z1030⟩,⟨(R u118 (R u101 Z1960 101) 118),Z5776,(R u118 (R u101 Z1960 101) 118),(R u118 (R u101 Z1960 101) 118)⟩,⟨(R u113 Z2921 113),Z6797,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z320,Z4001,Z320,Z320⟩,⟨(R (R Z1278 u9 9) u57 57),Z5231,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2189,Z6042,Z2189,Z2189⟩,⟨Z3092,Z6957,Z3092,Z3092⟩⟩,⟨⟨(R Z617 u74 74),Z4589,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R Z1487 u21 21),Z5381,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u48 Z2363 48),(R Z6306 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3321,(R Z7121 u89 89),Z3321,Z3321⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4904,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1652 96),Z5633,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2604 113),Z6592,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3500,(R Z7397 u75 75),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z183,Z3822,Z7630,Z183⟩,⟨(R (R Z1117 u21 21) u54 54),Z5118,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨(R u48 Z2048 48),Z5837,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2984,Z6849,Z2984,Z2984⟩⟩,⟨⟨(R Z352 u69 69),Z4097,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1355 u89 89),Z5264,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2237 u75 75),Z6098,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3125,Z7003,Z3125,Z3125⟩⟩,⟨⟨Z645,Z4745,Z645,Z645⟩,⟨(R u32 Z1533 32),Z5436,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2407 48),(R Z6358 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3357,Z7162,Z3357,Z3357⟩⟩,⟨⟨Z922,Z4939,Z922,Z922⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5662,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2661,Z6670,Z2661,Z2661⟩,⟨Z3560,(R Z7435 u89 89),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z255,Z3852,(R Z7731 u89 89),Z255⟩,⟨(R u55 Z1155 55),Z5144,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5871,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6890 u89 89),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z400,Z4229,Z400,Z400⟩,⟨Z1381,Z5304,Z1381,Z1381⟩,⟨(R u112 Z2279 112),Z6146,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3180 u54 54),(R Z7055 u75 75),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R u10 Z678 10),Z4786,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u32 Z1575 32),Z5544,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2461 48),(R Z6406 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3417,(R Z7313 u75 75),Z3417,Z3417⟩⟩,⟨⟨Z968,Z4998,Z968,Z968⟩,⟨Z1818,Z5700,Z1818,Z1818⟩,⟨(R u55 (R u49 Z2692 49) 55),Z6729,(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,⟨Z3632,Z7478,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3701,Z7537,(R u65 Z25 65)⟩,⟨Z1014,Z5063,Z1014,Z1014⟩,⟨(R Z1870 u98 98),Z5745,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u55 Z2797 55),(R Z6776 u75 75),(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨(R Z296 u69 69),Z3876,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1229 96),Z5192,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u34 Z2150 34),Z5996,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z3050,Z6937,Z3050,Z3050⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4473,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),Z5360,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u101 Z2338 101),(R Z6270 u75 75),(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7089,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z749,Z4859,Z749,Z749⟩,⟨(R u32 Z1633 32),Z5584,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R Z6512 u89 89),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3455,(R Z7367 u75 75),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z160,Z3769,(R Z7587 u89 89),Z160⟩,⟨Z1038,Z5089,Z1038,Z1038⟩,⟨(R u55 Z1997 55),Z5787,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R u113 Z2933 113),Z6805,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z332,Z4021,Z332,Z332⟩,⟨Z1312,Z5240,Z1312,Z1312⟩,⟨Z2204,Z6052,Z2204,Z2204⟩,⟨Z3103,Z6964,Z3103,Z3103⟩⟩,⟨⟨Z622,Z4645,Z622,Z622⟩,⟨(R u85 Z1506 85),Z5396,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2377 112),Z6322,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3325,(R Z7127 u89 89),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4910,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1656 96),Z5642,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2617 113),Z6600,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3510,Z7404,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z188,Z3826,(R Z7699 u89 89),Z188⟩,⟨(R u85 Z1124 85),Z5123,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u112 Z2064 112),Z5852,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2992,Z6863,Z2992,Z2992⟩⟩,⟨⟨Z359,Z4129,Z359,Z359⟩,⟨(R Z1359 u74 74),Z5269,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2241 u75 75),Z6110,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3132,Z7016,Z3132,Z3132⟩⟩,⟨⟨Z656,Z4756,Z656,Z656⟩,⟨(R u96 Z1547 96),Z5514,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2428 112),Z6368,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3378,(R Z7293 u75 75),Z3378,Z3378⟩⟩,⟨⟨(R Z930 u81 81),Z4946,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1797,Z5671,Z1797,Z1797⟩,⟨Z2669,Z6708,Z2669,Z2669⟩,⟨Z3589,(R Z7442 u89 89),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z262,Z3857,Z7780,Z262⟩,⟨(R u85 Z1175 85),Z5148,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2113,(R Z5891 u75 75),Z2113,Z2113⟩,⟨Z3026,Z6898,Z3026,Z3026⟩⟩,⟨⟨Z405,Z4249,Z405,Z405⟩,⟨(R Z1408 u89 89),Z5312,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2286 112),Z6162,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u118 Z3189 118),(R Z7065 u75 75),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z706,Z4816,Z706,Z706⟩,⟨(R u32 Z1579 32),Z5559,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2472 112),Z6416,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3425,(R Z7319 u75 75),Z3425,Z3425⟩⟩,⟨⟨Z979,Z5014,Z979,Z979⟩,⟨Z1828,Z5704,Z1828,Z1828⟩,⟨(R u118 Z2775 118),Z6734,(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3639,(R Z7490 u89 89),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3719,Z7550,(R u65 Z67 65)⟩,⟨Z1019,Z5067,Z1019,Z1019⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z5751,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨(R u55 (R Z2809 u51 51) 55),(R Z6782 u89 89),(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩⟩,⟨⟨Z302,Z3880,Z302,Z302⟩,⟨(R u96 Z1238 96),Z5202,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2165,Z6008,Z2165,Z2165⟩,⟨Z3055,Z6944,Z3055,Z3055⟩⟩,⟨⟨(R u10 Z567 10),Z4497,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u96 Z1452 96),Z5368,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2344,(R Z6286 u75 75),Z2344,Z2344⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7096 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z774,Z4863,Z774,Z774⟩,⟨(R u96 Z1644 96),Z5592,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R Z6528 u89 89),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨Z3462,(R Z7380 u75 75),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3793,Z7603,(R (R Z165 u2 2) u3 3)⟩,⟨(R u85 Z1070 85),Z5100,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z2016 101),Z5824,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z2958,Z6815,Z2958,Z2958⟩⟩,⟨⟨Z336,Z4045,Z336,Z336⟩,⟨(R u10 Z1321 10),Z5248,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨Z2217,(R Z6060 u89 89),Z2217,Z2217⟩,⟨Z3108,Z6970,Z3108,Z3108⟩⟩,⟨⟨Z632,Z4689,Z632,Z632⟩,⟨Z1519,Z5404,Z1519,Z1519⟩,⟨(R u112 Z2387 112),Z6338,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3331,Z7143,Z3331,Z3331⟩⟩,⟨⟨(R Z904 u2 2),Z4921,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),Z5650,(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨Z2646,Z6644,Z2646,Z2646⟩,⟨Z3530,Z7410,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z192,Z3830,(R Z7712 u89 89),Z192⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5132,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R u112 Z2071 112),Z5859,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2996,Z6871,Z2996,Z2996⟩⟩,⟨⟨Z374,Z4157,Z374,Z374⟩,⟨Z1371,Z5286,Z1371,Z1371⟩,⟨(R u48 Z2255 48),Z6118,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3150,Z7024,Z3150,Z3150⟩⟩,⟨⟨(R Z665 u69 69),Z4763,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1557 96),Z5524,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2432 112),Z6380,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3388,(R Z7300 u75 75),Z3388,Z3388⟩⟩,⟨⟨(R Z934 u81 81),Z4972,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1808,Z5685,Z1808,Z1808⟩,⟨Z2673,(R Z6715 u75 75),Z2673,Z2673⟩,⟨Z3613,Z7458,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3862,Z7794,(R Z269 u2 2)⟩,⟨(R u85 Z1188 85),Z5158,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2122,Z5951,Z2122,Z2122⟩,⟨Z3032,(R Z6918 u75 75),Z3032,Z3032⟩⟩,⟨⟨(R u10 Z472 10),Z4289,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R (R Z1412 u75 75) u89 89),Z5333,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2314,(R Z6234 u75 75),Z2314,Z2314⟩,⟨Z3207,Z7069,Z3207,Z3207⟩⟩,⟨⟨Z721,Z4828,Z721,Z721⟩,⟨(R u96 Z1600 96),Z5564,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2476 112),Z6428,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3432,(R Z7326 u75 75),Z3432,Z3432⟩⟩,⟨⟨(R Z984 u81 81),Z5030,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u34 Z1834 34),Z5712,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u118 Z2779 118),Z6741,(R u118 Z2779 118),(R u118 Z2779 118)⟩,⟨Z3645,Z7498,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3759,Z7556,(R u65 Z118 65)⟩,⟨Z1025,Z5071,Z1025,Z1025⟩,⟨(R u118 (R u101 Z1953 101) 118),Z5766,(R u118 (R u101 Z1953 101) 118),(R u118 (R u101 Z1953 101) 118)⟩,⟨(R Z2866 u54 54),Z6790,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z309,Z3977,Z309,Z309⟩,⟨(R u96 Z1245 96),Z5225,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2185 u74 74),Z6024,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3080,Z6950,Z3080,Z3080⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4557,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨Z1463,Z5374,Z1463,Z1463⟩,⟨(R u48 Z2351 48),Z6294,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3317,Z7104,Z3317,Z3317⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4882,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1648 96),Z5606,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6576,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3493,(R Z7386 u75 75),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z179,Z3800,Z7616,Z179⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5110,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2041 48),Z5832,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6833 u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z347 u69 69),Z4081,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u10 Z1327 10),Z5254,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨Z2227,Z6078,Z2227,Z2227⟩,⟨Z3115,(R Z6989 u89 89),Z3115,Z3115⟩⟩,⟨⟨(R Z639 u9 9),Z4733,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1523 32),Z5413,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2402 48),Z6348,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3339,Z7156,Z3339,Z3339⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4927,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z5658,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6652,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3540,Z7417,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3847,(R Z7720 u89 89),(R u1 Z205 1)⟩,⟨(R u118 Z1134 118),Z5138,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2083,Z5864,Z2083,Z2083⟩,⟨Z3005,Z6883,Z3005,Z3005⟩⟩,⟨⟨Z379,Z4189,Z379,Z379⟩,⟨Z1376,Z5292,Z1376,Z1376⟩,⟨(R u112 Z2269 112),Z6134,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3156 u117 117),Z7035,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z670 u69 69),Z4778,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1561 96),Z5529,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2436 112),Z6396,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3395,(R Z7306 u75 75),Z3395,Z3395⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4985,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R Z1813 u97 97),Z5692,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2677,(R Z6720 u89 89),Z2677,Z2677⟩,⟨Z3617,Z7471,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z288,Z3868,Z7821,Z288⟩,⟨(R u32 Z1209 32),Z5173,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2131 u97 97),(R Z5966 u75 75),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3042,(R Z6925 u75 75),Z3042,Z3042⟩⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z4361,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R u32 Z1424 32),Z5338,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2328,(R Z6242 u75 75),Z2328,Z2328⟩,⟨(R u55 Z3228 55),Z7076,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z736,Z4839,Z736,Z736⟩,⟨(R u96 Z1605 96),Z5569,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2480 112),Z6444,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3437,(R (R Z7344 u75 75) u89 89),Z3437,Z3437⟩⟩,⟨⟨Z989,Z5053,Z989,Z989⟩,⟨Z1853,Z5726,Z1853,Z1853⟩,⟨(R u118 (R Z2783 u117 117) 118),Z6747,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,⟨Z3658,(R Z7515 u89 89),Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3679,Z7532,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨Z999,Z5060,Z999,Z999⟩,⟨(R Z1867 u98 98),Z5742,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u55 Z2791 55),(R Z6770 u75 75),(R u55 Z2791 55),(R u55 Z2791 55)⟩⟩,⟨⟨Z293,Z3873,Z7841,Z293⟩,⟨(R u32 Z1218 32),Z5185,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u34 Z2144 34),Z5980,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z3047,Z6932,Z3047,Z3047⟩⟩,⟨⟨Z522,Z4429,Z522,Z522⟩,⟨(R u32 Z1432 32),Z5353,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2334,(R Z6260 u75 75),Z2334,Z2334⟩,⟨(R Z3261 u119 119),(R Z7084 u89 89),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z741,Z4854,Z741,Z741⟩,⟨(R u32 Z1628 32),Z5576,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2485 112),(R Z6506 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3447,(R (R Z7352 u75 75) u89 89),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z141,Z3764,(R Z7582 u89 89),Z141⟩,⟨Z1031,Z5078,Z1031,Z1031⟩,⟨(R u118 Z1966 118),Z5778,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u113 Z2924 113),Z6799,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z322 u3 3),Z4009,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5235,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2191,Z6046,Z2191,Z2191⟩,⟨Z3098,Z6958,Z3098,Z3098⟩⟩,⟨⟨Z618,Z4625,Z618,Z618⟩,⟨(R Z1490 u21 21),Z5393,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2364 48),(R Z6308 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3322,(R Z7122 u89 89),Z3322,Z3322⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4905,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1653 96),Z5634,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2605 113),Z6594,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3503,Z7398,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z185,Z3823,Z7631,Z185⟩,⟨(R (R Z1119 u21 21) u54 54),Z5119,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u48 Z2050 48),Z5847,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2985,Z6850,Z2985,Z2985⟩⟩,⟨⟨Z353,Z4109,Z353,Z353⟩,⟨(R (R Z1356 u74 74) u89 89),Z5265,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2238 u75 75),Z6100,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R Z3127 u57 57),Z7006,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z650,Z4751,Z650,Z650⟩,⟨(R u32 Z1534 32),Z5459,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2408 48),(R Z6359 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3359,Z7170,Z3359,Z3359⟩⟩,⟨⟨Z923,Z4940,Z923,Z923⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5666,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2662,Z6672,Z2662,Z2662⟩,⟨Z3561,(R Z7437 u89 89),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z256,Z3854,(R Z7732 u89 89),Z256⟩,⟨(R u55 Z1166 55),Z5145,(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5872,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6892,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z401,Z4233,Z401,Z401⟩,⟨Z1395,Z5305,Z1395,Z1395⟩,⟨(R u112 Z2280 112),Z6148,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3181,(R (R Z7057 u75 75) u89 89),Z3181,Z3181⟩⟩,⟨⟨Z680,Z4789,Z680,Z680⟩,⟨(R u32 Z1576 32),Z5547,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2462 48),(R Z6407 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3418,(R Z7314 u75 75),Z3418,Z3418⟩⟩,⟨⟨Z969,Z5001,Z969,Z969⟩,⟨(R u34 Z1820 34),Z5701,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u118 Z2771 118),Z6730,(R u118 Z2771 118),(R u118 Z2771 118)⟩,⟨Z3633,Z7486,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3703,Z7538,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z1015,Z5064,Z1015,Z1015⟩,⟨(R u101 Z1899 101),Z5746,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u55 Z2801 55),(R Z6777 u75 75),(R u55 Z2801 55),(R u55 Z2801 55)⟩⟩,⟨⟨(R Z297 u69 69),Z3877,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1232 96),Z5194,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u34 Z2153 34),Z6002,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z3051,Z6939,Z3051,Z3051⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4477,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1446 96),Z5362,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u101 Z2339 101),(R Z6272 u75 75),(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7092,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z771 u75 75),Z4860,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u32 Z1636 32),Z5585,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2506 113),(R Z6522 u89 89),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3456,(R Z7368 u75 75),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z161,Z3771,Z7598,Z161⟩,⟨Z1039,Z5091,Z1039,Z1039⟩,⟨(R u101 Z2004 101),Z5788,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R u113 Z2936 113),(R Z6807 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z333,Z4025,Z333,Z333⟩,⟨(R u10 Z1315 10),Z5241,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨Z2205,(R Z6057 u89 89),Z2205,Z2205⟩,⟨Z3104,Z6965,Z3104,Z3104⟩⟩,⟨⟨Z626,Z4677,Z626,Z626⟩,⟨(R u85 Z1507 85),Z5399,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2378 112),Z6324,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3326,Z7138,Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4911,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1657 96),Z5647,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R Z2626 u119 119),Z6630,(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3514,Z7405,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z189,Z3827,(R Z7702 u89 89),Z189⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5126,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u112 Z2065 112),Z5855,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2993,Z6866,Z2993,Z2993⟩⟩,⟨⟨Z363,Z4137,Z363,Z363⟩,⟨Z1360,Z5271,Z1360,Z1360⟩,⟨(R u48 Z2249 48),Z6112,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3138,Z7019,Z3138,Z3138⟩⟩,⟨⟨Z657,Z4757,Z657,Z657⟩,⟨(R u96 Z1548 96),Z5516,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2429 112),Z6374,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3382,(R Z7294 u75 75),Z3382,Z3382⟩⟩,⟨⟨(R Z931 u81 81),Z4953,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1798,Z5681,Z1798,Z1798⟩,⟨Z2670,Z6710,Z2670,Z2670⟩,⟨Z3591,(R Z7443 u89 89),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z263,Z3859,Z7781,Z263⟩,⟨(R u85 Z1177 85),Z5151,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2115,Z5895,Z2115,Z2115⟩,⟨Z3029,Z6899,Z3029,Z3029⟩⟩,⟨⟨(R u65 Z450 65),Z4253,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5317,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u112 Z2287 112),Z6164,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3190,(R Z7066 u75 75),Z3190,Z3190⟩⟩,⟨⟨(R Z718 u74 74),Z4818,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1580 32),Z5560,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2473 112),Z6422,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3427,(R (R Z7321 u75 75) u89 89),Z3427,Z3427⟩⟩,⟨⟨Z980,Z5015,Z980,Z980⟩,⟨(R u34 Z1830 34),Z5705,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u118 Z2776 118),Z6735,(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3641,Z7492,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3733,Z7551,(R (R Z87 u74 74) u98 98)⟩,⟨Z1021,Z5068,Z1021,Z1021⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),Z5752,(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨(R u55 (R Z2810 u51 51) 55),Z6784,(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩⟩,⟨⟨Z303,Z3881,Z303,Z303⟩,⟨(R u96 Z1241 96),Z5203,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2168,Z6018,Z2168,Z2168⟩,⟨Z3075,Z6945,Z3075,Z3075⟩⟩,⟨⟨(R u10 Z569 10),Z4501,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨(R u96 Z1456 96),Z5369,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2348,(R Z6288 u75 75),Z2348,Z2348⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7098,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z775 u75 75),Z4865,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1645 96),Z5593,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z6530 u89 89),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3465,(R Z7381 u75 75),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z173,Z3794,Z7604,Z173⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5104,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u101 Z2018 101),Z5825,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨Z2959,Z6817,Z2959,Z2959⟩⟩,⟨⟨Z344,Z4057,Z344,Z344⟩,⟨Z1322,Z5251,Z1322,Z1322⟩,⟨Z2218,Z6066,Z2218,Z2218⟩,⟨Z3109,(R Z6983 u89 89),Z3109,Z3109⟩⟩,⟨⟨Z633,Z4709,Z633,Z633⟩,⟨(R u32 Z1520 32),Z5405,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2388 112),Z6342,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3333,Z7144,Z3333,Z3333⟩⟩,⟨⟨(R Z905 u50 50),Z4924,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),Z5651,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨Z2647,Z6646,Z2647,Z2647⟩,⟨Z3531,(R Z7412 u89 89),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z193,Z3831,(R Z7715 u89 89),Z193⟩,⟨(R u85 Z1129 85),Z5133,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u112 Z2073 112),Z5860,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2997,Z6872,Z2997,Z2997⟩⟩,⟨⟨Z375,Z4177,Z375,Z375⟩,⟨Z1373,Z5287,Z1373,Z1373⟩,⟨(R u48 Z2259 48),Z6120,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3152 u117 117),Z7025,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R Z666 u69 69),Z4772,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1558 96),Z5525,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2433 112),Z6390,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3392,(R Z7301 u75 75),Z3392,Z3392⟩⟩,⟨⟨Z936,Z4979,Z936,Z936⟩,⟨Z1809,Z5686,Z1809,Z1809⟩,⟨Z2674,Z6716,Z2674,Z2674⟩,⟨Z3614,Z7459,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3863,Z7795,(R Z270 u2 2)⟩,⟨Z1191,Z5160,Z1191,Z1191⟩,⟨Z2125,Z5954,Z2125,Z2125⟩,⟨Z3034,(R Z6919 u75 75),Z3034,Z3034⟩⟩,⟨⟨(R u10 Z475 10),Z4301,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1413,Z5335,Z1413,Z1413⟩,⟨(R Z2316 u37 37),(R Z6236 u75 75),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3211,(R Z7071 u89 89),Z3211,Z3211⟩⟩,⟨⟨(R Z723 u74 74),Z4831,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1601 96),Z5565,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2477 112),Z6438,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3433,(R Z7329 u75 75),Z3433,Z3433⟩⟩,⟨⟨(R Z985 u81 81),Z5035,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1843,Z5713,Z1843,Z1843⟩,⟨(R u118 Z2780 118),Z6742,(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3647,Z7499,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3760,Z7565,(R u65 Z126 65)⟩,⟨Z1027,Z5072,Z1027,Z1027⟩,⟨(R u101 Z1954 101),Z5767,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R u118 Z2878 118),Z6792,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z310,Z3981,Z310,Z310⟩,⟨(R u96 Z1247 96),Z5227,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2186 u74 74) u98 98),Z6026,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z3081,Z6952,Z3081,Z3081⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4561,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨Z1466,Z5376,Z1466,Z1466⟩,⟨(R u48 Z2352 48),Z6296,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3318,Z7105,Z3318,Z3318⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4888,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1649 96),Z5615,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6578,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3495,(R Z7387 u75 75),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z180,Z3818,Z7617,Z180⟩,⟨Z1095,Z5115,Z1095,Z1095⟩,⟨(R u48 Z2044 48),Z5833,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6836 u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z348 u69 69),Z4085,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1348,Z5257,Z1348,Z1348⟩,⟨Z2229,Z6090,Z2229,Z2229⟩,⟨Z3119,(R Z6990 u89 89),Z3119,Z3119⟩⟩,⟨⟨(R Z640 u9 9),Z4738,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1530 32),Z5414,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2404 48),Z6350,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3351,Z7157,Z3351,Z3351⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z4930,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨Z1765,Z5659,Z1765,Z1765⟩,⟨(R (R Z2651 u50 50) u51 51),Z6664,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3553,Z7420,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z247,Z3848,(R Z7721 u89 89),Z247⟩,⟨(R u118 Z1139 118),Z5139,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2084,Z5868,Z2084,Z2084⟩,⟨Z3006,(R Z6885 u75 75),Z3006,Z3006⟩⟩,⟨⟨Z380,Z4205,Z380,Z380⟩,⟨Z1377,Z5293,Z1377,Z1377⟩,⟨(R u112 Z2273 112),Z6136,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3157 u117 117),Z7036,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z671,Z4779,Z671,Z671⟩,⟨Z1572,Z5530,Z1572,Z1572⟩,⟨(R u112 Z2437 112),Z6398,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3397,(R Z7307 u75 75),Z3397,Z3397⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4992,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R Z1814 u97 97),Z5694,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2678,Z6722,Z2678,Z2678⟩,⟨Z3618,Z7472,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z289,Z3869,Z7822,Z289⟩,⟨(R u32 Z1210 32),Z5175,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2133 u97 97),(R Z5968 u75 75),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3043,(R Z6926 u75 75),Z3043,Z3043⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z4365,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u32 Z1425 32),Z5339,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u101 Z2329 101),(R Z6244 u75 75),(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3234,Z7079,Z3234,Z3234⟩⟩,⟨⟨Z737,Z4840,Z737,Z737⟩,⟨(R u96 Z1606 96),Z5570,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2481 112),Z6446,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3441,(R (R Z7346 u75 75) u89 89),Z3441,Z3441⟩⟩,⟨⟨Z990,Z5055,Z990,Z990⟩,⟨Z1854,Z5729,Z1854,Z1854⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z6764 u75 75),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,⟨Z3660,(R Z7516 u89 89),Z3660,Z3660⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3697,Z7533,(R u65 Z19 65)⟩,⟨Z1005,Z5061,Z1005,Z1005⟩,⟨(R Z1868 u98 98),Z5743,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u55 Z2795 55),(R Z6772 u75 75),(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨(R Z294 u69 69),Z3874,Z7852,(R Z294 u69 69)⟩,⟨(R u32 Z1219 32),Z5186,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u34 (R u10 Z2145 10) 34),(R Z5986 u89 89),(R u34 (R u10 Z2145 10) 34),(R u34 (R u10 Z2145 10) 34)⟩,⟨Z3048,Z6933,Z3048,Z3048⟩⟩,⟨⟨Z531,Z4437,Z531,Z531⟩,⟨(R u96 Z1440 96),Z5357,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u101 Z2335 101),(R Z6266 u75 75),(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨(R Z3262 u119 119),Z7086,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z742,Z4857,Z742,Z742⟩,⟨(R u32 Z1629 32),Z5581,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2487 112),(R Z6508 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3452,(R Z7363 u75 75),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z158,Z3765,(R Z7585 u89 89),Z158⟩,⟨Z1036,Z5081,Z1036,Z1036⟩,⟨Z1977,Z5784,Z1977,Z1977⟩,⟨(R u113 Z2927 113),Z6803,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z323 u3 3),Z4013,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5236,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2202,Z6048,Z2202,Z2202⟩,⟨Z3099,(R Z6960 u89 89),Z3099,Z3099⟩⟩,⟨⟨Z620,Z4633,Z620,Z620⟩,⟨(R u85 Z1500 85),Z5394,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2375 112),Z6314,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3323,(R Z7125 u89 89),Z3323,Z3323⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4908,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1654 96),Z5635,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2615 113),Z6596,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3505,(R Z7400 u89 89),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z186,Z3824,Z7632,Z186⟩,⟨(R (R Z1120 u21 21) u54 54),Z5120,(R (R Z1120 u21 21) u54 54),(R (R Z1120 u21 21) u54 54)⟩,⟨(R u112 Z2058 112),Z5848,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2988,Z6853,Z2988,Z2988⟩⟩,⟨⟨Z354,Z4117,Z354,Z354⟩,⟨(R (R Z1357 u74 74) u89 89),Z5266,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R Z2239 u75 75),(R Z6106 u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R Z3130 u57 57),Z7007,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z651,Z4753,Z651,Z651⟩,⟨(R u32 Z1535 32),Z5505,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2409 48),(R Z6360 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3372,Z7171,Z3372,Z3372⟩⟩,⟨⟨Z925,Z4942,Z925,Z925⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5668,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2663,Z6702,Z2663,Z2663⟩,⟨Z3572,(R Z7438 u89 89),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z257,Z3855,Z7776,Z257⟩,⟨(R u55 Z1167 55),Z5146,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2110,Z5875,Z2110,Z2110⟩,⟨(R (R Z3023 u51 51) u57 57),Z6894,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z403,Z4241,Z403,Z403⟩,⟨Z1404,Z5306,Z1404,Z1404⟩,⟨(R u112 Z2281 112),Z6158,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3182 u54 54),(R Z7059 u75 75),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z695,Z4792,Z695,Z695⟩,⟨(R u32 Z1577 32),Z5548,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2468 48),(R Z6408 u89 89),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3420,(R Z7317 u75 75),Z3420,Z3420⟩⟩,⟨⟨Z971,Z5007,Z971,Z971⟩,⟨(R u34 Z1821 34),Z5702,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u118 Z2773 118),(R Z6732 u75 75),(R u118 Z2773 118),(R u118 Z2773 118)⟩,⟨Z3635,Z7487,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3704,Z7546,(R u65 Z62 65)⟩,⟨Z1017,Z5065,Z1017,Z1017⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z5747,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨(R u55 Z2802 55),(R Z6778 u75 75),(R u55 Z2802 55),(R u55 Z2802 55)⟩⟩,⟨⟨(R Z298 u69 69),Z3878,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1235 96),Z5196,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u34 (R u10 Z2154 10) 34),Z6004,(R u34 (R u10 Z2154 10) 34),(R u34 (R u10 Z2154 10) 34)⟩,⟨Z3052,Z6940,Z3052,Z3052⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4481,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1450 96),Z5363,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2340,(R Z6282 u75 75),Z2340,Z2340⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7093,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z772 u75 75),Z4861,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u32 Z1642 32),Z5586,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2508 113),(R Z6524 u89 89),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3458,(R Z7369 u75 75),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3773,Z7599,(R (R Z163 u2 2) u3 3)⟩,⟨Z1040,Z5095,Z1040,Z1040⟩,⟨(R u101 Z2007 101),Z5816,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨(R Z2942 u89 89),Z6811,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z334,Z4037,Z334,Z334⟩,⟨Z1316,Z5242,Z1316,Z1316⟩,⟨Z2209,(R Z6058 u89 89),Z2209,Z2209⟩,⟨Z3105,Z6968,Z3105,Z3105⟩⟩,⟨⟨Z627,Z4681,Z627,Z627⟩,⟨(R u85 Z1512 85),Z5400,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2385 112),Z6326,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3327,Z7139,Z3327,Z3327⟩⟩,⟨⟨Z883,Z4915,Z883,Z883⟩,⟨(R u96 Z1658 96),Z5648,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2628,Z6632,Z2628,Z2628⟩,⟨Z3515,Z7408,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z190,Z3828,(R Z7703 u89 89),Z190⟩,⟨(R u85 Z1126 85),Z5127,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u112 Z2067 112),Z5856,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2994,Z6867,Z2994,Z2994⟩⟩,⟨⟨Z365,Z4141,Z365,Z365⟩,⟨Z1364,Z5272,Z1364,Z1364⟩,⟨(R u48 Z2253 48),Z6114,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3141,Z7020,Z3141,Z3141⟩⟩,⟨⟨Z660,Z4758,Z660,Z660⟩,⟨(R u96 Z1549 96),Z5519,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2430 112),Z6376,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3384,(R (R Z7296 u75 75) u89 89),Z3384,Z3384⟩⟩,⟨⟨(R Z932 u81 81),Z4956,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1799,Z5683,Z1799,Z1799⟩,⟨Z2671,Z6712,Z2671,Z2671⟩,⟨Z3593,Z7454,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z267,Z3860,Z7784,Z267⟩,⟨(R u85 Z1185 85),Z5152,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2116,Z5918,Z2116,Z2116⟩,⟨Z3030,Z6900,Z3030,Z3030⟩⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u89 89),Z4269,(R (R (R Z455 u74 74) u75 75) u89 89),(R (R (R Z455 u74 74) u75 75) u89 89)⟩,⟨(R (R Z1410 u75 75) u89 89),Z5330,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2292,Z6166,Z2292,Z2292⟩,⟨(R u118 Z3201 118),(R Z7067 u75 75),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R Z719 u74 74),Z4819,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u32 Z1582 32),Z5562,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2474 112),Z6424,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3428,(R Z7323 u75 75),Z3428,Z3428⟩⟩,⟨⟨Z981,Z5016,Z981,Z981⟩,⟨(R u34 Z1832 34),Z5706,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u118 Z2777 118),(R Z6737 u89 89),(R u118 Z2777 118),(R u118 Z2777 118)⟩,⟨Z3642,Z7494,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3756,Z7554,(R u65 Z115 65)⟩,⟨Z1023,Z5069,Z1023,Z1023⟩,⟨Z1924,Z5764,Z1924,Z1924⟩,⟨(R u55 (R Z2813 u51 51) 55),Z6786,(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩⟩,⟨⟨Z304,Z3886,Z304,Z304⟩,⟨(R u96 Z1242 96),Z5211,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2183 u98 98),Z6020,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3077,Z6946,Z3077,Z3077⟩⟩,⟨⟨Z590,Z4509,Z590,Z590⟩,⟨(R u96 Z1457 96),Z5370,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2349 48),(R Z6290 u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7100,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z777,Z4866,Z777,Z777⟩,⟨(R u96 Z1646 96),Z5597,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2550 113),(R Z6532 u89 89),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3488,(R Z7382 u75 75),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z174,Z3797,Z7612,Z174⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5105,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z2028 u119 119),Z5826,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2962,(R Z6830 u89 89),Z2962,Z2962⟩⟩,⟨⟨Z345,Z4061,Z345,Z345⟩,⟨(R u10 Z1324 10),Z5252,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2223,Z6074,Z2223,Z2223⟩,⟨Z3113,(R Z6985 u89 89),Z3113,Z3113⟩⟩,⟨⟨Z634,Z4717,Z634,Z634⟩,⟨(R u32 Z1521 32),Z5407,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2389 112),Z6344,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3335,Z7152,Z3335,Z3335⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4925,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z5652,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨Z2648,Z6648,Z2648,Z2648⟩,⟨Z3533,Z7414,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3832,(R Z7716 u89 89),(R u1 Z195 1)⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5134,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u112 Z2074 112),Z5861,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2998,Z6873,Z2998,Z2998⟩⟩,⟨⟨Z377,Z4181,Z377,Z377⟩,⟨Z1374,Z5288,Z1374,Z1374⟩,⟨(R u48 Z2260 48),(R Z6126 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3153 u117 117),Z7026,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z668 u69 69),Z4773,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1559 96),Z5526,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2434 112),Z6392,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3393,(R Z7304 u75 75),Z3393,Z3393⟩⟩,⟨⟨Z941,Z4981,Z941,Z941⟩,⟨Z1810,Z5687,Z1810,Z1810⟩,⟨Z2675,Z6717,Z2675,Z2675⟩,⟨Z3615,Z7460,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3864,Z7796,(R Z272 u2 2)⟩,⟨(R Z1199 u119 119),Z5167,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2128,Z5958,Z2128,Z2128⟩,⟨Z3035,(R (R Z6921 u75 75) u89 89),Z3035,Z3035⟩⟩,⟨⟨(R u10 Z478 10),Z4337,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u32 Z1414 32),Z5336,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u101 Z2326 101),(R Z6238 u75 75),(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨(R u55 Z3222 55),Z7073,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z724,Z4834,Z724,Z724⟩,⟨(R u96 Z1602 96),Z5567,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2478 112),Z6440,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3434,(R Z7330 u75 75),Z3434,Z3434⟩⟩,⟨⟨(R Z986 u81 81),Z5036,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1850,Z5714,Z1850,Z1850⟩,⟨(R u118 (R Z2781 u117 117) 118),Z6745,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,⟨Z3649,Z7500,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3761,Z7566,(R u65 Z127 65)⟩,⟨Z1028,Z5075,Z1028,Z1028⟩,⟨(R u118 (R u101 Z1958 101) 118),Z5770,(R u118 (R u101 Z1958 101) 118),(R u118 (R u101 Z1958 101) 118)⟩,⟨(R u118 Z2879 118),Z6793,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z314,Z3985,Z314,Z314⟩,⟨Z1255,Z5228,Z1255,Z1255⟩,⟨(R (R Z2187 u74 74) u98 98),Z6030,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z3082,Z6953,Z3082,Z3082⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4577,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨Z1482,Z5377,Z1482,Z1482⟩,⟨(R u48 Z2360 48),Z6298,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3319,Z7106,Z3319,Z3319⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4900,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1650 96),Z5618,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2557 113),Z6580,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3496,(R Z7395 u75 75),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z181,Z3820,Z7620,Z181⟩,⟨Z1107,Z5116,Z1107,Z1107⟩,⟨(R u48 Z2045 48),Z5834,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2978,(R Z6837 u89 89),Z2978,Z2978⟩⟩,⟨⟨(R Z349 u69 69),Z4089,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1351,Z5261,Z1351,Z1351⟩,⟨Z2232,Z6092,Z2232,Z2232⟩,⟨Z3120,(R Z6991 u89 89),Z3120,Z3120⟩⟩,⟨⟨(R Z643 u9 9),Z4741,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1531 32),Z5416,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2405 48),Z6352,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3352,Z7160,Z3352,Z3352⟩⟩,⟨⟨Z920,Z4931,Z920,Z920⟩,⟨Z1770,Z5660,Z1770,Z1770⟩,⟨(R (R Z2652 u50 50) u51 51),Z6666,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3555,Z7421,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z249,Z3849,(R Z7722 u89 89),Z249⟩,⟨(R u118 Z1140 118),Z5141,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5869,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3009,Z6887,Z3009,Z3009⟩⟩,⟨⟨Z385,Z4217,Z385,Z385⟩,⟨Z1379,Z5298,Z1379,Z1379⟩,⟨(R u112 Z2274 112),Z6142,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3158,(R Z7053 u75 75),Z3158,Z3158⟩⟩,⟨⟨(R u10 Z676 10),Z4783,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u32 Z1573 32),Z5537,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2456 48),Z6400,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3399,(R (R Z7309 u75 75) u89 89),Z3399,Z3399⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4995,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R Z1815 u97 97),Z5696,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2679,Z6724,Z2679,Z2679⟩,⟨Z3619,Z7473,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z290,Z3870,Z7830,Z290⟩,⟨(R u32 Z1212 32),Z5178,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2134 u97 97),Z5970,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3044,(R Z6929 u75 75),Z3044,Z3044⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z4369,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u32 Z1426 32),Z5345,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u101 Z2330 101),(R (R Z6250 u75 75) u89 89),(R u101 Z2330 101),(R u101 Z2330 101)⟩,⟨(R Z3258 u119 119),Z7080,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z738,Z4842,Z738,Z738⟩,⟨(R u96 Z1607 96),Z5571,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2482 112),Z6448,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3443,(R (R Z7347 u75 75) u89 89),Z3443,Z3443⟩⟩,⟨⟨Z992,Z5056,Z992,Z992⟩,⟨Z1864,Z5733,Z1864,Z1864⟩,⟨(R u118 (R Z2785 u117 117) 118),(R Z6765 u75 75),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,⟨Z3672,(R Z7519 u89 89),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3699,Z7536,(R u65 Z21 65)⟩,⟨Z1010,Z5062,Z1010,Z1010⟩,⟨Z1869,Z5744,Z1869,Z1869⟩,⟨(R u55 Z2796 55),(R Z6773 u75 75),(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨(R Z295 u69 69),Z3875,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u32 Z1221 32),Z5189,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u10 Z2146 10),Z5994,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨Z3049,(R Z6935 u89 89),Z3049,Z3049⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4445,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),Z5359,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u101 Z2336 101),(R Z6268 u75 75),(R u101 Z2336 101),(R u101 Z2336 101)⟩,⟨Z3264,Z7088,Z3264,Z3264⟩⟩,⟨⟨Z748,Z4858,Z748,Z748⟩,⟨(R u32 Z1632 32),Z5583,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u49 Z2501 49),(R Z6510 u89 89),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3454,(R Z7364 u75 75),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z159,Z3767,(R Z7586 u89 89),Z159⟩,⟨Z1037,Z5083,Z1037,Z1037⟩,⟨(R u55 Z1996 55),Z5785,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u113 Z2930 113),Z6804,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z326 u3 3),Z4017,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1307,Z5237,Z1307,Z1307⟩,⟨Z2203,Z6050,Z2203,Z2203⟩,⟨Z3101,Z6962,Z3101,Z3101⟩⟩,⟨⟨Z621,Z4637,Z621,Z621⟩,⟨(R u85 Z1501 85),Z5395,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2376 112),Z6316,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3324,(R Z7126 u89 89),Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4909,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1655 96),Z5637,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2616 113),Z6598,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3506,Z7402,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z187,Z3825,(R Z7698 u89 89),Z187⟩,⟨(R u85 Z1122 85),Z5122,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u112 Z2061 112),Z5849,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2991,Z6855,Z2991,Z2991⟩⟩,⟨⟨Z356,Z4121,Z356,Z356⟩,⟨(R (R Z1358 u74 74) u89 89),Z5267,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R Z2240 u75 75),(R Z6108 u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R Z3131 u57 57),Z7008,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z654,Z4755,Z654,Z654⟩,⟨(R u96 Z1546 96),Z5508,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2411 48),Z6366,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3375,Z7172,Z3375,Z3375⟩⟩,⟨⟨Z927,Z4945,Z927,Z927⟩,⟨Z1796,Z5669,Z1796,Z1796⟩,⟨Z2664,Z6704,Z2664,Z2664⟩,⟨Z3577,(R Z7441 u89 89),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z261,Z3856,Z7779,Z261⟩,⟨(R Z1169 u21 21),Z5147,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2112,Z5879,Z2112,Z2112⟩,⟨(R (R Z3025 u51 51) u57 57),Z6895,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z404,Z4245,Z404,Z404⟩,⟨(R (R Z1407 u75 75) u89 89),Z5309,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u112 Z2285 112),Z6160,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3184 u54 54),(R Z7062 u75 75),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z705,Z4806,Z705,Z705⟩,⟨(R u32 Z1578 32),Z5550,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2471 48),Z6414,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3424,(R Z7318 u75 75),Z3424,Z3424⟩⟩,⟨⟨Z972,Z5012,Z972,Z972⟩,⟨(R u34 Z1822 34),Z5703,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u118 Z2774 118),Z6733,(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3637,Z7488,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3706,Z7549,(R u65 Z64 65)⟩,⟨Z1018,Z5066,Z1018,Z1018⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z5748,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨(R u55 Z2807 55),Z6779,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z300,Z3879,Z300,Z300⟩,⟨(R u96 Z1236 96),Z5198,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u34 (R u10 Z2156 10) 34),Z6006,(R u34 (R u10 Z2156 10) 34),(R u34 (R u10 Z2156 10) 34)⟩,⟨Z3054,Z6943,Z3054,Z3054⟩⟩,⟨⟨Z565,Z4489,Z565,Z565⟩,⟨(R u96 Z1451 96),Z5365,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u101 Z2341 101),(R Z6284 u75 75),(R u101 Z2341 101),(R u101 Z2341 101)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7094,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z773 u75 75),Z4862,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1643 96),Z5591,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2512 113),(R Z6526 u89 89),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3460,(R Z7377 u75 75),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3774,Z7602,(R (R Z164 u2 2) u3 3)⟩,⟨Z1041,Z5097,Z1041,Z1041⟩,⟨(R u101 Z2014 101),Z5820,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z2946,Z6812,Z2946,Z2946⟩⟩,⟨⟨Z335,Z4041,Z335,Z335⟩,⟨(R u10 Z1317 10),Z5247,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨Z2212,(R Z6059 u89 89),Z2212,Z2212⟩,⟨Z3107,Z6969,Z3107,Z3107⟩⟩,⟨⟨Z628,Z4685,Z628,Z628⟩,⟨(R Z1515 u89 89),Z5401,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2386 112),Z6328,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3328,Z7142,Z3328,Z3328⟩⟩,⟨⟨Z894,Z4916,Z894,Z894⟩,⟨(R u34 Z1723 34),Z5649,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨Z2645,Z6642,Z2645,Z2645⟩,⟨Z3528,Z7409,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z191,Z3829,(R Z7704 u89 89),Z191⟩,⟨(R u85 Z1127 85),Z5128,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u112 Z2070 112),Z5857,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2995,Z6868,Z2995,Z2995⟩⟩,⟨⟨Z372,Z4149,Z372,Z372⟩,⟨Z1368,Z5280,Z1368,Z1368⟩,⟨(R u48 Z2254 48),Z6116,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3143,Z7021,Z3143,Z3143⟩⟩,⟨⟨Z663,Z4761,Z663,Z663⟩,⟨(R u96 Z1556 96),Z5520,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2431 112),Z6378,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3385,(R Z7298 u75 75),Z3385,Z3385⟩⟩,⟨⟨(R Z933 u81 81),Z4969,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1800,Z5684,Z1800,Z1800⟩,⟨Z2672,Z6713,Z2672,Z2672⟩,⟨Z3595,Z7455,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3861,Z7785,(R Z268 u2 2)⟩,⟨(R u85 Z1186 85),Z5156,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2121,Z5943,Z2121,Z2121⟩,⟨Z3031,(R Z6917 u75 75),Z3031,Z3031⟩⟩,⟨⟨(R u10 Z471 10),Z4285,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R Z1411 u75 75),Z5332,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2295,Z6168,Z2295,Z2295⟩,⟨(R u118 Z3202 118),Z7068,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R Z720 u74 74),Z4822,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1599 96),Z5563,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2475 112),Z6426,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3430,(R Z7325 u75 75),Z3430,Z3430⟩⟩,⟨⟨(R Z983 u81 81),Z5022,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u34 Z1833 34),Z5707,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u118 Z2778 118),Z6739,(R u118 Z2778 118),(R u118 Z2778 118)⟩,⟨Z3644,Z7495,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3758,Z7555,(R u65 Z117 65)⟩,⟨Z1024,Z5070,Z1024,Z1024⟩,⟨(R (R Z1948 u37 37) u54 54),Z5765,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨Z2840,Z6787,Z2840,Z2840⟩⟩,⟨⟨Z308,Z3973,Z308,Z308⟩,⟨(R u96 Z1244 96),Z5217,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2184 u74 74) u98 98),Z6022,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3078,(R Z6948 u89 89),Z3078,Z3078⟩⟩,⟨⟨Z611,Z4529,Z611,Z611⟩,⟨(R u96 Z1458 96),Z5372,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2350 48),(R Z6292 u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7101,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4877,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1647 96),Z5603,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2552 113),Z6574,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3489,(R Z7385 u75 75),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z177,Z3799,Z7615,Z177⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5107,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2039 48),Z5827,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2965,(R Z6832 u89 89),Z2965,Z2965⟩⟩,⟨⟨Z346,Z4065,Z346,Z346⟩,⟨Z1325,Z5253,Z1325,Z1325⟩,⟨Z2226,Z6076,Z2226,Z2226⟩,⟨Z3114,(R Z6986 u89 89),Z3114,Z3114⟩⟩,⟨⟨Z638,Z4725,Z638,Z638⟩,⟨(R u32 Z1522 32),Z5408,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2390 112),Z6346,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3337,Z7155,Z3337,Z3337⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4926,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z5657,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6650,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3534,Z7416,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3842,(R Z7717 u89 89),(R u1 Z199 1)⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5137,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u112 Z2076 112),Z5862,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2999,Z6882,Z2999,Z2999⟩⟩,⟨⟨Z378,Z4185,Z378,Z378⟩,⟨Z1375,Z5291,Z1375,Z1375⟩,⟨(R u48 Z2261 48),(R Z6128 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3155 u117 117),Z7034,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z669 u69 69),Z4774,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1560 96),Z5527,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2435 112),Z6394,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3394,(R Z7305 u75 75),Z3394,Z3394⟩⟩,⟨⟨(R Z958 u51 51),Z4984,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R Z1812 u97 97),Z5689,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2676,Z6718,Z2676,Z2676⟩,⟨Z3616,Z7468,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z285,Z3866,Z7820,Z285⟩,⟨(R u32 Z1203 32),Z5171,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2130 u97 97),Z5960,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3041,(R Z6923 u75 75),Z3041,Z3041⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z4345,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u32 Z1419 32),Z5337,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2327,(R Z6240 u75 75),Z2327,Z2327⟩,⟨Z3223,Z7075,Z3223,Z3223⟩⟩,⟨⟨Z735,Z4837,Z735,Z735⟩,⟨(R u96 Z1603 96),Z5568,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2479 112),Z6442,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3436,(R Z7331 u75 75),Z3436,Z3436⟩⟩,⟨⟨(R Z988 u81 81),Z5046,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1852,Z5720,Z1852,Z1852⟩,⟨(R u118 (R Z2782 u117 117) 118),Z6746,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,⟨Z3651,(R Z7513 u89 89),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3762,(R Z7579 u89 89),(R u65 Z130 65)⟩,⟨Z1029,Z5076,Z1029,Z1029⟩,⟨(R u101 Z1959 101),Z5775,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨(R Z2891 u119 119),(R Z6795 u89 89),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z315,Z3997,Z315,Z315⟩,⟨(R Z1275 u9 9),Z5230,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R (R Z2188 u74 74) u98 98),(R Z6038 u75 75),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3086,Z6956,Z3086,Z3086⟩⟩,⟨⟨(R Z616 u75 75),Z4585,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨Z1485,Z5378,Z1485,Z1485⟩,⟨(R u48 Z2362 48),Z6300,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3320,(R Z7119 u89 89),Z3320,Z3320⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4903,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1651 96),Z5628,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2603 113),Z6590,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3498,(R Z7396 u75 75),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z182,Z3821,Z7622,Z182⟩,⟨(R Z1116 u21 21),Z5117,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u48 Z2047 48),Z5836,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2979,(R Z6838 u89 89),Z2979,Z2979⟩⟩,⟨⟨(R Z350 u69 69),Z4093,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5263,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2236,Z6094,Z2236,Z2236⟩,⟨Z3121,Z7002,Z3121,Z3121⟩⟩,⟨⟨(R Z644 u9 9),Z4744,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1532 32),Z5417,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2406 48),(R Z6357 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3355,Z7161,Z3355,Z3355⟩⟩,⟨⟨Z921,Z4932,Z921,Z921⟩,⟨(R (R Z1787 u3 3) u33 33),Z5661,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2659,Z6668,Z2659,Z2659⟩,⟨Z3559,Z7422,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z251,Z3850,(R Z7730 u89 89),Z251⟩,⟨Z1148,Z5143,Z1148,Z1148⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5870,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3018,Z6888,Z3018,Z3018⟩⟩,⟨⟨Z386,Z4221,Z386,Z386⟩,⟨Z1380,Z5303,Z1380,Z1380⟩,⟨(R u112 Z2275 112),Z6144,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3179 u54 54),(R Z7054 u75 75),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R u10 Z677 10),Z4785,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u32 Z1574 32),Z5543,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2457 48),(R Z6405 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3412,(R Z7311 u75 75),Z3412,Z3412⟩⟩,⟨⟨Z967,Z4996,Z967,Z967⟩,⟨(R Z1817 u97 97),Z5697,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2680,Z6728,Z2680,Z2680⟩,⟨Z3620,Z7476,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z291,Z3871,Z7831,Z291⟩,⟨(R u32 Z1215 32),Z5183,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2135 u97 97),Z5974,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3045,(R Z6930 u75 75),Z3045,Z3045⟩⟩,⟨⟨Z518,Z4389,Z518,Z518⟩,⟨(R u32 Z1430 32),Z5348,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u101 Z2332 101),(R (R Z6252 u75 75) u89 89),(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨(R Z3259 u119 119),Z7081,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z739,Z4843,Z739,Z739⟩,⟨(R u96 Z1608 96),Z5573,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2483 112),(R Z6498 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3445,(R (R Z7350 u75 75) u89 89),Z3445,Z3445⟩⟩,⟨⟨Z993,Z5057,Z993,Z993⟩,⟨(R Z1865 u98 98),Z5738,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u55 Z2789 55),(R Z6766 u75 75),(R u55 Z2789 55),(R u55 Z2789 55)⟩,⟨Z3675,(R Z7520 u89 89),Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43996 ok43996)
