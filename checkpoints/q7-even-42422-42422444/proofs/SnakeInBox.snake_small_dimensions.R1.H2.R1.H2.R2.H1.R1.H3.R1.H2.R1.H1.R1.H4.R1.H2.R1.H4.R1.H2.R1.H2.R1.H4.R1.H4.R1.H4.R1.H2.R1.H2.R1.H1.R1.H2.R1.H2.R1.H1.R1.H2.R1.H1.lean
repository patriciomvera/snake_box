import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s41210 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 3309861) (lf 747678904554274836) (lf 1155209)) (node (lf 59926403964965) (lf 8043618169236979400728) (lf 59926403964965) (lf 59926403964965)) (node (lf 13826097355) (lf 8855274920576303972398) (lf 13826097355) (lf 13826097355)) (node (lf 16577781959) (lf 1157559254183215118) (lf 16577781959) (lf 16577781959))) (node (node (lf 82209907429036952849072140) (lf 3391829) (lf 14093533206) (lf 82209907429036952849072140)) (node (lf 11879686289) (lf 9371783744745506291740) (lf 11879686289) (lf 11879686289)) (node (lf 16174948557) (lf 7822347328837284118582) (lf 16174948557) (lf 16174948557)) (node (lf 132507057856689) (lf 1157560355171254308) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 50031738740763) (lf 3539321) (lf 134151425392676) (lf 50031738740763)) (node (lf 67624193450011) (lf 9298059819944828796958) (lf 67624193450011) (lf 67624193450011)) (node (lf 1108007568553951430) (lf 8855365009061525962828) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2039929) (lf 1157559258746617938) (lf 2039929) (lf 2039929))) (node (node (lf 125905692598437) (lf 8855337954478412857360) (lf 9224317901636362715206) (lf 125905692598437)) (node (lf 1564857) (lf 9371864816135868874792) (lf 1564857) (lf 1564857)) (node (lf 14832804045) (lf 725164211529007112) (lf 14832804045) (lf 14832804045)) (node (lf 140204578693311) (lf 78074720927756) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 13490069641) (lf 3309867) (lf 6125057704176870785044) (lf 13490069641)) (node (lf 130304007577765) (lf 9371900836136794882072) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871693) (lf 8855364992568851546158) (lf 130305886871693) (lf 130305886871693)) (node (lf 128108474212521) (lf 1157554856539291668) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1946361877) (lf 3473761) (lf 7748371185964799000602) (lf 1946361877)) (node (lf 846777897163456660) (lf 9150539909450900865052) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 119861130461395) (lf 9372080996614564446262) (lf 119861130461395) (lf 119861130461395)) (node (lf 66528306159669) (lf 1157562554328760358) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 51129237069837) (lf 3441023) (lf 135251071254566) (lf 51129237069837)) (node (lf 4094124085) (lf 8043744273325080887326) (lf 4094124085) (lf 4094124085)) (node (lf 14564368585) (lf 8043744299713359953998) (lf 14564368585) (lf 14564368585)) (node (lf 9445854497302006923448) (lf 6272523563778688778248) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 127005875364007) (lf 9298239956233342550032) (lf 127005875364007) (lf 127005875364007)) (node (lf 178126521466952) (lf 9371927866530652176424) (lf 178126521466952) (lf 178126521466952)) (node (lf 8523603999) (lf 1107974028146950152) (lf 8523603999) (lf 8523603999)) (node (lf 3252619) (lf 90169349013516) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1207006484530167821) (lf 3473723) (lf 8560181044298291658772) (lf 1207006484530167821)) (node (lf 3154468879) (lf 7822131141761518780444) (lf 3154468879) (lf 3154468879)) (node (lf 6375989323) (lf 9150666020136072118318) (lf 6375989323) (lf 6375989323)) (node (lf 1639378441600868428) (lf 141300800765974) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 117110136348821) (lf 3178861) (lf 108861986488346) (lf 117110136348821)) (node (lf 135802102669479) (lf 6862963501421172195358) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330785941) (lf 9298140900131284402234) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104664330421) (lf 17248600134) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 34636696870935) (lf 6420169578360718196752) (lf 9224281857446180896810) (lf 34636696870935)) (node (lf 16980091061) (lf 7600842277067709333544) (lf 16980091061) (lf 16980091061)) (node (lf 138003542139083) (lf 9150666041026793046100) (lf 138003542139083) (lf 138003542139083)) (node (lf 13946306040905085960250) (lf 84671522357256) (lf 13946306040905085960250) (lf 13946306040905085960250))) (node (node (lf 97318121824421) (lf 6420178589958019465240) (lf 97318121824421) (lf 97318121824421)) (node (lf 117661570236615) (lf 8855274919476792344620) (lf 117661570236615) (lf 117661570236615)) (node (lf 729169) (lf 10805673996) (lf 729169) (lf 729169)) (node (lf 3326221) (lf 81373390077966) (lf 3326221) (lf 3326221)))) (node (node (node (lf 43433863667727) (lf 3211591) (lf 765702099425329174) (lf 43433863667727)) (node (lf 855780147877691534) (lf 7379481341585722294300) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 999912930287337614) (lf 8855364995867386429492) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1135039063399170220) (lf 1157536165243994138) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 84628054252200188107194376) (lf 3506545) (lf 9076843004048964386842) (lf 84628054252200188107194376)) (node (lf 3825541145) (lf 7379517371482252951582) (lf 3825541145) (lf 3825541145)) (node (lf 65426780905495) (lf 8855392028460266979400) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975031351) (lf 1157536168196784198) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 270367) (lf 6420223621556246741008) (lf 127557442535506) (lf 270367)) (node (lf 12819325103) (lf 9371765736944066543656) (lf 12819325103) (lf 12819325103)) (node (lf 9224362949183415074970) (lf 9372063014101892137072) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 139105067245805) (lf 9076563770976462258184) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8560118009301034123400) (lf 7527055291976643887128) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128106595147913) (lf 9150666019036560490540) (lf 128106595147913) (lf 128106595147913)) (node (lf 2105553) (lf 1157515273717448718) (lf 2105553) (lf 2105553)) (node (lf 3490073) (lf 7305658328797149446158) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1351821) (lf 3227943) (lf 909808493555531796) (lf 1351821)) (node (lf 59927477723173) (lf 8855337958876459368472) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436448843) (lf 7600959373956556062766) (lf 5436448843) (lf 5436448843)) (node (lf 1908841) (lf 141297176461332) (lf 1908841) (lf 1908841))) (node (node (lf 114908697059465) (lf 3359063) (lf 16509747222) (lf 114908697059465)) (node (lf 16174686353) (lf 8855337961075482624028) (lf 16174686353) (lf 16174686353)) (node (lf 16174948497) (lf 9298086854736732602422) (lf 16174948497) (lf 16174948497)) (node (lf 1153054011328954544) (lf 1157518573862993958) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 120409073885339) (lf 3277179) (lf 7748524313849688014884) (lf 120409073885339)) (node (lf 138001394393259) (lf 9298077834343338311710) (lf 138001394393259) (lf 138001394393259)) (node (lf 8120901719) (lf 9371900864724097204300) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445950812216) (lf 1099005863232700520) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12148121765) (lf 9298077826646756917264) (lf 12148121765) (lf 12148121765)) (node (lf 1548473) (lf 9150512894450206359592) (lf 1548473) (lf 1548473)) (node (lf 14832738461) (lf 1157518571849728008) (lf 14832738461) (lf 14832738461)) (node (lf 1153061709118423230) (lf 7305577262904345001996) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 110511187435657) (lf 3506477) (lf 8560036929110215540756) (lf 110511187435657)) (node (lf 6936768500368374268044) (lf 9298140881439586730008) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 990906280989769868) (lf 7896161322331974303790) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 136904835670185) (lf 90170758299670) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 5704687637) (lf 3162467) (lf 91269800181786) (lf 5704687637)) (node (lf 1098981675319459988) (lf 8855419025868775440412) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1744981) (lf 9150485882748046737466) (lf 1744981) (lf 1744981)) (node (lf 68727597867093) (lf 1157533967294447658) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 86322065875085) (lf 5829855753602429288464) (lf 8560235097389424853030) (lf 86322065875085)) (node (lf 4094074925) (lf 8855419026968287068190) (lf 4094074925) (lf 4094074925)) (node (lf 16711884953) (lf 9371909873022863589454) (lf 16711884953) (lf 16711884953)) (node (lf 69827377979483) (lf 8559928836122088685576) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 126456052383911) (lf 5829873772398985314328) (lf 126456052383911) (lf 126456052383911)) (node (lf 1630279) (lf 9298275998224501112872) (lf 1630279) (lf 1630279)) (node (lf 14967070879) (lf 725157614727577612) (lf 14967070879) (lf 14967070879)) (node (lf 3449251) (lf 93467883945996) (lf 3449251) (lf 3449251)))) (node (node (node (lf 95118293082253) (lf 3408193) (lf 9224263830953043476500) (lf 95118293082253)) (node (lf 97318524510375) (lf 9371657643955939688476) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912858300615) (lf 9372062977818008420398) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104396091621) (lf 141303082745878) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3691192343) (lf 3342701) (lf 129752707727386) (lf 3691192343)) (node (lf 135252682408119) (lf 9371720695450234617886) (lf 135252682408119) (lf 135252682408119)) (node (lf 1098999269854716114) (lf 9298276008120105762874) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1135043461982617780) (lf 14093533217) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 52231030431771) (lf 7895909104260166680592) (lf 115462009143366) (lf 52231030431771)) (node (lf 1564735) (lf 9150368779262130241576) (lf 1564735) (lf 1564735)) (node (lf 138003676356819) (lf 9372081013107238862932) (lf 138003676356819) (lf 138003676356819)) (node (lf 139654890217690) (lf 9076491713382424199176) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 97318121824393) (lf 7895918115857467949080) (lf 97318121824393) (lf 97318121824393)) (node (lf 1646665) (lf 8855337969871575646252) (lf 1646665) (lf 1646665)) (node (lf 1827037) (lf 1157536164304470028) (lf 1827037) (lf 1827037)) (node (lf 3293455) (lf 765690004797308942) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1216014783430770703) (lf 3342663) (lf 11140382742) (lf 1216014783430770703)) (node (lf 7583703087) (lf 8855220867485170778140) (lf 7583703087) (lf 7583703087)) (node (lf 7583965263) (lf 9150666023434607001652) (lf 7583965263) (lf 7583965263)) (node (lf 7583948847) (lf 1157559254988521498) (lf 7583948847) (lf 7583948847))) (node (node (lf 972878685320454292) (lf 3277173) (lf 9076897047244492931098) (lf 972878685320454292)) (node (lf 12416639145) (lf 8043600158137004769310) (lf 12416639145) (lf 12416639145)) (node (lf 119311441748167) (lf 8855401035659521736776) (lf 119311441748167) (lf 119311441748167)) (node (lf 13798732086116386258998) (lf 1157559257941311558) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1319071) (lf 7379481334988652527632) (lf 137453047332946) (lf 1319071)) (node (lf 12819292319) (lf 8855274917277769089064) (lf 12819292319) (lf 12819292319)) (node (lf 8389369947) (lf 88520082333708) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513900345131196) (lf 127552476479496) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 163830319906859) (lf 8855220865286147522584) (lf 163830319906859) (lf 163830319906859)) (node (lf 1044949476249747592) (lf 7822230230848925761582) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1892581) (lf 1157518572252381198) (lf 1892581) (lf 1892581)) (node (lf 3440925) (lf 93468018163726) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 22541666230281) (lf 3408169) (lf 1107966880112623636) (lf 22541666230281)) (node (lf 97318390292645) (lf 9371864807339775852568) (lf 97318390292645) (lf 97318390292645)) (node (lf 59929625469003) (lf 9298059828740921819182) (lf 59929625469003) (lf 59929625469003)) (node (lf 66527500509225) (lf 10805739540) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7674638256168252833928) (lf 3359067) (lf 945866977925742614) (lf 7674638256168252833928)) (node (lf 64324987297813) (lf 9371864809538799108124) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167571) (lf 9298113876334496874550) (lf 5839167571) (lf 5839167571)) (node (lf 7852679251) (lf 1157533967026012198) (lf 7852679251) (lf 7852679251))) (node (node (lf 981886983952629915) (lf 3416479) (lf 93469628776486) (lf 981886983952629915)) (node (lf 138001528610971) (lf 8855364983772758523934) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973385241) (lf 9150666036628746534988) (lf 5973385241) (lf 5973385241)) (node (lf 136905775554777) (lf 1157559260491448428) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1368103) (lf 8855364976076177129488) (lf 1368103) (lf 1368103)) (node (lf 1515697) (lf 8855392010868080934952) (lf 1515697) (lf 1515697)) (node (lf 6376087631) (lf 1157533965012746248) (lf 6376087631) (lf 6376087631)) (node (lf 1056893) (lf 765688905285681164) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1155085) (lf 3424565) (lf 111060607123476) (lf 1155085)) (node (lf 8707709974640019669132) (lf 9372080980121890029592) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472298815628) (lf 9371900848231422787630) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 9150634525732254580904) (lf 93469293232150) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10537345173) (lf 3309923) (lf 9076545766473557393434) (lf 10537345173)) (node (lf 65424767508519) (lf 9298239962830412316700) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973385237) (lf 9298077849736501100602) (lf 5973385237) (lf 5973385237)) (node (lf 13724936103172250681396) (lf 1157552658992398378) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 121506572230797) (lf 7600743184681767469072) (lf 127554758180906) (lf 121506572230797)) (node (lf 8389107757) (lf 9298239963929923944478) (lf 8389107757) (lf 8389107757)) (node (lf 50033349713947) (lf 9372026966613175435342) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727731871803) (lf 81372987424776) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 31338833174565) (lf 7526974227183351070744) (lf 31338833174565) (lf 31338833174565)) (node (lf 179225630408775) (lf 7600842279266732589100) (lf 179225630408775) (lf 179225630408775)) (node (lf 17114587343) (lf 725164211797442572) (lf 17114587343) (lf 17114587343)) (node (lf 3383707) (lf 127552744914956) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13758603405) (lf 3522881) (lf 747682203089190934) (lf 13758603405)) (node (lf 96218744414351) (lf 7379454319987958022172) (lf 96218744414351) (lf 96218744414351)) (node (lf 113813078204559) (lf 9371765743541136310324) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057627309) (lf 738678859909857306) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 47832447000599) (lf 3260783) (lf 7748524308352129875994) (lf 47832447000599)) (node (lf 1515577) (lf 7822203200455068467230) (lf 1515577) (lf 1515577)) (node (lf 1098999269653364884) (lf 9371864833728054919240) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69827109511283) (lf 15570108449) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 86441664369572614550765582) (lf 6198817656675055681552) (lf 135253218738246) (lf 86441664369572614550765582)) (node (lf 8523341883) (lf 7822230227550390878248) (lf 8523341883) (lf 8523341883)) (node (lf 138003407855819) (lf 9372062999808240975958) (lf 138003407855819) (lf 138003407855819)) (node (lf 139654822838458) (lf 6272640657369000624136) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 128104447402121) (lf 6420223625954293252120) (lf 128104447402121) (lf 128104447402121)) (node (lf 4899528713) (lf 9150503889449974857772) (lf 4899528713) (lf 4899528713)) (node (lf 1826977) (lf 1157554856002420748) (lf 1826977) (lf 1826977)) (node (lf 3440913) (lf 1044913185855029262) (lf 3440913) (lf 3440913)))) (node (node (node (lf 95668115996815) (lf 3162443) (lf 1125991174495322134) (lf 95668115996815)) (node (lf 3288670225) (lf 7600878299267658596380) (lf 3288670225) (lf 3288670225)) (node (lf 7583965257) (lf 9372080995515052818484) (lf 7583965257) (lf 7583965257)) (node (lf 201219084238894) (lf 1157518573728776228) (lf 201219084238894) (lf 201219084238894))) (node (node (lf 2080612379) (lf 3252619) (lf 93469494558756) (lf 2080612379)) (node (lf 16711622837) (lf 8855274911780210950174) (lf 16711622837) (lf 16711622837)) (node (lf 135804653068499) (lf 8855419050058031251528) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905775440087) (lf 1157552661139882058) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1351717) (lf 9297942718657935556624) (lf 137454523727976) (lf 1351717)) (node (lf 17114325151) (lf 7600959370658021179432) (lf 17114325151) (lf 17114325151)) (node (lf 6241820701) (lf 725156514947497992) (lf 6241820701) (lf 6241820701)) (node (lf 2089087) (lf 137448081276936) (lf 2089087) (lf 2089087))) (node (node (lf 102266259734699) (lf 7822230218754297856024) (lf 102266259734699) (lf 102266259734699)) (node (lf 1663051) (lf 7896026214343152943150) (lf 1663051) (lf 1663051)) (node (lf 15638241445) (lf 17248141326) (lf 15638241445) (lf 15638241445)) (node (lf 3359007) (lf 127552879132686) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1188972293469110281) (lf 3522857) (lf 8559982885914686996500) (lf 1188972293469110281)) (node (lf 130303739125925) (lf 9371873814539030609944) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323595) (lf 9298077843139431333934) (lf 130306155323595) (lf 130306155323595)) (node (lf 136905372803303) (lf 1157536164841340948) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 221207) (lf 3318163) (lf 1108013059601661974) (lf 221207)) (node (lf 93091568025198314593222676) (lf 9298086840443081441308) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7718232147) (lf 9150666024534118629430) (lf 7718232147) (lf 7718232147)) (node (lf 13651140118578579005522) (lf 1157552658723962918) (lf 13651140118578579005522) (lf 13651140118578579005522))) (node (node (lf 15944730714125) (lf 3539325) (lf 115459861659686) (lf 15944730714125)) (node (lf 1126004373065261210) (lf 7896161313535881281566) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384981) (lf 9372062994310682837068) (lf 14564384981) (lf 14564384981)) (node (lf 136905641238713) (lf 1157562559563251828) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 161631833538599) (lf 7896161305839299887120) (lf 161631833538599) (lf 161631833538599)) (node (lf 2105521) (lf 9298122875837170237480) (lf 2105521) (lf 2105521)) (node (lf 8523604055) (lf 1157552656710696968) (lf 8523604055) (lf 8523604055)) (node (lf 2105597) (lf 1062926485121318924) (lf 2105597) (lf 2105597)))) (node (node (node (lf 42334217805837) (lf 3473719) (lf 134150351650836) (lf 42334217805837)) (node (lf 3288719403) (lf 6862900449926877265948) (lf 3288719403) (lf 3288719403)) (node (lf 44535523106831) (lf 9371909855430677545006) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727060930637) (lf 1056790) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14295441557) (lf 3228009) (lf 8560054946807259938842) (lf 14295441557)) (node (lf 65424633159703) (lf 7600815249972386922526) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632852) (lf 8043735281518988918842) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104933028021) (lf 1157562554597195818) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 8117414157133615939724) (lf 9297843639466133225488) (lf 137450362978346) (lf 8117414157133615939724)) (node (lf 12685107357) (lf 6715398561528040243240) (lf 12685107357) (lf 12685107357)) (node (lf 104576584816600607743361050) (lf 8855401042256591503444) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 67627683373115) (lf 693629111150755848) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 57727112241161) (lf 8043483061248158040088) (lf 57727112241161) (lf 57727112241161)) (node (lf 127007486189767) (lf 7822230229749414133804) (lf 127007486189767) (lf 127007486189767)) (node (lf 778329) (lf 1157516373094875148) (lf 778329) (lf 778329)) (node (lf 3326217) (lf 137448349712396) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1171471) (lf 3227973) (lf 1044919782924828694) (lf 1171471)) (node (lf 855780697969082534) (lf 8043537106642709839900) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 8191291231262545068174) (lf 9150485879449511854132) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127393965) (lf 10805788698) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47832447049751) (lf 3408241) (lf 9224263834251578359834) (lf 47832447049751)) (node (lf 8120639543) (lf 9371729702649489375262) (lf 8120639543) (lf 8120639543)) (node (lf 65426781003847) (lf 9298086864632337252424) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440148023) (lf 17248977012) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 999903581619609754) (lf 7822131135164449013776) (lf 129755928952906) (lf 999903581619609754)) (node (lf 4228243487) (lf 7896026211044618059816) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956933029675210) (lf 9372026973210245202010) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419804) (lf 93467615510536) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6789194545579406164104) (lf 7895963151853741735960) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107132035271) (lf 9298086849239174463532) (lf 128107132035271) (lf 128107132035271)) (node (lf 1810593) (lf 1157562552583929868) (lf 1810593) (lf 1810593)) (node (lf 3375385) (lf 90169483231246) (lf 3375385) (lf 3375385)))) (node (node (node (lf 113261375897743) (lf 3342667) (lf 945849385739436054) (lf 113261375897743)) (node (lf 11879702697) (lf 9297978754052024352796) (lf 11879702697) (lf 11879702697)) (node (lf 14027448521) (lf 9150485880549023481910) (lf 14027448521) (lf 14027448521)) (node (lf 7584194609) (lf 1044925284308811812) (lf 7584194609) (lf 7584194609))) (node (node (lf 6107144219) (lf 3424633) (lf 111061680865316) (lf 6107144219)) (node (lf 1531963) (lf 7822320294045380313118) (lf 1531963) (lf 1531963)) (node (lf 999917878962176198) (lf 9298276015816687157320) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1144050661371723958) (lf 1157560357721391178) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 160532187643941) (lf 7600959357463881646096) (lf 135256305746036) (lf 160532187643941)) (node (lf 1056825) (lf 9298059825442386935848) (lf 1056825) (lf 1056825)) (node (lf 14832853205) (lf 725160912994074632) (lf 14832853205) (lf 14832853205)) (node (lf 8523800639) (lf 8560235080896750436360) (lf 8523800639) (lf 8523800639))) (node (node (lf 1417261) (lf 7896026202248525037592) (lf 1417261) (lf 1417261)) (node (lf 181425459019851) (lf 7527109347266800336942) (lf 181425459019851) (lf 181425459019851)) (node (lf 1099008067021611172) (lf 1157536164438687758) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3522847) (lf 137448483930126) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 1220745) (lf 3326245) (lf 765693303332192276) (lf 1220745)) (node (lf 59926403964941) (lf 7600959361861928157208) (lf 59926403964941) (lf 59926403964941)) (node (lf 14631403723) (lf 9150422825756193669166) (lf 14631403723) (lf 14631403723)) (node (lf 16577781927) (lf 1157560353694859278) (lf 16577781927) (lf 16577781927))) (node (node (lf 82209907429036952849072136) (lf 3424597) (lf 15570108438) (lf 82209907429036952849072136)) (node (lf 16174686381) (lf 7600959364060951412764) (lf 16174686381) (lf 16174686381)) (node (lf 14027432081) (lf 7896134305132256542774) (lf 14027432081) (lf 14027432081)) (node (lf 1153054011597586640) (lf 1125990077601628196) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 6107389979) (lf 3187075) (lf 135250937036836) (lf 6107389979)) (node (lf 67623924883483) (lf 7600977379558972555294) (lf 67623924883483) (lf 67623924883483)) (node (lf 1777753) (lf 9150512914241415659596) (lf 1777753) (lf 1777753)) (node (lf 66528440393833) (lf 1157560358258262098) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12148088997) (lf 9150485859658302554128) (lf 12148088997) (lf 12148088997)) (node (lf 1564849) (lf 7822347321140702724136) (lf 1564849) (lf 1564849)) (node (lf 16980353237) (lf 738678858701897736) (lf 16980353237) (lf 16980353237)) (node (lf 1153061709118619870) (lf 7305550241306580729868) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 11342651529) (lf 3326251) (lf 90169885884436) (lf 11342651529)) (node (lf 130304007577741) (lf 8855401009271242670104) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 9150512897748741242926) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905372803273) (lf 1157559254585868308) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5704458261) (lf 3490145) (lf 8560027925209495666714) (lf 5704458261)) (node (lf 1098981675520925860) (lf 9371900838335818137628) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14363033811) (lf 7600959380553625829434) (lf 14363033811) (lf 14363033811)) (node (lf 68727329415253) (lf 11409825834) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 85837127663781805736280084) (lf 3506559) (lf 137450094542886) (lf 85837127663781805736280084)) (node (lf 4094124077) (lf 8855401012569777553438) (lf 4094124077) (lf 4094124077)) (node (lf 16711885013) (lf 8855401038958056620110) (lf 16711885013) (lf 16711885013)) (node (lf 9445854496202495295672) (lf 76974940848136) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 100067236446375) (lf 9372026932528314974224) (lf 100067236446375) (lf 100067236446375)) (node (lf 21743894600) (lf 9150666016837537234984) (lf 21743894600) (lf 21743894600)) (node (lf 14967070935) (lf 1157560353292206088) (lf 14967070935) (lf 14967070935)) (node (lf 3318163) (lf 6272640659568023879692) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10537279629) (lf 3506491) (lf 8707754996888236507156) (lf 10537279629)) (node (lf 3154436111) (lf 7895918118056491204636) (lf 3154436111) (lf 3154436111)) (node (lf 5302214671) (lf 9298239972726016966702) (lf 5302214671) (lf 5302214671)) (node (lf 1639378441600868396) (lf 115457378631702) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 14295670933) (lf 3195245) (lf 111061009776666) (lf 14295670933)) (node (lf 135802505322663) (lf 7527046288075924013086) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470319253) (lf 9371927876426256826426) (lf 134704470319253) (lf 134704470319253)) (node (lf 134705544077493) (lf 13557309514) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 52228882915351) (lf 7379400270195359711248) (lf 9003056036550084984874) (lf 52228882915351)) (node (lf 12684992669) (lf 7822203205952626606120) (lf 12684992669) (lf 12684992669)) (node (lf 121510733373595) (lf 9298239993616737894484) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204713140411) (lf 7305604282303086018568) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 101716168335525) (lf 6641539518842936737816) (lf 101716168335525) (lf 101716168335525)) (node (lf 126457663258823) (lf 9297996777246626889772) (lf 126457663258823) (lf 126457663258823)) (node (lf 1056849) (lf 9396297740) (lf 1056849) (lf 1056849)) (node (lf 3162383) (lf 7453151216593801478158) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1215997190170869775) (lf 3227975) (lf 11006148630) (lf 1215997190170869775)) (node (lf 1450033) (lf 7600842270470639566876) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 8855392017465150701620) (lf 1712209) (lf 1712209)) (node (lf 1135037413527748780) (lf 945844442769276954) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 119309428007049) (lf 3539313) (lf 9224416956638909235226) (lf 119309428007049)) (node (lf 8120639529) (lf 7527091324072197799966) (lf 8120639529) (lf 8120639529)) (node (lf 103366625961301253300994070) (lf 9150539933640156676168) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13798732086666477846614) (lf 1157540566243360838) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 270365) (lf 7379454313390888255504) (lf 129756465823826) (lf 270365)) (node (lf 12819325087) (lf 7379535391378320605224) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956382669815962) (lf 9372081028500401651824) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245757) (lf 108860778528776) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8560118009301034107016) (lf 7600842268271616311320) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107132035209) (lf 9298239971626505338924) (lf 128107132035209) (lf 128107132035209)) (node (lf 1712289) (lf 747686058359308302) (lf 1712289) (lf 1712289)) (node (lf 3522841) (lf 7453232281387094294542) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1351829) (lf 3260711) (lf 945837291111366676) (lf 1351829)) (node (lf 59926403915789) (lf 9298059816646293913624) (lf 59926403915789) (lf 59926403915789)) (node (lf 6241755211) (lf 7822320302841473335342) (lf 6241755211) (lf 6241755211)) (node (lf 66528037642313) (lf 765700457271476244) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 6493974569610265067656) (lf 3424599) (lf 16778215446) (lf 6493974569610265067656)) (node (lf 1482805) (lf 9298059818845317169180) (lf 1482805) (lf 1482805)) (node (lf 8855378520966094717072) (lf 9371873831031705026614) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9445818463007429755056) (lf 11140382753) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 120409073901723) (lf 3309947) (lf 8560181053094384680996) (lf 120409073901723)) (node (lf 138001394393243) (lf 7822347315643144585246) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973401625) (lf 8855401037858544992332) (lf 5973401625) (lf 5973401625)) (node (lf 113643749955258445145505848) (lf 1157559260223012968) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 125906229502117) (lf 9371864802941729341456) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548465) (lf 9298086847040151207976) (lf 1548465) (lf 1548465)) (node (lf 16980353181) (lf 9127075848) (lf 16980353181) (lf 16980353181)) (node (lf 1153061708849987774) (lf 9224038646573628030988) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 110512261177481) (lf 3457327) (lf 9224119715764967358484) (lf 110512261177481)) (node (lf 8707709976289488486564) (lf 9298239960631389061144) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062963875027697804) (lf 8855392014166615818286) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9150666052579048063176) (lf 141298250317846) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 29139004497941) (lf 3195235) (lf 7305658335394219212826) (lf 29139004497941)) (node (lf 9002857885867424645268) (lf 9150566931048665137180) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7852433491) (lf 9371846811632964010042) (lf 7852433491) (lf 7852433491)) (node (lf 68727597867061) (lf 909820594022334506) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 103914386186389) (lf 6420151563962208682000) (lf 108863060230186) (lf 103914386186389)) (node (lf 4094074909) (lf 9150566932148176764958) (lf 4094074909) (lf 4094074909)) (node (lf 1794139) (lf 8855419053356566134862) (lf 1794139) (lf 1794139)) (node (lf 69827377979451) (lf 666607513118081032) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 126456052433063) (lf 6420169582758764707864) (lf 126456052433063) (lf 126456052433063)) (node (lf 47834058006599) (lf 9372062974519473537064) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967038159) (lf 1157503178955145228) (lf 14967038159) (lf 14967038159)) (node (lf 3482023) (lf 108861046964236) (lf 3482023) (lf 3482023)))) (node (node (node (lf 112710479126669) (lf 3440961) (lf 7748542319452104507412) (lf 112710479126669)) (node (lf 97318524510351) (lf 6420223628153316507676) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858300559) (lf 9372080992216517935150) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057823917) (lf 141303619682326) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5838675991) (lf 3162479) (lf 134150754304026) (lf 5838675991)) (node (lf 135252279746726) (lf 7379481342685233922078) (lf 135252279746726) (lf 135252279746726)) (node (lf 990910679573217428) (lf 9372062984415078187066) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1117027413064843444) (lf 14094180434) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 52228882882575) (lf 8855139796094808195088) (lf 127556637229126) (lf 52228882882575)) (node (lf 4228341815) (lf 9297942731852075089960) (lf 4228341815) (lf 4228341815)) (node (lf 138003676356811) (lf 9150666042126304673878) (lf 138003676356811) (lf 138003676356811)) (node (lf 139654890217658) (lf 90169080578056) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 128104984289447) (lf 8043492068447412797464) (lf 128104984289447) (lf 128104984289447)) (node (lf 5436416071) (lf 9371846803936382615596) (lf 5436416071) (lf 5436416071)) (node (lf 1827033) (lf 945844441829752844) (lf 1827033) (lf 1827033)) (node (lf 3326223) (lf 9529638926) (lf 3326223) (lf 3326223)))) (node (node (node (lf 113810124972175) (lf 3457353) (lf 891803990382395414) (lf 113810124972175)) (node (lf 3288703017) (lf 9297942725255005323292) (lf 3288703017) (lf 3288703017)) (node (lf 5436465169) (lf 9298239976024551850036) (lf 5436465169) (lf 5436465169)) (node (lf 8523472943) (lf 1157560354500165658) (lf 8523472943) (lf 8523472943))) (node (node (lf 972878685320454280) (lf 3342709) (lf 9224480007033692536858) (lf 972878685320454280)) (node (lf 12416639129) (lf 9297978755151535980574) (lf 12416639129) (lf 12416639129)) (node (lf 135804250415315) (lf 9150548940839411433544) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204444672231) (lf 1157560357452955718) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1319069) (lf 7600842263873569800208) (lf 129757942218856) (lf 1319069)) (node (lf 17114325175) (lf 9150422822457658785832) (lf 17114325175) (lf 17114325175)) (node (lf 6241869853) (lf 141302814277665) (lf 6241869853) (lf 6241869853)) (node (lf 9445872513900345000124) (lf 129751499767816) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 163831125213227) (lf 9297942723055982067736) (lf 163831125213227) (lf 163831125213227)) (node (lf 1044953874296258696) (lf 9371756733043346669614) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1884388) (lf 9529729038) (lf 1884388) (lf 1884388)) (node (lf 3473693) (lf 108861181181966) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 40133852274697) (lf 3424553) (lf 1125981278890541076) (lf 40133852274697)) (node (lf 97318390292621) (lf 7822347312344609701912) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928551710733) (lf 9371846805035894243374) (lf 59928551710733) (lf 59928551710733)) (node (lf 1621361844068098088) (lf 9933168660) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 188437) (lf 3473755) (lf 1044946171204288534) (lf 188437)) (node (lf 11363464596172608667668) (lf 7822347314543632957468) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 6107603027) (lf 9371900852629469298742) (lf 6107603027) (lf 6107603027)) (node (lf 8255365235) (lf 909818394999078950) (lf 8255365235) (lf 8255365235))) (node (node (lf 119859250954395) (lf 3441021) (lf 9076563787469136674854) (lf 119859250954395)) (node (lf 138001260044443) (lf 9150512888952648220702) (lf 138001260044443) (lf 138001260044443)) (node (lf 8120901705) (lf 9298239989218691383372) (lf 8120901705) (lf 8120901705)) (node (lf 136905775554745) (lf 1157560360003092588) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 30239724216359) (lf 9150512881256066826256) (lf 30239724216359) (lf 30239724216359)) (node (lf 1515681) (lf 9371900844932887904296) (lf 1515681) (lf 1515681)) (node (lf 8523604059) (lf 1157536164036034568) (lf 8523604059) (lf 8523604059)) (node (lf 1056889) (lf 9395421196) (lf 1056889) (lf 1056889)))) (node (node (node (lf 24740957921293) (lf 3506485) (lf 115458653700116) (lf 24740957921293)) (node (lf 8707709976289488437388) (lf 6346391615862070296604) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695823) (lf 8855401021365870575662) (lf 1695823) (lf 1695823)) (node (lf 9150666052579047833768) (lf 141298653020182) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 99516339658901) (lf 3342691) (lf 9224119719063502241818) (lf 99516339658901)) (node (lf 34638307581975) (lf 9372026939125384740892) (lf 34638307581975) (lf 34638307581975)) (node (lf 7852499029) (lf 8855364999165921312826) (lf 7852499029) (lf 7852499029)) (node (lf 13724918087124272185396) (lf 1157554858015686698) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 121508719730837) (lf 7822104113566684741648) (lf 129753781469226) (lf 121508719730837)) (node (lf 8389107741) (lf 9372026940224896368670) (lf 8389107741) (lf 8389107741)) (node (lf 67626072629275) (lf 9298276019115222040654) (lf 67626072629275) (lf 67626072629275)) (node (lf 69827243696219) (lf 7305577260705321746440) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 22542605918217) (lf 7600761203478323494936) (lf 22542605918217) (lf 22542605918217)) (node (lf 179226167279687) (lf 8855220876281263800364) (lf 179226167279687) (lf 179226167279687)) (node (lf 14966972575) (lf 738678858970333196) (lf 14966972575) (lf 14966972575)) (node (lf 3178761) (lf 129751768203276) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13758734477) (lf 3547567) (lf 765696601867108374) (lf 13758734477)) (node (lf 105015105904783) (lf 7600815248872875294748) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609439694991) (lf 8043618184630142189620) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104127590605) (lf 1157515274522755098) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3691241495) (lf 3285391) (lf 8560181047596826542106) (lf 3691241495)) (node (lf 3825655861) (lf 8043564129339985739806) (lf 3825655861) (lf 3825655861)) (node (lf 1098999269854716052) (lf 7822347338732888768584) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 66528440377431) (lf 15570575464) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 105014032031887) (lf 6346391609265000529936) (lf 137452242026566) (lf 105014032031887)) (node (lf 4228309039) (lf 7379517376979811090472) (lf 4228309039) (lf 4228309039)) (node (lf 120410684874907) (lf 9372081014206750490710) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072701) (lf 91268592222216) (lf 2072701) (lf 2072701))) (node (node (lf 128104984289445) (lf 6641584554839210524696) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729259986953) (lf 9298077842039919706156) (lf 57729259986953) (lf 57729259986953)) (node (lf 1810649) (lf 1157559254048997388) (lf 1810649) (lf 1810649)) (node (lf 3457297) (lf 84671925010446) (lf 3457297) (lf 3457297)))) (node (node (node (lf 113260302041231) (lf 3195211) (lf 11408850966) (lf 113260302041231)) (node (lf 7583703081) (lf 7822239228152575868956) (lf 7583703081) (lf 7583703081)) (node (lf 5436416017) (lf 8043618185729653817398) (lf 5436416017) (lf 5436416017)) (node (lf 1974385) (lf 17248321572) (lf 1974385) (lf 1974385))) (node (node (lf 32437673631771) (lf 3277175) (lf 8560054952304818077732) (lf 32437673631771)) (node (lf 12416524441) (lf 9297996769550045495326) (lf 12416524441) (lf 12416524441)) (node (lf 135804116164807) (lf 9150666034429723279432) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775308983) (lf 1157554860163170378) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 29140078370853) (lf 7379508356586416799760) (lf 134156257230956) (lf 29140078370853)) (node (lf 516153) (lf 7896107275837910876200) (lf 516153) (lf 516153)) (node (lf 8389369933) (lf 1157502079175065608) (lf 8389369933) (lf 8389369933)) (node (lf 8523833463) (lf 8560181037701221892104) (lf 8523833463) (lf 8523833463))) (node (node (lf 11678351531) (lf 7896017195049270280216) (lf 11678351531) (lf 11678351531)) (node (lf 1486237360290627659) (lf 9150404811357684154414) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16443613413) (lf 891801246435426318) (lf 16443613413) (lf 16443613413)) (node (lf 3408159) (lf 129751902421006) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1188989886728896521) (lf 3162411) (lf 9002704743684521541652) (lf 1188989886728896521)) (node (lf 103915460059277) (lf 7896161310237346398232) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082829) (lf 9371864819434403758126) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835915977) (lf 1157540562887917588) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 679959) (lf 3375457) (lf 1108015258624950294) (lf 679959)) (node (lf 134702591025317) (lf 7896161312436369653788) (lf 134702591025317) (lf 134702591025317)) (node (lf 7718264915) (lf 9298239977124063477814) (lf 7718264915) (lf 7718264915)) (node (lf 2007157) (lf 1157554857747251238) (lf 2007157) (lf 2007157))) (node (node (lf 33537051025429) (lf 3359103) (lf 127554489745446) (lf 33537051025429)) (node (lf 9224227824150619963546) (lf 8043735266125826129950) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564384969) (lf 9372081008709192351820) (lf 14564384969) (lf 14564384969)) (node (lf 136905641107641) (lf 1126035157578367094) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 100617059377319) (lf 8855391997673941401616) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105505) (lf 9371909852132142661672) (lf 2105505) (lf 2105505)) (node (lf 6376054815) (lf 1157554855733985288) (lf 6376054815) (lf 6376054815)) (node (lf 2105593) (lf 84671790792716) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1206988891270283277) (lf 3522871) (lf 135249863294996) (lf 1206988891270283277)) (node (lf 34637770743847) (lf 7379409283991684235292) (lf 34637770743847) (lf 34637770743847)) (node (lf 52232104534087) (lf 8855419035764380090414) (lf 52232104534087) (lf 52232104534087)) (node (lf 68727060930605) (lf 2105366) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117110136316053) (lf 3260777) (lf 9002776804577094483994) (lf 117110136316053)) (node (lf 11437260579666835849238) (lf 7895963155152276619294) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 134704738771155) (lf 9371909862027747311674) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905641074869) (lf 13288128545) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 8117414157133615890572) (lf 9371630615761105649680) (lf 8560199070791429079082) (lf 8117414157133615890572)) (node (lf 16980091067) (lf 6862972514117985091624) (lf 16980091067) (lf 16980091067)) (node (lf 121510733439179) (lf 9298122900026426048596) (lf 121510733439179) (lf 121510733439179)) (node (lf 13946306041455445950554) (lf 747672307484508168) (lf 13946306041455445950554) (lf 13946306041455445950554))) (node (node (lf 57727112224777) (lf 9297861658262689251352) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023060679) (lf 9371765739143089799212) (lf 127008023060679) (lf 127008023060679)) (node (lf 778321) (lf 765700456734605324) (lf 778321) (lf 778321)) (node (lf 3178765) (lf 666610811652964366) (lf 3178765) (lf 3178765)))) (node (node (node (lf 25840603766799) (lf 3293509) (lf 1098962979258581014) (lf 25840603766799)) (node (lf 792729753094504590) (lf 9297915703657241051164) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 936862535504150670) (lf 9371846808334429126708) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1135039063399366860) (lf 10335821850) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 13745439023113) (lf 3441009) (lf 8560235090792355086362) (lf 13745439023113)) (node (lf 3825639465) (lf 6715425577628246376478) (lf 3825639465) (lf 3825639465)) (node (lf 47834326425623) (lf 9371873840927309676616) (lf 47834326425623) (lf 47834326425623)) (node (lf 69826975260759) (lf 17248993398) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 8191210140627843104910) (lf 7895918111459421437968) (lf 134153975529546) (lf 8191210140627843104910)) (node (lf 8523341871) (lf 8855256902879259574312) (lf 8523341871) (lf 8523341871)) (node (lf 8191345281055680184474) (lf 9298276025712291807322) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658288700) (lf 8560054936911655288840) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8560118009301034123428) (lf 9297915701458217795608) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912455614601) (lf 9371873825534146887724) (lf 114912455614601) (lf 114912455614601)) (node (lf 1777873) (lf 1157506477624295438) (lf 1777873) (lf 1777873)) (node (lf 3408153) (lf 9076536752677232869390) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1187857) (lf 3391821) (lf 1044928579017981974) (lf 1187857)) (node (lf 11879702673) (lf 9371765730346996776988) (lf 11879702673) (lf 11879702673)) (node (lf 16174948559) (lf 9371846809433940754486) (lf 16174948559) (lf 16174948559)) (node (lf 7584161841) (lf 1157552658589745188) (lf 7584161841) (lf 7584161841))) (node (node (lf 50031738724379) (lf 3449251) (lf 115459727441956) (lf 50031738724379)) (node (lf 33539064422427) (lf 7896107270340352737310) (lf 33539064422427) (lf 33539064422427)) (node (lf 1108007568621101266) (lf 9372062992111659581512) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1144050661371592886) (lf 1157562556744679498) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 160532187676709) (lf 7822320286348798918672) (lf 137455329034356) (lf 160532187676709)) (node (lf 1056817) (lf 9371846801737359360040) (lf 1056817) (lf 1056817)) (node (lf 14832853197) (lf 1157506477221642248) (lf 14832853197) (lf 14832853197)) (node (lf 115457138711704186634616894) (lf 5460875833932270125068) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 26941055131685) (lf 8855256894083166552088) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410416455883) (lf 7600896323561772761134) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577798375) (lf 1157540562485264398) (lf 16577798375) (lf 16577798375)) (node (lf 3178789) (lf 9076689875064563744782) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 1351817) (lf 3162407) (lf 9932292116) (lf 1351817)) (node (lf 26941055082509) (lf 7822320290746845429784) (lf 26941055082509) (lf 26941055082509)) (node (lf 14631420107) (lf 9297996778346138517550) (lf 14631420107) (lf 14631420107)) (node (lf 15503777959) (lf 1157562552718147598) (lf 15503777959) (lf 15503777959))) (node (node (lf 82209907429036952849055752) (lf 3490133) (lf 15838576662) (lf 82209907429036952849055752)) (node (lf 11879653521) (lf 7822320292945868685340) (lf 11879653521) (lf 11879653521)) (node (lf 16174948553) (lf 8855364996966898057270) (lf 16174948553) (lf 16174948553)) (node (lf 1153054011597586608) (lf 1157562554194542628) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 102815008792731) (lf 3219847) (lf 137449960325156) (lf 102815008792731)) (node (lf 11585104751533025091610) (lf 7896125284738862252062) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973401685) (lf 9298086866831360507980) (lf 5973401685) (lf 5973401685)) (node (lf 66528440393817) (lf 1157562557281550418) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 125906229469349) (lf 9298059812248247402512) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564833) (lf 7896134297435675148328) (lf 1564833) (lf 1564833)) (node (lf 14832803997) (lf 1157516372826439688) (lf 14832803997) (lf 14832803997)) (node (lf 1153061709118619838) (lf 7453124193896525578252) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 13490135177) (lf 3391789) (lf 8560027921910960783380) (lf 13490135177)) (node (lf 130303739076749) (lf 9298122867041077215256) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629901) (lf 9298086850338686091310) (lf 130306960629901) (lf 130306960629901)) (node (lf 136905372803241) (lf 1157560354097512468) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 3557007381) (lf 3514795) (lf 8707601877799440515098) (lf 3557007381)) (node (lf 1098981675520925844) (lf 8855401011470265925660) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14631469267) (lf 8043681238323460374586) (lf 14631469267) (lf 14631469267)) (node (lf 68727329415221) (lf 17248370730) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 85837127663781805736280076) (lf 3539327) (lf 7748524314949199642662) (lf 85837127663781805736280076)) (node (lf 4094124061) (lf 9298122870339612098590) (lf 4094124061) (lf 4094124061)) (node (lf 14564368537) (lf 9150548944137946316878) (lf 14564368537) (lf 14564368537)) (node (lf 2056315) (lf 6124958618387998687240) (lf 2056315) (lf 2056315))) (node (node (lf 1035927981531660455) (lf 9372062961325334003728) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 21743960136) (lf 9298239969427482083368) (lf 21743960136) (lf 21743960136)) (node (lf 14967070927) (lf 1125988426656464904) (lf 14967070927) (lf 14967070927)) (node (lf 3350935) (lf 91268860657676) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11611021453) (lf 3350935) (lf 9002902902068126203924) (lf 11611021453)) (node (lf 4228243471) (lf 8043492070646436053020) (lf 4228243471) (lf 4228243471)) (node (lf 5302181903) (lf 9372026949020989390894) (lf 5302181903) (lf 5302181903)) (node (lf 1639371844329504812) (lf 127554154201110) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 954862087519273109) (lf 3244397) (lf 115459056353306) (lf 954862087519273109)) (node (lf 104465954168998) (lf 8043555122140730982430) (lf 104465954168998) (lf 104465954168998)) (node (lf 134704738771093) (lf 9150666026733141884986) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135043461982748884) (lf 13557047370) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 34636696870927) (lf 7600761199080276983824) (lf 9076861027243566923818) (lf 34636696870927)) (node (lf 16980091053) (lf 7895990182247599030312) (lf 16980091053) (lf 16980091053)) (node (lf 138003542139035) (lf 9372026969911710318676) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067032763) (lf 8559982879317617229832) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 92919941079177) (lf 7526983234382605828120) (lf 92919941079177) (lf 92919941079177)) (node (lf 126458200129735) (lf 9371783753541599313964) (lf 126458200129735) (lf 126458200129735)) (node (lf 663585) (lf 891801246301208588) (lf 663585) (lf 663585)) (node (lf 3211535) (lf 693632409685639182) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1216014782356914191) (lf 3260743) (lf 945846087204503574) (lf 1216014782356914191)) (node (lf 3288719401) (lf 7822203199355556839452) (lf 3288719401) (lf 3288719401)) (node (lf 5436465229) (lf 9150539922645040398388) (lf 5436465229) (lf 5436465229)) (node (lf 8523751503) (lf 1157552657918656538) (lf 8523751503) (lf 8523751503))) (node (node (lf 828750302635262088) (lf 3473779) (lf 9076861018447473901594) (lf 828750302635262088)) (node (lf 8120639513) (lf 7600878300367170224158) (lf 8120639513) (lf 8120639513)) (node (lf 103367511432038939215151126) (lf 9298113886230101524552) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13798732086666477846582) (lf 1157552660871446598) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 270361) (lf 7527046280379342618640) (lf 134154512400466) (lf 270361)) (node (lf 17114325179) (lf 7600896320263237877800) (lf 17114325179) (lf 17114325179)) (node (lf 6241869909) (lf 9372081032898448162936) (lf 6241869909) (lf 6241869909)) (node (lf 139105067180253) (lf 111059801817096) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1400875) (lf 7822203197156533583896) (lf 1400875) (lf 1400875)) (node (lf 1044953874766045382) (lf 9372026947921477763116) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 9445732885817342951584) (lf 1157516373229092878) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3375389) (lf 7748380186566983991310) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 90169886736520) (lf 3309863) (lf 1044916484389912596) (lf 90169886736520)) (node (lf 90673421238059478307651596) (lf 9371846792941266337816) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7315497035) (lf 8855337970971087274030) (lf 7315497035) (lf 7315497035)) (node (lf 66528037642281) (lf 1157518572655034388) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7674638256168252850316) (lf 3490135) (lf 945864778902454294) (lf 7674638256168252850316)) (node (lf 64325255864357) (lf 9371846795140289593372) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728595) (lf 7896161326730020814902) (lf 1728595) (lf 1728595)) (node (lf 7986913395) (lf 11141128230) (lf 7986913395) (lf 7986913395))) (node (node (lf 102265185861787) (lf 3375485) (lf 9002902910864219226148) (lf 102265185861787)) (node (lf 105015911211163) (lf 7896134291938117009438) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973385289) (lf 9298122895628379537484) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955257345633878072) (lf 1157560359734657128) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 15369347237) (lf 7822347307946563190800) (lf 15369347237) (lf 15369347237)) (node (lf 1548449) (lf 9371873823335123632168) (lf 1548449) (lf 1548449)) (node (lf 1826911) (lf 10805641224) (lf 1826911) (lf 1826911)) (node (lf 2105473) (lf 693631310174011404) (lf 2105473) (lf 2105473)))) (node (node (node (lf 110512261243017) (lf 3375413) (lf 93468420816916) (lf 110512261243017)) (node (lf 8707655931444491223180) (lf 9372026936926361485336) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132620) (lf 9150539919346505515054) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9150666052579048063144) (lf 91270269943830) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 46731190542357) (lf 3228003) (lf 7748380193164053757978) (lf 46731190542357)) (node (lf 1499191) (lf 9298140883638609985564) (lf 1499191) (lf 1499191)) (node (lf 5704933397) (lf 8043699252721969889338) (lf 5704933397) (lf 5704933397)) (node (lf 66528305913909) (lf 1157536166317735978) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 121506572230805) (lf 7379382255796850196496) (lf 111062083518506) (lf 121506572230805)) (node (lf 8389107765) (lf 9298140884738121613342) (lf 8389107765) (lf 8389107765)) (node (lf 67626341195851) (lf 9150666037728258162766) (lf 67626341195851) (lf 67626341195851)) (node (lf 68727732068443) (lf 6051198663690790535176) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 1384489) (lf 6715317487938654404632) (lf 1384489) (lf 1384489)) (node (lf 1468220762757857351) (lf 9372080988917983051816) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 17114587351) (lf 1157506477490077708) (lf 17114587351) (lf 17114587351)) (node (lf 3514795) (lf 111060070252556) (lf 3514795) (lf 3514795)))) (node (node (node (lf 112711552868493) (lf 3473729) (lf 9224281845351552991252) (lf 112711552868493)) (node (lf 97318524477583) (lf 6641584557038233780252) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858267791) (lf 7896026217641687826484) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104396091597) (lf 141303753916438) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 30238650343447) (lf 3211631) (lf 135250265948186) (lf 30238650343447)) (node (lf 1107989974287311014) (lf 7527055295275178770462) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 9003002018649834406036) (lf 8855355999663247949896) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1135041811574325428) (lf 14093918290) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 52231030431767) (lf 9297861653864642740240) (lf 129755660517446) (lf 52231030431767)) (node (lf 4228341807) (lf 9371729708147047514152) (lf 4228341807) (lf 4228341807)) (node (lf 122610245001371) (lf 9298239994716249522262) (lf 122610245001371) (lf 122610245001371)) (node (lf 1144052860663316666) (lf 7305649318299359805448) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 101716168335497) (lf 8855148807692109463576) (lf 101716168335497) (lf 101716168335497)) (node (lf 5973286983) (lf 7600977387255553949740) (lf 5973286983) (lf 5973286983)) (node (lf 1827025) (lf 1157540562351046668) (lf 1827025) (lf 1827025)) (node (lf 3375377) (lf 891790796242731022) (lf 3375377) (lf 3375377)))) (node (node (node (lf 113811198713999) (lf 3490121) (lf 1044926379994693654) (lf 113811198713999)) (node (lf 3288702993) (lf 9371729701549977747484) (lf 3288702993) (lf 3288702993)) (node (lf 7583965261) (lf 9372026952319524274228) (lf 7583965261) (lf 7583965261)) (node (lf 201219084517422) (lf 1157562553523453978) (lf 201219084517422) (lf 201219084517422))) (node (node (lf 7969822190145161560200) (lf 3162487) (lf 91270471270436) (lf 7969822190145161560200)) (node (lf 16711622839) (lf 9371765731446508404766) (lf 16711622839) (lf 16711622839)) (node (lf 135804250415303) (lf 9298122893429356281928) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204444672215) (lf 1157562556476244038) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1319065) (lf 7822203192758487072784) (lf 134155988795496) (lf 1319065)) (node (lf 12819226783) (lf 9297996775047603634216) (lf 12819226783) (lf 12819226783)) (node (lf 6241820749) (lf 141303082745889) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513899808129212) (lf 134149546344456) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 163831125229611) (lf 6715425574329711493144) (lf 163831125229611) (lf 163831125229611)) (node (lf 8560262142083443769480) (lf 7600878309163263246382) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906709733) (lf 10805690382) (lf 15906709733) (lf 15906709733)) (node (lf 3490077) (lf 111060204470286) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 40134926016521) (lf 3457321) (lf 6125012668180596998164) (lf 40134926016521)) (node (lf 130304007577771) (lf 7896134288639582126104) (lf 130304007577771) (lf 130304007577771)) (node (lf 7315496973) (lf 8855355985369596788782) (lf 7315496973) (lf 7315496973)) (node (lf 1621357445551554600) (lf 17248190484) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 221205) (lf 3490139) (lf 1062960569982205974) (lf 221205)) (node (lf 11363716799950966136868) (lf 7896134290838605381660) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7718215763) (lf 8855401025763917086774) (lf 7718215763) (lf 7718215763)) (node (lf 7986896979) (lf 1157536166049300518) (lf 7986896979) (lf 7986896979))) (node (node (lf 119859250970779) (lf 3473789) (lf 108862791794726) (lf 119859250970779)) (node (lf 855787295844155546) (lf 9298086841542593069086) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 5973286937) (lf 9372026965513663807564) (lf 5973286937) (lf 5973286937)) (node (lf 136905775456473) (lf 1157562559026380908) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 161631296618535) (lf 9298086833846011674640) (lf 161631296618535) (lf 161631296618535)) (node (lf 2105529) (lf 8855401018067335692328) (lf 2105529) (lf 2105529)) (node (lf 6376087583) (lf 1157540562082611208) (lf 6376087583) (lf 6376087583)) (node (lf 1056881) (lf 891789696731103244) (lf 1056881) (lf 1056881)))) (node (node (node (lf 42333143965709) (lf 3359031) (lf 127553281785876) (lf 42333143965709)) (node (lf 1433647) (lf 6420178592157042720796) (lf 1433647) (lf 1433647)) (node (lf 44535523139655) (lf 9150548926545760272430) (lf 44535523139655) (lf 44535523139655)) (node (lf 9150666052578913616040) (lf 270358) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 117108525703317) (lf 3178857) (lf 93468823470106) (lf 117108525703317)) (node (lf 65425170161703) (lf 9372080982320913285148) (lf 65425170161703) (lf 65425170161703)) (node (lf 64327672045589) (lf 9150512904345811009594) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936101522781667380) (lf 1157559256062263338) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 6936696433977169445004) (lf 7895891089861657165840) (lf 134151828045866) (lf 6936696433977169445004)) (node (lf 12685107381) (lf 9372080983420424912926) (lf 12685107381) (lf 12685107381)) (node (lf 104576584825608357357961290) (lf 9372062995410194464846) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 69827243696187) (lf 8559955857719852957704) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 57727112241189) (lf 7822122132363240767512) (lf 57727112241189) (lf 57727112241189)) (node (lf 179226167328839) (lf 9297942734051098345516) (lf 179226167328839) (lf 179226167328839)) (node (lf 17114587295) (lf 1157515273583230988) (lf 17114587295) (lf 17114587295)) (node (lf 3211529) (lf 134149814779916) (lf 3211529) (lf 3211529)))) (node (node (node (lf 112711552966797) (lf 3178821) (lf 10334978070) (lf 112711552966797)) (node (lf 105015105872015) (lf 7822176177757792567324) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439662223) (lf 8855274923874838855732) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104127590573) (lf 1157518573057687578) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5838725143) (lf 3309935) (lf 8707755000186771390490) (lf 5838725143)) (node (lf 3825655849) (lf 8855220868584682405918) (lf 3825655849) (lf 3825655849)) (node (lf 1761367) (lf 8855365006862502707272) (lf 1761367) (lf 1761367)) (node (lf 69827109511255) (lf 17248878696) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 122606218076303) (lf 7379409277394614468624) (lf 115462277578826) (lf 122606218076303)) (node (lf 4228309023) (lf 7527091329569755938856) (lf 4228309023) (lf 4228309023)) (node (lf 138003407855771) (lf 9150666044325327929434) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732084845) (lf 7305658325498614562824) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 128104447385737) (lf 6715371531134182948888) (lf 128104447385737) (lf 128104447385737)) (node (lf 7047028745) (lf 9371864818334892130348) (lf 7047028745) (lf 7047028745)) (node (lf 1810641) (lf 1157560353560641548) (lf 1810641) (lf 1810641)) (node (lf 3490065) (lf 7305604285601620901902) (lf 3490065) (lf 3490065)))) (node (node (node (lf 113261375783055) (lf 3244363) (lf 891806189405683734) (lf 113261375783055)) (node (lf 7583703057) (lf 7896026204447548293148) (lf 7583703057) (lf 7583703057)) (node (lf 7583965201) (lf 7896107283534492270646) (lf 7583965201) (lf 7583965201)) (node (lf 7584194665) (lf 1157533966891794468) (lf 7584194665) (lf 7584194665))) (node (node (lf 50029859676187) (lf 3375481) (lf 9002776810074652622884) (lf 50029859676187)) (node (lf 16711622825) (lf 9371783745845017919518) (lf 16711622825) (lf 16711622825)) (node (lf 135804653068487) (lf 9298239987019668127816) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310323383) (lf 1157559258209747018) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1315079681447624741) (lf 9371765723749927010320) (lf 135255768875116) (lf 1315079681447624741)) (node (lf 1056829) (lf 8855337967672552390696) (lf 1056829) (lf 1056829)) (node (lf 6241755165) (lf 725157614459142152) (lf 6241755165) (lf 6241755165)) (node (lf 69827243728991) (lf 9076689871766028861448) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 12483657899) (lf 7527091320773662916632) (lf 12483657899) (lf 12483657899)) (node (lf 181424653697099) (lf 9297978763947629002798) (lf 181424653697099) (lf 181424653697099)) (node (lf 15906676901) (lf 1157533965415399438) (lf 15906676901) (lf 15906676901)) (node (lf 3440927) (lf 134149948997646) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1188989886728962057) (lf 3195179) (lf 9076491719979493965844) (lf 1188989886728962057)) (node (lf 130304812884139) (lf 8855392002071987912728) (lf 130304812884139) (lf 130304812884139)) (node (lf 130306960629963) (lf 7822347324439237607470) (lf 130306960629963) (lf 130306960629963)) (node (lf 136904835915945) (lf 1044923634168954900) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 679963) (lf 3408225) (lf 90170288537626) (lf 679963)) (node (lf 134702591025301) (lf 8043735265026314502172) (lf 134702591025301) (lf 134702591025301)) (node (lf 12470512453668972429395) (lf 9372026953419035902006) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 68727597867123) (lf 1157559255793827878) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 51129237069845) (lf 3383707) (lf 129753513033766) (lf 51129237069845)) (node (lf 1126003273486385306) (lf 8855392005370522796062) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 16711885015) (lf 7896161339924160348238) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302812360920) (lf 1157562559697469558) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 127005338443943) (lf 9298113855443775946768) (lf 127005338443943) (lf 127005338443943)) (node (lf 9445588753034933305504) (lf 8855419032465845207080) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604047) (lf 1098966828892192776) (lf 8523604047) (lf 8523604047)) (node (lf 2105585) (lf 7305604284502109274124) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1207006483456327693) (lf 3359035) (lf 137448886583316) (lf 1207006483456327693)) (node (lf 25841409253391) (lf 7526983236581629083676) (lf 25841409253391) (lf 25841409253391)) (node (lf 5302214727) (lf 9298140893534214635566) (lf 5302214727) (lf 5302214727)) (node (lf 62129722466349) (lf 141300532297750) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12147990677) (lf 3309929) (lf 9076563780872066908186) (lf 12147990677)) (node (lf 11437512784544570728470) (lf 8043537107742221467678) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 119311307530389) (lf 8855419042361449857082) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104664461525) (lf 13288874054) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1302559) (lf 5829873768000938803216) (lf 9002920928561263624234) (lf 1302559)) (node (lf 12685058221) (lf 7379481348182792060968) (lf 12685058221) (lf 12685058221)) (node (lf 138003542139091) (lf 9298140914424935563348) (lf 138003542139091) (lf 138003542139091)) (node (lf 13946306041455445950522) (lf 9126985736) (lf 13946306041455445950522) (lf 13946306041455445950522))) (node (node (lf 89464347826477860678582280) (lf 9371648634557661675544) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 127008023109831) (lf 7600896322462261133356) (lf 127008023109831) (lf 127008023109831)) (node (lf 761945) (lf 1157518572118163468) (lf 761945) (lf 761945)) (node (lf 3244301) (lf 5682263785514463297550) (lf 3244301) (lf 3244301)))) (node (node (node (lf 43432789811215) (lf 3342661) (lf 1125984577425457174) (lf 43432789811215)) (node (lf 855780697969082510) (lf 9371702679952213475356) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 999913480378728590) (lf 8855355988668131672116) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1135039063399366828) (lf 17248239642) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 84628054252200188107210772) (lf 3457393) (lf 9076743924857162055706) (lf 84628054252200188107210772)) (node (lf 3825639449) (lf 7896017198347805163550) (lf 3825639449) (lf 3825639449)) (node (lf 65426781003799) (lf 7896161336625625464904) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826975260727) (lf 17249026170) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 999903581619609742) (lf 8043492064049366286352) (lf 135253487173706) (lf 999903581619609742)) (node (lf 8523341855) (lf 9150404808059149271080) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956933029675162) (lf 9372063002007264231514) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672121417788) (lf 8707628889501600137224) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8560081976655523119240) (lf 9371702677753190219800) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107668906183) (lf 8855392013067104190508) (lf 128107668906183) (lf 128107668906183)) (node (lf 2105561) (lf 88520215674894) (lf 2105561) (lf 2105561)) (node (lf 3424537) (lf 9224110705267177717774) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9346855575561) (lf 3457357) (lf 13288128534) (lf 9346855575561)) (node (lf 16174686383) (lf 8043618171436002656284) (lf 16174686383) (lf 16174686383)) (node (lf 14027448465) (lf 9298077847537477845046) (lf 14027448465) (lf 14027448465)) (node (lf 111225898279994892218925104) (lf 1157554857613033508) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 3959676955) (lf 3473785) (lf 127554355527716) (lf 3959676955)) (node (lf 34638576050203) (lf 8043681222930297585694) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108004270019068102) (lf 9372081006510169096264) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1117028512710705334) (lf 1157552661676752978) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 99517413531813) (lf 7896107262643771342864) (lf 137455463252086) (lf 99517413531813)) (node (lf 96718788214909369626001440) (lf 8855355982071061905448) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353243) (lf 88519813021704) (lf 16980353243) (lf 16980353243)) (node (lf 140204578889951) (lf 639588114377064460) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 33538124898341) (lf 9150404799263056248856) (lf 33538124898341) (lf 33538124898341)) (node (lf 119860593524939) (lf 7896044228741662457902) (lf 119860593524939) (lf 119860593524939)) (node (lf 15638257863) (lf 1157552657113350158) (lf 15638257863) (lf 15638257863)) (node (lf 3195173) (lf 9076707889463073259534) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 1220749) (lf 3211559) (lf 891794094777614356) (lf 1220749)) (node (lf 33538124849165) (lf 7896107267041817853976) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679437) (lf 9371783754641110941742) (lf 1679437) (lf 1679437)) (node (lf 1108013067185733798) (lf 88520618328084) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 79724190736521) (lf 3539285) (lf 16375513110) (lf 79724190736521)) (node (lf 16174686377) (lf 7896107269240841109532) (lf 16174686377) (lf 16174686377)) (node (lf 14027399313) (lf 9150512902146787754038) (lf 14027399313) (lf 14027399313)) (node (lf 1153054011597390000) (lf 765703206922960934) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 120407194837147) (lf 3244411) (lf 7453376408669798318116) (lf 120407194837147)) (node (lf 103916399583387) (lf 8043699237328807100446) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973401673) (lf 8855392030659290234956) (lf 5973401673) (lf 5973401673)) (node (lf 66528440393785) (lf 1157554862176436328) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 15369314469) (lf 9371846788543219826704) (lf 15369314469) (lf 15369314469)) (node (lf 2105535) (lf 8855364989270316662824) (lf 2105535) (lf 2105535)) (node (lf 16980353229) (lf 765700456466169864) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099733975230) (lf 81373255860236) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13490266249) (lf 3457325) (lf 91269397528596) (lf 13490266249)) (node (lf 130304812884109) (lf 9371909843336049639448) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062970472298815690) (lf 9371873826633658515502) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 132506789159081) (lf 1157562553120800788) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 5704491029) (lf 3539297) (lf 9002749782979330211866) (lf 5704491029)) (node (lf 1098979476296204436) (lf 9298122869240100470812) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14631485651) (lf 8855337977568157040698) (lf 14631485651) (lf 14631485651)) (node (lf 64329148440629) (lf 891806195512819754) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 85837127663781805736230924) (lf 5756068777307456864272) (lf 9076707902657212792870) (lf 85837127663781805736230924)) (node (lf 8389107771) (lf 9371909846634584522782) (lf 8389107771) (lf 8389107771)) (node (lf 16711885001) (lf 9298122896727891165262) (lf 16711885001) (lf 16711885001)) (node (lf 69827377979507) (lf 78074452492296) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 126455515512999) (lf 9372080975723843518480) (lf 126455515512999) (lf 126455515512999)) (node (lf 21743960140) (lf 9372026945722454507560) (lf 21743960140) (lf 21743960140)) (node (lf 17114587355) (lf 1157562552315494408) (lf 17114587355) (lf 17114587355)) (node (lf 3416479) (lf 7748380185467472363532) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13758505101) (lf 3375425) (lf 9076689878363098628116) (lf 13758505101)) (node (lf 91276186993368266130636814) (lf 8855148809891132719132) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 6375989263) (lf 9298276001523035996206) (lf 6375989263) (lf 6375989263)) (node (lf 1639378441399271468) (lf 141302814277654) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 2080579607) (lf 3309933) (lf 127553684439066) (lf 2080579607)) (node (lf 1107989974287311014) (lf 9297933719155262193694) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 134705007206549) (lf 9298239979323086733370) (lf 134705007206549) (lf 134705007206549)) (node (lf 1135043461982748852) (lf 17248632906) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 52228882915343) (lf 7822122127965194256400) (lf 111063962566726) (lf 52228882915343)) (node (lf 16980091037) (lf 8855220874082240544808) (lf 16980091037) (lf 16980091037)) (node (lf 122610245066955) (lf 9372062998708729348180) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578660539) (lf 9002704737087451774984) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 128104447402149) (lf 7600770210677578252312) (lf 128104447402149) (lf 128104447402149)) (node (lf 126458200178887) (lf 7600959372857044434988) (lf 126458200178887) (lf 126458200178887)) (node (lf 106390194915959185433296928) (lf 1157533965281181708) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3244303) (lf 747675606019391502) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1216014783430656015) (lf 3293511) (lf 765703198936973334) (lf 1216014783430656015)) (node (lf 3288719377) (lf 7895990175650529263644) (lf 3288719377) (lf 3288719377)) (node (lf 5436465225) (lf 9371909858729212428340) (lf 5436465225) (lf 5436465225)) (node (lf 8523751471) (lf 1157554856941944858) (lf 8523751471) (lf 8523751471))) (node (node (lf 972865490711117960) (lf 3178869) (lf 9224434971037418749978) (lf 972865490711117960)) (node (lf 12416639157) (lf 7822239229252087496734) (lf 12416639157) (lf 12416639157)) (node (lf 103367511432038939215052822) (lf 9371900862525073948744) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13798705064518622036022) (lf 1157554859894734918) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 270353) (lf 9371720687753653223440) (lf 135254024044626) (lf 270353)) (node (lf 12819292335) (lf 8043618178033072422952) (lf 12819292335) (lf 12819292335)) (node (lf 6241869901) (lf 141296371245064) (lf 6241869901) (lf 6241869901)) (node (lf 139105067180221) (lf 115457848393736) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1342104577880981547) (lf 7895990173451506008088) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 972891882211819656) (lf 9372080991117006307372) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2900082) (lf 765700456868823054) (lf 2900082) (lf 2900082)) (node (lf 3391773) (lf 9076545759876487626766) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1122313) (lf 3326247) (lf 1098959680723664916) (lf 1122313)) (node (lf 90673421238059478307602444) (lf 9298077831044803428376) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5167996941) (lf 9150485876150976970798) (lf 5167996941) (lf 5167996941)) (node (lf 62129453998121) (lf 9932382228) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7674638256168252850312) (lf 3539287) (lf 1044943972181000214) (lf 7674638256168252850312)) (node (lf 64325524299813) (lf 8043699236229295472668) (lf 64325524299813) (lf 64325524299813)) (node (lf 50033618231379) (lf 8855392018564662329398) (lf 50033618231379) (lf 50033618231379)) (node (lf 8255348851) (lf 17248337958) (lf 8255348851) (lf 8255348851))) (node (node (lf 119857371906203) (lf 3391869) (lf 8560235096289913225252) (lf 119857371906203)) (node (lf 138001528610987) (lf 8043708244528061857822) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901717) (lf 8855419052257054507084) (lf 8120901717) (lf 8120901717)) (node (lf 136905775554793) (lf 1157562558757945448) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1026919682631073957) (lf 7896134284241535614992) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 2105533) (lf 7896161319033439420456) (lf 2105533) (lf 2105533)) (node (lf 6376087639) (lf 9127862280) (lf 6376087639) (lf 6376087639)) (node (lf 1056895) (lf 747674506507763724) (lf 1056895) (lf 1056895)))) (node (node (node (lf 900812294652559497) (lf 3391797) (lf 108861583835156) (lf 900812294652559497)) (node (lf 8707709976289488486540) (lf 9372062965723380514840) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062970472097464460) (lf 9298113871936450363438) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8855486620552901755048) (lf 141298384551958) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 46732801155093) (lf 3260771) (lf 8560036932408750424090) (lf 46732801155093)) (node (lf 31339772698647) (lf 9371927859933582409756) (lf 31339772698647) (lf 31339772698647)) (node (lf 7852466261) (lf 8855355991966666555450) (lf 7852466261) (lf 7852466261)) (node (lf 68727329169461) (lf 1157540564364312618) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 103914386186381) (lf 7526956208386795044880) (lf 115460130095146) (lf 103914386186381)) (node (lf 4094009373) (lf 9371927861033094037534) (lf 4094009373) (lf 4094009373)) (node (lf 67626072694859) (lf 9298239990318203011150) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727732068411) (lf 6124985639985762959368) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 26940786663461) (lf 7379400274593406222360) (lf 26940786663461) (lf 26940786663461)) (node (lf 1468220762757857351) (lf 7527055302971760164908) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967038111) (lf 141296639590412) (lf 14967038111) (lf 14967038111)) (node (lf 3547567) (lf 115458116829196) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11611119757) (lf 3506497) (lf 738675003700232214) (lf 11611119757)) (node (lf 105015105904807) (lf 6715371533333206204444) (lf 105015105904807) (lf 105015105904807)) (node (lf 122609439695047) (lf 8855256909476329340980) (lf 122609439695047) (lf 122609439695047)) (node (lf 139104396091565) (lf 141304022384662) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 47830836387863) (lf 3244399) (lf 137449289236506) (lf 47830836387863)) (node (lf 135252682399910) (lf 7600842271570151194654) (lf 135252682399910) (lf 135252682399910)) (node (lf 1098997070630109332) (lf 9298077857433082495048) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2023543) (lf 17248698450) (lf 2023543) (lf 2023543))) (node (node (lf 86441664369572614550798358) (lf 9371648630159615164432) (lf 134153707094086) (lf 86441664369572614550798358)) (node (lf 4228341791) (lf 7379508369780556333096) (lf 4228341791) (lf 4228341791)) (node (lf 138003676356763) (lf 9372026971011221946454) (lf 138003676356763) (lf 138003676356763)) (node (lf 138555311210682) (lf 8560027915313891016712) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 128105521160359) (lf 9297870665461944008728) (lf 128105521160359) (lf 128105521160359)) (node (lf 7047028807) (lf 8855355984270085161004) (lf 7047028807) (lf 7047028807)) (node (lf 2105567) (lf 1157552656979132428) (lf 2105567) (lf 2105567)) (node (lf 3408145) (lf 909805195020648462) (lf 3408145) (lf 3408145)))) (node (node (node (lf 113811198828687) (lf 3539273) (lf 1107976775717404694) (lf 113811198828687)) (node (lf 7583703085) (lf 7379517370382741323804) (lf 7583703085) (lf 7583703085)) (node (lf 5436448785) (lf 9372062981116543303732) (lf 5436448785) (lf 5436448785)) (node (lf 201218144714798) (lf 1157516374705487908) (lf 201218144714798) (lf 201218144714798))) (node (node (lf 1269787) (lf 3211639) (lf 7748380198661611896868) (lf 1269787)) (node (lf 12416622761) (lf 8043618172535514284062) (lf 12416622761) (lf 12416622761)) (node (lf 122609976631495) (lf 9371909869724328706120) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204444672183) (lf 1157540566511796298) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1319057) (lf 8855220860888101011472) (lf 135255500439656) (lf 1319057)) (node (lf 17114325167) (lf 9371783751342576058408) (lf 17114325167) (lf 17114325167)) (node (lf 8389369941) (lf 141303619682337) (lf 8389369941) (lf 8389369941)) (node (lf 9445872510601273245884) (lf 135249057988616) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 102816082665643) (lf 7379508360984463310872) (lf 102816082665643) (lf 102816082665643)) (node (lf 1044953874766045320) (lf 7822239238048180518958) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16443580645) (lf 9530515470) (lf 16443580645) (lf 16443580645)) (node (lf 3522845) (lf 115458251046926) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 40134926082057) (lf 3506473) (lf 84672327663636) (lf 40134926082057)) (node (lf 95119232770189) (lf 8855364980474223640600) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947084) (lf 9150503890549486485550) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1621361843598065704) (lf 909815645347594260) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 679957) (lf 3539291) (lf 1126015363751493654) (lf 679957)) (node (lf 11363716799950966136852) (lf 8855364982673246896156) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 6107619411) (lf 9371909859828724056118) (lf 6107619411) (lf 6107619411)) (node (lf 8255332435) (lf 1157540564095877158) (lf 8255332435) (lf 8255332435))) (node (node (lf 1286173) (lf 3506557) (lf 111061815083046) (lf 1286173)) (node (lf 1126004373065261226) (lf 9371873817837565493278) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 8120901657) (lf 9298276018015710412876) (lf 8120901657) (lf 8120901657)) (node (lf 136905641238745) (lf 1157560360539963508) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 161631833489447) (lf 9371873810140984098832) (lf 161631833489447) (lf 161631833489447)) (node (lf 1450145) (lf 9150548923247225389096) (lf 1450145) (lf 1450145)) (node (lf 6376054863) (lf 1044923633363648520) (lf 6376054863) (lf 6376054863)) (node (lf 2105599) (lf 909804095509020684) (lf 2105599) (lf 2105599)))) (node (node (node (lf 42334217707533) (lf 3424567) (lf 129752305074196) (lf 42334217707533)) (node (lf 26941189349415) (lf 6715326497336932417564) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436465227) (lf 9298122879135705120814) (lf 5436465227) (lf 5436465227)) (node (lf 1941613) (lf 1318934) (lf 1941613) (lf 1941613))) (node (node (lf 12147957909) (lf 3211625) (lf 7305676349792728727578) (lf 12147957909)) (node (lf 65425170161687) (lf 6715371534432717832222) (lf 65425170161687) (lf 65425170161687)) (node (lf 7852433429) (lf 9371873833230728282170) (lf 7852433429) (lf 7852433429)) (node (lf 139104933028053) (lf 1157560355573907498) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 8117414157133615939732) (lf 8855121781696298680336) (lf 135251339690026) (lf 8117414157133615939732)) (node (lf 12685107373) (lf 6420241649148895789096) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608357357961242) (lf 9372081009808703979598) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 69827243499579) (lf 9224038644374604775432) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 31338833174537) (lf 7895909108658213191704) (lf 31338833174537) (lf 31338833174537)) (node (lf 118211393167559) (lf 9371729710346070769708) (lf 118211393167559) (lf 118211393167559)) (node (lf 778333) (lf 747686058225090572) (lf 778333) (lf 778333)) (node (lf 3293449) (lf 135249326424076) (lf 3293449) (lf 3293449)))) (node (node (node (lf 918828892453732493) (lf 3195205) (lf 945840589646282774) (lf 918828892453732493)) (node (lf 7010555477762724118670) (lf 7895963154052764991516) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 999913480378728646) (lf 7822320306140008218676) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 130307497500845) (lf 10335035418) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5838921751) (lf 3342703) (lf 9002902905366661087258) (lf 5838921751)) (node (lf 3825655833) (lf 9297942726354516951070) (lf 3825655833) (lf 3825655833)) (node (lf 65426915254295) (lf 9150512912042392404040) (lf 65426915254295) (lf 65426915254295)) (node (lf 69827109511223) (lf 17248911468) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 122608365592719) (lf 7526983229984559317008) (lf 127556905664586) (lf 122608365592719)) (node (lf 8523341879) (lf 7822239234749645635624) (lf 8523341879) (lf 8523341879)) (node (lf 138003407790235) (lf 9298239996915272777818) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727329366077) (lf 9076545756577952743432) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 128105521160329) (lf 7379454317788934766616) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135754527527676485877768) (lf 8855364991469339918380) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2105565) (lf 1125988426924900364) (lf 2105565) (lf 2105565)) (node (lf 3522833) (lf 7453178238191565750286) (lf 3522833) (lf 3522833)))) (node (node (node (lf 927837191354318991) (lf 3293515) (lf 909820588183601174) (lf 927837191354318991)) (node (lf 11879702701) (lf 8855256896282189807644) (lf 11879702701) (lf 11879702701)) (node (lf 14027448525) (lf 8855337975369133785142) (lf 14027448525) (lf 14027448525)) (node (lf 7584194641) (lf 1157536165915082788) (lf 7584194641) (lf 7584194641))) (node (node (lf 3959660571) (lf 3408249) (lf 108862657576996) (lf 3959660571)) (node (lf 16711622809) (lf 7600959365160463040542) (lf 16711622809) (lf 16711622809)) (node (lf 9076798002144061571270) (lf 9372026963314640552008) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144050661371723990) (lf 1107996569813041226) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 160531650773029) (lf 8043618164838932889616) (lf 137454792163436) (lf 160531650773029)) (node (lf 466993) (lf 9150485872852442087464) (lf 466993) (lf 466993)) (node (lf 8389369885) (lf 1157503178686709768) (lf 8389369885) (lf 8389369885)) (node (lf 8523800671) (lf 9076707886164538376200) (lf 8523800671) (lf 8523800671))) (node (node (lf 12483674283) (lf 7600878297068635340824) (lf 12483674283) (lf 12483674283)) (node (lf 181425459003467) (lf 9371765740242601426990) (lf 181425459003467) (lf 181425459003467)) (node (lf 16443547813) (lf 909815644944941070) (lf 16443547813) (lf 16443547813)) (node (lf 3490079) (lf 135249460641806) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 11342585993) (lf 3244331) (lf 9224065672569438814228) (lf 11342585993)) (node (lf 130303739125901) (lf 9298113859841822457880) (lf 130303739125901) (lf 130303739125901)) (node (lf 121509793849485) (lf 7896134300734210031662) (lf 121509793849485) (lf 121509793849485)) (node (lf 136904835899561) (lf 1157552657516003348) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1220629) (lf 3440993) (lf 7305649328194964455450) (lf 1220629)) (node (lf 134702322458773) (lf 8855392004271011168284) (lf 134702322458773) (lf 134702322458773)) (node (lf 120410953392339) (lf 9372062982216054931510) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528306159701) (lf 1157560355305472038) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 33537051025421) (lf 3408255) (lf 134151559610406) (lf 33537051025421)) (node (lf 1126004372998013082) (lf 9298113863140357341214) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14564384921) (lf 8855392031758801862734) (lf 14564384921) (lf 14564384921)) (node (lf 9445854497302812229816) (lf 630578716099051528) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 127005875314855) (lf 9371900831738748370960) (lf 127005875314855) (lf 127005875314855)) (node (lf 5704884297) (lf 9298140890235679752232) (lf 5704884297) (lf 5704884297)) (node (lf 6375989279) (lf 1157559253780561928) (lf 6375989279) (lf 6375989279)) (node (lf 3187075) (lf 8559982881516640485388) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1207006484530069517) (lf 3391803) (lf 7453376399873705295892) (lf 1207006484530069517)) (node (lf 3154468903) (lf 7600770212876601507868) (lf 3154468903) (lf 3154468903)) (node (lf 43435743043599) (lf 9371927869829187059758) (lf 43435743043599) (lf 43435743043599)) (node (lf 68726792233005) (lf 111061479538710) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14295474325) (lf 3342697) (lf 9224137733462011756570) (lf 14295474325)) (node (lf 93696104730989123407757334) (lf 9297915704756752678942) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007206611) (lf 9150566947541339553850) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664461493) (lf 13288611910) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 17044242358287) (lf 6198808649475800924176) (lf 9076707904856236048426) (lf 17044242358287)) (node (lf 12685058205) (lf 7527055300772736909352) (lf 12685058205) (lf 12685058205)) (node (lf 121510733439131) (lf 9371927890719907987540) (lf 121510733439131) (lf 121510733439131)) (node (lf 13946297033705831219258) (lf 1044909887320145928) (lf 13946297033705831219258) (lf 13946297033705831219258))) (node (node (lf 89464347826477860678565896) (lf 6198817661073102192664) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1035945575865450695) (lf 8043618180232095678508) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 761937) (lf 9395511308) (lf 761937) (lf 761937)) (node (lf 3293453) (lf 6272559595874242691086) (lf 3293453) (lf 3293453)))) (node (node (node (lf 43433863553039) (lf 3162439) (lf 747687700647411734) (lf 43433863553039)) (node (lf 855780697969049742) (lf 9371720694350722990108) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 999913480378695822) (lf 9371864822732938641460) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1080994217999302828) (lf 1157533966220705818) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 84628054252200188107210760) (lf 3482023) (lf 9224317877447106904090) (lf 84628054252200188107210760)) (node (lf 8120639541) (lf 8043591150937750011934) (lf 8120639541) (lf 8120639541)) (node (lf 65427317907479) (lf 8043735289215570313288) (lf 65427317907479) (lf 65427317907479)) (node (lf 65428660084791) (lf 909835987185123398) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1318945) (lf 8855148803294062952464) (lf 137452510462026) (lf 1318945)) (node (lf 12819325111) (lf 9297978760649094119464) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029609626) (lf 9298276037806919712880) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792886373586534460) (lf 9002776794681489833992) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8560118005452542083208) (lf 7527046284777389129752) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119310502125705) (lf 9371900847131911159852) (lf 119310502125705) (lf 119310502125705)) (node (lf 1777825) (lf 141296773808142) (lf 1777825) (lf 1777825)) (node (lf 3473689) (lf 91268994875406) (lf 3473689) (lf 3473689)))) (node (node (node (lf 44531361882121) (lf 3293523) (lf 13556596758) (lf 44531361882121)) (node (lf 11879686313) (lf 9297996768450533867548) (lf 11879686313) (lf 11879686313)) (node (lf 14027432137) (lf 9371864823832450269238) (lf 14027432137) (lf 14027432137)) (node (lf 132507057856721) (lf 1157559255659610148) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6107160603) (lf 3506553) (lf 129753378816036) (lf 6107160603)) (node (lf 67624193450027) (lf 8855337962174994251806) (lf 67624193450027) (lf 67624193450027)) (node (lf 1108007568621101254) (lf 7822347340931912024140) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1144050110474928310) (lf 1157554860700041298) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 11611218085) (lf 8043681215233716191248) (lf 9076707920249398837318) (lf 11611218085)) (node (lf 1564861) (lf 9298077839840896450600) (lf 1564861) (lf 1564861)) (node (lf 14832853149) (lf 141296371154952) (lf 14832853149) (lf 14832853149)) (node (lf 140204578889919) (lf 6272532573176966791180) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 24741897609229) (lf 9371765728147973521432) (lf 24741897609229) (lf 24741897609229)) (node (lf 119860593524939) (lf 8043618181331607306286) (lf 119860593524939) (lf 119860593524939)) (node (lf 15638257831) (lf 1157554856136638478) (lf 15638257831) (lf 15638257831)) (node (lf 3227941) (lf 693635708220522516) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p41210 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27c95692b10e1a23dc47c87a70f52243c46d867d0b7e11d43af89750666013494952b1a512027c3cb879b193e17741cd8395255f145c07489fea55b4a2404f87990f2e1e6c64f8ca1072a0e3c34d86ab054a3142955d19903d54a263cb879b193e48545b082e3091a1e743cc865b0cba4a64650878d0bba0e6c1ca92a719264a2495592ad0e1a1aac62892af25624aa44ba801113fe02ec07652a98bc20e6c1cc92a8a5631e743cd8d9923be18b2957c7970f3a3274139879b193e0b8c94c86370f1a003c0df8813102a1ea43d588db0fbe19f42e2847108ea038463d8975005227fa956c78d0f321e5c650879b193e4a64246921516c20b8c95392890f3a327413986370bc217742e085090a2619f464b8c7b11b61ea42f58813077606fc00783e6a5571e5c3ce8c9d04e61e6c64f82e30f32196c32e92990c6e1e342f0839b073223e447e87a90f56236c40a867d037e11d400789752553013404852a78d52143c2b7870d0972220447b5289a42a1e743cc865b080e19740fc92990f2e1e6c64f8ca119264a2470f84c31e161aac952d2a3074d4a263cb879b193e101c3cc8ca10f3a18b42fd863507924a9414586ab0d8e49b494452a587424a8e42e92a1a3f205ea90ac79d0f3219743cd8395071e485436391d102fa0a8294fd1fb032d4a76400923d9132216a90ac7970f3a1e6432e8395253a48f20bace7b02ea200e4019215074d4a763cb879b193e1e649458ca0a47b48f4628529b8c0a17aa94cc7970f3a32743cd8c9f0c1631ec3068b610c1217842ee9297804e0fba94ac8fb12251f8e3d787e2a52704ec53d529182fa076a947c69b05494a3614f86c6a5171aac76c52899e2e3c64349928787464a162f388552507240c45452818d560a8c628527f9d6637440ff8e7ca4fb17741cd839501d149ee0058232a4f33acc11f8e9aa4ef10f47765275862e0452939c4fb078d471e20791c6a4e317842ee800107dd259620781ff00fa2592937c8050f67240c3d9526d8f321e5c3a4855523c5481e4079207076549ae148817aa4d31e743cc865aa4cf1e5c2d885e4a4cb0d4c169837ca4c709fc0be81d8a4c30e1c2e7815aa4bf171c3bd891b113549764178298a4b7128c2ad49c180be01744e0468b8f3a1a2a92cc9c700b6278a424c84906f9465e2f3919703d1495e33a866e93ef03644fb4acba4ae017c02e8acaa4af2bdc02d8c08a4ab05f40f152538fda0c143d68842a4a31ebc453524f8f5223e259ccb6106b62ce2926c91110490a4e1a58292a48f05ac2c4805502712206488888091471eb445185c69237247448d429386420b4c1be92470525492e488882ea4930df4923c82f12222122922c5270e4118a631487229b6736d46d9839ca48709fc19e817d04513a0e7418e85073949060b692310bba0e7291fc8fb106148f60be833d054548ee2ff85eaa47317b42f55237867a09fc1ce52358bea109a072c16d01c93a8e7528ea307393a1e7438e89073938361af83149c17382c706839ca4670fd48e1d1c303d548c60b680ea8f8b1f144828872a3db179c8f68194a45f01a43e38862a4570ccc915522d80d220243e3c8f10f8d20f648e883ca4571e442bb837d024e2124914c9110fcd489e1be88dd11be2132321c7910f2a190a912c8f1120d488e2e38891123a226a910c5f70bd5222648e8888a43f206c460c903118148763ce87990f2e34dc3338d2e976b1e645da8c189bd308fc1218de898371e743cc87971896311431c8c1a96d71a3c2f34b698bc20e6c1cc804d01192d8e3ce879b16d62d8c3058b6890cf2264433521b847a07b290cc6d90c220eca8fdd1db1009338e3cd85dd0bae1a6c26984b719c5208e3ce879b23f51e963d28822a42f208c1d192158f4a2172909c005045148461fc91c303d9483e1fc920da3760ec2905c7a5101d482640783b5240f1e944345205920a1f12901c43f239548063ce879b0c5618b41e481ad076206548ffc867113220328fec79d0f36183c3088c98a3f7183c3088d4aa397472c2f3487591e221d28fcc7a5100547de8ed881aa3e71e743cc91f2990b19ac3338c8490ff226443f51f5806e37428f9c2190cb947c611f81e8a3df179c8f6c807120a22aa8f5c1b502f147a61218198a3cf10f477551e5879e0ec28f1ce5d013238ea8f0c79b0f2e0e541c382c50df1477e2f4879d0f3617842ee85fd07ce18d28eec5dd0bae002c26951db92061fea8ecc79b0f320e541c786c723a20a828ebc9030f7547563d183f6a3a7465443a51d18f361e6426186c4a39f1b8462451cd8db234d28e5c8b11cc347041fc4bb58f3a1e647308bb4a39310348e3c3f7238b46d41d151c39042470644c88768f4721dc2f387a311612e8e3ce879b0f2e2eac5d18667169146fe1fc91bd876a46ee8d08872a37310348dbc3f7074e46d643891b3920621528d8c79b0f2e13cc37b51af810e01d2730c79d0f3218f431f8c429c83398404c8e40976b2ed431c8bb2a35b0ae40cb51ab823201028d4c40d074d469e34685e6a34b179c1da91a3915646864828860a33f179c8cb81ec903f23c440f47a18f42467645685e6a33713e437b51998bce465e40f919591e222b28c9d18b0332464640e918f920a201a8c6cecf0d223b628c5c23f03d9462611f8eb0a30f180c37c518587320e540cd81daa30717842ee83b707c9) (ReplayFast.packedGroup 6 0x1e7464e879b193e325c63d860b01661e646508395071e01243558c51099a31fc31c8f0725324ac606182aaa5331e743cd818b02fa18d25b0c09f09a513363cb879b193e02d44ff82e502ca325c63d85130f3a32742388b61253200c402a804d14f625d413a84cd0f9e1f443e987a70f521eac3f387dd109a22840a680dea53302cc92ec5e10bae10c26b6c7af103101263cb80b513fe05d43ce8c9d01661e6465085e10bae3c4431c8c7f16c201242184b618f2e02d44ff8c9718f6003c00992a912e902d690a87970f3a32743cd8c9f192e31ec305851301661e64650878d07320e3c94c8d6d24fa027c05d80b518a229ec19682df0e1a2d8447b82330f4e05c492e4d6da42a1e5c3cd8c9f0f3232843558d6d18a14a660ba92150f2e1e7464e879b193e02cc3cc8ca10bba175c5dd863b1e221aac62880bb09a505d690a87970f3a32743cd8c9f192e31ec305851308e21e64650878d0bba0e6c1ca869b02ea17bc3639299177609bc31d83310cfa236446d87a70f52243c47c875f0e1a15dc1728a7b13fe0304074529982ea17bc3cd87990f3a325c31586c70bfe18d434d921501661e5c1cc8395071e498c0be800f046601244ff8d6d817649f2024c0310f2e1e7464e879b193e325c63d860b0a2611c43c682e50e1a23e43d48b6102ca1f4453d804912ea09d40424b6180621e5c3ce8c9d0f36327c64b8c7b0c16144c3cc8ca10f1a4ab46b6863912ea013463f41758d36485425487970f3a32743cd8c9f192e31ec305851301661e6465085e10bae3c1c31d8639177631fc2188031009a01544ba8a7b1ada0b8c16f8b6118a205f40ba52158f321e5c650879b193e324c354879d193a325c63d80b30bc2175c1cf8c7f08624a6495792151e214a662eb85e101661e5c3cc8ca10f3a327464b8c7b073e31fc218879b193e182c78392158c76014c5dd4c9781661e5c3cd8c9f0f3a32743cc8ca10bc2177464b800f242a31fc31c929919261aa478892b107dd4a663cb879d193a1e64650921518fe18e464b800f016617841cd839925324afc0488dd112ea00d405f8a7aa57f001c94ccc97001e17743cb879d193a1e64650921518fe18e4059839b072a4a6295ec00709a54abe2f792aea42b02cc2f085d7242a10c2957c79b0f321b1290ac0b3242a325c00787970bba0e6c1ca80072533388407689ff01b6392290ac0b30f2e1e7464e8799194217842eb863b1776014c2184d6d8f321e5c65083330aee1e7464e847504ea059c3cd8c9f0f1a0e6c38688f711f21e9c3d487e70fa2227c09280810b8e03bc0a3805924c22bb264bc5e10bba325c30483ef0f2e1e7464e879b193e325c306802716c105363cc879719421e342e7839b070e15dc19985c7024a0df40a680ef02b22bb264bc0b30f2e1e6c64f879d193a1e6465085e10bba175c1cd8395192e18ec31c8bbb18fe35b494c84310062013402a897514f6059c13a8577066613343e787a70fce0494093809f255e48526b6c7970f36327c2ee839505ca35b491889fea5331e5c3cd8c9f19261e6465086a9253236646cf92b18bde1b1294cc7970f36327c649850f0f323284354878d0e1a23e43d487d10f3a327464b863918fe18ec5dd80b30bc2175c94c8431099b00c4026897502ce133264bc0b30f2e1e6c64f879d193a1e64650878d1b363c1c1f092992562236c3d488f91ada325c64986a90a1e1c3264bc7970f36327c0598d9b1ada3c1c1f08ee7079212a464b850925770ecc95cc3a5256f46cc42f4d6d85c60b945b0802d13fd325e0598d9b1e0e0f843cb879d193a4a6495888db0f5223e43ee8d6d0f36327c3cc8ca10f1a17742eb870d0e161a6c3558c9709a6314406f80bb13fd4ac605987970f3a32743c685e10bae173c33e846d08d211d463f8c8b12ea10c4043845ea53309cc13a8b61005625d2940c5dd072a48c264bc6cf01661e5c2ee85cf1e0e0f8477384ff09c2325a90ac0ef01661e5c3cd8c9f0f3a32743cc8ca10f1a17842ee85d707360e3c04f84d3026e1a6c53d870d255a046447c863b0c721ea45dd8c7f0fa210c4026897504ea133623a808481671e5c3cd8c9f0f3232841ca838f253202cc2fa85ed0be64a0478540b38f2e1e6c64f87990bba175c90a80b30a1e145c64989ff0992132c05d86c6816748543cc87970f36327c65085dd0bae02cc34d86a90992324a059c4cd013e4a6431b87970f36327c3ce8c9d0f3232843c685e107360e640598a7b02c615dc19992ad0ebe0ddc17182e5121e245c5b089ff0f4e1eb446c87ed0cfa049c2388475006231ec4ba802d012102ce266809f0f3a1e6432d865d253218dc3cb879b193e32743c692b10e1a23dc47c88ff0f4e1ea43d6890f11b61f8405989ff02ca038400792a912ea4ad613a84750cf902ce3cc879719421e3405a80b3192631442b792b3865a1d7a958c2e505be27fc0598c50899b48543ce87990cb619743cb85d707360e3c26692b114f6015409d52b1a53218dc3cb879b193e1e7464e879919421e342ee839b072a15dc199875f255a243c1bb82e305ca1e9c5b089ff11b203b433e802d08e231ea266c7970f36327c3cc8ca10bba175c34d86a9099a324a956c3330aee1c343af929391ee4a26488890ea42b1e743cc865b0cba4a6431b87970f36327c64e8ca10f1a175c1cd838f242a2d8417182732512)) (q (ReplayFast.packedGroup 6 0x3342783c5dd0bc20f9c3ce879b0f3217bc319928d1421359e9708f0695231e743cc87971522359c6b152e18bde1e6c3cc86c701861b1296fc399071e08cc5488d18a5bb05e496dc28b0d8d4a7694e83a4a5b302444d14f07808634549408f06a5af18445d34f0787320e5478392d58016078a783c5e10bba0fbc3cd87990f2e317c78386391aca33f45188bd5975a182c5ea52d3853e001c1144f078bc217741f7879b0f2e3c1c6cd83d5259e33ea968c40d1df14b3e3068b7aa59b00546cc52cb945e1b6451352bf8f321e5c3cd8d650f3a358c2f085dd07de33f430580131b314ab63cd87990f2e359436c8d52a3bf171c386924f113d359e31e8be69a331e643cb879d1ac617841cd8399071e024411989a717ce00dc31e8dd09a2b17cc9344a918f3a1e5c5484cd187a23b9263dc79d0f3617742f083e70c661e5c67d8a2f1756005c2664c5f8f3a1e6c31987971ac228b45d38cf70c222f5600b8d98952318e431f8be494231e743cd85e10bba0e641ca81d907ce17fc315482f8d560cb414b870d105e244447b498b874e091694e8178841f1e743cd85ff03a218b2021d2bf048a083c3cb87991a361e7468a879b0bae0e6c1cc838f008628441198bd50c7637446cd800302762a44019898b003e00843194a1180864afc3048245041e1e6c3cb8d190f32346c3ce8d150f1a17741cd8395006200040038c7b1b36359c076863b14222f5428b82e5008a1c344c5890104ea11d40428b818f5e1f5a021d2bf0c120914107879b0f2e34643cc8d1b0f3a34543c685dd07360e541c7800f2596001c0768a110a2e0b945c0898b008a010c5ea8a910c76388495680ab0d360aac62f4b818f2e0e6c1ca800f0bba4b2c00380ed14224afc1cc824523be2e040ec85ff0026334431085eaa597003c1ca8399048a1e5c8ef8b8103b2083c3cc8d1b0f3a34542f085d707360e3c119809117aa262c31d927f1ba200cc03e8a911bfe04e412881f1020a01c28efc00f048a083c3cb87991a361e7468a85e10bba0e6c1cc8395071e477c119809117aa262c31d80111cfa37445088173006603b462f80bd1521477e3cd87971a320b8c0d6800f257e182412287991a361e7468a878d0bba0e6c1ca838f000e03b48ef8a110c5a145c00885ef13160aac022804318be2f5454886ab0c764ab2962c0111b314afe3cd87971a321e7468a92bf048a083c962838f073208cc964c395258f00040f152c5848a083c3cb879b1a321e6468d879d1a2a0e641ca8bd50c763c1c305860d19a22e04961c02703c509160048244a583468c2f352bf9702183476a4d098f361e6436342458f361e5c68c879d1a2a09143068b8102fe1e5c3cd8d190f3a3454122860b19a218345c082951316083c3cc8d1b0bae0e6c1c78bd50c7637440198a91001604ea14ac5e107360e640158090848b09143cb879b1a321e6468d82950d52342260dc7990f2e3b5c3aa8edd102b1d2c408c31323c50a5676c82459daa4a5c3cb829518be05c43cd8d190f3a1a6c14f92bf170218cc17187970f32346c1c785d7073604ec54883330aee058c2ee8395102a262c122800f002203b450842458f3a1e5c68a847504e61e6468d878d07320e1c0df881110261e9c3d4890f0fa2212c3af808306fa0164122825f183520563ce87971a2a09cc3cd8d190f1a17841cd83990122003c01481bf1422205428b87ab11fa1c3295fc797052a060c62f52978be21e743cd85ff038e18b214ac79b0f320a2c76a85f10d8e1e5c3cc8d1b0f36346416f832d0d5605c43c68295105e1e9c47b870d0a1e34268ee8d08a42b1d2c78751d38bce474c1fa4d918746327e94e8176992f1e6c3cc85f30d8d31ee3cd87971a321e6468d8395071e1a6c35586a918be3424155809f018202ec5488a1102c615dc19981270a2e0b940708c518fce24443ed4bbb8f562372107c7990f3a198431b879b0f2e346468d878d0bba0e6c1ca838f041e013c0038a9118a200040768bbb1422317c28b82e5255a1a6c00482aa98a31e6c3cb8d190f3a3454304860b24e233425ddc79b0f2e346416f87991a361aac31b878d0bba0e6c1ca820f009e001c54880ed255a145c508420f8c6e1e6c3cb8d190f32346c3ce8d150f1a17742eb839b072a0e3c1078005031205fc0058c5f170203b409d86ab05be18345088a910a2e4ab2107c6370f361e5c68c87991a361e7468a85e10bba49a42f685f3041e317c3558f0b0c16183466892971701083e3cd87971a321e6468d879d1a2a1e342f085dd072a0e3c15580b70186000c05e8a111a120fbc548851705ca1aa41078cd092eb0e641c78189104b000411946358f3a1e6c7858e7f03aa18ce31a85e90c6513366c883cf1b31083e30592ac82eb089432e414d811e000404640b587320e54059c1db000a0782024c79d0f361e643cb878d0bba175c6508c9d193e325c63d84710a26182c90a8175016a27fc0b282e500922eec137863b0cfa236c3d487dd01662d8407040b3816600c43cb80b513fe325c63d85e107360e640078013012225d2059c7970f3a327464b8c7b08e21e6c64f860b0f3232840248bbb0c761e34137867d11ba1eac450884d11b61ea43ee88d90f4e20943f3817501663c443558c51066202d44ff82e502ca48542898395071e083c0b882ab013e030406e814d14f501263cb8175242a) (q (ReplayFast.packedGroup 6 0x1e5c03f858f1a9e17742e785911a620e1c1cd85951666057422884f9091a1e646b18577121e03bc1f885bb00b201ac4d1806f188a099c3e687b1112214e4392852b094a045c08985d7071e0c5c0f9840325b2195c10c91d909a6000c26647cd824e1e643cb879d1ac60ccc2bb816307320e541c783870f9a1f940418123001e036c9208a2c80ff14ac4878117022614ac5bd807ea5c708a432e52d9a4ca17842eb8431080501fe48780ef022e49943ce87970f32358c2e7839b07320e3c1c38317080a100c96c807f021e0574037845103e6002c0018233099b18dc266407fa4ca1e743cb85dd07360e540748dad00fe28b296cd2650f3a1e5c2f085dd0bae0e6c1ca838f013e03a451680ab18da0a8415285f723e610c2959c395070e0b1430182c896f714ac3f3c7990f2e1d2203fc7970f361e746b082e50a2e1e646b183330aee058c932878d0bc20e6c1cc81230fce1e9c3ed889d01c2171c007807f25b1243e3cc87970f3a358c199857702c649943c685e10bba175c1cd8395121e4acc51680e9013e20ec0918e690fda359c3d6891716f61d7a959c1270f2e1e741c385cf073605640638b329b5f1e5c3ce83870b9e049c1cd815916661e646b1879b1ac21e342ee85d70a2e0b940678d4f093e13ec2ae86cf0e4a36bc34d84c89b5f0ccc2bb875b25261c2262fc49f0995243e04c81278f321e5c3ce8d63066615dc3cd8d610f1a0e541c792e30f4e243c0938daf0c6e4acc3af8c6d0d36317a6d7d2651b5e39243cb879d24ca0e3c1cc812704662f941058e2a98bf1aa415580c31a89049e002812696c3027c05680e914590b7e2168a9100850a6635582df0531049e97187a70fce1e643cb879d1ac615dc0b192650f3635842f0839b073202444d192ed1a8a049c34d86ab18da2d8496b803317ca05f49748cf718be02ec97852e98bc217749744b618f3a1e5c9768d450bba175c5b041278f3a1e5c97187a70bc2243c3f387991ac60ccc2bb878d0bba1d7c31b92ef024e4ba697483ee824f1e5c3ce839b072a177404f80ed145a02ac63685e10732499404889a319ee317c093817d00662f92977c7970f3a17841cc839b24ca02444d187991ac615dc0b185d725dd4bc63cb879d0bc20e641cd92650122268c2ee839501da35ec0098a2ca5db1e5c3ce85e107320e6c93280911346243c3f387991ac60ccc2bb81630f3635843c685d70d521d7c31b92ed25df4b5c01a843100854bb63ce87970bba0e6c1ca809f015a4bb2093c7970f3a17841cc839b24ca02444d187991ac60ccc2bb81630bba0e540938d73013e004c976c0ed14594ba62f887970f3a17841cc839b24ca02444d192e30f4e243c3cc8d630aee1e6c6b0878d0bba175c1f385fd0c5a36bc019803517ca010c0be843118da18dc95952e38f2e1e740b192650f3635843c685e10bba175c1cd83990fb623dc9718a2d0a2e0b9406f80dd001e027c05680911a8a268c0098cf707de134c34d86090e194b8e93e8399072a0e3c1c3800324814b560b292e2a55323ec3ee529985423422932cc6f0f3a1e5c3cc8d630f3635841cc8395071e00240038001054231b43558ed91a1217bc93881e318bd3a7674e8ee8a3a3212c1be518982ca03840428ce78fba23ec3e840c19a8a0304636491d8bc2175c6b391d10be6109a442c7ad110920ee3cc87970f3a358c3cd8d610d521aac6a280bb18d91ebe3d7883a906b247441a4c6f87320e541c78387000249025f5d23114592dee31b8430934b22943f0482f8f560f3c8c48e988f573a4411f8ea8899b027c3ce879b0f321e5c3c685e10bba0e641ca838716f60f9c26686090bda18ac31992990bfe17ec50882190cb6498c12c92a919ce20bc6b089a518de3124238816704ea0cb433e88dd0f56213493282cd009120be2ee85e107ce17fc6738387073209643cb92e90a2620bc5f583d11b0a08fc6c44e9d87a2367a417c6090f1a0b7c4174ce7870e0e6412c879b0f2e33ec62d8c130d563ad411f8e9c899b17742f083e716f613343cd879719a233ec67392d51e161aac0618c5aa5ab17743cb85e107ce33443cd8cfb07320e5496a92c4a59b183c96652eb9dca10f477852e9870e0e6412c87971dd23a4475486ab047e2faa96bc333024d4ace35592b2a51b0b7c3864b7b8f361e5c2f085dd07ce3c1c6688cfb1e0e0e641ca8b7b251a078a5bdc5dd0bc20f9c78392c51da913363cd879909521334354800325d617742f083e70f3a1e5c1cc83951b3e3ba41e88cf700164b5c5bd81e30bda284296bc79d0f3606b430686331e154b3e3cd879925d54b163ce8797258a182c96b52c58f3a1e5c9678cf6a4ab0e641ca9254a55f183496252998f3a1e642f6865c899b4ba426652958b8e02043e988a098f71fc444d44cd80061332517c7dd11f6227a266c7970f3628bc3ce84a90f3217842ee839b07320f9c63d8cfb000e02444d28013099a17b4957865d1422367c94c9294a5d31e6c3cb92e90d5e02dc63747d38f561f4a44bc7af112d4ba625480b725d14bae2f986c4a5d31e6c3cc87970bc217743648ee900060f9c6cf83d119f54a563578c6e8fe324743f847bba52a220a3cfc8710f3e1eec02052e780020f9a972c5ed24d1359e0018d66a5c70384628812691df241447752e18f361e5c30086f8a51b1e6c3cc829f0bee1b1a668c4cd07aa) (ReplayFast.packedGroup 6 0xe5454080ed07de28c467e860b1b32005c5d6818303c52a063cb87990f3635940358a8116c3182c3068cfd004e2eb2557c66918952a0654087990f2e24745068c71072a0e3c05a81c505412a063cc87970f36359434d8a8105ca145c3c6870d11f223ec46d806b0bc217742eb8bad04e600040838dcf07ca3b9467e83cb152319f431b84150862346a540c7990f2e24741cd85dd072a03a45184a5f85c60b945d6802d146128363d8879b0f324b6a3d8c5f70bde283448e87990f2e0e6c2eb838f0f621ea409d8be71a360b7c01c8ab4941b1e643cb879b1aca01ac1cc839524e231bc0008cfd1462078c5ea491d800624743cc87970bc2177450683ed19a233f2506c91d1e0d268e65086fb1075261e2f789678bf617aa4a7c06b0f321e5c2f085dd07320e540f183ed175a4b3467e491d800e041a448c57725ae1fb43af4107820e22443d48d6685bf1e743cc82df008522462eb8107071e0e6c09d88910f520e6c1c785d702761e743cc80430cc22a446e88a911dfe38843cb85dd0bae132c2568aa300722f7a448c10723c61e743cc85cf07360e1c3d480430cc22a446e8840f1de6154c08787a702b920ee3cc8797255a20ec6a9483189521b12083c7b123c617842eb88311ace041c00188910851243e2bb83330ebe048c3f6c917114a1fb2448c891080a154c48780c3077617aa487c5e10bba23de1e383c10bfa0fba448c5cf07360e1c22883fb02ba043a42ac79d0f362242418c7b110aa20c2448c5fd0c59220e3cd8797259521560c48d089077034472648318f620e541c7929882731ec42f5410182722abc5408101149104e609c8af501ea330a3e6c6751cc91ec61cc838f0bee17cc11947ad804202423d4c5e10bae14e421847a788a210122ddce5d1dba0c0c752458f820239b2060c79d0f32010c3308a91018114e63ce8799085b17cc32e4299a44e19f2149c06b0f361e5c665860d16dd04e607d80f3165d049e18181ea81831e5c1cc838f1ba208bc060894f0072259a060c035006e297a03fc06b0f2e1e344c38a8d141a32ac62d816704ea02ac149406b8f3a1e5c2eb839b071e49940358ab30276000c0609265024e01fc6e94127a4ca1e5c3ce806b15660e3c2eb839b0276041e3cd8799017a02fc364407f80fe1e5c3ce85e107320e6c9328091134603042eb838f00d62acc09c85dd1b3e01f47009281145a004c67b842907ce1144202810700e501fe3cb879d0bc20e641cd92650122268c06085d7071e01ac559813b0bba0e546b38d9f00fe2e9c0088bea80ff0e3c93285d707361e5c3ce806b156604ec6b380c100fe049c67b40c1871e49942eb839b0f2e1e740358ab302761e646b1879b1ac21aa435580c0824f1e5c3ce85e107320e6c93280911346175c1c7806b156604ec6cf8013016228b203fc7970f3a17841cc839b24ca02444d1807f0bba049c1f7862124d1049e2eb9265071e0e6c3cb879d00d62acc09d839924f501fe02192650f3a1e643cb8be50cc22a448fa406ba4ca1e643cb879d1ac61e6c6b085e107360e641ca838f070e049c03f80912482268c516806b008600d46b980db002600446d68cf7174e359c6e986ab18da0a6416fc6611522374214cc399071e49540be8621017749a4119406b8bc2499403585d7085101fe03592650bc2175c03f8429008501fe0b187990f2e1e746b185770666003c03f8d450a7210b4092926507320e3c01c8be505be101c68a87990f2e1e746b185770666003c03f8d450a7202ec516879b1ac2145c1728299013e02ac6368395071e0a92216c7970f3a003c03f8d45017628b43cc8d630aee0ccc29c879b1ac2145c1728299015631b404f8395071e4a3c3f687ad122e1e5c3ce87991ac615dc199878d0ebe499403585d70bc218dc2168043071e0e6454882df800a08ca14cc1630b1d02ee29c806b0f321e5c3ce8d63066615dc0b192650f3635843c685e10bba175c1cd8399072a0e3c074883b0176027c63681230fd21fb43d487ad1062245c14c875f02e218dc11982de8a7301ac932879d0f2e17842ee85d70b9e0e6c1ca838701de056459980f51ab2156c6d78a2d01d220ec48e8dd31dea10a4207804280ff01ac3cc87970f3a358c19985770f3635843c685dd0bae173c1cd8395070e1aa4287807f01de056459980f51ab2157c2ad8725091a1d6c48987a911062d8425c407f8f2e1e6c3ce8d610f32358c354806b066615dc0b192650f1a17842ee85d707360e542dd8a2d01d2027c09187ed0f5a245c3af84290086359c20a8dd280d71e643cb879d1ac60ccc2bb879b1ac217741cd8395121e03bc03f800f00d635142dd8a2d0a7203a22ddc50f02c60b94056858f81c231440914539800601fa035c90f0f3a1e5c0358d590aa603bc3cc8d63066615dc0b192650f1a17842ee85d70996132404f869b1ace048c21887ed0c6e1eb448b875e80ff1e743cb853900fe351229cc7970f361e746b08399070e0e3c1ca9241145a0b9428b85e10736499404889a30f32358c0b1878d0bba1aa405692ed0f4e1f6c47b80e10e1a004c30483ef19ed01fe3cb879d07320e1c1c78395024e490451685e10736499404889a3121e01ac6ac855300fe33dc009809b1b29133642a83a6818717742e784fb09f218041e1407f8f361e642f085dd0bae0fbc26584c9018617bc363406b8f3a)))) (q (q (ReplayFast.packedGroup 6 0x4a5c4708259114a312c3ea87ab07a2020a05cd207032d02de12881f6809735240568ab4805300a402580250f321e5c3cd8d65073617841cc80ed1032297c05b89a7011e003c1f08706816f02dc25485bf005237840128e0117be1e643cb8003000e02e405f8d771b5628c455a8013002200cc3efcc9f074902de01280291c0216fc5ef80ed00961e643cb879b1aca0e6c2e78399072a0e1c6a486ad18e2128c0ae8ddf166a000c05b8d771462004c00880cd19fa2eb465083b703b2066c4ba40ed8052009470087990f2e17742eb894f1bf500b611484290cc100a6025839b0bba0e54435802907c203ac3cc879714621e5c3cc85e107320e6c025886b00520f8404789a70b9e0e541c3815d166a016c02e8c4b1a6e0edc6a98b7b019e20ec6bf8ca100220b340cd8bac805700943cc8797073617742eb8395071e0aac0768bdf09a631c4518802b1c4500a643585bf004a1e643cb879b1aca01ac2ee85d707320e541c7802905561f7c638860d175a078c0168e1509a628c4015c0af1a9100a643585bf00961e643cb879b1aca01ac1cd85cf07320e541c380290c1a2eb40f1802b005a269c518815d166a016c02e8c4b1a6e46141db89a28053027c43587990f2e0e6c2ee8395005228c400180ea80531e643cb879b1aca145c40b800f00521f8240bc5bf0f321e5c3cd8d6500d60e6c2f08399072a023c0f18a808fc31e643cb879b1aca0b940128f0b0b7e39ec6b583c900d61e346cc80e117d61f8445288ff102e2384385867d0d1a21bc2f38191116222a40de88991206216c3fd83a30c7a05da435ca9100d61e643cb879b1aca33f430587071b3216fc00187df804a3c2c73d87990f2e0e541c78c508e0f01ac3cc879719fa11c43cd8d650a26012c1d4860b07ae21b445288ff0b7e00943c68395071e1c1c1558bdf251a31c2383c79b009617f43cc8797078a01ac67e84711aca144c1d4860b07ae21ac46f87df004a0e6c2ee85cf072a0e1c04f815d166a058450684f30006367c0758da314621c1c0704a0d80062832548c7990f2e33f41cd85e10bba0e641ca800f011e269c00980eb1461297e7008dfd0e06380a506c0251b3e1e643cb85dd0bae36544a7c4c90956352247ec5f523e521be6fe87990f2e0e641c3886e8b7f002c2df486f9d32090c50645bf8f321e5c1cd85e1073216fc4d38005011d16fe00285be903318048d845bf80121e5c3cc839b072a17740768a31004a175c1c7813b10de2ad40568b6e809716fc3cb87990bc20e641cd804b011e269c40c800b11bb17742f083e70f3a1e6c3cc87970bae253c3198a110bda10c468c8d1a903316fc3cb87990bc20e641cd804b011e269c2eb838f0276206455a486f9b5a35ec03e8dda8b7f001c02585be8faf1f5c429886e90331e5c3cc839b072a17740768a31004a17842eb83e709a633f46a48013015a35ea2dfc0250f321e5c2f085dd00120f9c5ef8e9d19f9012e3cc87970f3635940358b610095052e01287990f2e0e6c2eb8395071e027c09d82ab156a02ac638404b8f321e5c3cd8d650296297c0a58beb18b600a43cb87990096269c0b3800f0b7e22943ea80851522238c429881911ba237c47e87e10f3635943c68aaf175a00b40ea8a310a2e0384386809f17bd2a46018806b0f321e5c3c685e10bae2a42557c1bd03222aba2dfc7970f32052c62d8beb001e1e6c6b28817155e06440e88bad05c606f2025c021029500a600780250f321e5c3cd8d6500d60e6c2f085dd0bae0e642e085bf08ea11b44d38d1b011a00ac014804d009600c45d68a3117ce2ad4171832f25aa02b45ea4c5b8bc217741f2814a98a3387c155829118e12fae03587990f2e09cc13a8bad0056269a5f2c0250f321e5c2ee85d7096e2dba557c5e10b9e0e641c38aae97bf00943cc87970f3635942ee85d7072a0e3c15584d30c6b31c43568d48896b154c27b414b8f321e5c67e800f004a0e6c2e7838702ba2cd45ef8a31096a3c2c6fe814b1c8d12d63cb879917be28c467e800f0f3a1e6c31981d50c6a000c3cc8797004a17742eb8395071e0aac63884b51c4602bc5b746358f2e1e645ef8a310b9e0e1c1cd815d166a33f400780250c6a38ac0a58de0896b1e643cb85cf070e0e6c0ae8b35052238246ed814b829612d25efc39b0bba0e5400180e8896b05843cc87970f363594289806b0c1611c4012878d0bba175c2e782e5019e354c27f86cf0e1623e447f88fb114a227c3f085c701c212d45eac09f16df134c6a44aaf88be097c4ba4a0d84be312a4bac7990f2e34dc557806a923b22943ea47b184ea11d4040402596de003c50686090f62247434d87990f2e1e6c6b2806b0f3a1e341cd85d7071e0004684813b156a058c0128cfd0c6611c42898023003e28c44d382e504ea1c3447c88fb0fa2236c04292b5006618dc4ba8be6804b1e643cb838f123a175c1cd800102762ad40b18005001e2834304869b0f363594035878d073200940108a31134e0b9428b827508ea1c3447c88fb0fa2236c04292b5006618dc1198be696df2dbc2f085dd07ce0e5448e87b1071e041c004929896f71e6c3cb85fb0ded2dbe3cc87970f360e6c1ca891d0bba03b45188a0d0f621e742e783870c5617ec2fe85ff058e328427f883a9503269c9578bac941b1e5c3cc8a0d18e224743cd8d6500d60e6c2f085dd0732) (q (ReplayFast.packedGroup 6 0x3b6c2ee85cf0ee61b6425a8bb299670f94609413b8aa633da058c0b102752fe676e8cb30c0616ec628919f1966180c76e85bb0c0a2fe41c78387063632ec65b4ccb8ee63b6a65bc6090f361e5c2f085dd1dd61dcc65b4cbb8c121e742f085dd1976199c1e783e5194d32ee304879b0f2e17842ee8cb780d6332c3058cb6986b30d45a2860d186532de1f28caa99672fe41cc838704b218241c7831b0f3a1e6c1ca85bb180a300c600860d01662cea603ca810f3a1e5c6598667196d1eb61e080470f592fe61c7838706361e5c2ee85cf17f217fc30286031e1e39947868ee50ee60c0c27f8e4709c232ea5fcc38f070e0c6c3ce879b0f2e0e6412c8bf90bf618047878e650e0e3a64772830303da35ac6038c01103a0ab433289050df621846384d099156469a5fcc399070e09641c7831b102e16ec76e8d0917f2301611f8e8e97f317a43ce87990f2e301c6028c010e522ffc1fd865b17f218e476b4d098f2e31e46848773150232da63cc79d0f2e2fec63bcc070cca3002457c8af0bcd2d6e3ce879b16b647f463b860d18f135ae7878e650606464a5aecedb057238ea5adc79d0f362d6c5ae860b16a52fc68f78196902f1e6c3cb85e10bba205c75c8ead17e217fc3028603155e3ac47548eb71acb10f43b9806b1a6a182c1f28cda97e33ab43ce879b0bc2173c1cc838704b235942fd86011d623aa422b843d016a316c5f88d309acb17a43ce87990bc2175c75b877300d635942fe8eb10cea3acc32d865d00a610a26b3c399070e0e541c78ea29acb3adc1cc8387072a0e3c7438ead0bc217742e78ea908ae10f471984ff059a0ae42708c82902f205c7634d4f8bba173c1ca838709fe346e16686d8902f17842e788170c02115c68d8d4e9ac730043958c429ac31e643cb8c27184a356639587292421353e1cc83870c0609642f085cf0c02115c2fd8c5b1daa34c421e8ec09a3717ec30186010f3a1e6c38380b518b62a045f8cbf10cce2e1c696861119a92e265c38b890c162dc25d5c79b0f2e4b145d54817902e18145578d1b1db534de3b986709a371e5c2ee85cf09fe3b743b98ec11c7610f468d46d98f361e5c36c4d318f3a1e6c6118c210c1630225f8c79b0f2e4b1469a48779a52199c69148178f361e5c2f085dd0b9e0e641ca838704b23b7443b85fd08ae13fc1668d311db61b6640b86d90dae1b545f846d98f2e1e6c40b80490db230e2698c5cf0bba13fc3cb8d090f5608fc54087731c5e346e2708d2890ef3b7443b8ed51db60e641c382590f361e5c3b9806b1892183405a8b4c9a3321cc33888cd920a233243bcedd0bd21e743cc87071a121a4c540877300d619d42f392791162196c44c840710ee0fd2684c23f1d3d33f69048198972f182c5cb4cf78bba173c27f84a6998747bc0cc4c9f9166179a63dc8ab0bcd31c626a83b498db357c5d2861119e9316e2f085dd07c931463498eda97e713647674beb8e6e1cc40124be58bce2f7e39a872f00492f5621e8ee6979b101c1fb4bb38f2e009461f8731180d2b56332896f00ba2b525d8cbb30cca2ec25b7c24103d12d8612081ec955f17842e7860508ad2a461e783a2950319ac334806a94bf065434991ee945f1e743cb8b171622199c5674a0d8bce468c1d849a780861e743cc8d01134719945e6863b1a0925d66048cdb0cce33524a7cacb12f123e62eb85dd09a60e541c782ab0f3638647788ef91cee3bd414884b70e06319246ec163015a0b8407046bd8d7a17aa46dc0bf06861f5244bc79504e6183c33e486f8cde0fd4435d1c111a920ee2d3878a902f2fcc8e78c3487d719b430686e487d30fa42ed83ea8ff30d1c3b647e188fe15ec2f247dd8f320bc435c871e8fab05ac09d47d186661d7216fc5ed0b6a0dc44b3878a80530bac01441838b8e31ec0a8414b829e14dc44b87f881db0a4481740eb89861292025c2e50a2e00ae2e38a2f01b900a628f80e8804b1e5c3cc8025146249f40018028804b00a4015800300520094711800517bd00ae01287990f2e0e6c2ee85d7071e027c269802b0276012a014c7970f3217841cc839b005602444d381670f3635943c685dd072a03ac51882e50a2e4afc30482df11f623e43ee870d005233f400980e1013e2f92014c7970f320e6c1ca85dd01d628c416f88fb0fba17841cc802b0122269c95f879b1aca145c17281670f3a0f9c2fe8029175a18b400885f102960382014c7970f3217841cc839b005602444d383950bba03ac51892bf07ce17f4014879b1aca1e3428b82e50c120b7c47d88f90e161b3c38680ed03060e641ca838703b218d612882c90355060e01287990f2e1e6c6b2818323ba18d216fc7970f3217841cc839b005602444d392bf0c1201ac23a827502ce00a402c878d0bae1f4446d8083256a004431b8bad0862346c16f817f25bd03b6076802b80020024003802a81db00943cc879707320e3c0768005000608a45ef8be71cfe374c0ff8eb48e0f08fc74c40ed8f321e5c3ce839b0bc20e641c78091134e03b416f822f045216fe2fa865a85bf1e5c3cc8d1b17ce00dc16f40ed8bc20e641cd809100521e643ce85dd0bae0e3c1c38429086203b4228807504b218141e183ef0bda4a5c97140ed8c6e01ac3cb87990bc20e641cd8091134e11d413a8167005201643cd8d650f1a17741c383e711ba33f43058cd1256a) (ReplayFast.packedGroup 6 0x307c4adc05f00c2256a25ac4b518cd1eb63cd87ac97131e743cd8b8898cf008c02c83870732097c2e78395058e177427b8bf91692090c61cc6d91db52fe602c83870732097c2e785e108be177427b8ec1088a21da415c82b1d6d2d9661e879b0f3235cc3958b650c1a32d205aceed016a3c725a4cbf91d3d205e2228e908f5b1eb440b8b490c162cf260fc79d0f2e307c619cc330cca30e2601c24304823a225fcce9109b23a5a415ceaf09b23aa203fc79b00fe20aa5cbc3b5155f468440e48ad8eaa0092441c443088a3b82411c7551dd104ee20691d4816b1364782407f8f362fe44118b96804737c43cb879900461d2405a860500fe0e6c2f0839904a207cc09d8551155e349c03a8005042e024209dc0b50c063b6c03f80b50bfe18141288c5b0c0617742e784f70276067c7608ed51d9e136465b413b8b9e01fc01187970f321d2c18985d70e92156c05a825103e617fc1cd8399072a0e1c0d1817f03c6056409d42478f3a010c3338ccc827701fc05a825103e61e5c3cc80230e921d2c1cc838f00e222b40438232804702d4301807f072a0e3c1c38df104a207cc0fb831900460b2430186050bba173c0d1817f09fe04ec6934023870e02d43018395059202d46f8807f04a207cc30285ff071e180c2ee85cf09ee06440f28399072a068c0bf81e30046000c1508edd1db61b643b9824690730114119482b97f233ac3068b728ff705ec15dc5e725061fea123c7970f1a00940358049110609a41a9816505ae091c41588df109a20e41be82bb065a034463340b580fe1e643cb8815180602d26a8c387072a0b1c6a84d7f8c020e1c1ca82c70bfa0eec6a8cb5d1aa1300e3008edb180618041c38395058e35ee5ae80489abb1dcc5d58ed497431e6c3cb806b1aba18345d04d578f3a1e640358d570e5632f26bbc79d0f3201ac3948d2e816b01fc3cc8797102a02d26b9cb8b0c1e336244acd6b10c514d629a877b112a229449148ad8bd21e743cc865b0cba0fec0f780788e7f1a3c3aa85e70e7e48944564d278bd21e743cc85e10bae173c1cc838f08ae01d402282330852196a4bac79d0f2e25d2690c7990f2e349c69487291a4132ee65d88629ad723c44674d5592061fec0bb47a18d261dcc3d04c6fa31e215a60dc77300912e765ce8e6c980b18e40214be5a50a0e9a5cec0951c4d241e29983f88f431d043d08906816b01fc6b380b5096902c6637839b0bae0e3c0584b878f3a1e6c6788d550c222e725b1c6970bcd12d63cd87970bba173c25a40b59d8217ec3cd879716c602d462d92b30df63b746a88b871d1d1eb63ce879b0f592e1e26a8c5b016a17a43ce879b0f323b545d58b8717ca30140f7865d1dae19d461a872918363b6436291d9093e00146688cf0980b2eac3ce879b03e635cc3d64be5975607d46b98c3c970f1e742f085cf150230140c986670aa6115c5c34b638bf61e6c3cb838f070e0c640fb82351ad61bec1568edd1d1e0664407884511663b545f28b629ad717ec747838709aa0e3c18c81f51dba3b546b58d7316c61cac05a8c5b186935ce0fc86650cea0ed476b885f11fa240c73987fb036a05da6b5ced507320e5403586751dae23f40ed8c5b17552d8e3cd80b518b62d8c61e860f0c1a32a26b3c387072a0b1c76d8b5d1806012265dc8f1119e19c2601c7731db92fce5f98cbb1dd52fce5f98c029aa32d6c76a4d4b9a6a308c636c6671a5921de3ce879710ee307a03fcd67070e31b430087970f3201fc3a587490f3617742e7838f062a155425ad2b3096933de3cd879700d635443058cee9907320c36b8d2499773b8c26e8e3c996f2eac5d9866717f31e745fc4cb39de24bac9084c6d98da18142ff87970f3201fc3a4874b0f3a1e6c2f085dd0b9e0e3c1c383150aae042c2aa845709ee37c462d80792566067476d8ed516b62eac37086d71a9619946924c6d8f2e1e6403f87490e9637c463685fd07320e1c12c8395071e0b1c18a810b00f202d41dc83bd16ba2d6c38386d91e1931b63cb87990e961d241cc838704b21e742f085cf072a0e3c16383150aae115c5ae8049190a353c5f691e71df12d765ae8e8e80ff01fc6b34c3d97561e743cd8c350e562d8c6628611194d30d63ce879b0f3231b2602c79d0f32064c3338ba50e522e72601cf0309b639325fec86707692fe65ca882319d12eae3cd879700d64b145d5860f19f52ece3ce879b1869205e306860f181d1eb66208b470c22303225ac4f90df504ee2a984a680ff2fe440b839b0bc217742e78399070e01fc302860104b237c42288405080201d42a984fb0f5901fe1c38395096a180c164881717f20e3c1c38317096a3b7430185ff0bba173c03f813b09ee3b545d9819d1db61dcc59d8bf31d812ece2ee85cf09ee1b645d98eeb1e06393426d8bfc80ff205c1c78387062e12d476e86030bfe08d40d18ed5199617fc2f4879d0f320e6c2f085dd0bae0e641ca838f00d6012433a8ed70cb6197421083e50452490c0b8800b038a03a43ea809119a201fa59dc79b0f2e01ac6a8860d173512d640b838f070e0c5c1cc82591dba12d42fd8ed50f3a1e6c6028bb31806300430680b516752ece2f4879d0f322fac5d9872b188630f43328675184a3b5c1fd865a97671e6c3cb85e10bba01ac624860b196512d640b8bf9071e0e1c18b839904b23b741ca82c7180a))) (q (ReplayFast.packedGroup 6 0x1fc1c3802300b2097430285cf0bc2117c30185ff0f2e2da43d6898f1e1a3c3c3b98c2696d31b642ff807f00462da41208eb096d31b6463086050b9e1784011805908be201e5408b628db301fc011805907320e541c382570db22d6c40385fd0c0235fc6018c3296b712d43cc8797102f0e3c1c3874b0e92155418a48078046300c2e785e100b2117c1cc838704ae12d43cc8797072a0e3c18b88171a4e220c6138c2517f6201c39585fb1e3a0b1c68d4817871e0e1c18b80231806173c2f0805908be0e6412b85bb102e2fea403c8071d3128be77c8f1d1ac23ada40bc0230f531ea42228eec8f53205c1c7838706361ea418184451cbd205e2228ea88f53300c1cc838700b2095c3ce879718ed1b6636c860907320e1c03f802300b2095c25a85e10bba175c1c788170c02300c3d683b907763084251927108860fbc77c8003000a100426982290f51205e25a8399070e01fc011805904ae17842e7881708be300c6a78c20902f18241cc838700fe008c02c8257180628ba36cc399070e01fc011805904ae0e5436782c7102e300c3d683bb0db1205e36786090c0d05361cd85e10732053203fc8170bfe01fc76a495f86261d2a0d0c5ff1da901fe40b86050b9e1784011805908be180c03f8eeb088a31845b1407f902e318430285cf0c0617745d5895f03422d6c37084ff00fd257e1cd802300b212d440b86050b9e178422f8b631106349c93084010f3a07cc3d68b6900be01844af89550c1e2542630c6050bfe316a40bc02300b20e641c3825f102d2e2638186e696c71e745c48b630c22183466a4b638f3a1e6c696860f19ad205e25a802300b21e743cd8797073607cc63088170bfa180474f8f0d04861eb41dc8c2108863be42008d2716d2498456a8c66902f318401180590bc2173c5b18d5d1d3e17ec22f881718423a626aecb6318c212d401180590f3a1e6c3cc87970bc2173c93691e308be349c4418c271842309440385fb0c663bac78e8ef907921ca490748078046220c25a926d0f361e5c3038ee51e1e3bc439483f910e624144308807076a47a426a82ad0df528be2e785e10046016422f839b24c2316c3d6898f1cca28bc09f8e4699d706e40cb4c61896a2d8c6758c6124da3572630c6cf18c135762fe86d907761eb46ae8f0e9a9f220c693c5530809346e5f6879b0f2e309c36b8c2299d72d8c3678d4e96c72d8c7474c398bc2175c47e821708612d8e121802292b712d4484c7990f2e23ce2a887489167234c479481191a6242225ac02300b21e643cb8399070e12d4302860104be256c26a8811180630e40d68ceb0db23a7c7818eb7032a203c4038845120a22cc40e921b05f21d2c5b18f1c99d712d4300860518c30e541c382cc9873008c25a86051022300c02c83870732097c30085fd1872346c7868c2108863be42028c6119d5346e25a85fd0c0a18040118059070e0e6412f895b1022300c61c8d1b0f361e5c74c8e9f1842349c6334ceb9872008c25a86051022300c02c83870732097c30085fd0bd21e743cc85e10bba175c1c78ceb1a363c343d68c2108863be4200927107de10c400292e298431e743cd8b41184618346104d1b9872008c25a86051022300c4ad84d500b20e1c1cc825f0f361e5c36c82ad23d2203c42288b31a36349c62486d30bcd349e3ce879b0daa19946204d1b8f361e5c61386d5184533ae3cd87971d323a7c750877318cf01ac624860d169930e601184b50c0a2044601895b09aa01641c3839904be18042fe87990f2e10cc1dc87ad1d323c3475886d9055a06644078807108a241446b881d0ce2486c3b982f9242920460118059096a18141c3839904be17f41ca81f3196a008c02c84b50c0a0e1c1cc825f03ee204425a8601070e18141ca82c718ce008c02c839904be256c26a85fd187232de3cd87971502090c74c8e9f1d421dcc0358d350c1a2e32633c02300b212d430283870732097c0f985fd072a0ee46338cb582fe076a633c02300b212d430283870732097c4ad84d50c0217f41ca8c6704861eb46194c67872a0e1c74c8e9f17561b841638b5a92b712d430283990bfa0e54059895a98c3155c8f14c339a363c324adc95b0046016425a8605070e0e6412f85fd18660eec54087ad1da930ce4ad802300b212d430283870732097c3ce8797150230ca4adc4b50c0a0e642fe83950166008c02c84b50c0a0e1c1cc825f0c0217742e7895b09f621da4adc02300b218141c3839904be18042fe839507720ef403f8e991e1a090c68d44b5896a180c5f98399096a0e1c011805912b609742ee85cf0c0613dc2f0845f10ee31840cf8a81088a1b647754c618b9e17840118059096a117c2ee860309ee0e641c3895b04ba21dc2ff898f18b601fa4adc5dd0b9e12d430184f7004601643cc87970736175c633874b0e920c4c2ad926117e6256a60fc395071e0a843ce879b0f3234b4697928b18c1256e2e785e10046016422f84010bfe32dc4ad498f888a3b924adc02300b207cc60f8b6912b62c3402d898e98cf12d43018bf318cd2d9661e8bab0cca2d92633c4b518ce07dc0ce85dd0b9e180c27b85ff1969320e6418d2898cf12d43018bf30bba173c25a860309ee17fc6338cb7833a32d662d807f1da9319e1c78387063217742e784b50c0613dc2f0802300b2117c0f98877110610042028b690216) (q (ReplayFast.packedGroup 6 0x94411820e8c6b02d46b386d91326173c2f0863508be10041cc9297132e0e3c1c38d27063207d4508c0530465083e94b80230f3a1e6c316820f14211b661ca83870592173c2f0863508be264c2ee84ff18ce1b6478e8ef918a2321a411c5ed0bde208c7734b6b87622cee8d087fc9327264476087c913263b745f98b3a932f008c3ce879b0bc217742f6862b041e0f9a4c9c635132e2fe231ac6351acd02d605a8ec091530aec0bb48779152179a05ac877016a1e6c3cb80230dee13543cc839b0bc2173c1c3899312b61d248f083130a5615440ac845715ee319c60d4b6387f23b1a57bc25100f1264e76a85cf0bc221dc05a802323c2007c22f85eb0f361e5c37b84d50df20e3c1c389931a4e0c6462d81f703362d9460f8b629327173c2f0845f18ce3b7476383b510c2241443988ab07f235dc33a8ed70be623ce5b58ed8803f008c2f585dd0bae0e641ca838f070e094405b81f3034e0c640c081e3003e000400180710272134c08584a490ef1f2405a485b9d9e026c71d40b58f321e5c05a887711e6216c76e487795ee264c43b85cf0bba13dc76d8395070e0b2436c4c1f888a381257bc8770046067c57b85ea90ef173c2f0845f0c6a067e0cf8e8e816b216c0cf87990f2e17842e784571d1e02d431a8c671dba1d242aa8edb10ee13542958c1ba37e390243bcc5b1daa1b643ce879b16c632cc0cd88771a621b546364b498f460fe42958c1f094d02d60cf885b1d1e17842e784570f321e5c31a8c67016a257c42d85e10b9e115c0cf8e8f0c6a319c05a87990f2e175c2ad8748816b17742e784f70f3a1e6c78e8f0f016a1b6469288771a4618340cd8b8495ef008c1cc839504a201d40f981a70302007c0f146d98db21e6c3cb8c8290b717842e7838f070e1c9442d8c1b18c230cc18c81f704a2117c2e785dd09fe17841f2879716922bdc2228e0318ee1dcc1e78cee96933c34723877309c22d2257bc5cf070e0e6c0ad8cb30ee6380c7358e4d027e0f3c57b4cb38f361e5c0358d350c16336a630c19f0bc217741cc83951d323a7c3b9806b0cea3a6c47e81db07ca2eaa60dc19f0bc2173c22b8c610c6a319c60d84d518a2469260dc19f10b617842e7845718c218d46338c1b18a20e541c382c90db23be4643c7a307f2321629584a698371e5c694877318363be263cc21f03e931de70184e11bbd319e441843d1bf131863cd87970bc2177474c8e9f1aca3a52619c5e10b9e349c31a845e983f13548d24c1b9a420ed42958a2e980f0e6c2e78399072a0e1c12881f303020564601c1e3003e01c242dcbf31676216a5a4c7970bc2177469484451bfa0f9467b4b3b8bba173c27b85e10c6a117c6658797132634a231ac023072a0e1c31a485b8bba173c27b819f07320e5474c8e9f16921dcc42d8b3b11fa076a517d1bb07f1205612881aa833f1e643cb8a2f033e2054776419f8322008c8f0819e8f971a743528c68833f28bc0cf926d1db9067e2ee85cf09ee06441c38395058e1e745ae8bf30f96067a5fcc0b517f237c25fdc85f099b240c2664b69879e2d6e95c83b096274adc1d14a2f8322008c8f08191132f0e1c1ca82c716ba306c76d4993888a37c24c8d1e3131f0c4c4adc7990f2e1d2a42dc06b1daa19d476b480f804617aa0cfc19116ba0e1c1ca82c70bba173c27b8bf30f3a32540248665033d1f2e024866719291f26011879b0f2e17742e7919a8f5312ac1d244b58e923a8212bc3cf0741067e5ae8bf319f90676011879b0f2e1be437b82ad09aa33f20a6c8450f9503069168198817722643e440b39132216c1d3407f89c20ed2011c399072a01fc01185fd0c0a02ca011c07f096a008c02c85e10b9e095c2ff819d08be1ea46938c61110602ec0e28cd112e902ee2e785e10046016412b845f00fe067c0ce84b50f52349c441860301762d6c4078d1b029a17fc2f485d707320e541c791d903c6000c0008429183e08a43ea86670181203e75b8241145d1ea61c7838701762d6c18b85cf0bc2008c02c825708be01fc0ce85bb0343301c63c40bb8b9e1784011805904ae117c03f819d0bfe12d42f485d707320e541c781f303ee0684693817f03c6000421480ba8343173c2f0802300b2095c22f807f033a1e743cd839b071e0e1c93081a10632256c4418c61029a34c44c8898e84af12d401180590bc2173c1cc838f070e203c12b8b5b062e117c60189931106349c3d449938f321e5c5fd8c27184a1cac76e480f896a008c02c85e10b9e117c40788831a4e478a407c02300b20e1c1cc825f03ee173c2f0845f096a0e6c58991e31a4e0c4c407815d1325203e2fd802300b20e1c1cc825f00fe06b43cc8797132e3a7c77c8f1d184e30940ca8729101e0fe442288789327008c1c383950bf60b1c02c839904be01fc3ce879b0f2e0e6c2f08d1b16d20754047899296d30e1c1ca85fb058e008c02c839904be346c03f879d0f361e5c0ec8b691327264c4c786d719092da600f807e9627008c02c83870732097c0f9807f072a32d2588cea9079e3ac24c8cb1100b625e4305899096232c443058af6932f090c74f4993962e016c4cb498f9626016c4c946d98f361e5c36c91cd00911b6636a86e1190d01fe36c86050b9e1784011805908be17fc03f87990f2e31844c7874b0e92256c17c852b11062d8c75882411965263e36c8c610732) (ReplayFast.packedGroup 6 0xe72945c7030c2d4a0e17382c8a503025c817527d85061a1a93dc8b3101549562ff9254a4f30f44793526987aa1852911d2230a6d499621f83f4a4c70f447a2526189b20eca92cc47b078549560e381a6a4a30f5436c524790e249168d991a8a483025c8135109840600fa72fc3c909aa0f12710ce5f10f131c663884a29ae70fd431e866e892747d471084931ae643bc884510f8f4a235a877c43d1ba535ce71084931ae643bc3028cb29ae708fc71084930bce48f42068dd31d1210cc88785fd1ae548de2fe83c2a45b12a48d44cb3881a32ca915c4a5094613a48de522786ce097265ac201196948763a7874b06d620ea90ac7510e920cec3b7520f85da1c7a903c3f9240314ac2525065897e1292167c09920c90b2e1678381059547f62958bcca3eb10348f9d19d0bce21d491e91e787ee477629591dca3c313541d951dd894a12a41d351d987b20f748de84a7094a13bc25f85e4829716540a54cb39ba6179c219923d1965473e2aa84a48983130425249038792240a8e6c4d5094d321626a8c84a37b14f42a485e4a3771d3c3b7837f0f1546d615c845a8927179c206923d233a21d424951b1a33a179c43a923d0925469e04d904ea34b120434351a388f61a1a8cdc38307220b228cac8670765464e28e84fa9e0f19d430a4eeb8396069a771c10f02d604c42f24ec18e3e18ca754c5ef0bd53a9605d8820996b467465a88769d3b026c83e4e97813a4302710c2010bce46748e0881f116207a42068e209d1f1f0442e4e898cea31ec2f3919d119a470440f88b10cda0fdc0f686410ee214ac17c87530e99397e3d281e89cbb0b944284e41a33a207c8f84e3d836605da71dd2c11c5f10f41da4e2b887a0eb2710c3f50cd2191270cc23d1c2b0ae40cc4e09813641a26fdc23d03310ad615a82b110a1377e04b8f869bb74b041d94dd3881a474a6d7d2850db136b68da83f49b5704b40064d9fa33a08f440f81e89b2b06cc8f64493874e124c1fb4d7f87a60eca6bbc40d07ea10cc6b9c3c307921b626b3c3ef0b9a13ea6b2c2ad035a06a26aec3d51e85353e38186b29a6b10fc8de83f49a5b0ba41644d2586160c441ce43478b160d1c3ea4d2381364162690c4131a3701f401f4cf7840233ba481c903078533be0dd817699c70ab40d54cdb834e06b40bb4ccb89aa10cc1e3426984d2474265ac81f23b6306a659c3c307920e8a643c1ab035208d40d681e9190747dc0bb4c779002208460d4c6d881a31868e283f4986721644588646983f1e9460dc17717f307a45bdc1ad046a069a588c70315ab31ec47786e69383026c8284911813a42aa487c7530ce61902482c2f903d9240e21983f491f704a408948f188260fd2474c09d215d239e21f83b4829705840a548e58cd62b5209cc0230271012e0b2804a9123058c448482f816a20ba46fc09f19c50b7e3cb82de91bb058c48748d38f224a9a462c9c124b122de0b1922a914b008c9004899816a2c42415c0b51055223628888dc8fa31e443e847ab816a1eaa429c2ef246d18a63cd86288e1b1e4c386470b8f261c2a092c1630249048e0b181228ef71e3c3bd47098f261c22042c167010902060b380808cfb1e5433e40e182ca038206ec16501b9037e0b280de8eb71e443ad475f8f221d7a3acc7910eb11d763c8875c8fdf214c3f7486d914a2232422c8a510d91fde45287f68f8321143e047b9908a1ee23dfc8990f7d1ede44c87b690fb237c43e482791be209a445c8fb111520de47d883690f7244443d483f922220fa45ac8d311d122c647888c48f7b23c43de48a7920a22da3dac9050f69228648188e6913f240c45a469991ca1a622f3c8b10bcd171e45385c6913b22842e3489b913e171a427c89d0b8d213644d85c686fb213c1be4593909a0df229ac7910b261ca42b48534829f05840a7408382ce020a0a8c16102a1225e238889691b7013c46d483b8f2e20ea5b1c79b24891fe63cc87f88f63059c3d849938f2a4ad2479c2ef24c5233e540921c812305bc048408b82de022a047c16f011d04de0b58136811b05bc046413582d604d20aec16902b905660b481588d131e7434446878f3a1a1a342c79d0d091a0e3ce868281cf05b407340e982da03a23b7c7990edd1c8e3cd87228f171e5c3c547218f361c8238fc79b0e3d1c763cd871c82b705a40ad47898f2e1e223c3c7970f0d1e163cb87848f071e5c3c1476d8f321db23b5c7990ed51da63cc8768805305b401448ab8686491a430c0b51d51212e0de837d1096204e47d881290a30df42e3925110a1211e1be8305107a211a31ac09b20c511861be885310a1116e0da819687370e6c8be869722cd0e6e34a869322d109862f39195119d096e23085cd08b5067e12d838304c102d67608993033e1e5c31a87990e92154405a80230bc2173c22b91e1070e2dec1cd895b0626056457b852b09aa319c1da8861120a21cc5b1419f833e3b0236cc40d0745067e31a8023132602d42f085d70b9e0e3c1c386d9130e17ac2f885ed033e22ac22f8d2708020c64218805303e922ae2ee85d707320e3c1c38251016e07cc18c82330aa6001c26984a48db318d40cf80b5252e17842e7845716f6135401189870bd617b436c8c67076a3b744308905115623ca5f9c68f1db11b661cc838f04a207cc41c80748c6b264c93680b51ace18d47768eeb0ee6))))) (q (q (q (ReplayFast.packedGroup 6 0x1b3c1ca83870592008c3678773035635ea770cedb033a206442d4d4b8ae61e743cd87971a953a463328c429c4f1b94712c8b3115d388e18981f69c371e743cd8bab0cce35045c8861119c137e677e84ab1e1537d66fa8f01095a388a6fac4ab096e386a6f4c79d0f2e30c461586651839371e0bb8e72852b008c2288075052a0f0a5f4cc2d185e1aac5f4488387320e541c783871bd2220c7434d859d721dcc75b4d6182fe001442a83ee9a63389c3b98e24987f3c3c3b98f0c932f4a7c0bb48a598f6229c30b420f887a075690683f4838b3ae475a868f141906760e2819d041e0752441c241047e37920eac79b0f3a008c2f6862d0c5602d42f085dd07ce0754016420f841e1e6c3ce8023038a17b431681ad0c560f240ce85e10b9e115c05a87991a6207548d789971bd20654452880d100a21846fa8e75247a476c44183a5187e20bc6b08c2518461aa478c4997838a17b43ce80230f3618ac4cb8d310bc2173c0ce8457235e083c05a8399072a0e3c1c38e911d0e10f46f282411ac220bc7504d318bc217741f34997932e0712107c79b0f3a008c0e285ed0c5a06b431583c90bc2173c0ce8457016a0e641c78ee11d5a34c46c28229041e2a041208df9235e01d46c9807b0036319e1d887b910d1083e1c780b5033a071469883991b0a08a477085ed0bc2173c22b88a5041e3a52452c79b0f3a008c3168399072a064445281d9235e319a6c2c19d038a34c473b80b51d5a1e6c3ce80230bda18ac2f085cf08ae17745d881ff25ce37225d8c79d0f2e2ec2698c79b0f3a008c2f6862d0c5617842ee81d507cd33c60fc81e8976f46741818bb69883101c3304c158d561b5478b4bb7903e07b2417c79d0f32196c32e840703f2371c0f4457395021e743cd87971882199462441c58bc2173c0ce84570bba0f942b981c50f573bc41e78ee0838b17742f083e50b9e067422b8573113233443ce879b0f321eac203866103f22edc21e81c5081e25d48d7865b1b0a17cc0f48c2518463c2c40f869d233907162ee85e107ca173c0ce84570ae6334405a86d31a6220bc0e28d84976f17742f083e50b9e067422b857319a23b946788d31081e110c4ba91af1be91eae2ee85e107ca173c0ce84570ae6226466887990f2e1eac60a8bb7235e36146e38e9983da0be43a54dc78f321e5c41091c11b330fdc29587489b0b17742f083e50b9e067422b85731132090467883cf1bf92ede2f085cf033a115c3ce87990bae10a42df8bb6982b3bb41e78f0e8f5717742f083e50b9e067422b8573113233443ce85d70f5633c46b084431bea46bc21480430cca3052678c5dd0bc20f942e7819d08ae3b9436985731132334405a8241105e37d40e2c1c519e11eae2ee85e107ca173c0ce84570ae6226466880b5087a0f3c6b087070f5609040e28dfd19e346bc016472d8e5a1ccc012483190620e9261fc79b0f324b72016c79d0f3217842eb8399071e00b20cec247033a203c2fa8807176f0e3c05a8399045217742f083e50f3a1e5c2b9889912ea304c0ff8bb192c62ec45db4c139cf60f3c73a49759b9e0f3c6e3496395021e743cb8bd70cce2f6a403c42108011eae01181a7105d1b4e40387ac8ae71e743cb8975150230343328c1288db46742f3881f247a07a444c83a2848f02d4011879d0f361e642f085dd07320e3c2f6862b0cba196c31683e708420754114419d886602d43ce87990f2e0e641c7846d033a06b412385f50be615cc114866107f61d243698dc71cea218477487ab1dd91b4e3698f0f1d62373c73d87ab1e1522a60ff88a88f5707fc34788a88da70f3c011879b0f2e0e8c42b91a1114e0eb430b84d50dee1eac36992868f570e8c42e91f91d023c5c94386a102f1091e0ce80b50f3a1e641cc838f0cba196c210817f0451067623680b50046069c3d5824712c63ac47728707033a2cfa4b1c5dd0bc20f943ce87ad175620bc4b144b5879e12d2589d2b707611eae05a85e10bba0f94589846d0046069c21982470f563ac4772870703392c4e3ce879907320e3c330865b0bea21ec114419d9d6210cc3cc879707f61d240ce8f0f1e1a1dcc69b8c4b187e235c39887a503d91eae2ee85e107ca1eb441787ab096b2c4c1d842478046069c2ee85e107ca11b43ce87990f2e3a6474887ad17560f3c123866707f633c461a872909692de62fa85ea92c7199c5ba446d8b9e178422f80b50f3a1e642ee8399071e101c330865b0bea08a41f2846d0ae621ee01181a712c6000443d49639cde39ec738823f0f5921ee43d8d99036a361243dc1b303763a62236c0b50f3a1e6420386610c6e0e641c783f10cb617d41148573008a00c42ee85e107ca016423687cf800233422b9c399259111b63ce879916ea2de44b1846d0ae61ec420b887b0f9d21562f68854913b0bb4390437782ce227444d87d32552020c1bb80e0a5d309f434352e38a4214641df52df8cea191496dc8b12339184e3818612a5b30f243174d73a33a207c43a8d6b1ae54b5e03c807325ab09ec0484ce3846a338a966c4d91c5d4b2e04e90a8a58b10f41fa4e459c8e39141ce52bf82a6095403c52b98f8221e295acf9b013a3eba959c75b255f4a244244d739ae607a2900c4a924014ab602f8082a54f135494cc4a909454a3e2aa84a6a3cf10348f3528d82b201e26e6c33d04ee0e726e5cdcd1b96) (q (ReplayFast.packedGroup 6 0xab40d6824780460e641c381a904b1067624e868f0042007c3ce879b0f321e5c12382a31df23ab43818cf919f61cac65485e703de48f40ce86608547091c24e8399072a0e3c1c382a31d6e11b438188df000e382a151c49d0d1e1a6c00f879d0f361e643cb8395071e23f42df870319f233ec2f3872b247a32a40f786610546101c62c86af074116fe3ce87990bce48f41d18407081e198410f8dd4848f091c24e41758f3a1e642fa817488db00843ce87990bc2175c21485bf0059091e34780210f361e5c23682471df111b62f38c9f23821e9423644f799e21e743cc8661259e101c25483a088db007c11a879d0f3207a40f681f917d62f3433042478e061dcc67d41c587320e1c12c4021838a3b7424e80211212091c34686910f923c0a123c5d70bba127434d89090992008412385e107ca02d400f82350f321e5c2e7874b05f21f2427b919f11323abc41584ab19b9071624e868f0042091c00f82350f3a1e640e285f50cb6197420381f908d9071624e868f0042091c00f82350f3a1e640e28661080e10845ce887723660e8c4ba8c1303fe11b25cec899250d071624e868f0e4a008412380b50d36007c1cc838f0452201c2198b9d10c222640e24b9d83f208d48cb4657879e2832309c7030dc5008624e8b9d101e184c5d98657080614ac01185e700423b3a5d9c49d173a184c3ce87990cc2101c2f3923d074e12ac7674b9d803e127411a8b9d0c260984219890910323b6c69b8edc973b203c48485ed093a008c2f085dd0786100469383c907de101c1d1923d00062e745d8c68f0bcd2e8e0ff81e897134a8c1d14b4790ce0ec2441c1f902ed1c1e16481a88da71dcc6ea449d9db20a562f9880e833b101c1d14139803e1e743cc87970cc207bc3a5401f901e007c2f98ed8803f007c40785ed1da9007e0ce801f052a184c09c849d1dd23ada309c7990f2e1a443478f050e921544767449d8da6067414a802310ee476c8d986130ff605dc14581ad036a12740d38e9e893b1a6c2ee85d71032132476784ab093a0e941e48e1a8c271b4c0ce801f052a1e743cc8399072a0e3c1c381f903fe19842038421074e375425588191b9515ce4008176852b1a3409c801f033a008c43b88af113e22cc2b982950e06352c22888830356069c15681ad0dca199c3094295901e17b409c801f033a008c75882410e0e37f40d38451100e0a522b9c80f0d1a1b4c8ce8d6b193e1e942f68023003e2de409c8399071e15cc7588b47100e08a46e781ff17612d1e3cc8797086634dc74c8f0e8ae71a34369919d1ad6327c3d286cf0272007c3ce879b0f321e5c38185731a96312469b8b471b0a07a40fc81ff0cc210846ec4b478f321e6c62386d30d36007c3ce87970bba175c3a4855107f613243308c2d03f21abc3fd46d380462de4739413983e60b1c09c86d31db1232e04c8e4a90ff1a345c448558bba175c24f84c88f5b090c0ca46d3803e008c2f581f30cae100c0fb838f070e1b4c2a8855306311b4e00f819d004617ac0f98657080614ac0118ecf0d2200842f3449d8f361e645f4402190fe48f425580211cbe0e92010c6910956127200fc79d0f32067436980230bd617842eb82c7085219840fc85f30bda23f401083950732008c0d381e30bc2173c42a8e23003e11743d6401f835a007c8c6887723b6371a42ac023034e17ac2f085cf10aa301c22e485580461eb601383c2858f087c0f940218f5a1b4c47e819d004617ac2f68399072a076c2f985e10b9e008422e91e3072a0e1c71182c7058a4b82163ccb71be10086011879d0f361e643cb8395071e0e1c01086f705460b1c5ae80490cce325464d8c4f182a326240bcf051e3100861cc85e10b9e0e1c0108855012201c40ac83990bc2024403881f7072a076c2ee85d7071e0414151881724621324062800c90ab00841cc839503b6205c00188551dfa025c70f48558bba175c2698df51c35205e40c8d50804317842ee83ef076e008403a47ad833a1b4c01185eb0be617b447e85e10732205c0f981f90cae087c3d6843300ea46bc1e147ad87320e540ed879b0f321eb47788f0b1b9e103c8e98c190d3a305a3d6c0230f361e5c3d68c2107920edc37b8bb310aa232c77c8e951dea1c0c0da8ba291972d1c46588770ce21b6c76d4b47a3b646cc0bb83a3036a103c6dc485587320e541c783871cee39fc6d98e81081e1a348e9481787320e540ed80230bc2173c22e83c30792205c73b8de11cf6110c6104817902e352c3cc88551842309478586a90d3a3b8242ac855036a3a542218de490ab3bc42218dfc902f1e743cb8b4d168e19945a046d3833a008c2f085dd0bae173c1cc839525ba4b1c40b92ed03b221541f785eb0be613246bd845d11061b4c6fc8de89af71e5c3cc8d7b0e961d242eb85cf102e156c0858eed00e1205e3cb8799102e35ea963d2dd005a008c1cc8395034e17ac2f692c69af735ec76e4f058d1a1a4478e88191e094bb696e800100594b9e11f8194a5bb008c5bc52c9903e21d40f68a8107f1320e64181eaa41b31040f44d638f3a1e646b14c4183f23102776c5e107323bb4016800501213bb63ce87991dd935863ce87990bc217742eb8429005a358433051af80420242780d289109d3bb602280470cc13ba640c8eaf1c67026c7194ee1a50a0e926bdcd7b1dc1398673088209af7) (ReplayFast.packedGroup 6 0x1d546fe85ef1c012e762a9840296db17842eb801f03420fec21885cf070e0574028810e96cb04fc0f68ea500d128463aa8bc292171ca457a4741803e0e641c78387063630e450841a192120e3c1c38d2703420be418d84050802101c29580b51032007c01185e10bae0f0c1e48431000e49c42f78edd17e62d943a0890b247a0e8a5b2cd310ee6025473541a19a4e24240d08b9d0b7522b600f8eb31b0a22b403585ef0cea3ac20d0c5cf070e349c0ac801f0bc2175c1cc81a116ca079412e80730802011c2184b658342173c1c38d2702b2007c3ce87970bc217742eb839916da02d4430825d00e61004218808707ce36241e88b65194d2e760fa8b9d187210025b6c023078617842ee8b6d0be200141f748ad9d7236144568eb496db20644848b9d1d6e2db475c4b9d803e0e641c781f5142210025b6c7a10a5610125b2cca30cca32aa4c7c63d0c7632c24bac01f1dce0f446cd4139803e1a34348813892bf10fc0ea495b8d1e46748ea881f17d607b21d6c4d5075923f6004822e91f31e743cc8ccd0c76333a46fc67519e920c60d38e948fcf007c76b46e3803e0e641ca838f070e3c5474182011d71182e466866e893b49fc24e8e71040636d224ec201041636f2236c5e10b9e094422e42a38bc2007c2eb8426852b103477d4247a59246720bac7730dc504e677f88191e250126450887680430f540008d92803f008400f8ec6805b1e643cb88de803f478c151802d052a01241e488fd048e0e641ca85e10fce00842e7845d003e09440ed8175175611b409c87990f2e1c9c4af88168273007c151802d0bc21f9c01085cf08ba09441238175009223f41cc839503b611b41e48bab08661e743cc919d10ea0fd41fc8407081e1ca43308139043e3762149c1b5032905d614a82a30fce10cc1238f0b052612748e9402d809200841238399072a05d4016800103c63b54418860b05461f9c2198049003e08d43cc879707aa369c46fc7490e9614ac17c921090630a8c3f3843300920f2400f8235175611b46ac860b87aa3622236c3c90f361e6461a860f0c162ea20bac17508d91f9e02483c90f9f008c1e142a3873202d41238049071e0a8c668800124250a8e010879d0f3217842eb86610852091c3e78048848f01241e480230f3a1e6c2f6862a838b0a440bc4107887a2182061c1ff24d5012601180c3038a0a8c0248433020e0f0a024c7e7004201240e28ef101863ac41518f0b093a091a3f3c0210092071477880c31d621f9c42c879b0f3217cc418482f8132391a3f3c01f046a1e743cc881f10ea07a462083f4893b1a343488f0d10323bf2151c0210bc2173c22b8049038a127415185f31e163b942ee85e107ca1e6c3cc8cd719b21a74506449d80424baa151c0490186071475880211de2007c11a879d0f321974151865a838b4b9420380c30f361e7401185ed0c5a071494b81ad0f3212740fc865c8f933be477a85398d1a179a24ec01f046a127490b81e8893b364473840c380421e743cc85e10bae030c2f6849d0cb9030e14a804901863c2a24ec65b043e10a2061c04905260e8c8d980c31e1a1a3443b429380423bc43ce8799080e103c330821f1b9d030e34d804900423bc405a87990f2e17742eb881910563bf46fc87c909923c3c2978d3f1a7a337c395849d19710126010801f00461e6c3cb860900920a4c47e882b0fce030c37c91850a71030e0108049052602d440c801f00461e5c3cd86f70df217841ca8387058a18242e7825108ba1274061482b816a20642eb85cf0ab2263c2ad4293871e0e1c1498317052a1e643cb874907320e541c783871d460c542aa918d11bd0a4e024801f00461e6c3cb8399070e256c76e829304b2066c37c429392b600842eb85cf0526156440c80210c1217842e7845718b62d9229cc2931db9012600f87990f2e20ac47c8049105e25d429c874b03de38ca4bac04911f212343e4882b11f201244178eb70d2a25d475a4b5da50a0e824bac4ab1dc120be00f823512ea2d7478b85f3105d2d7634888de92eb1a5446f44f7a3f6065226ed20b117d091e00f82350f3a1e6464f91d30f4a4832024c8f900923c7434a801f09ee3c64381897518f6229c4778617035a091c1568e4f09ba21fa4bac0491e3a13dc78c8703004223e434a848d003e008c2f085dd0b9e02d447e8e8518f6229c30b81b51d42094422e927289ef012447c8f1d0d2a13dc75c88fd0a723a140fc87fb0516325a27bc04911f2007c78e8695046a327c43b87a5236613da47cc0491dba49b476748df803e08d43cc8797233a207c74c48998be617aa415c0211d8d1f2601085e10bae173c09c87e70852156c369c31318f10a8e20381f9033b38841fa404980921b4c0ce429385460a4a369c1e50c12041a0e2c1c5003d041e2ee85e107ca00849388d608093067430480210bc217742eb810711fa127463c83ef0852000c01380491a2a23e4151852b18a2467443a86d30b7f103c1fb404980460e541c3804885270a4c5f58ba0893b008400f879d0f3217842ee85d703de19841f7800108510126164804903522d72151c79d0f361e641518beb0e52331c664860d16d90a8e3cc8d57054618345cf872b16cd0a8e3cd87991ab61cac65f4107833a1c943048eb705463ad46c28c5b24e2041a151c6930ee61c0c00f88af18f622cc45386e50c2e))) (q (ReplayFast.packedGroup 6 0x1f360c5838f0732007c05a822b034217842e784570fce1e743cc85d70f9a2f64697863d084e34123e6c18b071e0e6400f80b5045606842f085cf08ae1f9c2eb883103160e3c1cc801f016a08ac0d085e10b9e115c3f3879d0bae2f5c31c87cc8dc7062c1c78399003e02d411581a10bc2173c22b87e70f321e5c1c386e31cee3ab477d820110aa2f645ed872b062e2ef242ac7e7034202d43718ead031639dc1008efb071e0e6400f822b0f3a17842ee88230eaa1eae77a85ef07ca4bac3d586751791208e3ce879910a91b8e0c5838f0732007c05a822b0fce1e743cc86e3150210f493b88611cea08040f4881f10462156012866517c5208e0d087e710464bac8ce86750e4e01aa371c18b071e0e6400f80b5045606842f085cf08ae1f9c2eb86e312c6233c418c63f0f9b109c4d346e383160e3c1cc801f016a08ac0d085e10b9e115c3f3879d0f321f343718eb917b22f5c31c819c8f9b1f3405a8399072a0e3c1c3872d17be484475147cd816a1f9c011879d0f361e5c6b9919d18f622b44308d6b23421bdc92b84d51d621f3471547799a6e1a4c13041758d2638940ba418b803e062c76b460da47a0e920c5c5e10342175c91a85f10bee1e743cd87791dea3bc433a860d10aa18fc418869d0d4a2f840c58c6890ab3bc477a879d0f361e642f085dd0bae357c61a870307ca3be440c8eef099212ac6a14831834217842eb92350bee3bd42f88ef10cea183420a8dc900461e743cd87990f2e18fc3aa8efb0e921d2c17c885517c2085c8ce8ead103e079c11a823f106121560d085f11de217dc77a80230f3a1e6c3cb87030d561aa477c86f710aa318c0c58bdc8c1b1e743cd860d1a222df434e86a90c222d723bcc779131d28463d183f2931f17c476a4779881a19d403585e10342175c91a85f10bee008c3ce879b0f2e1e342ee860d1a222df41718611199a0f944848d6f0742341c287856f0ef23c5c38486f711fe460c680859d086e228a3bcc2e30ee61de436892df066209ac95943a18bba175c25484c90742206491e8f170da2179a484c79d0f36344434e86a916b9232e3ce879b1a221aa4683460d8f3a1e6c3cc8d1316fe183468b487b8c1e05da42dc0250f3a1e647488c24905f22c432247cd879218ca3a0c87725be230478686470bde1d5478b41a18342216a29ad1ef23d1068600f85351c922e8400f8535034210cc2a98b9d16da129c252840708a213542548ee70b772fec1da45358e8224241c783870f9a04f45d485348b1f06cc05c45358a6a19d43e6801f0e8224243cc8399071e0e1c18d858f1dba16ec333887b045620bc72a8e651ca617bc1008a111cd120be33a887b131e232c2f7882e931f0e3c1cc801f04561e643aa8bc30e7e12744c780f500a229fa43dc5f70be23ac478581ed0d1e46622ddc9090e8214d42c78edd070e0e3c18d87cd027a068400f87970732009431c863b0eaa010c5e283fb045608bc02a85f7020239a22c7c9090e8216ea29ac7cd027a1d040d08909071e0e1c5d5831b0a6a0fec2dd806b003e1e743cd87990bc217741cc838f198e3314657863f178208ac0c085f70be2062c62a86ab1e323c2c3b98c3d1e2e20641f24535827a2eac035835d0a6a24241c38741071e04f45d5831b00d606843ce8399103211446c2825d173e09046b18c010b1e30ea29ac4a712120e1c3a0838f063612341f885dd0b9e13fc36785bb00d61e743cc8cc70a6a32f23e6c7410342007c3ce85e10bba175c2e78399072a0e1c57a8ac90f9a2b1c0ae815900de11442a98b9d094a4974000800700120f9c26985ef03c6334443d8b74958f1d04484838f070e2ea43ce879916620e3c1c3831b1cda1cac57847cd95922bd43a08909003e1e641cc838f0cce19d459b8bb31cda39543e685ef0be239a41158e530eaa08045634bb39592199c33a8b3717571d04484838f070e2ea62a99274966f1d040d0801f0bc217742eb85cf07320e541c3815d02b201bc2288553173a129492e800700a6000400484d307ce17bc7588e7b03c6080443d8b3695932bd43a081a1003e1e5c2f085dd0bae173c1c3806b004a18e431d804307f62b240ae8451094a497400380530002134c1f385ef19a22f2a564c06b004a18e4021863b003e1e5c1cc838f159208ac11780550be2043c3e64af58e8224243cb85cf071e0e1c077815906362ea42dd8af4975324241c38741071e03bc18d85cf02b21e745d485bb15e12ea61c3838f01de0c6c2e781590f32199c33a8edd17520e1c1c7831b0f3216ec7588af30bde1d5475a4ba986062bcc0f6872723311d064848edd034202d42288b6d003e1d047248ba18132399a3a0c1a1016a11445b6890910322e7c2e7838702ba1e5c5d4877300d6009431c863b0eaa2e840218e4b1cd20fec09f8b2f15922fac3a08af49753068405a845116da242440c8b9f0b9e0e1c0ae84330f3a1e647268e6b027e2ea478b868f0eaa009459886670bce02ec0344ba9921202d440c81a108a22e7c7268b6d1cd604fc2e7838702ba1e743cc85ef17523c3433a8b3096db2db45ce4ba9816a20642f785f7121206842288b9f0866008c5d08e811e1a19d4035872710ee46748ed8d6b24ae08d412181f31d3e07e466d4ba18bde0684228877300d619d431c8e4700862db404c87cc973f007c6ff8e051c061dcc03580250cea) (q (ReplayFast.packedGroup 6 0x6b400f8399071e39f4788802503f208ac0bb80b523b604e443b402580d60a8c00f85ef1e2217840d081ad0046173c01280b5078604e422e81f3046a09448f68e9a804b01ac15182e3003e17bc0d087990bc2173c1cc83871d6600b4012845719b2233c4ba885b03a20962012c025003e3c440d087990bba175c2e78139048e3c543b98f131032132477f8559095614bc69e42e3803e008c21983c317a900b60d0801f1d6601ac0d682a30be217842eb84270bde3c44171872d005a39f4393879b0f2e17743558cfb073e4af46a3402d803e199c3328d5900591cb603581ad034217842eb801f0546109c2f88e7d0bde3c4475987270f3a1e6c2ee86ab19e60e7c95e8d408d571a7435582bb02f11c9e3ce879b0f32010c3938d130d923442393c01f0cce19944ad802d805a3c52364c6ab0d52262a352c0430f3a1e6c3cc8bd317a22f3c34e866523a50b8e00f8e7d0f361e6424e8dd102ee103c4008bd317a248f435483a685470684035801f00461e742f085d707320e5417185f7084e078c0ed86e305461a947598e7d000212746e88c87081e46140218baf0cce2f3a352c6a50cea1b22352c2e30bee1a9473d46c985c617dc2f081a10bae007c21386e3081a1b42352c2e30bee17840d085d7003e109c206879b0f321a94364828b008601ac0d6879702f220043ff91db238222c439386750cca21dc1f9852b0e5a1d2478747278da207e432246a585c617dc37184a9081a17840d085d7003e109c35286d08dc70e54035839903c6007c1c788248da301ac1cc839503b6078c00f879d05462f3c000849c8d4b17840d085d7003e109c20680430cca36b48d446398f361e6468b863b17a10b8e035818705c5142620791d287431e743cd87991a2634443558c5c86631e743cd87990f9631ac3508d5e85c7007c2fc42a3834202d43e7829588da07ca0c5c01f1e22080475a406b83421e743cd87e7054619d414a806b0c661034778406b8fce0a5420683c90fce0a8c14a863d00d619d41d086a5031606843cd87991cee3bc42f78ef50f9a1f242f38c9f247a47e41d2817b09561ab47778d33076e128a14ac06b004a0a8c33387e70cea19e41d086a503160684011879b0f321e5c3c685e10b9e0cc414a8d0518322dfc68b845d076e01bc17186f71a1a2c2436a85090b3205841ae8e811e1a1c2c2f788f51202246c230877b04122fcc3a0433180d6068400f879b0f3217842eb8331084e345a198c79d0f3618cc03581a1003e1e642f085d70662109c66743318fce0a8c33a818b00d60094333867707421a941d481a10a260cc442288ff0342007c3cc85e10bae109c2fc8b7f0d360b8c3864331803e1e642f085d70b9e0f5c2138d0518322dfc22e806d002a2622151c5e103421e643ce806b0fce007c2eb84271a261034371429583420a8a035c3a10d4a1f9c0c581a1003e008c3ce879b0bc2175c21386e3052a17e431983e1066201ac31c840d1a222df468083b71a161b547408f171b461d5434e81b31e3a091c74f88231d6d18e6011879d0f361e5c37b83b7081a3402198c3c90bc206842eb801f084e008c3cd87970bba18e419886f710320edc2648d0319fe1aa476c43318c7618e42f081a10bae007c21380430e4e0cc478c88170f563a12198c7990f2e1d2429583f310ea467442a8ed8852b1f9c2f782950cea3b5214ac5ef0dc617840d085d7003e109c1d086a50fce062c011879d0f361e643cb8399071e0a543a483310dee20ac206822b1daa34445be8d01179e18441db88f886631e5c3cc87490a561b8c2f081a10bae007c21383a10fce1034035879d0f3634445be83f310e221d48d9919d0da222b4786429580d617bc37185e10342175c00f842707421a943f3818b0f3a1e6c1988c3f052a1c9e0d087730e4e1ca49688a10866301ac2f785e10342175c00f84270f3a173c40c855906623c3c20687291a1d0cc62eb81a10b9e20642ac80230f2e1e6c37b806b0bc2007c213879d10c21ca414ac2951d0a34445be8331115b18441d148618f3a34ac1db8b868f971e743cd87ca90ab1a3476d482388da069a123c7970f321d2c17c87490a56091a1d0c1a1003e1e743cc85e10bae109c41180430742199468948238dc610343f343a18fce17840d085d7003e109c411806b03160e842fc86e308661a94011879d0f321e5c5be83c3079221541d18859247a21d42f387271b323a1242ac5e10342175c00f84270f3a1e6c688806b06620e8a384c201179d0cc6171869b10b248f445885e70c8a1c9c368833102e631743618d070ade143c3ad92930e110e862f081a10bae007c21386e30d4a1f9c3ce879b0c1217bc31983c910aa208c21b84410bc206842eb801f084e1e741d08861081a2df21d0c06b0bc206842eb801f084e1e743cd840d1a2224241d048618f3a21842068d0690c31e743cd878d0ade103468888cb05c6143c6b791de90ab1e743cc80250cca103468947c983421a942ee85d7095213241d28819247a1f22411c66518091f36348868d1dde206477c47ab993e21dc8fc91b302f61abc1d246e383423b1a352c7e70316007c0d0879d0f321e5c2f085dd07320e3c05a822b0dc61d243a5852b05f21f345408831020e080441181e71042206c40f91c123b621548ce817b0d4a1eaa42ac40d07ed041e05a81071d5920c673b843d1ce9) (ReplayFast.packedGroup 6 0x317a5f1c2eb03512df623e8b7c81c70734071802e97c30bbc17381a897bf12dc5eec3d50e060e945e786168fab0f44035457f821a15fc3ea4bdb87c20f0a118ce93057238fa116c22d071608c25ecc44523c92f5e172851701be1406673808289fb14042e584fc91371024205889a83c30ba413c819b03c12f562da815c97a7148428c83c497a317242ea845c979f48f445e4bcd88a210025e5ca1124b21a225e4c6050f9e0f1c28d83ee978b09f43f38a110f9d2f0e2ff862e9783180c2f54bbd8b4a117a5dac3ef07892e865d08bb3888611148a34baf8afa1db25d5c76d0d992bd612481ef15e92ea6127831c97433fac21e8fec973f17fc0e382ed03512bd60e381f303ea26b434e824f05ce2bd25c3c47b0fce07cc10882190d152dfe2f889668dc7161c3714b7d84f601b40464b758b4e1d1c3c34b6d86de0d940fb481986ce2062371c6e30eda2d7619d81f496a3100420283c3078e23e62d188f8966f19d43224b31881e0e8a584c2190bea198a57ac33506392bc6780875a959308d40f94ac7881e2b166d683a695830c4c0894aaf86261d3a556c5890fa92a3e1ea83a29503129c252851909fd29fe03e801a949b100432e84190d1128462428688941f264400d49d39ed226de1e8914a935b071c2ff81a8885f11dc22e442b885e175421549a78df21bfc28e8722934716c43c449918f7221723e1c7b30f85263e1e883a28c3f0bd430f81e293131dc43a849758c0a06aa4b1c0db0039256e2a884a6921307dc19b81f29203092414381a691ff07440d348f98a36144a47ac44307f1233e189811491970874184c30903e922e610f8c7900ae0ce40848007026d22b630281f7034e21860f9835f05d220e242dc1f7107207ca42ac5af02b91f161fc87c500d1214e1b1815c907309fc19b831c906312dc1d2482b838e20962ff86309047068c40cc35f03ed205e0b78169101f094403847eb8cba197c1a085870ed51f9e23d827d0d111f861e786150762219c45e47cf8c0a0f0a3e6c5e90cc61f2e32e87c989021a223d5c5190f3b16ac18f479b8aa2100a3ccc40d07e91e5e1b185a9021605623c6c28110711d06048827b03e51cb6379920e8e4f1474390462985ea18a2384c34b05a62122373c577251248a4926875d024a0c0c10646e3868a19643b646d18372185c26e81968d9314a407446a9800600043ea46a593a62d440568a4c8d3b17c40c746838aa2129233bc1f306c207d231cc57b0b021292310c1cf058206a200fc01f1b99179600f91d88bc3007c77145dd803e48aa2ebc01f2379173e00f8d248a27007c3f0439d803e214a18fc01f0bc90c7600f839c85530c741bf831e854f0aa41c482a689931a24341827d093b08540f9446d803e07cc0d381ab042a0ba41ce43a18dc219c21cfcaaf07610e662038395886610021c7c02516590e1e07a8a7e84c309843384245848a0e92198c00904550b8e2d0835d24bd0a8e6b588b8852b290c06689b6848f28dc06789ac83cf2a3c58380f3195906862aa810e81f728cc56280fb1581062e18981f4830b1f4c3f54181914e23bc30b8d650dcd04e629791d4820f06e40ca40b9860607b205ac3c9076101ae27082b90171010e8c791e8803f007c407402d8d26179a012ccc101e62ab2011c5330606484200fc06b030e007c035862107320e549614021840210346c8401f80d606b40d0801f07320e3c012802103f2060473b822b016a1b8c0bb85ef23b6010a010c1a1003e17842eb8427004202d40d0801f004a3bcc03581ad004600b46e481071cee082c0bb91db02720a541e1413983420e641ca81db0bde010e0218ef4820f007c0d08ef30bee17c40c28ef51de2105433a83a0805b008405a806b0342008c1cc839503e60f0c236800100120762010c1a1003e0094779806b035a17842eb802d0bee17c491a81851dea3bc433a83a10662105443b8dc9113e008430a402d83420094756801f0bc2175c213801f03420094779806b07320e540168ef103c619d400086d11b92007c0d084151de500b600f81a1004a3bcc73b820100d606b42f78ef502ee1ffc8ed881f005a010e3e68876805b06843cc87970bc2173c22b896303ce21dc17c8bdf0e963bea012c2a30be20e3c1cc801f005a08ac01285e10342175c21385ef00d606b4011840d020e0f0c21980431cfe062c0bb83f5016347044004043881a17c41c78399003e08ac2f081a10bae109c35285e10342173c22e85d7003e109c02185f1071e0e64115806b00461e6c3cc8797070e127409c86670c7218ec5da825900de01b40cd8b0900ae1be463e80b10dae283c0668e4c820f010c3ce87990bc2173c22b89a7134620c43848106805b009415185f1034201ac0d680230bc2173c1cc8395016a0f0c22e8059005a07cc128806d03b2003c2f78ed90bc206842eb801f084e10340f98235016a0ea42f885ef0c121e6409c86770c72091c73791ed0d1e264440b42478d922f4c66789890416144c3d887d707ad00b615185f100d602d401183c3004a0e641ca8247005a0762123c01f071e0e64412402d834217bc2368ed90bc206842eb801f084e1e6c3cc840d008604e43338c19182e1a7401641398bc206842eb801f084e17c42f7879d0f320e541c783a11a264ac4465402d881a1e6c3cc8c19182e21dc3549244804b0a8c2f885ef00d6)))) (q (q (ReplayFast.packedGroup 6 0x79c070864d001e1a2c1f78609053104860a386bb01e605a457e85b700b205a40a386bb01e605bc4ae80250c6e17440b585e3070a111c587845d08be0fc41db83b91642166408087890e9e18a45838035082d047e0af86bb064a212437384611232164c3e9816f02d2051c079895d004a18dc2e8816b070a048404085b7006600d407d81e70cb20e3c3ae8725023d1b9e0b78169028e1aec079895d064a009431b816b08de11d40f3868b0c9a19441c780fb00661b9a090c59310a21f4c09080808d7f15dc3af46bb828e05a40788aee853309d423a82988ad315a43ac468b82d205ac55480f3165118960b4816b028e17441c287870202177c1c98721137205bc0b686250c4600bc35d868b0022005c4bf46bb82d205ac52c80f315791a2e6d287731b41194e0a38653197d0e3e0a3816902d60e3a329c16902d62aaa31dc87711421ad20c0c703030118a632985ea8b8f13cc25345a1a21e19c21c3c5e3072e0e1434485ff04b10cbe28b8e5c82fb1dcc37441498842100a0a3c16902d6044472c402582d205ac08880251cb105162f7870f0c55050e2f7870f0c590506466866c827f110c120819c823f1e24025c04b0e621cac597404b92162bba012c04b0206009208dc76f0e9d012e012816902d6012c07c8a38809703fc012ca450bc60e5c62f816d148a28041c38cbf0a2e0b94631816b14fa05bc4bb816915de0e4c0af838d0bb20e5c13a8475009600943b78141027e0cac197811b023e314c5df91890d7e003c0088b6702fa23cc91d81e2828305b4500816f12ee05a4577816b06ba05140a0835906aa04045eb8bff18e62cac007801103c22d9a09fc14308ea09d4428837d023a048448e89a50f6204fc06e414384ea050a025c2750a2e0b94199804b028705240a3814306fa24744d28af280970ccc2bb847504ea145c17288510b8e05140a08b810f620464025438798c629140b68a0102d629f40b7897702d22bbc1c385df0726057c1c685d90fba18ec17082d705ba2d9c6398c530d161bbc65e810108ea168435d876f0e3e18a401286cf194a15dc28a82e28d7705b4500816b14fa05a4577815f0d361aec35c8cb9004a15c42888af098c729142f183970f2a317e3438cbc8c77291463587dd18be05b4500816b14fa05bc4bb816915de0e1c2ef839302be0e342ec839706fa21248e8891d134a31649448813194a31a45b38011111a32e4631876f0e46009430486230aee1f440df8cbd02e211d431d8085177e00c41194c69948a31ac3ee8c5f02de25dc1c3868b18d211d465e4c6b82d22bbc0b5835d06aa04043778c728fbb05ac5228a7d02d22bbc1c685d906560ccc62987dd004931a60b68a0102d629f40b7897702d22bbc2ef815f06fa21244d2928918b232943148c63197215c428880ad10a2050c06e4c59934a247428a8c5898c71a6c35b80250aee1d6a62fc16f12ee09c413a8b670d1632f262dc5df02d20b8416e8abd15be1aec31449258bbe0e4c0b4892512321dec367871f0d361adc62d46ed8ba20e14376878a98bb05a40b5834b06a22ba437781008fbb1ae43b7477782d205ac07986ef020205bc4ae8475064a177c0af87dd241e272c596874d0d363c6c3ad89170eee228a377c5d1070a1bbc3c54c5b8eb62cb262cc01308e6038408c8084948b03dc5224b2b8ba20e144c3878a948b05a40b580fd81fa29121c3c5d1070a1c943c4838695e71ec408c80dc95572aac0798b2a939703cc2bb8b2c937305a40b5816d139603cc4dc468b8bc60e5c312868a870f05a40b581010bb20e34392876d0e520e1c0b48aef02d603c453e472982d205ac39b872b071d0e1e0b4816b0e520e1c5794c5584ee08ca628c3ef090a11fc3304c4f83fe05da5dacc3517693126764809b1c69311e1e78dda988309440d34c3f848219ba61ec5af02b130ee02a8aac98730a0404847c58886090c3e24c35878a11e41e34c2d880611dc2024c218ec21d3a60cc3d5037633bc30a8c17914e1ff260ac47b0d11304e129824b0639301e36282f10d9923de2e585cd11ed1eae23b8639094e1eac2524c018ec21d3c3a5836f10752fae1878b6d0ea12fa68ce8d6b24ad0cc60b7816b071a178c2ec8397084e0cc402b4a61841605da4f7c16f02d201ca4c1c16f02d2114403944f7836613dc71e4973a3f605da412c3d1036636423f4c70f0d8d1f963aa868f0e1b4b6c32346c39d4e0f446c346c1a3860fda092c123029e1fc43f240a18bbe05bc0b4816b0bb205b46e08009000e00040508943125a25544f780ad015625ec4b984d30d761b04361869b130626141728517066615dc4128be9021e25fc07a81251b0239443f48beb249e06ec386482582de05a44aa816d125a05ac4a18393071a0e5c1c2897d019e38a46be8beb035a06ec0d98e45104a38b24f7cdc1000e381c050816f02d225540b680c71259028605089af9b82001c708419b86661d6a050cdc101420024003816d02d626bc0528393071a05b415089ee814302840cd4a3b8bde1c3c318419b9b820024000819b002205a40b58a3b018e35f20cdcc01072605a40b5839717d628ec52881d914c2066c5378c05819a38da530c16b02d228ec0b7807114c2016c6ba80db1bb930066c180db1c512fee8d991db074a02bc0bc4bf382de05b40d68011005e35c25f5c0ad015609125f4c5df0bb2) (q (ReplayFast.packedGroup 6 0x10545484c77a3662a4231fc4b7052218fa639c4b705221a3c31f4b65888a09045b24c6b8aae1012589c3d116251ffe3a987fe98d3080463b4395880e0e541d84c67879e21a442e8c6387620e645484c5f8976128262ec7010c2d316e0bb8709052531660d582e9034d314e3b88670989b1a448b64c3d858206aa61dc1b51e0d21862f48251102a310443080b696272c4c4c74bff879e3d3a5edc1a703560ba40f14bd7a1fa06e48764bd5836a0712364c1bb0d912f461e883b0977f0f540dd8d9090f7179c8ce8877247a22c48ed887b07451c1e383864497531a5c7fc4b818d2244025bac6911fe92d9e1e88830965f47e40e24b2987a6319c594482f905e2162596c3d116b50476337811d05252cae0dd80db07aa0a644c8801c90f721ec3224b2987a606ec4b144db89b60ed2590c4ab095a411258dc36d02b12c3e2568b07879e0e9495b8b068c7b0f3c8ed91b3113e05dc548863d0c292c1e26d83b295fb14642654213842607d2579c40717c91096212831e95e313542234aef879210cc3e743b7882e07440d381a9070e0eda574c3c909aa0e3a56fc653063e11242004add889e194a415c4211056201a122c3d504892b6e9428298848b06ec1224ad38a32134a55ec4010b4a1572415c5a510562aae2ea845e95530cf419a81f48fff05ec323870791621ffa0e5c3830722072c3834a7d821204da52cc35f0639194e20d8652948b113c27788f694730f441d94a01835634b40d349cb86be272a4f9c37f07160e2416481e3035126e62f489b893db20ec3a549cb86c225d209bc339026d270e2ea8bd1179126963a289a4937313a45e984a2934b0cec3b5497f83762f724bbc3d11b5d257629991d48f3b1014616879c922f0c741608916924b17542ed84d2922f07340d4490b989a2b6c06789ec91e73f5c21e8fd491bb237456e80cd13e5237606c80d11385220607389f082bb0db40ae43b7876e220446e4427986a109c2c0857b0941023e13d808e91bb0edc8d1863291b7128c253857909a522b627483dd071d228642e83a691233f2c04c8fd2910309f4319487d844e088c18e482b8b4a22e423e845e9053349c2a98b9d08ee129c2d5845e904707e417c81f48ff30f241c747dda3b646cc4508179074a184435947db812e3f023e8c23f05251ec6181918a8f0f0f441d246498c923f923bbc5790b02100a1f9c40d07e51dbe0da875f8572065c93d887e8ddb1bb4201475d879e0eca3a0c235058d1cb61d292b724c11cae2aa88fa8e530f4495d470983f22b2237ac5a309fd1bbe2a8879b0ddb1eac20246e98a46128a373c579063d13461f083c4899f13442e984ce8d9305e435dc6ad0c2d1ad625484a309aa311a31fc8af193e2f9445a91f90d6a18fc0bd46b9881a2f92345c3cf1dc1195604d8fca8613086c1844653883e0c7a326c8f90809192e45888588c93026c7e341818d1a0602197c165065d18a61af82c885c70584171462786421c22312c68d1a9d188619988908b7b093c41145b998721d022dbc8ad12e9077e3c888dc828b17ec0a241438bf6050a0cdc577033507760ef839103b9162e2fd86208aeb080c0f445638be220aa2b0c5770fa1145e1b48c3c8a2b0d0c61d44478c0a0f1a20bc5fd17b50ee61b88bd4871f18141e243878a3a1cb21bec2f70d910dce1b28b748603161446d42e58b161fe214cc3d50749079e0d481ab038607045d441e1868a160c3b6417d888a090c67e415f87060e4416241478d2605f2090c5630b92158208fc4e1076504766b58808820315f43b540fd87220e2c15040fb8326037c15f88350fb103e62d3878881e748e43b7404b8ba20e142fd878a804b051c0128103004a051c07c804a810b22043ed404b828e00940b4816b01fe28e2012c16b004a29f40a3816901f900960a380250c6e05a435d89b901e6012c08f811d06e60c0462e86530a2e02141c789cb0fa2244c95480fb0132037a07dc1470d7603cc0b4816f12ba26e4025811f023a0dcc0128637060202144e5838f0fa2245c62c8afd122a2eec1a68ad306962ba40078011157a0784304862713261a2a042c1470d7626e4079804b023e04740b4816b06a204041a68ad306962ba417e816f12ba0c94012863702421a2c04280fb0caa17441c2878b0dea17aa042c47500660834414924d123a2364042867d001e004430481e1157904862e885e3072e0e14324868912ce1e2a08fc16f02d2051c35d80f312ba00940b587950f221a2c596864d0c9e2c1c02b80351ad1012e0b78169028e1aec079895d004a17440b5838504da09d407d868b0c9e012c3a78788809705bc0b481470d7603cc4ae82750d1600940b5826d01f6194458380350c9e0e3c325826715a61d340258dd718f20e1c2f5411d82d2051c35d80f3064a26e40af816b071a176408e85b90b7a142c28885170a2a2c8458d865315fa1bb462d810108c2249439287290d6e1daa08ec169028e1aec07989b9004a18dc0b5811d05ae0b9416e8ae90ca62b7c3778101023e0e3c4e5874d0e521f4448b890d123604842cc8b210de618943bb868a824305bc0b481470d7603cc4ae815f114611d43bd868b0d9e189208fc38d0bb21ae43a8876a823b05bc0b481470d7603cc4ae83251372009431b85df02be05ac2f1859310920df443e89a518b22bf4373811f024221444e58575023a) (ReplayFast.packedGroup 6 0x1844aa494f82de05a44a745e18ba205bc0b485e308ae01ca18dc5e1063538c67188df3027e3a9a718c39302d20e341cb838502da3abc7438de71c62110c1218d3513c6033c5674eaf827e378c756c23f087a0672751c5ab09f53a861e792ba8e4f103c8db46e98e421c9c3744e9f835209e40d54baf839209340d345258ed22ebc832876c8a3f147c29284a2850b0a140484e9b9fc610f47f04e998a32160c18f4e9587020dfc150476b86821daa298c531230214cc86845318a6214bc86c43d787560f5a748c5e90cb53a1624084289d07120c2144e8186be0b324dec66b1379209e162885b05910b660da83cf096a0ec45ad885f10d246842b691db113e482c0bc8617032e0ca416c850f0d5a02a414b8833110a12e424a8c7a841b09bc413823f041929661738a58884b10940f44e7f99d606e49378d06921717f42f548dd91ba242a3cec7770f3939ee23d92e8824339ec09048419776210264ccc99021939f627e84fb0a360f0a73dc55d0af61002656c071195a01d273bc4890d1139d62da81589ce7084412481f297f71ecc0d98bfb003939c636686c50a4e0bc4390479d8a321e72737c5790a32168c18f4e6d890a196a735c52f0e7539a617382ed0d8d399e2d2831e9ccb135437f4e4d84ee3932384c1b31c7a1c240ca4e5f847e330a6d3c5f31b4d39766168589086139562fb85f12285014602880bd1559163e1e8858e922f180c48b4d998bde36620e5c5ff03950b8e3c782e2876f18141db4e078be6381a309c68d0c2518863c886208fd317bc3f44dfd8c0637f26fac5ef1be9260e3008982999b17f466644d18bfa1342729c28705de0762728c42111720522726c11506da097a56ece4d0a9a2b72727c129021904f6034852b05f204f408a4e4d95ba150c56f4e4b931e3d6a696c815188202dc42d835f1a5935662f9929a902f205c6ac4e498b96156a19bc3370629391e3b087489c6731bc14c4c3d87aa06ec53f485b8c06094440b8c3d10b5265e0da89969c5b0f843184e29890a49f2430c81710c13896242851b07cd388671085ef0bfe0edc2f68e218bfe105c26883e103a216ac8c986309c3f17fc7544e1b8bfe07440d448398bfe20e26ccc5fb082e0f846cc485b988209446fe885a9b9f11441e34dc79b8e373a705c7610cc5225692b88950761381e3b0821f0cc5381610c87610cb9373e8d0918f0762373c0ca4839902e094405b8c4103e60c3c0e7883898c70f3c62d8867247a318a701c75303f2198a700c4a90d9937fe38086309bfb0b0c12a81aa9bf3120414386869beb1c3c362482b9056052262dc801101a316a6f8d20b18b537a63b9873a9bcb087418381f49bc316b43c147b18f623dc26eec76118421d2c3e68dd9870620ea629cc530ea1375e24383ee9bab07cc12587cc9ba30cec32e4da78ec2369a6e7c1ad25b1373621086629b970dc43c54da78d9a1b1c3bb8da69b93087c210865e9b8f19cc3374d5f8ec2357c6104dbd87be0f026dcc7610d99220604f800f01b622026d9c449089e36cc18f4db5881e07fc3604c5d851631743654db3883a150c2014dad881e3e626d3c5230995369687586951a8d1c1e38381769b4707e411a8ca29b4316b43c44d9b910607c26bbc85d10f235da4d1c9a30ded1ffe14587fe9b331c3c0a28631050e468a6c9cc7b231e362611f8e149b0f22bc459814682672aa409987770189361638786ca9b0308d417c81f69af73f4c86682b923d135d61ea81b9053226444b14d738ea61b32436c86d106535c638786f683c31b2c0f086c69adf0f643434d698ca60c7c2a183fe9acb44dc34991389ac73fe43478ff49ac334f48444d5f8e92356e1b2878a8b0f161c2184d5984a216da6abc6cd0d8a354617887269a9f1ddc2504d4ba07a1a4c81d4d47a1ba1a4c86f4d41a2061a4c8824d3fa2ce1a348b24d3d8d26422a699cff70d263fe2698d1230d264482695d0cd1a4b1a4c8674bcf979e3c1a68bc41510f7082c43d4d15848601a2689c2b9207519162f483b70bf1109690f86448847108c2124d1197c231a2687c20103d1343692387989a17080471e4c979f5e07fc20789031002208464b4d0787aa258a682d14f0bde452a681cc171e0d12fe18f85d7097e12825f0c40d1205221e5548be105411fbe3f7888688ab1154226831e9a0313d422a83c699ff2004481d23d2382240c1d14cfb8aae052267cc443239533ce2ab8402922f092448b4c5b836a316a678d14d0be6453a60dc2011835339e5e78c3a922f093c48b4cb7823232dc1d34cdf8d2e454a66dc82f074d335e1a2874a99a3110c437454195ba152c2a08ade92e706d411f8972876f0edc2684add880a2b74201498389da0f7c1e2464d93061932667c45113062d4247cc40511f210024d1c6fd06d6268a47cc3fb0f9e23e42234ccd87ba13b41e2464d979a11443e7864d088d332681b85f32071331e8ac85ed22ad331689a85ef226128be21f8a2f11cd047633a811c920317a448086849983026c84a4cbfa1e617bc87a4cbd90f24b1265cc20303d51f7625b87dc996f3a3c0204cb1996217cc2f6916c996345ac2f79172995f082c9504cad8b660562655c41504160102654c1b5189d329610191aa994706d44b9c973052531de63b8876993704d419c8c99868607d23f1c7e31231325e5fc8c4e992b06f46b688e298fb))) (q (ReplayFast.packedGroup 6 0x7a2566c47d05092b0e120919e94eb0ae47b74a5989ea0f1a51ecbd7036606ec88d4a33a04206e481249ff9e62025c7b349fd879e3d8a4fcc1b5079e3d524fac1b51e5d27c65ff8f4c936f0f544db49ef836a3da24f0c2010339277e94e817a8fdb1fb409149d1812e45924e2ce09223126e6207915893633ee41818f9a935f0e2c1c882a491ef169447b49578c0a111c61a85a5063d07361838c98828319d40a08c7a839307240e6831c92a73db41488f30925f16b427f49179b4a1a5c6a34907a412065247ec335063923e60dc8bdc875b0eb42514025804a3a623cec0250f391bb601286ec90fb009473747ab804a2962377c02515b9108e01284228dcf00946d946a5804a35a2329c02511f117960128916897f009425f4455804a11522a0c0250a81178e01286ee8bc3009432945df804a2b7a2eec02510f9079e01281e68bb3009460945d7804a2bd22e8c0250f55173e0128b508b6f00942db446d804a11b200fc025003d156601285e48a2700942ee44db804a175a22cc0250b9d0e76012851287270094933438d804a0e7218fc025063d0c76012831c870b02648304331915e20446f44295895231c2115c0250bd20f1c2d28c35094626e437341ef809a30e20b7c0250c0215e426584f3186a399c1e3403980720f0a0b6c25f03ed05ae279928e82d30a5453a40c9a582136a063c43d120d00e630084fa804b00944e885df0661009601286a51c6d00962ec85e3004a00de0038428804b03240128cf30806154447e8e36804b3adc01b8025045636c2012c037019205bc0b58039004a015c6e0403982d205ac01c4037819205a40b5803713a200e60d08558806f38dc012803702da031c01c416d881e3b0a01bc03703dd00e60b5816d136205bc0b689df006624ba01bc16f02d205ac01b8a3d0066255a01bc16f02d205ac01c803712790c5e2f98e0a8457001c75341ef82de05a40b58ac3146600d44a940c993a2032419885df1d8503260648e37012626ba064c9d1062e08ac1c9816f02d205ac1c2816d081e0e3406482c908b226c44e2892f0066277c0f789ef00b6278222cce37018e05bc0b4840f071a203c1f8822b1c6e17440b585e312ae28f40198ac303de2b344f785e108b2032c2ac84f3160927be0b78169101e37b2064c40f01910e361c98385058a032671b816902da032457180c713e9032671b816902da034c06489c4862f0e341c2831702d205ac08689d19cb238da4bac821118e07ac323872f0bcd25ae43c83f48bbf154c2ef494f900238f247ec09b0132398a472c6011131219612187788dab476c0e246d1836605e2009cb3d12c2004c4e846c390ca22cc43f46ad96962e2c0308abe846308c490d45e180b6017c58145df82d205ac08742cd8366065205ac68d2339009601280b50c060b320d2c1a518ea033c57041a581a2033457d4025816a06940128393070a178430282c902fe06a222bc2410ef10e5e22182411a6d069605a8393072e0e1416481a504ba25d20d2c385072e09741c283930592009405a8005034a3af422b8dec834b071c2ff81a488af363476985df0ba2178c1d483d308b20fb44a743ef93fa27e436a89fe84b31c0c3684231a32237ea115c16902d6043205ac231004a07e42e8839302de05ac1c685e3072e0e1422b825913de23f411280b51d563a1c6f38dbb0456090c531896b006a1ab205ac02511fa08942e885e30462115c4f78397070a09640fc88e50d860e5c1c2825902de05ac11580b51bc636a411f8a63006a25aa05ac397070a09640b7816b02da0fbc0f48a6313c625ac40e80352342463c6db8dc5032a02d45f948e58ba2178c22b816902da239247ec397004a0e3447e48e59dbe3a4c6fb84450486278c56780c71c7d1b0e757813f1be51ab61cb838504b217442f184571c623aaa352c0931c210cc6765809b1c6d08c61188397070a09640b7816900e237b2118c2310c020b36012838d072e2de4198822e8463178c012839704621a2493e85fd16f108c61c285d10f160fbc2f1805908ba0e5c12c839302d205b4166823113c62b3c6028bec87df0e4c1c68397070a0fba118c393070a0b340b781690886239477b823117ed0fbe12082431d0d08ae21e84431be502863468e40804b0e5c1c68229000e009470b80931c7d00963528397071a08a400083ef004a14ac0fc8d8d0062242c2ef85d102de05a42f183e708ae028403983d10d8637cc120844303b339840f4404b8bf648e2012c397071a08ac11485d10726009491c89670bfe012c6af81d90e92193c75943ef872e0e341148007000200c42ef85e307de028435683d51af2024c6be46ad9c3a0e4c1c68397070a024c72246a5872e0e3411480310456177c1c9816b0bc617640b685f30bda1c8c000800703c60fbc26982ab01421ab473c8f091b2e387414884b713e2005c35246ad87260e34155816b02da0f546c18d9d1af21ab41488c650c221a92356c4b71af206ec1ea8b4f0d5a2dda763c23d1945014e02982288ab317440b4816b0bb2043c08683130ab1200e93584b710053b0622283b49d730f245e14eb7813238da759c5df0726178c7594eb5802e24ca4a7c16f02d2253a759c5fd0bf60f9c7604eb198d60c5272cc0991cb10c6e11e8194804b00942ef85d102d20e342f1838506353a9e70880951cb1253e565894f12d2) (q (ReplayFast.packedGroup 6 0x174c72443e587ca11fc7364225867a0894150484f909e4a243ac4bed82ce141c76d4b2f8a0a2cba585c5c90af6357a568c36f003d2ade16a819317d926a63b0828308b20c743a7874b0f021dfc2a289a90bb619fc39049a9956e1a224cfc7610e96391c2bd85a90216156a1f2c52707c923f67238c210f0223f24b6c92912da2c2c02d8c1c92db017402f8ad0925326344cf896c918b2314498892900c224aa123cfcf1f8e3f3456e8fc882d305a412380d901a226a2575d0032002401c56e900895332a6455a866b14d51a0604d905506e7025480240378be600dc2f543159bb21a2201bc5f30ec219743628619006e1d3c3a586eb06e500de3408db9066a17cc3b086c50cba186418b82f1006e37747234037890200dc18a4ae7815a2b9a340c3171b7217cc3b086c50cba1a0419a861905e23c3c1504ae588ce1c8a570cae515c22bac788c59708ce1e443914f0f8af6120400484290aae0c52340c2f10be6391c6108365066a0c7434085eb1bbb1bac39085cb1abd2a9e2b8856f154d0c56344838309920c5201bc57b0aae00da1b9c3731bb93c3637585ea8f7715bc3dd4f0b888a115a487cdf5121e0512784c60109e60efa2afc5a309fe174c2af42c385860b0418e4f058aa20ff26f4c6931bd1353e30084f312b6268c782853b1a9d3c162278449063e148c5564f038f4a2dba1cac3cf07292f3e1ea8bce9e0302548284eff87a62d1c0164a0f941e263a77ec3cf1e0d3bee1c4821b1b193be630281a69def001c00482a09deb1eb48c88b6e9de74b9c8c891f09de3138415c817c885b1d842164eef8e6619c2776c7370ce13ba67d78ee781363e4a772cf871dc702547cd4edf9f0e024c7c9479b8f3615442038405086612d258dc073163601d276ec24116de443c92b4d218416348242ac36d10a903760d981bb2051021605782dd0972021406e4edb88e6213a573c0cf01a22b9a76cca7315361b845514e77a10602648634289851239da76bc291210d27c64f883d507a2442a5a6c26500224ab24fac11f10ce00b23c7cf3513ea3cb21adc78f06b64742294c5970b322e3217bc52905ee1c8259ccb3906ae0d4c5a64eb59dae3ad44bd4ed7802a0044502499f8cd6267a4d7c18f001626ba731d033095640e2597c0ad1cc50d762cc8b84867f0d743bd4051867e014227cc5cd0bb613e2475c5ad1c8d18961488625036a2cbc4754d039a0621ca418c3cf106136e62f98db89dab06d46f14ed38d2e21da6d0c3cf023d1be637e86f906ca3682024c68d00921892767c423062d03f607e87aa9d9717a43654a598c022962761c479090e01ca1f6c9670bd618041f64bfd8bce11145fe4ebd887a46fa6d2cda50eb93ade22584009d470f1475183c29d6716cc037815c9d5f16bc4294e8f9d1e0e9a047c47d011d3a7e3018dfd1d3e0c72755c60316f13a9e206813e854b0b241bf82a49d33026483c4e938136025c7ff4e87813a39e604a80992015346668c88f49ceb1804737c4f31ccf129c25183c7186a16942bc8bd3063d189e1908627107f20fc1824e6385ae034406e47bb8eb61eec25c47ab866a1eaa271c84d1112138a730c5a508ee0c7a72cc5270e3d35be2fe86311ade18b2722c5f1247535c62fd8d709c7f1a342494e37882a080c3234e31887e0ec26e4c2c71b921f9c4034aad894a128c29d84eb063d0ce608a810f06722ab21cfcb6f088a0e7a70ec415131d023e036808e914b1a3438188a49c2f110c20783f4980b30140ca4e118c0a06a2506c3d31419382e2078df7887a12d25b5c3d316d633ba6d1c18b1b46388a6f9c40f18c135766ae83cf24c535766ae90d29bdb39ec3194de7882a2f926f1d29f02f108ae26a822a9b8b129c251852b095246e26d6c40d1b5937060878853022536ee20791f29b6f0f3c6d44db39b52179a6d8c43f1691305e1ea81bb02f2305c30b4da990ce48f41d98da589aa367694c83a49b2f473c2aa818b06260c040894d8d83ea07cc18683071a8d257e206895e9b0710f420684b4941b10f45064b89882a082c5c44d7d98d633cc2198d79880e12d26b4c40719e50e66433923d07620e641d14ac18aae2b021cacc7b18ee46841ca479d8aa61e74253487fa54e21fa6a3c2490639340e8d08e2e8d6701243594c9989e608ae11584a6992b00047954c75800e3e5a609c3cf18262a42638c4c3239d31961e991948f3b154c3ce4c39879e31f4609d2b70765301602f801a8f3b1e742524bff88261f925fbc3711ce926fe2cc89be845f08bc5bc8228857f0b540c982be805705942b880ad00552fce64a899297db225c00a860f19292f5e1aa859f02a12dde2ed851d071e117a5aec5a508b92d6618c82a906c207ca3b4c769068a2d725a8c51b063d140619d831c86f71a5c86743798d223db21bbc37706f20dec070c50101c12d3e62a8e2304592cf626184a28d7f0ccc35f48a38b3a119c451472382c615dc78085608d6f1adc3914ab78e2e0c7a4ecc16108d601742cf818293ab0bdc294923083df120c0f749bf8dc21dea066c9bf019a276406c89d4819b03340678b58937f2aec4df80d1156d09a63ca8268824b166c06c812489e313c42534b05866a0d8418e41398d2e04e2581c6970a5e472a57ac20b08261c1e33a870695c719d43f04aaf8aae2aba56fc1bb1a0633da56ec43d047e4842567c1992322) (ReplayFast.packedGroup 6 0x334c6728c0b15f21e542bb80ce80c315c40568061130233a467a8cd5181a2bfc3c880cf86b2033c4ec40618f2a03844b4897912aa11a41ac806112fa05942cb80cf0305038613982e100222b2c23a80e08d83250c5448a83150e2a2c54286ad88ea199e2cb822089cf282c0568ce48873294c528893f14aa295c52d859708ce059c42743fb815a26644c6899d12f6165c57243ed929602b44cd43378ac202b46a14311926a249c498892d1e2224e20a8c5f30ec200ac6dc86c505e21c8432d81510e9e0fec15fcdb9006e0cf42f987610d8a0bc477b8ddc82a304942f987610d8a36e4178802b0e42172c6ad41259b7217cc3b086c505e200dc32d802b0e421d2c0a88337024908be53786e1151904966dc85f30ec21b1417880370cb600ac6a887210ba6172c3a58e4702a2049419e831d061e08a414f8ddd12b606260c48099045d091e7d78119206508be74990c483133a1c82a41519c8e1d843a58db9006e17cc36282f10aae11641118ddc8213042445541258842496a015c7610be6196c2038db9006e0cf436282f117821c441238125063a1dfc3a58e4705f20c4418787ab160a0d8c295857b1cc222ac948802b0ab60e74211831f1e1208a41178483053e1bc41be802f00b616645758053918a02646ae81a4805736e42f987610d8a0bc401b865b0e22091c092833d063a1dfc3a5830f00a600aa06cc5050eb2243448d87f1106a22243bd83ed0312058406c8151109e139c15f8439184d06263c88a491666062458b43ed8f22322c53d81891939014e19e837d053e014a1f2c275156d02063ac8621122a2a54533894914862a1c3e9806104ca11cc0404269867a0bc418e83490d3609a41f28b191a7634e46468a9b02c21e4435f827305aa0ccc957426987da0b54333877b154630c46a48d4506660afc41b816304d1199e48f8921251220dc15f8a650ac230ba1f6cc9317de19ac64043e5867a0bc418e83490d360df404f829f045200c402683e514e6188464843e581b20b544ac8a41163e2c7413a88b6867f037c171877b123e248c94487f70eb22e645af8abf0d5a2e2c06c8bd685c72e6c5d68b8d174e29742828791031311a4391402b9b7217cc3b086c5006e0cf4178865b0e22091c092831d0efe391c3a583110b4616342e68bc1252222ac2bd8e6106c62c143d583490d9e18dc34d8725031200ac06f80fb0ef62e6c4ee8bad171a2e9c285816507c903ee48f892125124aa43ac8b991532276c5978b5e81bf2e4c5a1866b170500ae367872505c60594015800f002e00441f681ef12fa25e44c289810d8224a2015c2e100560cfc06f87d912361dec57680fb15b10cfe2858511163100ae170802b0cce0cfc49092a901be142c2888d1c8ccf0b846948c271916142c07d402b85c2199c015806102a21fd4954883701be0afc2858511191900ae5368c4b186231143c8851108d200aa333c33f0cd6248495480df0a16144461442e385c626ac4de89b285c7199c17189e50cd62882171c1630ae21bac3be82e30a0a289c33589e68ccf28644f18667142d1df62348a2d0cd627a2171c84f05c628c2375c6eb139106266dc85f30ec21b1401b833d05e2196c3888247024a0c743bf8e470a921d2c18885a31bb218042e6857b1782062402684288dd7273c4e689c70d8311a411043e588d2213a0c4c0371b720cf42f987610d8a0bc418e874b06220d8c3d58e470af63984582830f05f201dc36088c50312076c06683e5005e06944f8801713f20dd2360cdb90be61d8436282f10e962c1401b833d063a0d8c18888ab1c8e14ac3d5830f080e4b4c2ccc07705f207e4112805b1f861b047df42478832107418f854b0efa391a02dc0770f1e091c462896d00b602b42cc86ea8f1f01dc0b4878f0b3a23cc74d81191f0a3e0c56e8f7e8f1f1e3c50a89f7138d1e3e57380ad1a39016e462896d015a28fc4a2805b14c51bae51a805d1281167646280ad12d91666462896d00c2017c056893c86eb3dcc7ad8f4516ca3ca21abcf25088a3d5206ec78f01ba28ca092c5f30ec21b140928f0d0e950886282884e824b17cc2f58357024a00dc13b8221044617cc3b086c50e221b3c32d8db9067a0bc431b869b0e4a1bac30086f11c8e0f9472485450212398407784290542118c04f83751a7633b46a98aa70a1a0b8a1bac1df152a2a943348a6686af049401b82230be61d8436287110cb618dc39288990dd618043788e4707ca39242a2810b021239842148b23161a290c5938afb164a2c6423187950b3a057e2868722824b17cc3b086c51c923c346dc8037067a17cc3b086c505e20884150809f239e03bc13f82770e222f04367865b0c6e1a6c3928e47133e15142a78109063e39841ce846302be39b42828125109a0dd42cc8357137e247c944875915ae19ac58a484d8a0a05842cd80d91099049628281250b3205842cd884d909e32245fa866b194116665708a36824b04941ba8357137e1664282891f12424a2444584e70eb22c041d58b148eb315bc3ac4375966a077c52441258a0a05842cd8355109e053c54c87f10ae204941ba884c9cdb39b42cd8edb01b20d540a787f50fee20dc49189bf17260afc6184edb94e6077c6484e6d9482077c58f484f8f2215bc4274e49806e0cde10a8383066d37762e985db08513766178831d0f560d9472386ff0e42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcf400987171bea2c2c0b080cf009a17ac2ff80e10c36060c01586090d36391c1be801108c60c7c2a58428815b171405686c108e2119c30741099d6a005c05686c08023027c28a82f1019e0cf431b8725024a09cc046810911c6236402c8d6d2512056c46282e1054205c40df8eb5002e00443ac8984824b0494138826507da24aa0adc5a906c6042c0ad4125866e04940abc16314d1049616a8193024a2a5c3358ab2824b04944898813037a3ad40568a231456285c2cb8156866f27ec64780ad14ed05462f987610d8a004c38b8df5121609a40a84163985602b44f44125866e1afc51541098f2a0494046816311c2236494486bf067e077c273822f015a15c44518a30810302040848a8b129a2ac453583e514f109a62d68d5a80bf004c3b08df500be09a41b8ce470b5a357a134c05f0be61d8436280130e2e37d448586f4845f14442868a0a83bf33946a18c91133a0f9461741258cfa238446c891d2512077c3ac8125067d077e4a38eb5010504963328ab482131d6454f8a930cd22992040c90d122a1fc45dd8081011b09cc33e4081952e29dc523894b00ba2f5a02fc5f30ec21b146dc82f1006e0cf432d80130e2e37d45858161019e01342f585ff01c2182431b869b0e4a017c04084630b9a10646af8747021202340928ed90eb224545dd925b08b2098c33e8ab314ee1b8455241258ec217cc32d86c500261c5c6fa8b0b02c236e41788037067a033c0268081083217346af805f0c6e1a6c0ef408d8ec217cc32d86c500261c5c6fa8b0b02c236e41788037067a013409280771abe17ac2ff80e11216060c015840703f218dc34d822f011a077e0ef80ef24b508be8938fe7027e128c88980d99c46156a046c077011a3fec8bf82430886298a046c077011a3ff421e820f128a2a5c53883e514c50236121844514c502062f987610d8a36e41788037067a196c00987171bea2c2c0b080cf009a017c2f585ff01c2186c0c1802b0c6e1a6c392831f0b1a02341b885a70a9604241c9802f085200c410f85dd04460d24117826901b20202117c6210f2208ba1c9c0370ec217cc32d83710212004c6fa8b0b0d8a1c5c18f854b0b4e02342c68db905e20cf40b080cf009a017c3c885eb0bfe038430d890b030600ac20381f90c6e1a6c39284290062087c2ee862106920e4c1eb822f9db21d642b78081122a4a241178bbb112e2fb44a543d79eea3d847ab8ead1eed0e4e34d862100ee27540b48eb51f96020406c88c5002e08ba1b8c7610be6196c36280130e2e37d45858db905e200dc18f8e4711fa1e04111821508521d842f9865b0d8a004c38b8df5161605846dc8037067a3ac2140c5690eb21afc54e415782c61e4439182210a0e3382046c2df0b52391a026c48305020134046831f063a055c03c405f9b7217cc3b086c505e200dc06780131bea17ac2ff80e10c36196c38b8b0b02c2060c015863700be0cfa17bc27306b219f4470884505ed0cfe66c8c89184a26541f28d2e80bf004c2f987610d8a17ac30d865b0e2e37d45858161030600ac304833f19ea26846a68d4318861434233801504e2017c1eb87d701050cfe3b085f30d8a004c6fa85eb0c36196c38b8b0b02c2060c01586090c6e0cfc1acc66912e10cfe13982bf11c2211423482f78cd230bc61b8c110a0a00541eb42e38e9e169c3a542bf88d219f20c1c5f30c3a17aa0b0c4771cc20e4c723402b8be61d8436280130e2e37d4015890b125e054637a8e468057004c2f987610d8a00ac30d85ea805700ac3b08db90be61b14178865b006e18dc34d8725024a0afc231848302a22b440af8161170a2aec5b98b8f1732167c17b416182c2165c2cd8ab882c305841108b8b174a19a45a5416196862e0c3348b9082bf05840b3895082a30afc2318151002617cc09287611b721b141788df51786038432d80370c6e1a6c392874b019e042459c83590a520cfc0c1879105c61b845278b5302be2d5a171c2e317250d665c28b9b0cca2e5217bc50d109d0afe00985f3024a05443b0865b1bea2c2c6dc86c505e22f0c0708717006e18dc34d8725063e16342d3854f0e9622ac0678b39067e10a40188225013e0afc5c28b450cd22e5215fc1830c4229743708a4e83072eb43708b5e82a3004c2f987610cb637d45858db90d8a0bc401b8e471842357c1b285cd0bba10a2092c0130ec217cc32d82df0946267a070ce812439033e1b0801e8057004c2f987610d8a1c5c32d8419083a0c7c2a5840480271d842f9865b1b7200dc19e86c505e218dc34d872500561c8417b8d511ce2176c2e58503024a2b440a882bf0842256c63588ab01c2033c0c1802f0872372c3c5807707062db41b58229019a0a7c1ac80131f9609048018f910232414a1accf391e3e04647954183871a2db492140cf915606b401780cf0306059400b837106b2199c307859708ce213c1bb89a08c1f2a5c3078d2e86ef05942cb884f1562310c2b880ad00be0dda333caa51a9a183e44687e30ac10d664cd8a9f1a8634e468f84730f220d621b8c0170c1e3da20c1c1ad005e0c442398183136a287450f8a1b14261e541acc5970e45060e2398167030628ac5118667142d060e00a860f1ef202747a240cf9156033c1888a051416281c5048a0302ce1ab2070c281011a0c741b88078819f059445586c117ee0184670897b19ba) (q (ReplayFast.packedGroup 6 0x2de47d0428f85721384361875c84db15dc1368c991dd109b67d985f30a02370c6df8fb51f6e1c0c7738faf1f26186479183d50376183c60b897f0b3a185c476828f051a12a425984af056e22f445f84a509461edc91e91f90b3e135400d8a8f19de3ee4309846f04da1dd4428461b80063e1a30ccfb70a023ecc2f98fb50d1a000c7c382910fba21da307c89f23b60f540dd86c917b91676381859d0c2d171615c81248b87098c2e0cb3b1afd15de2bb8ee88b5b12ac39645778aee16b42808fb51f563e4c1e783a510ae46843ae84d5094e167c7dc868f0d15167e2aa859e8b6b032c00e45ad895216b425184d50aee14047da8fab1f721a3c62345ada39e169e7c9859f81323e6a2cec8bd117648f4459887f0749166604d8f948b271a3c43b458da416116a16ec3d5037647b464f8c7b0f7247e490588a70036007471e8ceb0c2a09b416e8329041a0d4c2c945778be63eca2b4d1a9081a30ca2b0c4a70ab717ec07c453789aa0492294c347022514562228b9716c1141e26a852b145d140e1e887a88a033ecc2f68fb089f317a44008821189e2dec5d144e7920606b441081a709c708d45d1448f900220343844489881e33fc6274487846a3be2239c85d23cd11c61b085008073176c2e6803909f111ae1a2865918a911a62cb83ab0a0e138a21cc693193d10a60e481a6884747bc6fd43fb87aa29fa1f6c20308490f96381868d1c4d0f5e2098ca4872710f403f437d879210cc1df4377985a100c20e831e86eb114c18f436b897613ac250436583724b9a1afcea500cd0d761798be286b31a4434b917a86af06ac62c8bdb07060b221a4d24f0e1509f613e8684867f17b42f783b6867b10cc11a8be8866f080476e4311a3f237c20f3c2c303cd0bde17c898885c32db43c442df8c6237e431542a5880a2bdc3cb80b6853f2d640fa42838a760c7a140c40d23520e8c25483c9121d03e63878d710dfa0dac07c427b8d8e1b34291889c84e7090c6684271849a0b0c74f42658af22f4c4ab4257879e095c95383b284c706ec0bc40f38afa03ca117c68d162101de34d807684530f4450740858a220212112c52716ed088617382a483bf110c68c41bf87aa27f201ac3330069069634b8e6a8327395465f41838a461ada0b2c35f2505058e2f78d8482c315f44d2415f8bfe23fa0abc5b51b9505463008d00824b1a4c6c341098e1e17bc36283411b0903ee124849c81eb3c0c64f40e1978a3be206fc201100220840bb817b03d607a416d8265051e0d3442340d989f221f2067c20b1c7902f60cf827b0cee097a056c0992109028e04c9068811b02647e540818a36121c18f4077896e398a030d14f01da43da02fc095207501763b086c680b706d40284053836601460ff8ef2809b2cec0bb40378696189a01ac19b0aee1fb2009c4db094d00463b085f30d8a00dc0088283002617ac30c8c14802736e401b8011050617cc3b086c505e20cf418e80510f560d8c01a80130912226430c8688806b00dc2f987610d8a00441418623142100ae7dd80951f89004e3b08db9006e0cf42f986c505e20044141831d002e004c029807700a20d94723830f069226a432881f90c6e1a6c39286890056175423185cd0d9e2f04948815f0bd61bc4026822514fa0df406680df01f6016c01a805d0ef619ac1ae405d97362eb42948220806b2cfc525803512c1016e7c88f7d1dea3e3a029c5f30ec21b1400886191d5101462f987610e961dfc01586190bd500ae34485db0e41005e1b783610e95004e03b8037002219442f98db9067a1d8436282f105060c744d481f90bd6186434485d50b9a176c3908bc10efe1804378874b1c8e0be4187852b009a089453e837d0056004c02d8aeb002e16647e1840f1ef5005e0d6802f00a5004e0d6802f00ee07e47828051118a25b4009805d0372005c835839f20cd01760518f2a80272314009859d034a0f3c81740518c9206e4793404d867a0a7c2518229100e156a015c077035a00bc0158375009a23147f8404d802e0692015cf3f1fa241ec84783d1073d004e0b480bd14f900462f987610d8a004c6fa87171216004417184ff0ec236e42f986c505e2004c6fa85eb0bfe038432d8b0b0e2e0044171831f08321d3c231874b10760e0c1a48037067a0584568804d08460b7c30d81830056182431b872500a20df414f84a301b208a2028c69b00a201740b282e100be020419f81df045e018417b801713420ddc6a640818f220ccc2b0891512322eec230808d04ca09c44b7405f82d2020202ec8c500be01741388109122a1d6435f89b480bf0cfc515866913d5017618889350a0a24ca008c7611b7217cc36282f1002637d42f585ff01c2186c485865b0e2e2c2c0b08037030600ac304833d0c6e1a6c39280cf009a017c04f851502a2004416f83650e8e1e2c18e858d04c60df401780ad00ba231407a8bbb0212023449b40f5922a224c1408a2903be26ec4e78a250aca123c07a853682131f4c5dd8083011a0054504405d815a01dc0b28109024a017419f8281122a2eec046860f1a3d01761ab805d011a0cdc0c9815680bb238446c891d2512020c5a6828100ba2b5a092c3ed011a2364944828106b20cfa056c5c50b861704092831107f604240568946824b11cc23a846b19a900460a88db90be61d8436282f1006e017c04f82250cb6) (ReplayFast.packedGroup 6 0x43524ccc99d135234942f38999218526ae4d590c6936b417486c84e11d4126ce82c90d321c6138495d86931aba36ec0008f9e933b267486648a58376200445e88a504c5130629e84c0933b248411590c3135226742f58861136643248638fd3111643024d9c5eb0bf2427434d8725219210341a78be10f82231c0739017000e3e6c1058041006a191a4cec9a9124208ac861909d133a432420690c720aa43042708c12935324844d490c2935743046d090549353226448d8877213a36ec86390cb0c1e1d7a4d2d1f90f4a306a4d0c3d113e9267e0e88e2c933b432468890b492432484866499ba38231a24cccbe12191265618f83d90789263621e8b02931310f45a4422b845642a24c2c3b116b6218c2548875240d26063848f4092fb19d48644971a1922bd43af496fa192342c7a0496da3b61b424b4d01701cf024c82a40db81b6039c4eb4961809a431a4acd0cb12af1a3c8674955a47a479a4a8c3d117f501360da83cf087a0ec416c804c81f303e4253494d89e603e42e3494b892a0e92115c7f70455252634890ca8ae708042b444af89561a4435c422ba18a12bc84e822b2186431c0da90c1079e10f46d482d90ae51fa621e823f05b2328a2c8c20112e512be3f490c481bf103406f923d238246a41d1879907ee12bc25984670b22488a3f4d239213a08ac86487e921860d3c8fc920b20aa024c80b870900063d02461c43d16251fa6861840d216a080475690c0845739d41154631840208f44a48d0e8c2718c424286868503215c46182808ad3103430984a90ad24a943a9828b0fd125268fb8e3c928f23346e34945a18e432c5ea9016928706b46ff4941a3ee47c249fc4a5094624f629584d51d7924e6297813a90d7136471d4735881e240a2d0c23f087a24dc2d087350e7219c443583f88b4310f411f8add03da1ccc2d04937847e467c8e5873704c1157e252855f094524d60da892f17e124ce042801c9263103c5484731881a080409d870d0e624aaa497c2b920a924b67a180011f39228e5f08800878b228c1e2428f922a3852115d0cd04560a3c854492b938242b2147c7f7051d249e26c86951c75248e203840f1c0e3e6a147d0c312420a3c4918927216a430486290c712530f3c6d48c5a924f431c86090c9036a0f3c01049239132431486090c7036a0f3c6d488bd2516432a147d0a3213e0f3c14790a5081a083a147c899214e0a3c8274921a18648e4754891b10ee179c8d991c1218a479c864422b8fee08aa48fce5b1cae3e6c16e80011e8108ae866891f0456427485490c3218e431486490550572245422d422ba152226484e822b21951d7e7a080011f3508ae86390c5036a17ac82a822b0ebd247e8668ea9218648e48648cb312371a34865491983662fc248ad20b069d244e254801091ff327c43b8ee123f2227c2548c5d02f123f664f8ee123f212a40bc828b02c523ce77c8e11046a0ab43bc812508662bc2476c4d914710fae0d68ef91c2208d415683ea91c31114121890691b30aec06748c587a216b245dd28516cd22de2ff81c70c5a38942b145218a42128a455ce3319d50a6614c8c6f020d22963508616914711541e144dd87aa137244ece2f087a32ea44bc1a725d2050a449c4bb0cb521fe26a887e911b14f4832488b879e257a444c4431ba521fe2548ea090fb469c85047e7887a08fc3f34587880630b42c3415b83ea056c202484f893e2bf2426c093210d211e2d18b50908b10f428447839a26401222ac4e908a916c62d88782907f16ac18f483b813241ca41bd0cd0132422241ac20103fe3eca417c09920fd204e96591188fff43143fbc09b20a91fd685a87f3812a40b23f8c09520791fbe86787ed8132422a3f3c3d3020e47fc1d847e3a26645dc18190c88fb3391c2d88d5e8faf0f6c18f451f9a6e332c0a340e78a3e039a3e9cd0f23ee33da3e1c7c300cd0dd633183750cc11db61c5825e8cb72ab42a384a486eb17b43f3434588960dd206ec65f0cb60d1408040ab81560372390d15f0eaa4562178c3410e420e241788baa86833b2c1a086c489bb19d426e4589a2564304181915286830d043b641378b1204da3d4c3d90c730a0c18f863907fd1e3e18f877715591e0658d808107851dfe1c0825c8cd7080477a44dd820e137433542698e9e09a43a4477da42a09a48dd477b845a31540fb47759636024496a838325191d662fe8ea88e8f1b9c200472d8bfa48e2391c4f304d11c2e3f781228dfb2f342bd87a68deb12dc31d44739a064b121a7c87908e508c62f38445168d053e71181cd1a8d030611e8acf1bf608c40608323101a0d3c8e083f90b2a053c41f87f284cb18142518265094d189e2fe8c350c4e0f12375c6030b8e13cc13284a28a87150c20246c98132420233ec4150cf91b0e20a86c1905e0e8a35fcc6f151d0a0e2a382828d6f107420c831e8d5b0ae473f467da42e15d233bd08101324312335c1b90c29199e7ac8f27047a3d4a332cf670ca3026c79e4649a0d218ae04c90a88c4f0f7418f462383fe47e460f46218132425a30ec1ff081e15dc5d14619914a2ba4117461382c61ffc6fa459f881a191a2cec33b0d9915de410881b0f7e48f48ed803f074600540bb42f385de0bcc06243f3881a47141f9401f8496094c00f8b0503e9140604d8f8c82831a4c3b9814088df3ecc136c26d0bd2))) (q (ReplayFast.packedGroup 6 0x14423b8a3321822f342038003216a431c4b08f409467248c7494477944e4302028cee71246014423587f68167284c7a040518136014451a80b31f9621ac84183a908ee07fc519908888ef33cc635847712ce17b451bc4310b92117a519c4d9142d11ae6798e2308d6062a028c0b319e6101c519809701363f2c802800300a128ce63585571d3a113c5198a35813641ca519c3131c46057408a40b392461fda028c23d00a23c8c0d9819523da203424a80b280a321ac0ff80511c8206cc34a8691143e3da2235c46b155d176604b902c893b232c18e85d9093928c691e8a8e945b1804667477b83ee07d413b825f06fe1dea515c6010bd528a61e88398944f17f46674a2590ce123a511c2931a1e45aa510ca1d1f61287e7b789871ed928767db89871f69286e1e88e3d0732200250cc1b514c1285e2228b9723e128561008d9e94270f441cc848e942312a43ef4a0f81323cf2505c1b317a20f446024a09813a1b22503c4a909492816254916d002245aa491c09d1245280e11e8d0e93ef06d433549f1829210844038c79058e087c3a2837493d708fc8f649dd847e467a383c4150e0d276634a9150808f011c58d498da2c23ebc7f7886b225d25be2418b1a8e0f082c3834961951e48f462d494583663bca34fc23f0d3e250611f8d94925b256c39184ef09d21ada3ecc0950132401225fc5510fb2101461683bd089e12fa3ecc4e918bd1d2661684050bf61f642c384310e9e1d242e48d5a8e471a0c4ad85510b8e13bc39149238bc61b2248fc20b166d246e0ff894102f51df604c908c8e471df42c1874f0e461d2248bc09920f921ae0ff8ec68a6324ac47580f921862584298891b131a42cc301891710d643aa48dc91f0a6121f621e91ca8a63430407c89f112c2430c475892b123603e443e89230d9e18044ee90d90a621a5c43b91db18f6463c2f391c1128a1c242df892c9247245c491896f122e27f2441c88303e9258647590c4925724ac47580f9218a258434a897092c3430c48d89d912c221f24ecc92b01f227644f5822a93bb434c30090e093b323ac07c90d10c0224ac47589dc92e342a430190cc9257430c2f3886712e224ac47580f9218a42a48608603259a43324b8c87d13f2327c188896e928b06d485b823f1152041c496492b91d603e4302892b13b221f407c891b218627e464f91f9241606d43d68709036a3f4c7a0897102ee000c0fc89450ec237524ecc0f90c0a23ac495887d13f225be64f920b0fa242d249ac40f17c921f6475887c9247348c86d48eb81f223ac30190a901f223ac30090c1123f430c84e804d13f123ae86690c301f223ac4fc909d124627c469588770bd2136c4ec83d50376183c48f492391d6433469290cd213a24d44fc48eba18603e447589f9130227dc501896f136a248c6fb4a0393e2136c8604981a18603e484e89f91302180402690c0930327e486188eb130242724fec311193d248e206892293f7130c00849819302433449789b5036a3b540cb880d247a47044fd90170152479c1d38923924643224fdc0eb0a56001c2df8f9a9303327c6dd91f924163e6c000898093f3246c86349f78c0642a2475d0c301f2427448d88ea93e3181485448eba18e15cc47589eb8c024302475d0c7216a23ac4b7d0a90c0a430248fc8ff21ad23ae47589b512e6247c0ff875e923f003c11f83650532201425491db002225ba475c8772366179c8e091e723b647ac0da88a9123d136e1e785e70d16219c25484a309aa38aa009c4db063e23ac009469f85321a7c3538c1693d30f54673925093cf00444f1c4a916d1271e2078256923703e448d85fb219a17ec2fe90c1218627744e3493f887a24fa48dc0f9123617ec866491ba18603e42fe90c11236278a4f2c3d117a22fec42f491b923625a449ec0eb127a2cf24f1d0c301f217f44c490c08dc308fc21e8e5f0bce098443386e11c5d277611590c48dbb1b7c36e889c93b7103c0ff8eac93b336ec496435581263ef20a5c355029524fe56384a9127d275e0ff8e40939f1a346dd49cd87a226124e4cf490d1a3d1a1bdc37b21890ba6620881505d2206416449c798f6468421e8e2f00fe136482b49c1849e07224dfc7b710ce0f4c0dd85b51afd26f604990168b83170467749bb89fe147436249b5923643324d9c8790b7d11b612888151212206423649a9849a3baa4cec1ad0d6926662978cf892af110c58146b58f4221dc17c91db1b350ede0e8815f076e0f8420b85ef1cf618ba2afc623087108ae34a90cc81f31fdc862855f01f2430c11590c70ae70f3c140c43d130909b635a868a845739bc86040f984da157c91c822b21861bac2b98957219243048658281234238bc26a80f88ae7430c0739017000e36ec7cd44f9a3422f42136c55f0456430c84e857313521bac27c8bc110c226645e086eb0c6e430486383cf087a37cc073826d000e405a27cc99d09f2431c86190c9081a12d421e90c289f31bac44c90c721820f3c85a8bc11b52432c45284f90ebd26a62b9822b133a179c6db90c6933b1bac8604573a18608ac84e92390dd615cc41c8999a19243042068dc51fa6135469a4573a18648e439290c9216a15cc72d8e5701be432a2afd0c50abe4332490cc9f0f4a31ec466824116c233e42218eec8abf26744d489211332430c2af84a9136626d434986b90d16) (q (ReplayFast.packedGroup 6 0xd440be8da302fa06d40c8819f04860a4c65191ed101a201440481f92382476c40f8d6b02f20dbc20881ed05f2108c1d086a7038a1a84525874f030605ac4c688fb2065060e5d0825b1682307461182f50305108e61091fd062d1046897816b11c244aa1b7c243052620246b5881f100a476c0da91ed06de21ac0f682f9062a0e8434681c522ce3edc395903a874345942aa844318a50c563b08c21062e10b43a5848106290dbe89791370aaa4a3c3468371226905f68b08d97226208f494784d50aaa110c1b7816b2296420c0be8e2f01a648ba1b7d16f06e245b43468d9321050d4610d828f036a090c8f6829307422032147c01704ef026c841421b802e014407f892b1fda455c6d1912d10d63eb40a5d07f0287001c079c0932061005e00b899300a203fc495819101e60ea45d081430626388c0c5877b0dae09dc2aa825f06ce0db41b78e4f029607663ed8fee829714ac0a584231d7a17ec732414ba4061264517414382863fa47f9823f051d050e30487250486050c10d8351140608044f0881d159e076420891a1240a239c03480d702950d463929163251e13541a888e6843744cc897928f09aa103469a4143895e44cc877840d093211ca079c01700a203fc495819102860c4c711818b0ef61b5c13b821b0aaa097c1b6836f1c9e03cc130d281229103ce2fe875901e61d2a0a1c0171326050c7f58fe91fe617f411f8d0f17c220820a1c993002e014407f892b0486050c13086dd02d6458c3a8912e8dbb45345d0912b051f10344f042618486098414786dd0ea3280c41085fd17c11b862fe85ef0c5e15641f08f668dbb458c8ba90851b26024c346903718e245ca147d12f226644dc147907284c34534895915114ca41f20a1c261028619cc2579133081a09ca0a1c143095f0bdc5018a1510420e8624d8a4e828744cc0a184af2269050e8998443028a050c1e481ad07e6126c47e426184c20e848ba851584023a9a1d0c96105ef026c8424261a26644dc34a8888802f264c02880ff002e24aa060c6551fdd005e00b872d1fd6012c7fb80c11fde155494784d506e238bc17b8ff48183249c7fb40178bda005c130896701810bde43385388183064412184230dae0e840609167251e135428a82f711390306121843f0e4a3bc406086dd0dc11b5e1898e231c9a062a211c52b0aaa23d45239166874344bc89b8555251e0dc41d0913484c3012c04d89272111005e2f6801700961d444858243088645248a88555251e473c2548371229e1a342118e4113d6098436b81730d651d4651185ed0886090c4859149225645448a7855506261a343a8877104c1288e2f6890b2256084e1898c011c45005e2f68967002e025c2f6890b047a2764534902f233e084c29582f911f63eaa00bc5ed0322242c8958e2303161b4c13b8fab04be0cb400b8a2294d32e844ec91ca802f1d8400b4a67812e000c816499380a203fc49589930aaa4a3c26a8a671b2e44b2533cfed0e4a08f4533914714d24564501881d23422ecc1da4a69a28e3fb4304863717420d441da4a678e5a171c8ac907f22ba29965328e1893270144420ca6322a90d4643187c7103e35ac2228b6116de30fc033867106a207f44c98841060929968c88a0294c7026c83f4a5d812e40c252dc44307e9295e26a92990f0d29561e882808ebb4a9c3ae40ff81fe0232529d1ff17a10e861d08d0881ff026451f8051141e06cc07f907e94a30f540d9928b062222fa07fc24308861eb440680bb238201a407f88f4949f470447a48e18f5a238440684d52382129c525c52b11e9292629585c6948f0e844394a43812a40c24c1c40d1a6a13546e248a1881e22820b7c5c709e6260c0b784a2948302548174a3f80061f6251dc1b5048647b2519c6950d2245e2511c691229d258634a84928743090c21f91a1231e233447383a123d1251e2fd8a3a924711141218946923708f4406882114451eee34689408f470ab48f445d184863652286c68d111111de3468cb2865b1e8c70b421383fe367a088cc3d13222a3a028c5e300a1015604c906280a3015402890fa80ab084c028811118d633cc2ab85d100aa44bc2ab8c6b19e617442289149080e10cc58984b51ece45840008faf08ee246c8b28291000640ca02ac55719e631ac02a846a8427178c4b0892300a23fbc109823d0e4a43146798cfb080e458c1008d0f1042206c91e91db11820e9c1d1817b0c8e02a4286832d0d5e1eea109c191218a084c897496180a204442358cf30aae31ac2e8912f21023ebc04989612065286e8b384e1057233f24b0c00300a63d9a088c92300a2178c86240558626388c0c5806f00aa0442028c94500a1084e2ab83131c462fac109825e928b001c280474999e62b0402a818a816706b4339814280a318d40598c6b19e6155c235843300a21404001840716261d247918407162612d40ff8f691c8211dc1bc4749880e16665898f588a03025c115c09b20090146059805118d611442cc8051016611ac280800318d6114411581ff128a3d8a115cc6b08a208aa280c0b319e6101c0288c6b08a211ac2ab822b03fe140423b809b12e6423a280c06116424a9223bc7491d5108ae04d90748167248c2808923045602cc34081ff0006286c7a040b38456248c5198003016642d2115c051124611dc0ff90c1145a08ac72044779246) (ReplayFast.packedGroup 6 0x211e423912f00b6287e7d78a03800e271e0499032908f01446d183728d43065416e81a100a245848a591570d4240d40038fb1013224ac0b58c7122de273c8b647e79b2e0dca350c09303290dce04c892a832b0684841805120fe0dcc0ca907300b63e4c00087e6832b1a841b988471f2600040ca8f3c908f0684841805120fe1a841b9831110d221744e3475d836a0f3c3ae87de8c4b00047b24591a47a36921b9c1a100a20dcc49586a11b2e155494791cf095241cc841859112e607fc50d900520fa05ac2779089210a18946af90868d430b748404373908e1a844b981ff14360dca4f0cfab00023d8a350c9e1108e1a841b98a031437001c7c94a03836a2bd483e9073210a27ec00190871cea3cf4528908893c3211c16e89e112e607fc7d780071cf1278642386a105ba44bc73c800700063ebc7b3896d891e103c5184961812a40d24a5cfb1124f00047b44907852e384c707924885bb026c16e47e78fce3cf216ec8470d42013416e48fb90ae252c63d48478342420a350c05120fd0b7616e81a1210601446d1819e85bb025c16e454f80023cf216ec54f05ba401483981a120fa001c3009083036a12247c942dd8a9e0684350884720e61f6c0038dbf1f6e370c7d8869509260b723edc40f0fb5211e0d981a1206a40b47098e0f20761a5424988a905bb21dc16e896c8d431a84423800711cf000c791447788ee3d62423c1a10f7642248418695036a22a23ddc0031eb11a860d09035205a40ec79881b50d2a22a43a8454f834201448048c7520ee016c8494423872640ea1a1c1f905f2108a0ebc1570e9506860eb81a10d42062c0fc8e23046a365c02887bb00060d0c27b854f1ece0de42a2c43d092d0d0e00b81a10d42075c001818b03f2388c11a88e70bfa001c1a1923918a90d0e2fe818b1c460c4c0e6834300de044c91b83c70a8a211a3ddc1d703421a840c581f91c4608d46cb80510006153c27b8f670eb2239c34d84f7124e287a2a7c4f71ec9075e0d086a1031607e471182351b2e075c27b89fe83af153c0d086a1031607e46cb80510f76075c47d8001012e45947d7840f100523ee8199039087a1a4424b42539cc601dc256916483af014400b81a10d42153c3dd8d97120e062c0fc843d16b60f240eb88fb087a25820ebce2304a6127410981d7128d258604b9163210210342b485bb09c2459a483c1a10d42062c0fc8e23046a365c2548011087a23ec2569163210215a450d48fba06640dc493856920751eee6cb828e8a9f0684350818b03f2388c11a801706261eec473800d009e153c089810d0a8a01bc3139237108f0f6442348e789ee3d8a3ddc1a10d42005c1898e230f76365c44ece9d22911eee20b800100de073407f46a180a2005c47381a1251e473c25485190d42000c63889610982265426a80ef0f7623ec483848d0e4a363c6c58f6d01be3dac2f6889d0dba259c53a47bb891a1c948958f63229e3aec75f80df229a012c3dd915092c313044ca84d512c23d924cac5fd09de2652483c1b3047e10f448346a18436014400b81a111ce246c35089e1251e13548e784a914061ca450ac0931e79280e3948f3093c3005c0d080511236278424680ef0e4a26343968513012638e471a908501be421a4f0d02f02d61cb4289903b206e38fc81c46a1a51e0004226899313c2024c35049e193b63e1a4c9d02f131b024c83e49618e52451a48dc0f320fd23ee3948f58889b105c1f0844c91cf2014470805111ce23ec7b3912f22aa15660d9855891f73d9c0d99155225e45242fe800709123eba473c6510366239c47d8559146923f62038ac491f723ec04d87db081a421247dc5ed0136242c83e48e780a2298a470c0031009227621e823f19f921ae51a912e8a9f153c0aa810e900b140481980932101125e63d91cb2342125c1da45818b02132a3edd1b1092a126c8db477b80023eba3a8c0011f0d11de0008fa8851f29748488093209506860d0847700a224ac147819501321b5e51f8f3c832b123c0ca923d14ad0a3e0d0847700a224ac147809910761b5c36e472b881a40da36ec28107a23cf236bc09900021a864ed8f9281873eb4061915a8aff219c91e8a571471156621e8a5325cd12be11a919e88ef01444958017051e12bc0d0872d0a2617f473384f30132421c84284772111144e2fe888d0ab20f120d0c1a100a21b2449544af80a2245c495444d889a17f41e284f30a2614f4240c58304d110460088761095246dc2958269094d0e864dc8fb286df3ebc11f840f03fe06721a8c4071c050a3e028882f12550686028819f813a24aa0caca251471060e7b280011f5904a60948555251e068475788fa82fb20140ca40ff8afe045201bc3131c4623ec727854f02b9005e02880ff1256005c0be8ff1006e368c7f44037802e00dc0be8ff30b223fc20bec03700a203fc495817d1b46060c0cf8ec713ee20d48428007045f024c81b421ba05a024c839419f9b4644cc12184430239060e8ac89f7225905f600b803700a203fc495819122ae0a3c8b08555239e05f436b913082fb12a48b5891b247a46a2024c097206900de00b805101fe24ac0be8ff10caa3fbc6cb91cf09524a3c2aa8fe909aa06d44b9823f03f600dc2798feb1742241a01bc4d51bde37ac3928ff706e23fd4346822f009200dc4ee417d8436005c02880ff1256)))) (q (q (ReplayFast.packedGroup 6 0x29a404984431f9529a62218fc094a3408c04990628263473c254813114a1299681b8a5d812642124dfc6eb0d5a26fc49a80091dbd294e8e784a90dd6001c6388a4f14a329443468ff7147e3eda528cff5147e3ed2527c0070c0a32cc49a8a4b88de4a6a523d0831fe2024c04c9035218e473c00384a91f6228fe20784431589227e1488244872f04bc02b889f072d28963ec90169447026486649d58132433a44fc6eb113e00244ea86ad0d423b7c34989349437421c049903893ab002c44fc6eb113e1ab43508693137f181443b8cb31242103c76f8001137e27540499063210a3cf42f989ca93ab1a6c8118f311992272e0dd83d511fd26fe4df809320c61f7484349bfa0463cc43079038913f1bac44f8007137e1a4c8818ff71f6e103c08880031edd26fe0038ff9220a3ee4207811100063dc244fc0070dd6227c49a8fb6913f181465980070dd6248443b919d18f6103c9128fb908de227c7da8b3d0986355c07587530a5637a244fc8ef113e0faa1cbc057072e420c049800b206924d6207892190ee46cc324d1d315de0e8a30cc6050356069c15681ad0c3104be0978921224205ac3244921825e0b7483480992152473c63881290952447c7d2868d126904be73a8fdf224634c4490812e933f240c2078fa48ff336ec7c04131a39e001c0988ad287d702d46b587030d261dcc0ba83eb09aa1fe494549958b9611724b2c60516f125368bb843922e923de47b868f0d1a45f247bd1790d2645ea45bd1770d1e45ca392c52b149d0d9e1b38f0120010d9e04980992029015e1b3805686fb21e442e83f506fa0e8a1b3c3670ab3002c16e43679cea09764d685fd038e069c1b385f103960b2417382ed0d3a35bc10c825c80af182402b8725116e418c45b85590e5a0edc1f88609069e22543e088f713f2025449ccfcb1e7a40146908a1a91ef365c83948b78ab21bac39683b707e217f4049809901f2365c45b9103204643c471f88d598e2440245bcd97112a0d3c8168fe91eb21f040948d211f511566375872d076e17f446a908507e2024c04c80f9116e072c7b590370252022c2ac48d58e5a43fa45bcd9722651c9630480570e5a17f405180df8e4a0fc424680f91b2e444487682dd1d16447474680df18e2447a3c9c697127111a600288b688cf119c234427584ea2fca197c793065d23462fd894c912b181468843418bd20d023eec2910fb91c763928d648d3f1a7c38e48898bfe48e2112c5cb0449213e2d188f6908f17cc70240e7812a039a412c09d0fed0ede2ff83b68af315e442740d9893e0362010c17100411f9e22b8e670e3313a44ca439780ae0e5c88d91710dd63fc4898916f08861de411a85b68a7f338c3bc4057872e015c2fe812f09e6129c251852b095248e48dc911c825f3f7c88891231a62448422188890ef2142488e8235058e3e9202bc3f100ae27e4097808c860317f44cf412f8bfa48e437587ed01324224097908480af22b42fe86eb0fce072c132923909aa13bc1db853f104a1c0402b83011fba05d47ed43018dd6441487f9103025f1a4c44440578fce1bac0e588ad0bfa0fc4132923909de0edc29f83d9104a1f3c34f89d5086611ec217847d0bde1c6431781ad025e14ac24f83f910e2476c0bc8177051607e436682e5018a015c006412f894a03ac6e0800d060204bc18e89cb049e07c229fc53f063e04c4006482587b21f3c23d85b70c66093c42a81cf039a0c723f4c09320591f9e7f485fd2272099437584430fce06ac11a8779226d1f9e26a82ad024a44da3b7c53306061e823a8c09920191a6604c905e8a7f001c18f853f0d311a7e38f920f039e384234ccdab1b81115e29f9064872f0e5c7ec906321da441437591030886090469b88d511a202ec459806901a603540a343979cea079434f845700021a647d8916f22e23fc40ff8397221e2dba22bc60508ae1d443b78ff91f02157c7fb476f8886090430e8fb90ef23eda3a8c0070ea1115e7938f7108ae3dba3a8c7510ebb3f2c0498fc08ea3110c12086a10ef21ab6844809320751a86845809320791a7e8908fdf2246115e22184568d33072c70d922702bd18563118c9e8ab307941f8842b045a3ecc4b28ff285bb41a4049902682631724098853f1b8109661e78894841b0f546d741a189aa2cf20cac0011e65036e0498f3080d7024c81a40218d5a1a7c12c83a9032a0b740d080510e4a06443508559036a0f3c0358751000207741f4875d01b6008450689bf114a200440688bd0d3205dc149861503fa083206dc00701b640c23aec7e91ec91d463f48fac8ab3252c2ac91568d5b1a7c12c86a103fe1ab46548b3b0eb91ab635081ff04b206540d0805122ae103c4128f690126000c81a46a18d3e09640ca80510d4228bc026912c8d431a7c0ca81a100a21f9c898469f85ba06540d0884722c109663b78a230d4206540288a25147e1ab412c80070ea23c8c0da83d500423ecc4fd869f1f691d4651f81950d42288c3b78a2500a21ab40018259812606d43a88f311cea0f543c1903b004222ac12c90370952004481c46ad83063eb400390311cea1ab48ae4a3f944a06547d58a31800e024c8174a258ede016c350476f944a288c350819500a228bc049902d06e64a3c0b58c7109aa44dc3b79134945f01443f34a259446065402887e72255288e350819505ba) (q (ReplayFast.packedGroup 6 0x21dc20a800523ae346c79e476d83e607d41b0876d16b11e8e1fe87ec8d07010c25780170c0a009473a825d244223dc4b285b7046a194c21980990c0a1a0c250908a8d0742645f4909a895f1a0c257872320a912be1fe8e750d0641cc84484af21151a0e34187230f0702644de47238f3a010a370c35d24610ff602186e10e4617ac2a8895b125a0ef41fe47238086005c2fa87228dc3010c00b84bf24411b5e947855506e11af604a90c28d07002c00b466f8d26457a033c60500ce111a021c0170086171e83f800b01e5157e04c90c28a1b1b3c698911b1f4a21ec88e44f38d1a456a257c3030d262b0a224c44907b21f3a1cec68f193d0d560038fac8187030c818416f895e186200bc01700863fb43ce8890802f005c831816f0bc6005c73a835504860e7484590890ef210cc693439d82de0d5412185e3002e39d4845908920aa1a4c8f681b30dad0d560b7879d02de005c1aa860520d10d561ce8e7520d2422482a869309420d54839439d8bc6422a0b7c017008641fa00bc01702de1e74468416f802e178c73a816f0f3a27541498a2282df1e742f18e7513aa18ac302839d03ca02640b7800713790e765118099094242d200bce750086457487c839d222e005c149915e873b010c87c8e7522ba026447584f322be1a4c43b91db11e606b40bb802d0f6e03cc00380031f5a3d941058c3d22b20e748ab44f380864a3c2aa91cf09de370405f80f2894316dc2e78235077f10cc3bc439d8c0a48e21aac241176d0cb630084f30b8e353c251854708020efc971839c84e7396431641dfa112157c7c9416f829a0264695816b8c2a3e6a0a6c099216904ee7d6915f22ba157c89640258aa2181494d8c9912b61a0c27782690d7a0094496844907f904a66ac848109a5019e61a89951769010e02180671f95034e04c835480cf010c0b5809300163f0202bc693027621dc092852b2366135491684a08087077c033805702de05340b58b79211220dc02186ad01a604a49028fb710e6385a033c16f029a05ac033827313f61d8480280e70aaa09a49474273a10e1a3419680091f25019e02b82b902de05340b58b790087110c121804323d214ac4068809094e129413480bb238235ac27783bd077600940338a5b0cde01ec2038673091505360a6816f00ae1ab48ba88370252090c1a78d971f6e1e942ba9136829b05bc02b850d0f061234842844304860d3c206814d2416318413980670f5a19cc33a8015035a1b84841478382de015c04c80930f061e8c48a8d7a8f47473c63884a914d234323c1c0ad18e240da286c783210e1434842478380ae090c3928e148ee3025482d4725a31e482c63d868d069e45ca37fc099203905be0b781df8c0213cc02b82430b8e14ac47a81df10e61dc48c787a30dfd05be0b788d700ad17461018f9282df015c0b785c70a56010a0b7c16b00ae05bc04982430ba247a400587828ba3110c4068809238235ac47a86710a5603ac356859f8ee61a820b7c05711ee2922069c0d30e4905ae02b816f00423f6402b816f0042174483183f102d6167a392c4431a29174602b816f0ba2008483145d180ae05bc01083f122060ae4392895521fa174404c8a510d1a23544c0495580ae28bc0b748d181324272392c02122061cb439290f121fe245470c472587e2365c2cfc09913010a4e15c86930a6905be02b859f0e4a13cc59e88d105263f2c7f88fc109e6128c0b784a91aea3c9a149c4f3167a1f1452884f3167a06d4121829323da482c37586a09273024c81147c580d6420a392c7251fee3fe47ec80570872482c7e586930572049448c845b09aa3c9c2688ff08e4b167c02b88d71492110c121872522fa1bac0a6920b12a91c9612186931c2a1a84406872501d51cc6349908b22ee24548d6459f80ae167c30085fd11ee327c90589390b3e17f430088f700ae1f1451d91030e62441251dca3b00ad1f168b7873122e1167e73a859f00ae23dc64f920b0f8a24e67fb8ff11fb246d47e547c59492420c51d90628b3f167c0258938808723d43e2887301a6010a49cc057127223dc02b8a531fee3fe47ec82b9024a246426a84d11e4d294e02b8a49993e05349058443048625568f480d300d1167e2cf89551f96422c843868f088629248e549558b3e015c49ccfcb11af422c844873188862192333d1710d1e45b2318d1350d1e44e22e8cc9f17e2482c0da8dfb21e1167e73a88f700ae167c15c8cb322e9167e2e8859f00ae23dc31880930006408a318cbf10bce06d48e0895522d517462cf88f7082e10cc00191d3081a08ba2cfc8f700ae17442cf86308ba30ae48818ff70ba23dba2cfc8f700ae199c2cf80568ccf14d47fb46278ba6172c27486268c6323dc3338ff722063dbc8ba8631226d199e3338ff91fd23fcc3988fd88ccf327c905819903223864333891921e1167e46b8439233a482c4588199046a07cc0fc8939123243fc88087550b3d24e67b68f6b081a1f9246bd10512323dc2375c44310f2235c77788f4872f41b404c90ae826342c404c906e825f06ec683405780ae04bc1cb813101ce2894302813101ce1bac1f88a4f148e356400580ad11d635dc04c87c120c6000c49c4a47906e1a344da82658132421a056c0ad219104c65238a53137e365c10d91cf0952099437581311ab229ac76f800914a222545324a6b958e) (ReplayFast.packedGroup 6 0x291c64f42c9829a0a3416482d114450c063378c9e85a308fc70a920b013210e486742c9847e20dc01382b91c2a2024905881f0abe2b3c0f681f905f20c5404c834f21910a3600c862a816b1a3405a88750276445c14690270fba12dc8768be5081e0ade0048fa4851b04ec88b80071f4a103c2df920117c909f620781ff196d09be9478555239e2b4c3b28268849b4a3c2aa91cf022602fc2c28ad2844314ac2df41cb88021e9c40384190a8e0a0c3ba84e91b7904ee00b84510197154420240278196009a094c45702521e7400b8001251e155427484ef077a0eec1b8831f0856022403a827d0915032e00b84510f4e1bf420084bf0a8e2c6c241828309d212ec1e083df0a4e1dd44038340804f333c00b4025867e0c0200cc025065a181400c8027211241cc84590550302421c2c988f323b606b40e3906303be07140039004810318a416481530229009e00c8025065a181400b90892116420c82a8693115e1e7463d88f3116641fc45381ad07d6421c659893508ae42147c983c50be600241e488ff20c50066012860501021e74013818111ee072c00c800b038e26b492a8221046a1a740fc919680330094040879d004e18140c081cb11ee006488180932076001c30a8fb68033181404080270302005c012879d039623dc64f91f9049a23cc0d681d1003204ec87c915b000e0714818401991e606b42f3923d193e1814065826f0032103c32440198bce1dcc4578811193e47e43dc80591b863e846df80191f6909be7a586231e45032e3b988af1022327c8fc87b90bce0164018800704de024c81190391c1e384c00cc90302f205dc204840b06520a340fd801902ea049438286ab056e1cec29688508033137c26b80cb252a0062137cf4b1e6207147b6424d8c0a4414311837c8397181489c9137225a44d4479802d087206b40e391f921e2071481680070e6a3ea2013c0250102009c00586ad0f3a03cc3508693012626fc81a4027804a02043ce81cb0c0a009c8ae9103049a0d5c7b782350c3a3edc12ec0070d5909363ce915d0c0a000412e8fb6804f0094040879d0396005c302802706ae27cc11a824d04aa1e1418e82d106ba0e3c349877311e610e40168779115e31ec0d687b923f21e9491e84331166229c46684470f9e2f2433684d509d20f246eb846302ea04941d283a3056e143c2b6826f0276455c7b290f9000e0fac33d8d0719de05e40fe890684df1e5422081e903da0c8c137832f10a2059c49d438f8f3a3dc48af91050c3a0df67dc80070d41009e3ce8605000204ec1be88f3004e0e3c3e784d5086614fc092437d800218148828fb904bb103c311893506fa18e447b41cb804a02043ce80170c0a44e48989137225a359445785e711e631ec45987b7247a06b445383eb226a115c73383c50c1e0f247ac83a31a0e103c81680071f5106063f3801682df0f5456f41298c1e399a040c025065a181400b8d2b199e23ac861893500123e6a012c081065a0604012860520fe4224839908320aa399c2aa91cf09d212a40b790851ab204a4843868d149d05be33a8895081a418c66d80090ba102061968181004a181429a8081219a45bc8e784a90396440c5bc8009001605ba0e5d28f09d2473c2aa802522ba181444a917502524a6c003800308de3dbc0dd84888303009400b81cb030212044754181915a1cb400b85f107f9020601286050c32473c254808116f2002400587c502df03cc1178675081a336c1018ede81034a3c27491cf0aaa009430280810c6e3564094929b000e000c05f846f06ae044c11a82f9233e07b4279873510410206012808122ae45ac44a90fc8103473c2548025010243e48ac86750402336c60c84150305020600b91cf09524a3c27784e909aa1554012860502de11541e2831f0102183c1e48ec300ea0e940ab823510ae21643da8181103e22c412e81ed18e20be43a687530d0619d420686408d0743fc81b812f1ed505be8e78555111a161412e81130d1a0be40b7463988ae183a30cc0250c0a005c47590c3218e2de4864897d081a00247cd8203126a1b044da83c9111a0f12240d28f0aaa473c24087188c1f13bc27480170fae0f1229ac025065a181400b912d216a44dc8e784a90a6a44c439685132266085c35c45358a6a153e878800b043514d68e784a90a6a085c89a8dbb12fe11da29ad1cf09524a3c27784e9002e31c422b902d078a0c7c59583db1eb10ff60e38d6f0a261a7a196c32d07fa0264839907f21121dbc84543fd865a026400b883b20fe42241fe872d115a072c84288950a26418c34f85f1038e35ba1fec60521060ff4843868d0c32327c43b82350a6a418c5bc9085081a3a2229ac6050c46183c257c54f1f250ff66ac9085112a418c00587d8865b03bc302801708a2373c27484ef0f02175431c413b827643e2036c06d005d0a4e8ac8fad22ae345c87c425da202456c44a9172842f1a3489a40438d1a3db200bc043002e1c8c7e94043811a005e02182170e460cb48668043042e1c8c1fe8017065a34ac12e9051125e14d212ec2170e460ff400b90cf052642a200bc217008612bc19683fd002e16dc329825d0e4608d42198d2b12ca1a0c32984330b6e08d430284a121c22fa48724683a1c62fa4873421780860cb4257801707fa03bc341876d0432085c0fc87a3013242247c990850d26))) (q (ReplayFast.packedGroup 6 0x2842fe85ed09a2105c1f0875909aa10cc47b80e5019a41fa072c0cd0a123e4a066cc9f24160ae48d6894315a9028601080a10cde27f48ab40a1804202847c9908b0d2636ea050c06b00420c4421c86a080af0c4421c4027808e009c02b80a1015643e48ac8fad1eca008433788d88157005c2288bcd0f4e151c693896f0ee9028605590f920fe008415c80a105a2457a055c01708a22f343d386fd0a8e349c218808981122c6a050c66f0525015e0508027008e02ac2fe805720c6421479e8f931146033a02bc019008e009c05080ab0bfa0fc415c80cd21fe015c04c91051b2e03e2066c19105960084094822f03661cc448c40ab87e210ac0c882cb041a06440ee82b9039643f487f8f4b037210345aa40a1804e011c0508417086602ac8318f93004234f428440ab8142134426a80270006011c15c80ab051a09aa055c2b909a213542fe83f1085606441658021025202ac206859f18fd02ae09291768143009c00180470156418c842908301423e4a055c9390572008405580cd00ae45c2066c0210572116c4cb920b041610e47dc40ab804245ac2c6894c814306d457a4027800e0604013814d1235009e00c81810002011c013908521063cf483f84dd01422b22013c0470322077400b8019000e0b2c15c81ef08a204ec5e687a70dfa151c17080a11a4e07d42ef81370f2e009c5ac84e9054e0e241e080e516c603340b488dd01560fba0f7d0311eca39fc8ab4181800e011c00081ef0bfa09348319085200a0084206908b0d26257431f90550302421a126c5fd008e093449c426b824a4412126c2b903220b2c0108129045e246434986a0845f0fc47b58f71081a1dcc16441ef808e00040f7820da0c6421484189e91e7907be00382b9039643f47a58e7f2045072e15c802101be1a4c8bb917113d23dc206fcbf1123227ba023c0170032011c0119068808f006402380b501be005c40b8fa5002e205c88b840f03961a346988411223d072e6dd911681bf005c00c8047102e001c81380011ea61cb4876911b147a2f7c6838b2b223e1ed42548c7b002234c2023c0170032072c023802321da3e947a980df222e04ec0a68bcd080e143206fd11d21da082c20990ed223a2efc88d85fd049a34c404c80de808f07bc00b80190046005c88b8451179a1e9c2a38d27008d07be00b8019000e072c0f7868d041a08bc6988513223d08be2fe82e8841b008c88d90ed223a409c7a99251132204ba0f7c0170032072c10685fd03de17f400b82e900310836011911b223a08347a941cb802e00640e58001004643b488e8fa5222e1054105813b029a446c69892de8397005c00c80010396008c1f8800321da44748138fa51a6210341058d9712560d3c3e091aa8397072c2fe83b703df32cc88e41cb8046446c876911d1a2e3e920dbc0b5002e11445e687a70dfa151c3ce8b1b0012120c21840b5802e114469381ca8143005c2288d27179a29140f78b1a804718141744019814206dc89b80b5029a45748448019224217f40118f6f013243340c088f71282440c00586ac804708fc8be85fd082e10cc01190cd126e07b60c088f6836f028405a85fd002e399c38c84c10d5902860f69073016a053483f801920d238d471c8609047e028484586930ee608bc79e824d047e24dc8ce89dd1c8227ac6b5832305fe09ac0db866d08c2238c15f424d9ba636bc21983c9246d08be1df84168143005c3968021210a418c00485131f26421c10180a083db0c0405a85fd045e0ae411f8e151012202c6b588b30a3e08bc18080b50bfa00640f687ef03020932180c0b5045e0ae400c81ed22720b447ac8d651232153a168c53709a10b2663f812509aa109a117c019016a053488b81ed1a6217f42f382dd000e267a0f6c14d002e07b411782c90a2613cc6c942c98e5a17f416481810e4a3622164c5fd002e399c38c84c10f050a3600b844d09a108be2fe80171cce1c6426087e883db17f400b8e670e32130416e414d802e189c2fe84511b9e48dc27787a8825337842d883c6816b006405a9069211241cc841823f029a07b484591cf004204a42549063210e23e410bc0051e7907b6349843924160d9479e8001000a3e4c4eb90628253420c8e7812909520a6479e414da106422482a814d210e1a3464f89dd24160c0c1b2908b03da3cf20a6d05521064224013907f0ede422c10b8f3d029a0d9210bd0890ede422c0f6c021000a418a0a6c80d101248f48e0881f23ce462c8f88343210902d60a680b5042e08fc0f6828d22de0b24404918f103e31ec11788f6851b08fc70a8809103e08bc126c8f71b2508be482824c83db08fc3ce822f22de4574146917d05922034404918f2382207c63d86ad03da1ce400385bf1f6d0b261b287d11ede0014881428da2de473c09484a905323dba117c23f0f3a0ae470a880d241608bc180828d087245c2146c4390d42000c07580071ee214ac1468fb8845f1e748e78c7102521b5c254822f22ae22ac7b2422fa38248f48f3822e842f44c489b82b905a2065c90582c9042e327a164c2c91aca327a168c1b9036a3d6400290f0859344c48e78129095222ac7ac40b5829a0064890911b0592447c346870310ee02d4891877302ea035c1f242c9a2361e7488b82dd000603ac0038f530a563e94146c3d5238d0536146814d059220dc11f8e152416) (q (ReplayFast.packedGroup 6 0xbac2ff82f581360bce1f7907285d70bac7dc8fb71f26268479142eb993e31ec31191a11eb223b489b416585e6068c0b282eb01890bb61288af7101e11f41bf4071835628041b48070810306ac62c808084e30bd417681a280f309c40d3407180f201c456681a687eb37f41f0858b02120c721b1c2510bfe02dc4848362870709440fb8d2d121217fc1b1c31907020e0c2de836318050f7e8b183df22c10fbe79e8f9307ca420a1f6cf7100023ee21f5c60b18f50f960dd88a887c70f3c56f43e18bfe26a2139c2730c5d0f7e56f8f66878f15e42ad43c58d2e0f0604d908a877f2f447b743bd9f5e188c89743bba2d21a3c8b243b78a8610c4200438f83a2251c1f1889685571014200857b0aba16a4155438d8cae31ec27c8f7887130cec294437f80e22b34048919b03450aae2e6845325ad0a1e17781e3071a0aac143842c82b317340ac40e18c0a03841438bca86fb01bc19c4375802e20a2071cde50b6e194c07d824f16fa1b9c18e83df01c50dc629186f686df0f44107c40f041d0d96299887c86bb0e64016435788363ada13fc0b7061a09440f9839104fe209c0d14233816e094469681f312121e742ff831907020e0c2de836303c608cc043880e82af0f440ab434390ce2f4205ec149043e108416380bd11710cfe26c8bfc865f100c2028c2d146d0cb60908404864713842e2431598aa08cc0fb838306310c061bf838b04be242217fc5a515561572174c73f10461f9216fc74908d509be36b826e85a32cf426a8a3885930f446d9405580aa075c1648a551e950b3e25384a506e209a42c18ad280ab015487c42b585be0ffa0a6c3b5080e053202ac055056a0b260018a50857f154c25284a70a3213fc2d58d26856b075c2a9828d1e9502fe25284a7017e12f406c428d87a209ae25384a504bb135425492ba84af31ac037822e849b14ac43e422f99e6155c19c42139ad20e8a106d2c117a1036606c84ff0b5e043a103c2cf0a61081640f8875019907be1a2840483db1c3c37c41dd888a30fa0ebc63521f506e60dc8c788397201c1638421043e0dd20dcc80708420b1c0a4821f036f05841ba41818dda224c1414169897a196a0aec5e710ce48f412b41578732179a0a6c43307fd015602a909c827f0d1435b8400827b1114432413b9d6e196a094c34702ae1d32027c04f10aa0432088c40f022103960728c68819b23d42218241027a2d82036c6731d71016e011801710810096012806c804700140114057893612548dc4029881e46c2011c023005214c402b8001002e43ec7d780cd225e016c8b0841708660dba066c01721f600840008faf081e000c81980cd22c2105c21983f510e246cc1d38253029a0e6c28440cd802e43ec7d7840f036a0334481880114c207148b1889922c9033600b90fb036a00848b48faf081e3b347648601019a459c2848c9f23aa179c5f28441086e47e49058565247a12c40bb91ad1662081c1028467056a049205ac40f0c0a02d207cc40f0251008e02b8022819b0e6c09d804680af000c2804023802e446400280170ef6005c87d840f01f23fbc0118817124244bc066805681f3103c00b90fb01f244bc094c1ff027d03e6207801721f6181401490c50886240c46380f922ce00940949161123e458a07cc6cf00da03e20a6c8e51b3100e601c83c08273103c09c413b8626388c0c5821318aa07343b181d6826f07fc07a412f83fe07aa083c817020d00962688e1b0de60092094cde50bca16da083c5b70bca07340ae8eb314b103e602b850881cb470447840df8cea0fb206dc8991465033630080170002325a05ac4e7091102ae43b91db233a207c00b817712e607a40d684872231008e26883e1082e008c70d4057802e015c1cd40a1847a02e2036c0171c41015e00b90fb002e008488c8017008e18146ac9163081a2f844639161166e00041058fae808f28cc69f4029813a1b2400bce75002d009e3dc8c9e804707440af8003005201b200cc2910de9005e011800b0d5a008c00b85f11215005e00c8023002e205c2ac8005036e002c013907f057207ba013c0170032008c0058817001215640028027043207cc11a804721063cf47c98107081e1afa023ce15101a482c035923d057210e40238a8f1cfe103c7c340479e463cc47b88c9f081e02546cb84111391009e013908521063cf46d68a8f03722f3a013c06b0572009c20680a101b5009e81b8e7f1ed5008e0139103008e3edc01191210042015c8b785fd029a457420789030bce07b441b4057804e440c0238fb70046448400c80571ede02ac4b6915c80af009c00186ac808f009c12e4023802e008c00c4027808e009c05a80cd01ca015c83190f91e963e8415c840f01421cb487e40a18d7e33aa02bc047004203940668019004e02d402b85fd0eb223dc050907f1eca0ae448c40a18bce21dc64f91db24161c2439a8f2280af033407280470032009c05a819103ba0284010801903220b2c06f908300ae422a06fc0210572037c34988f722e23dc444c8b3d03720f541dd8b5281cb001c52880470042006401382c7046a0334072875911ee21dc64f91db24161c2470a8f3c81cb006401382c7046a001c0668047004203948418f3d211606e452f40e580420ae470a80df101a1a4c3db903d22e204bc7b840cd8006294400c80270002000c05a80470042) (ReplayFast.packedGroup 6 0x31e063806f1ab2205c3028ccf00b6075c06d9239033e44d47ac81352261067e3028ccf0c6e35645e0819f016a2514525419f80b63d948ad8cc7026b1a440f540db80de031c0eb88170c0a036c280800706d1031e063916300de181466780c721f6205c897889522a9031e063806f102e44cc0378605199e031c0eb8cc1016a140407ec0071f65031e0eb806f102e031c44a8a34818f18146678a62818b20d40f4406f80de03140eb80c704a207cc0fc80b7061e388c484885b10720724163849d00ba09c48b39161229245941e78703026a000c1f480fd1ece303c3348c18826b431409a8253099e091c55040fda2c23d9c5b59148818b031403782510392031c7118e9700ba216c41c917922de08bc84440c580de09440638e23018a3a5a02ec0fd04a202dc187849d04e2218402e8222818b01bc12880c71c4603140cf40fd84a202dc187890910b6218441c876101f9017614e805c8447094405b830f093a09c4484886110721d8473486c7050e068a062c06f018e0724062883904a2388c04e90c70446432a062c83910c202dc12882c7061e242442d80c50ec203f400641c980de094406381f312121e3471180b7061e32b207ec1c90006068c07e827a845f12ac5834223879e16b20a9c2010c8d01be13f806f018e075c0a98603225e45248aa82e3087a089c7d7822305ea0dfc8b2822f080e0a9c00091611ece06fc1a188a4845f10f41178c6086ff004418b84a911f90bd621e85e710ce2f4410342278c46103c4b542238c0607e411182270586321a175c62311410916311841082a709fc0eb806f018e0bac897914922aa10f417a804700221d842548ac7158a3ebc203831703f2089c1bf85ff02a6321c706824486ff0044254843d16d2458217ad15522ce179c433839321010bae13f81d700de0b8e897914922aa458c21e840d0f3237dc8e091610bfe31a2155c43d11e10a9e6fe83e10bda162c18e85dd0ece198a13fce9d04fe0a1612a854484ff01bc531425793361e6212ac49909363af2095cdfd07c2162c18e84590255091690e82e30e9606ac12a878a82a71d842ff83e102a606ac0d48255039e11644f68c2082a71d842f98e6908b24872094c11302520452037c0c700de075c897914902a622248b08257079e0914023860304fe001c1de8c6684ff031c03781d7225e45240a9888922c2095c1e78245008e180c8b29033054e133c03b82911062315c42e83e900020ef2122c011018a12a46d3828b048a277c7b381ff0ef5095e2f3868b145204b40018f6682a744bc8b1820104ae458433a827f0002054c7d7427fa2c23d9c1e983de84af458c70f85ff04ae001c0018faf077a0a147b34257a2ca44bc8b18201054e40cc267807705222ee44ef822d045f0f44103c0011ecd07be0038fae825704ac08940c580221314263813f0a9607ba037c0c703ae01bc30185ff018a2764895914b012e40bc00380031f560f947b140c5818a081c0038003045e44c489b8f5909b223147508913226908be1178695008e45bc7db8f6f00220f3c0ff81bb142108be2f3837f145212a425580111ed9081e09682070d2a40ec8b78b0f2111081e3458048825b12a40088252818b04b40038003040e44dc34a80c4840f20d4103809b07dd04b62ec812d000208bc34a917522de0f8c7b7422f8bce0dfc51484ad1e6104b641a812d040f1a548ba8fb722de19d40a9c3cf0d8504b643b91b300921a2c2568f8718fa40da062cc7b10ee46848d980c51eba23b48a2406f80de3a72087d14b136e2b7a037c09d00dd03160628407082a1004790843317a1031663b8e4a80df075c063894500de226406290b51f36252430a40c58c6e31ac6798433080e0da434885eb096a32c2037c153000601bc85a8f4121920f441cc8c6880df000c2ab8c6b19e630b42c3840708621d3c2e98777025a043c03786e118b2069c0628459035a0a2c1f0898b092a0bd20a9c00d0d022ebc2ab822f04ae054c62c842908b20e243a741eb89562b6a0b2c095206d056640f81ea820b16c495f8784818f04140b280c70d9214c2063c64d020a2014063800706c62054620800310320562063c10502ca09fc2988207100a001c3108e990efa3ebc181812f104247040639154840f04140b2820704ff0594082880503ae0e0c0018007218a3a64862877d04fe180c2ff82ab073610cc1c6427f84fe0eec44c8faf1ece0ef48b1828590ba387213fc6151f5d05661288cad159a0a140ac8af682cb2094082c40904a216dc20488050006001c12882eb0826180c2ff80b704fe24241cd82ed061a041418e816509520dfc8a444139a5a102617588050812001c20990fb225e106e8aa80b51f5d104e3268409900a000c2044411881e32f2204c2eb081220148a4916922aa3d9c87d83d1210227d48b38603000e3ebc1de885d166110261758805000e000c0eb914922d23d9c7d783d108120ef442e8c9f1c3a102e1dd889922c51026301835d22cd0bae1758817100a0bac003840b0c0a1022205c64d05d7201400182ea881318d41fec09b21163e4c83f83c50a5e26ca1e2d0730c463e4a175c2eb10b60bac402800704a20e6c03882ed0bfe054c05b827f1212041418e816509523a741bfcee10d16274a175c805000e3a741758055078a180c1b4cc9f146a188c77342eb900a001c1cd8e9d00aa))))) (q (q (q (ReplayFast.packedGroup 6 0x252a072c9b70761036606c8a551c163da2040c06f00be0204018806f00be039452a8d831295039602f843d0bfe095a040c40d0102036652a8f22810310f496280e510e217fc8d98c7d14aa3da203fc05f00de020403f804507e201c441d88ea80ff017c0408001008a01fc4228fb680ff124c03f88890bce219c91e8393034d020602f90ef00de017c0228081000e02dc12682ce816f29547b5408180fe222442281c880ff21147d940718002005c94791cf0aaa000c094851909fe036418585c90d510116037801700fe454c8a8869300e243dc02f8081008a003c0f540818d2609441f8806f11d60d8c299899d188101fe038825100be01fc040800102be098a040c24700ff01c402f825100fe00040af8003010101fe03f806f00e2017c1f8816b008b01bc12880b703e60554407804505d9055600b815502162a02038c06f002e01c41198269a2a61a4c8a8423380e2017c11982470002098e131869322de382c7db4263a2e2382c7dc424780be08b4037423380e235046b2805f0bfe08cc000843d048e1a4c1138fb6848f089c7dc423380de01c402f822d845a1a4c52a8f6e845b29547b8407180be01bc00b8071018e44ac8a580ed03d736ec4f040ed80de005c87b8c9f23f206ec67b826311523eac00380ed00c233c44e541c99f62283479140818bce48f404081a7a10624c47c9408190ce024c211407180de005c04090f7002e44ac2ff8c9f0f4a01c4007862313c101c600b912b0bfe01c40d1c007132501c603884e31f55020602f83f100de01fc040816b86ca23aa040c07f00be46746b585ff087a21f42958081046a34dc33891370e6e467a03fc06f002e017c8be843d0bce219c03f411f879e37ca063c06f1312017a05cc43d1a6d017e037805f0172031c8ae816b11d6047c27989fb1485047e037888922ae005c8a385e710ce0f3c08f907e82d701bc02f80c7017f005c94791cf0aaa1b5c13485190eca02fc26940c780de005c02f80b9228e457487c915f04e2031c89682511a5a07cc2ff81f922ae41fc016887709c2219c8ed812502ea48640bb40c7a2be45743b98271005a10e463d923d0f4a23bc0b58fad018e07fc45485ff03d206b48ab823503460ab409286e509aa18446ce416b802e451c000810385923d92063cfad03fe2fe445440b980de178c081869b11ee07240378017018a1e740b580b90bd217fc37687ef0a56327c2f380c70f4a219c3a989ab045a049c0fc81ff1b9a26c43d0416ba2a244dc8be90cd0bce28a41818c9f1ede1e94000812f1f6d02e600b85e7017244ac85a8a291eb2000c3f940b9802e08cc05c85890c2a07ac3d040b9993e1e9443b91db0bce02e4148816b060604bc0d38247000e28a479141a78002186a05cc17b02f207fc0d681a7046a02e4514875e848f1a6c514895282d7405c003816a846744e48a985e7193e188c51483ec80ff454c03f908a845b44ac123907283d714ac0a48faa820707240378017018a1e7408188f7219645ec8a79135233a179c5148303103e3db4097818380023ed2081c79d0be617ac2ff86ed0a5614ec2a3813f0976128c6ab8753106e031e3f7869306610316037879d0705017e03780c700be031434d801703d64574279887723b6040c89681059b2e0a0a081d159233a207c100926b2062001c7d681e9115208d40d681a70bfe0a4a063c05f0d3623dc062919d244a457c8ae87210ee61cf417c80b700be031434d88f700de005c0f5915d22be1dcc8ce92250e421cf417c8de90a56456464f91f9225a0804181926b218640c40828113000e0b941168be6818b01bc2f1806f04661a6c47b8017018e4674062881f229a44cc3ce87e3025e3ecc00080071ed622ec81b40c580de08cc34d88f7233a48940629139226e1d543b98de90e7a1e7408190b4818b1a6c47b806f002e031c64f91f9233a207c2f3820124d603140c1812722a60804093903d000628a47b841839162433c80b8755000e38dc7cd40c58f3a01ba02fc05f22b601bc2f1823311ee005c062917b22e644d48ce8201103e049c3ce90ca818b0154886405f80be0314037801704f6451c8ac8287225a20e412881f322ae07e41e786751832060a143c06f002e451c1439157079e080433a8adf03071b0c0c14287840201bc2ff85ef050e3d94000815f03a23eb411a84150cfa01b42124287802e451c12e88eb18d2025443382d1206109761e8928f04ba473a141c251016e07cc484830f04ff1e34656427b80be0314037801703d7015488340c58bc601ba02fc06f0392017c06281ea84e319bc8ae41eb8bfe005c0f584a9228e45748ab866f0d1507ae2f484a5094607ac2be8d56818b17fc03782330189091e6d09130818b1bb429d81eb095212ec1a2828308020d5c203848317ca0e9c03a8859046a207c0628d6483d717a40f5405f9d52017c0378017228e45748ab83cf0cde36ca02fcea9039201bc119801700be44cc8958d652262345c164847680bf01bc1238017045e34ac138869322a245bc8ba83cf040219d4361805f000e3eda138c01722e2454c8bb83cf15be02547b880032079091e0378017057d017e02f90cc845f005c64f8623196a45347d982c9044700047b541eb86820bc438d86e8839301bc0cfc017018f015487b406f818e01bc40b8605199e44bc87d9155026b02d406dca1f2101) (q (ReplayFast.packedGroup 6 0x4522086ca41218102ce033810d1c3e02ca05ac355206102ce0868d59009e005c059916322c2080412086750fa610947b384150ef502ce086804f016a356417b8a631ab2043c0598824821f08045b7881b23b6026c0bb908303763cf206fc41501bd0436086804f002e043c09a411394064202087c10d009e02d62808007112a02d4525410d802e013c0868fef22aa420404c89c7218a001c6798faf080e000c0728f66821b19540868a630c6e013c08780011496044c09b410f809e1cb408781138d22026c843410f83ca026c1798cfb10490436531804f021a28ac2fc8645199a150404d8f3d210a3e4c20a80e4821b013c00b80470c0a467464f881f23f2306c17b40df8482037a076c01703ad03960ff857716dd02ce000855718d633cc0598003089e214c19c40b38aae33cc72e8112809f013c89580b32292245c03f40b39d3a013e02780b2818f001c81640b3802e21aa027c04f00cf005c060404f818e016c00b804f00ce43ec8aa80171ece22248409163012610348198a5b000e21c47d791d71a41019e02780c700ce162c04e85311c46062c189824f0492053c18e83b919ad019e063805b013a14c41898e230c0a03942238c351d662d74467404f818e016c00b804f21f645848aa8f6707aa04447d780072066110c630840d22c63564096889f22c9013e063805b01da019c04e85311c46062c189804f016504168ab91591eca19d40dd926881db031c02d80ed1782019c2fc8637013a14c4711818b06261b4c07d885503f2043431a8a4b022e041440087bf0076026c03e8f3c820b019c27a84ed01c22f0446582c31c2206b430f8177230e07e40fa87430cc2314421787ce81db031c02d8605013a14c4711831300ce039600b8855022a213c73e84fb0bb62d7206cd25705463c1a063c2df002e209433b40c5995e0d3a059c18b1c4635643ac8b4f00ce21540e6407f9b2e01e62f1892a80e3180c072405d808a180c037805d0bc634b4038912d043629543dd407180e201bc022805d00f201fc00380b30b4d01e603c806f008a01c402e85e3006201fc1b980b38aaa000c09580d880ff0154063807080f301bc022807100aa180c03c8f9300021b7203cc03100fd01c6037805d0bc641fc03881431f5901c6022806f00ba178c83f805503fe01c41b985e3251e1554001812b09aa3d942e0915680e301bc02e85e31235017603c805500de0114301805d0166043c69691391f5210f400080071eb240b41e882c916521a3c8988071226902fe21e8001081a1662059c05d00f201bc0228603016634b489c893d108a1a3c89a40b3808a180c08f405d80f2017405f80070189017603c805d020a0154022860301da000c696820b22723d6420a83d1177e1f943618d91226202cc89a40ed806201e402e810500aa011407681290019017602286031bfa01bc236805d225904a63018d2d041618dc3018415100644d41c791310cea0f3c360411f9a5a086a087cd2d20e503167d680c51f5104168ac80c5226502fe03c80ed012602fa076d031018a40b205fd07f018a41ca03cc05500f201bc02280c7000e02fc52a88e681cb0bac31184a910f2088425240c780de011406380010dba024c52a8f30818f3b7c05fc603048901fe1228f9280f302fc417805500de011404c8dfd0c0601740f280ef0552422c8428303040231a465a8079190e48f4347838b00fe421c254865b09460fd428b90830d0a3b0c33a83cf194d02fe02a806f008a180c05f915f1236001c0018fad1eca188c30a83d110d21a3c1d981a122b502fe02a80450c0601bc6fe805d0f3a4324117895912d2001c2618b3d1f360fd426a8c39218d01fe1d38787082a12ba03cc603190e320c16081ad00f101c61fa84a9078e473495d405f8aa6115c1b584f1068a17841ff405d8dda14ec2a3813f0f12176c27583710cb50116022805f07e201bc00b8071107209440f981f900fe02fc87b915122963d8c67781bb0ffa476c45388770d1a453c02e914d136e3c1a05fc04500e201bc6cb80c7017e017452340bf808a01c4082806e80ff09440fb830f03e624240378d9704fe000c000825103ee0c3c43085eb1072365c1678cad0a7a1d141448e831d2101c602f806f002e01fc895915121ee01141f880bf1ec6278403888eb1b761a348a780e5229a00444fd84a904fa40ba072c06f002e01fc05f89e100be01148958f6307e201c4475834f0f820f5c001902e817f01fc037801722a244ac87b804500be0fc4072868d229e03b48a68889017e00444fd914b136e23ac25484bb205e0b3c0dd87df04fa15240fc8ecf1f5503b600b810f069e17fc4d240e580be01bc00b807f2256011424980ed229a0206444914a80ff01bc040800100fe3ea402f840f21e201141f8807111d64b146fb8879226202642ff83c480ff01bc040807f008a017c1f8805500e223ac0008129087a047c7d980e5111200444f18fb0823f10f40aa816b0d1a047c8b7416b825210f40aa840f158e37dc50241558bfe089a094c40d0402003c0c8843d258a48cc0ce887105fa0bec11a823923b623040af817702f62cdc32182db1da2212a072cfb70d1a3ed2040c0811eb201bc52a805e8103017c03f806f008a015404080b7111203640188007059e14ac21e83f901ca21cc34691a1077d039600b83f910e646840728f6d13ce) (ReplayFast.packedGroup 6 0x941d4806507a21e745d9802716b6219c25491cf22be00b42f3868f22ba026c8ad406580ca013a01bc015009e009433283d1006e019c046809b8c062262046c39b016500de01b81150165019e1d48011022212a45ad403787a20ea40888bd110be46cc109808c802b00940278015006e019c05b809b111610348778f691a6a135494784a70ab608b2033c03700ce026c05b40679eda3dac20690ef1a6a1a3c26a928f1ee100de21f811f0136046c8b14015804a013c1d48067002a00dc03280c701922ecc13883d101b22d6c45e84a9020a17bc06f40c98aa6129c26a8ec110be46cc03e40c7816601963ce8f64806f0974064401580ce009400a8037018e111403240e5a2aa1a5c8af406587a22f448d0839b11f6458c4c3806522c1031e222820d006f0ea47b28113022e179c11884450c06219c0df80c71ed10056033804f004a032401283a9022203948ac915507a22d6c5898015095a10548969031006e3eb2072c3a90222387c16f8cf31af20392064c3a902223d947b58e1f05be3da419b8f5880cf013c0128067019204a4059879d0257456c347915e82533db47b28f710aa61a3c8e68bfc8193032408ac35907750326222820d1ece045c22280c91e79019e03385e304ba3d92033c3a9022204a40338115041a1a448b98015226904a67b68f671eca12ac3488af319e5019e0f283d100cd047e7b3811b84aa125a024c04922c1045e7b386971ee104568b18015225d044e1cd8f67067e3dba088c43318d62eca084c6a10d1e286a083c68f131103c650a8f3081cb44c400a916a81c707fc7d6406781ca019c89a80e3225d03968ad915501c71a4411840e1967a141c07540df8e1e1b14084852481b30f44433923d14ae0eba063c70f0bde22641da83b109aa0f242ad89a3056902ce960802680fb154c503878680cf11ac4f88cf3083e155c18483130235013e012819100fa013c7e98f410a62019c3ff85e3219e005478590c912e22262055ce1d0c9638da04ec02d1edd026e21f83d118d902368ad850322a900561008b6f073e020440d80151aa90206222824106be2dba03ec0250752013c7e98f41216a14c40338e1f218e06ec63387b9088a30f43f08f9b105625f2033c025009e3d0429887f7218a178c4ac8156809f0234027802514120264031c6dd20fd013e012804f0d36282470f8a0f0132018c3018899210602b4222806583762b8a031c3a9136e02642f1848d088a009c5ad885f09521ecc8d984a3074613542b68063037624cc2e14063a2de0d748b8404f804a283c50480990bc6421c0ab803b8d1e1fba013c44517a10096013802521ed009e00b81d7004b00947f5803b131a40bc0038fab00063d8c8a38bb3004e45340888080807700ec012803d8f3a045a01dc0251139009e47892b91a4100960338017004a044c4a28025804a009c00b804f00ca106a012c03d004e005c027802501363d9c0898017048245a40f286051f5e07fc03e81e9077a20744108577087248143df8407082a459c031803b22c6333407887472189026e013804f007a00941e089450ca2026c04e8ccd1f2620940728407082a1d1c842409d8c0a077a01ec017007a044c4a2803c80cb079430283fc807b013c0138605002e00f48b08faf03fe02ac06f840a807b009c09a869703ca18141b4402780ce005c43580b3004e04d400b809d0226016c00b8f6722aa18147d7873522aa103c03e84431c2e00b4439887122ce48148eb858b00ca346c01e80f103f23634298409d8166009c09a8945013a026c29880c7211241fc7c98a3f0956261c84340c791e63b4c0d681cf23b605dc0fc8d8c8167009c09a8605002e0094059912f1ece12848b38ccd0252261c8409033110e459412984cf05222202059c0270166031c01286050b6e173c047811f104902ce09a8027004a28d430284a1001a04a404d9088804f04d400b804f004e016c059912f22c245547b380d901c2110c1ea8c61080e10348b1821f0cbe17cc00383bb04a62b6a06cc05b002e3d9c8aa8faf002e04448b040b3826a009c05980d8818f025c06340b380b6001c05980490d2e255c56d84ad2061036602d80b304ee255c0dd8ed31f5a1ecc1fd40b38d2e26647b240278c0a005c013912f22c216dc2e784a1046a10cc8b380b3022a458c06c8206816718142e784330b6e08d400b8faf02563d9c8408099020e4312013c02700021a5c05991311eb22b6c25680c681671a5c08a80b30d2e04542db82350c0a173c219800700920f5406c8ee1095a40da013c02714ce000c6ef80030d2e01240018d17012e40dc0718680804f1a5c09b8fa922623d640138c3c826f18142db85cf046a10cc32881371f620364250846f17823eda09bc6050b9e10cc2db8235025609da059c6051eb23dac0598f68826b013c00b83c122d104ce04b9168825730f403e87c2825318142e7844f0b6e09241278449199a162c370831f02660c7208fc5b70492093c30285cf1df61bbc18e85d307ba08940e78e511bd903661ea81bb01b104566e485f3037102ce2db833d0b9d013e02780ed21ed013e02780b31fd6045408f9147111214548a6411f9d3a043a08ac0b3009e3fac08a914703ca2ecc12d824101f23eac000914b1ec60fa40df81bb16e2302413c877f03c504560598115021d045e48b90c0822b02cc74e410f8bc6))) (q (ReplayFast.packedGroup 6 0x2c023902f0016011c8188f8706de3cc2023c009046203140c88073008e17d410c81f303ea01dc1258ccf0f4e289c0b087cc808f01cc00b89d1012e011a03bc1f303ea0d8412f8279135d011e0398017008e04640058faf22c601dc6f34047818a01cc00b800b1f5e458c03b8de7000a011c0948a2d025901ce04b8073021e459208ccb7f008d043e062879d0421042e10c81f503e617d42f1810b048e0a7c5c38dd08217046c1ba4073846203140058191021e17c408f8119043207cc0fa800506c2097c0be84b722923d9c5968433080210140c48419021616e4039417d846217c408f80c5043207cc0c881f506c2097c11a800b0bc612dc08d829f15520cec0c78b09035a101c1d391b302f9046e2a98b9d06fa349a08cc10f023212dc2f88967008e3ebc6f39162823312dc0628b7f0bc623dc08c914d1bce3eaa08cc0c516fe178c47b811914ba12dc6f34119848a28a40028f22821f043c8b080c5229600142f1866702ae3da2087c11b018a08c408c84b71f56043c8a6821903e6001411a82991ec5043e20a81cd021e454a08cc4b70462031400581910f3620c41e7923d16b610cc6938401080a326c29d8119048f10142fa821903e607d43b681610496293208dd149096e03141e78b5b086608c4202852b0802101c005818918d6046c10c81f3000a08d414c8f668233101c25b8431124a11fc2418a8512f6091408c8033219e1f94864424597623ee2011d14900463d9a062c0c5037508be6cb86bc818b213411880c51b2e074a062c017131a08bc00580c48473025c7f742339ee216847b142318012084a117c00b0d1e1a82116c09722cd089e2d08fb882b3002c76f40ab8406387405588590e5e0562112c68f0eaa18ea110c65d0832132210fc099201d086e2bc837109a5084e00281d083c7078c18b41118222458a108c0952195081e25b868a840b002c4c941ef9f721a5c7d741e5802e06ea087c097021d078e6ee858083a30744005899303bb005c40241d1837a06ec00581d103ba078c12e8ee483c73ea40efcfb90b423eb20eec3d103af3e1c0e78ee283a7002c01341d187a206ec00581d104d614ac8e3891a83a30f44005826b0aa6009a0e7c55304d507260e48f30839b164c25b84cc839302547a041bd801603c20ddc00b100906e604b800b045502867dc8f8101423e6a0d5d1a3234a10020d3c40d131e215c42c91a110ea28e464283f683433db43478f70833f16847b8416d863205b20cec7eb0d121f242ea876b161104de242862c826b103c3cf85be825304d409b808d0251010e0218f6e831748f48e0815482d712a40b3d1cf2169059620784b516263da20afd1cf10fe4a3a0aac40f029f47742df4143a28e455c8ac8fad082a31da089c11317b104de8b9869122c504d66269160825b2dd47f7412986f23d9a08fc21103a626ba08dd16522d20ba48b14113a3fe1eb2088c69722ed04162f8846881f7005c75140f9802e43ea07ac4f322b9039e236801481b3001400a405d80ba0052022c0450029008e1f8802280df01bc00a40d582ce4a52066c20312e903260cf81d6818f15d490f8e36818310cc2e7408d84861372040c01721ed01f629c84e118c901b62e68430804b0f3c4c24015804a005402a4065811a467200ac065002a000c3ae40678952101c200843307590196012801500da0194033879d01820ea45d080810bfe000444c800300fa03164c4891a81030004062807d0136098c138407d8c6e003c0c888f70076020403e86308103379404040c58cae455c4228fb0818300046cb8889251e473c26a84a91d4244c48ab80f91f61019e0338014816f258486340b3a07a00b481d408d8f8e0812040c0fb0c060b0c0d489c1035501f60ff808080db0054012806d00fa44cc0078191000220d4040cb6f01020e7c40e881b079e23348ed81dd02f605dc16d827480fb00540008025002a0194036808d016e12340078191016601f205bc983225902360368065004a0054000848d001e064403e808d016708042228241066e2dbc1cf881d10360f348d09205119a476c1da806903ba19c40bd817701aa166c33c86db05b613940de8d6d111d02360008fa9088a105425a91310bfe178c318838f1ac901f603e820101e901f67d48bfd254e379a036c065004a00541d4806d00023ecc03e9159137211cc9538a3e80fb20a40018165219101b605b808d004a0054032800100fa0ea45d0800300da40c47c3903d11161034239820b17fe1a4c81a84d52072158481d406d812602cc2ff81d102be08d4036838f20fe3b7c76b80c480db09c447b840d12be17bc036886e816f00540328d9700cd02ce059888b210502ce7d69157082a12d2046c01500ca009403e8001000636c48ce8fad20621ef46f380a7195501f61d4882900cf000c013406591c20052027cddf1f5d00ee7da868f1f7100de4ac803b04c9009e0738a24802b00dc1f88025002a3c9c1d48ba1139a009a01bc0151fda013c01280151e4e009c2a9927900fa215c8d091e1094d009e0608015804a009c21f8015006e2734012804f002a009c01b843f07a201946f983d1087e2f445ad820d10c612543e3881f10ea35ac7d7916907f21ccc06686710e8244ba032c3d1087e37cc1e88bd116b6468409688fb03dd00de1d482851ece0a040df88891ed1009e0278037002a) (q (ReplayFast.packedGroup 6 0x3b401dc0530076013c01f894113c1014e02789d7007f00ec029803f004201a666f914880cb001c7d540538076013c01091530d1e453c029907d1326026407585532181014e01d914700a6018e0d18faa80a700ec027802122a61a3c8a781ff132603ac001852b1ec616fc0588e3c809f00ec01fc04721ed00ee087803b00a6018c052869b007e2014001804f03fe055c791404f90ee476c069403f8142013c0c48007007d013e01f8007051e01940ec403f809e027c01f8d9f00d2038a01fcfed007e3e02027c87723b6179c3df828f009e01a408c40a1814202960038804814301640508189013e02940ff92b4814b21dc8ed804702ee02b40da89f8814302840ff8ee8814303bc43b91db233a489440f85e70f7e05dc0bd81e9255606c40d7823b0642028404f8297189220b4925923f107a21241ad83050f223b340d28ec481430a3c02780a5120d018e087805300c6030c05080ab0bce219c2a984a5094e12a426a814d17c902868ce881f00421e744eb80a08187018c0878053233a207c01d802102ae030c01880f300021ec43af40f380be000479e8d931edd030e087806300a6055c72081ff1e461e7400180c280c7043c029806301e6042c6d8814a821726247f640f381e6367c6d880e281e71fe47f640638076043c02980210592018c00082331ec902b68ce881f00424aac09389b1007e457a031c02100c607fc0ef406380c6000c43b91db233a207c34d92ab03d205dc0bd8321047608dc0d8890701263b7c6dd907e80c70b2402c80f11e463d9404f803e80a700ec087805300c603cc05640f784ee4582079c021073603cc1008111100e261c219800700020b6481a89e5022d03ce010823f09ee000408b40ad821e0084031810b01c9018e02980630f3a02ae003802680c7014c00080ab00a6043c05680071742018c4e680f2815b00840cf8f648157014c01d810f0156008407b8001025a2cf407585a30fde1a4c41b84eb018a02b41008129015104b60e481b325ce28a440640f780be154c000826b07a20272055c0070042000435080630b4203ca029c10f00a602aa05dcba91fdd02ae402802103de07fc11f800309ee045a029c10f0076014c07b8b3d01d6154c2a380ab0b4e07fc0758553167a13540968099017504b60ff8a171fa502ae01080030b4e07fc05581291ee102ae0ff80030d2602ac8668f6f024e15fc41040ab89d602a406280ab015903de013810f00761e7402940bb942e3f2a054cf3d01323d02029c0a900a603ac295809f0d3602ec0ff80f700063d94094c57f129d03de0ff848d238e04d46da8727079a15c419280f7023f1c2c25c405380a602a205dc02103bd02a601080e513b607ba029c053004240c42d0903c80a73b7c0298801247a4704049815520fd014e0ff8021195205ec029840f014a02a4747405384e2261c8ab403b821e02ec01d8053000e043c01d80bb00a6179c91e811f04a61e1c00089fe823f014c010811f02ae00040e4411f8aa600040ab81491ee23db47988c731ed5034e71e866480a7014c001815713ae3c8a061cf87012a1d7a029c9d71dbd00ee05d810f0076008401b8115039e00041e881a08077043c0298021000600ec0d04053821e0084061805312b1030e3f8868f012a40e2029c10f004204543ce80ba80770084029803a8177043c06980bb000e030a08dc6bb23d5030e43b91db01863eb40ff8e3d0213000c7b240c3813e0084034803f044d02ee08780d30176030c818915b11761892061c80501a6043c05d80010592043c0108232817721dc8ed80c3021201a663d918f233a207c2f391c10176219c11e8d9f087e480c7189265243637ec18d8ba303fa07ec03485670b2a0f341e5834b05aa370c6df8850821321dc8ed85e70f7e042408cc0a5007d0426010822681a7043c010812b01a600844ed80070075034e0878021021100ae069802a807f21dc8ed919d103e179c8e087bf03fe22a4284840f007e01042df812f1c7a05ec0d78435010603dc2b5832b030a048a052c1ff081e0104052817a821f011c02a410b82160954072410b8b4245a2065c5fb03d9031609f853b06ed02e602b8d4a808f011c0dd409d9ede1a4c7b840738802100c29d8344808f011c3ce81d280af02546954047817200240058073013a005c023805b00ae07440658f87206604e481e409d80e6002c7c3902f081e10f40ea83d10139015e02b80b9801601cc81840578012002c039805703ca40ba059c3d50052126c8e3405780163e1c81b80b32066015c01440b3801640dc0d3809d800a3cc2039c00b03ba002410285c700e6084c0058047019602740598005041e0f4450a40b38432011c34d8fb9087a195c7d880051e462f444318d6b03e608d405c8a1c813b042c2078097018a103c059800500964b1452a91c1013a3dc2059c0050165042e023869b03de3ee421e8693004a2882065c2190022078c10c8847111a3a1418b4073812e024c842840d00e6031621e8b13000a3d9a039c07302b102ce21e816480e710f44788873158e468414a4047801607740048073008e01de005902e80e701cc023800b207101ce03b8005018a01cc1188047001606448198f31206e28a408585e3009602ca062c00500e6011c00590331f0e3cc4514841517622c4c81e8433019501ce002807280ef002c023822a80e7) (ReplayFast.packedGroup 6 0xcc8ab8f6922963ec44db820e80670fa412d81bf178e2a0c4bc8151004a00cc7d5409b80fe036403d860500fa02f40a48e7301a61d8400a805900ea05fc03380490736026a06cc17f100a01fc03d85ff017a0024302806701b2050c8fa83a123e5036603f807b017a002430280f101b23ecc49f914c81e301d40bf8067206208bc13840d980fe17fc302807502fe103406c8d97016e37dc08640d984d2230c6fb893f1295026e1308ba10cad01ee03e9221017901d603e8075013601fa03ac0d9035a02f403f800502fe019c48d880501e2299400b8993130627342068229029610cc03d825100e9036605e807f0c0600140bf80671882246c40280f1002e264c5d089cc80fb01fc06c807d1781036606c817f00ce246a06cc0bd000a05fc05e807f004e03c406c88051b2e052400b88f714ca25dc4c940d982fe201400b817f017a009c40280f11b2e23dc0048edf136e069a03ec12d00fe21842f480bd00fa03642f88067029a176c00b80fa825b01fc05e807d031a07d40bf812d060e067203ec0bd031a07d40bf807d0626009a03ec1b700fe02f40c385e90352218406c85f10bea17dc0bf8067058223dc03e880523ea29920dbc07f017a06340bf8d8d004d067600b818882ff002c05e407da0fe3d948ab915d22b601f48a34151a28e2e848af8f6522ae3bfc8ae40bd817a01fa079c0f30be2071c2ff82731c52054493e41698bb61c7a079c5f101e62e7c7148562820f3e94003818e81470be4441407f938a005c88a8067222e01fc88f893d05b901fe0b48067222e028c03f8107224505a60339117087a2624012868d22362dfc890406782fe019c88c80670f3a42a403380a282c312ec365851d0945037620c867f01ba30b2055c0ab0805038e0fa86ed0156058411040ab880207cc0db81f4812314ec2f485db02d202aa033c0bd01c60674033814b0f3a0242033c0bd00b20dd4033419d837602f2048c0bd000a39cc048417f83723822079c1c30bfe0672048c0f304a205fc2de82a5195a112c04841b9891a06e4037414f881e21e442e814e829317d40a441b1808e445a0d2c6930d69068e8388093000e40aa0cfc67307d5057e3bc8d810f4105764c3914e828f06cc4f7412d9ce6180c0f341298daa21da090c04701923fc47c08a191fe501b6228806d0f4d0466834802320e503be84080ed802e41f2073c2b909c2051a06dc3350b390286347911e802b0864079801480cf03bc06d805900ce0024073929b0141039e033800b01ce2f0405c40e79c8a005c005810d072a02da050c32f05fe01b620081210af601b2033c0050bee17c407685e30142019c7b486670591019e01b8066814317d42f880a101da178c48085f70ed2001400b83e901ce245c86b8d5d21aa43643aa88de81cf005c8a540a1808e039c09480a1025a04a408c80470bee447c2fa83cf0bce48f430684ab223a002463e8fa6825b04a402385f111d244a2094c0470be20e5c0738119008e04a4033c3cf0bce057443380670c19046602385f7223e1a3c0cf85e32245039e0238017102502ae10d865a80c702ac2f6923b01ce382408c80e7015617b403185e316fe07244448009222e448488f89cf1f49018e07380632231046605585ed0346046407391190bc6259c0e4826f222e448488f80070d1a21147d2411981ce046488a403b808e00ec87840e78042011c05585ed00aa242c87b40b381663e82055c0ab002e018c09689c48157018c05580e7222a057c88d40e78156365c01080e68157018c0559115008e008487b40ab8156018c88c911b1afa445c7058fa5000e4902073c047004643c2031c0630bc601bc00580630bc62012031c1a50bd217d4037805d01ce005c8e784a921ee44ac8a382eb00c506960d881a303762f040d181a5251d072e8a5914f1f5645448a381bf0d1a069a0d2c4fd001606920e0c1c1135d07264fd896704dd06c600b896500dd069e2079286834b2f0413741a3978201120cfc691223106765cf862c831f409c02e902e830b008c896417d8096037a0b2c023222905661cd88e5022905563ce836682a3176c38f856281f72ed46b380fa829b270c3028bc908ba172c41f8bb4802b1d7400580148297002c3ae4149838e39cc10c81f5135a1eac0c7413f83620abc6f141398d1e081a09ac6750406105466d412d808e00840644129a0d602648554119802e4462085c04721f103ce12881f281df178c076c00b0311038e00480bc81b739cc10c85f503e607d42eb80d308e2070c0c7829b0339034e2fa82190f962c22061caa9054102f605e801480a3011c02840bd90b60112058c099203d02b604c906a8157008408740a5a3d606d414586170e023b2a050c9112249027e2018bbd0801023e55e8402810f2cf426186f11d95014e16381cb08420524403857d117202f4043808e807f196c25d878e8047014c011803f012e02844a0809f0002001c79840a1807e014c4eb409f8c363c8a029c0230d2e00fc01083c0804700fc01d8017004625044eb804f8ef63d9a011c03f004200ec00b8115073618040118fef1132458c33589f7036645846cc8f668047008400b839b0c0204540a8802308a222646e783c322c613b411f83c92102080433e809919463ebc1bd804f22c1008e0108017073618041d49155004606cc24480da809f0f64352403f808e)))) (q (q (ReplayFast.packedGroup 6 0x1bb42a380c50bb600fa024c08b04c100be02c8039001a012c00a8051005e0454015802f10ee022c8a787dd229500be00a80510f3a1bb42a382e1018a176c27580910cb6148c07186fb03f208741568819063207dc4cb82350cce330a015c01500a2005c0ac87a70a5628b45138017045a327c8fc8089012e005c00a91610f4206d4051400d83ba0234006801500a2016404a8097005e0dd401590cd027a433a017d16922ce04f47f7400d807201242f6800d002a014406e809f080e17ec017811500b2023463d8089039a248c7fa4049801a00bc045808c805f00540c88301007201441ba86ed0a8e012c3b6810105c2085401783811032269c02485db09d6196c29186fa80931bb42a386b70f1e100423d8e90805f00540c8830100a205b2006c01503220c0401c8053008e17cc4c3805703ea07dc10a825f07023a541b681db01fe00bc376854702c200fc35b840108fa11e4006402f80720054028804900ea027c2e5802e80af00e44c385f3002a0644180805100ae17542ed8419080211f423c847b0cbe07e410a808f00920c3418e871309961b2c145801500a21fec0458068811f00e44c3801503220c040298051008e0dd418c838103b6003202bc1810072027c20e88990be600540c88051005e172c38882e100ea0c34047839104be07cc32c8c071cd2015a047c015008e064406182c51d96015e57e86fa805f00e420e85f3002a011c35b84cb005e196460380c30d9900be00a81910072014c028876d00ae153419c400d802a011c074802f0019015e2d9815a8093175420c808e8073015c01c8049011b09841ba810c80e7454c134868f02b9012601c8073009101ee00b80bb01ee02340884049802e005402380c900a2012405d839b01ee0444121860101820472024c015008e032464f8017002a0c44024407380b200e40398015008e0324028806d10ee476c63d918f0e1246746b58987002e08b4044807b048608e203dc0151c2a34dc219807a81130054028813280f7105c79e407380b2005402380c9002e0144058406d802e1d6408a403980ae005402c804714a200540288073002e289c51684510f4e0e6c295887718f6476c8c7870900f6000403683b707b600e203dc01500a23dbc0a38f6b1ee23da40a08235034901ce039807b001e00548a6914b062222fc0df8c3a80f701cc00a914d229627840da870680e701ec304801500a245344f09153041631cc20a8d05229e261c13488770ff62f948d9828b095a01cc8a4407b802a01440d991530112453c4c3826900f50226347812880af02dc04480bd00b20054023805500a2034c06d898700ad03c67dc86931441036e04a90c681a7318c00a40b7811202f400a804700aa01440c8887718f6327c8ed91a1231e0c4438480d306021db40fc817b051602dc2f78189002a0144023831502c2078406d870f124d036e37685470bc210042198001076a3dbc2708f3c81a70054023805510ee476c02c8c9f062246cc04480bd01a605ec1458095218e06242f78073802a01440b08073080e1b8c70083a681a70054023805510ee476c63d918f0e12016464f83112366179c04480bd00a207e409281f303ea0a7c4a58235049617bc1cc91ed03560f240d686330e2e036c254877709960e9c2038072811302f400a804700aa014402c80d3011221dc63d91db231e1c2406c80f1024a03ec31f8222824b025410590c881f73ee46398fb281e345cc7b6820b0305036643b91db24d60842044c0bd002a011c02a8051032223dc08a8a130dda17ec4b381a10a76151c170821b0122196c04483010eda000418a40d3802a01440698c630ccd034e00a8051193e0c448b6917118e645aa05ec79d002a011c02a805100b201fc04589870163025c8b2916318e645a2045c01518c603da03fc01500a20164116809722d20c8c8404075802a014422f832c80cf025c02cc501206600ce0338033011601d400b8059002a011c528807f20824114823903f0096410c2b4820b017901fe033903b00b2022c81a9039002a00cc0238a51206210f401085ef0ac2012c06f84d509521cac2dd406780ce00cc03a801700fe02c405ec1951f1102c600a803300ce01fc19180b11f0d01fe3498dbb2061019e0198075002a011c52880211e6e413400a802100fd00ce00a804714a2008401980bd207900ce04580330dda154c0338553130e1bfc80840338dda154c02c8032817b1bb424680590a5602f400a86930bce0e648ce922502be37a421983ab080204940ba84070562234c5f240bd802e40ba045c017011640ba058c0751929022e045807500023cc2045c015008e29440458059206a008481e8f87013640dc025903b0646401204dc87723b6082c20a8de702f61abc386408b80ea00540238a5100421a3c79b901300fe41343ce80b081130d14044407f802e412449f80011f1501d600a804714a2008403a807d0d1e40f203ec01500f7365443b823523b638f40fc81f280eb005c81782c9002a011c5288021207a005c8178693002a011c528805900420f441359039206a40ec2f783c702f9019e10f901a80b3016400a804714a2008481e86972066005c817804d18c640c202cc015008e27f452840338ea2406200ac17f00fe02f4739806700fa01d406c8149002a086400480d300b201ec0028761068e022c3028bb30136) (q (ReplayFast.packedGroup 6 0x226401984bb014900660b8805d0032010c64f87a50022448c0138049222e1e74854812703fe00f2024c17100ba009c422803c8087010c0b8805d0022003469889870071010e0b8805d0032004488d83cf008634c40248fa503fe0e7c7ef804b104248f40c58a91074a445c20384a90275012e0ff8011224604bc09387392152471c3ce9116809305c402e800705b9010e0b8805d04da446a00cc17100ba003488840118022001400c85510092004400582ce804f3d4c164802a8033012400c8011002e009c722804b008603d4081404b8012072a021ca550086136c7b44049802217d45e085e3004f011c88b8f5314aa00aa00cc06313f6009a008c04900c600442f185310d32003401183848023012401080110027178c88b40118042012403180790096004488f8013002e006405640138d1a04c2008c011111a12ec0098051009e445a028c9fb0aa20b3a027c01109521d8444c89fb002e181c167867f0a563a4420391b68097018c03c804b0042012400b80990bc6445c835857320d9007e00f90a88093003400b85e300ba41f48a3912b21ee28c4017403d80023e9201cc6310046028489140378aa64502019c547018900be0b8801700563eac03880448057003400b81652255007e0068099023100666dd82c901323e3c0008f3a801b00ac017801f002a0064010800d006e00cc00190871e7a03ac21e804d05920f4429583f3210635840259084806f0054017801f0032003421e89e5127e12ba015c02b000e006400f8015004200348458f930d1e36ea017c0ed003f00e400a8047001a007c43b91db006e00bc00c8021002e454c01e8177036a452c0258987229a453c0308bff00c900f600a8039003e00640fc8173159247b201cc015003e21dc8ed88af116a00dc01786cf0032008400b813f02f205ec0da81af00720acc8a98ebf1d76452c0258987229a453c1048755044a4744358850f069100e600f887723b600640bd81f9002a31ec8c78ac9033100de00f8989001900be00f800d012636ec00a80190042005c01980071f723eac1918fb6804b0f1c06f401f802a0064010800d002e00bc00f85ef006e130c001817d04d20274003893f03661f547db401f802e007c012899300720062012c06b003f00bc006801701d6000c295801f22963da41e891c7000e3ec200fc02f01d614ac001800d002e06fc8e3801f239203f200fc00d005e03ac2958017004a000c0df91c7002a00640108899007209a47d58087058e0a7400f402f802a0064010800d005e00f445b840d002e453c006843d127e2c4c029403d802e00bc8a780150032008447b804b0072199a017c0150032008447b80170d1e454c0179177009600e48b8402f802a0064010868f001a024c1a7903d23f2000c0038f71019e3ee2012c015003200840068017005e1a6c34788f71ac6454c4c1843f004a45da017c02f007a005400c80211a6601247f9800d069e1d748fc8007130e0482024c0171fd600640068015009601347f8403d802a0064010800d002e00f48a98269130e452c0da82430f5a482c375403d801a038401bc09300b100be00a80190042003400b88f71ac6453c4c1843f116e0096012804b0ccd006600a804700aa00ba006c015008e00f402a800d003201f43ce8049015100360068015003201443ce8036801b006400689870f3a00f400a8c631ced003600c801500a200f4509800d0139012600c800d8006003201fc1b5079e18f477e885f0b2222f200cc0150092008401e8019007e04aa00cc049193e005400c831122ad0066024801922b200f400a802122be013c8ad863f013602d2027c015130e015a00cc03d00320b247b28003005500660248019002a008401e803f84e2261c01c91568033005402480210256327c8fc8c7b114e00f48ad8019036a0f3c08d868a803300f40248015004204ac8af915b003240c48ab804b22ba00fc4fa907e807f0f4408440198c6e04e400c803f039a331c1a840498216005201ec017228e005c01e402f802a011c040402b80ce00540178059005600840068049228e452402780732296016c4f08311029d016e00a914b036a123c4db87b712c641f2027c01518f6327c8c791f90e1207aa024c02b002a00840068059009e457c8aa804900af4574191907e80930054010804922bd013e015801500b210f44f2804f100a00ac00a893f00b210f44f2804d0042252c02b805b013a1a6c00080f0809f10f42848989009d016e00a843d13ca008447b850900a6179c43383b10792327c8fc8291096e00fc35981c503f21c040d681f30c6608d40cf4057802a10f402c802b13ca00844c3804b127e014c07d805700023dc202bcc730445014e0c18f6c809300e48ab8967130e331c639915a807324a400a402f802a00ac010800d002e016c017815901ca01b407b811713d20442017c00d00b6005c015801500ce31ec64f918f23f21c247b3402b802a011c528400d802a011c528803900b20034015802f009201fc1304049802a00e402c800d005600bc0288047032201242f988990dda1e743038547018a1c5c25d81610d8a128c55480c305de146c14f864f0c6501263ce8039002a0164028802f11ee03640fc81f3015608d4203801517ca31ec25b918f009238543b84049812a43a201fc2bb24d500be02c8039001a00ac01789870092) (ReplayFast.packedGroup 6 0x5c52a9116801b00040028009003e00347a94025804a055c00f4025802e000400491231a621a3c4c3911e802f001400f8009001b26b402e4001804600ac0038009003e008c006801700760044899802f030a008489c8609205a31cc89a8cc500023d640ab828d004a1c72000c023000200aa013c0011ea5001600f802d000a004488e8019004e003400b81190126041a016c01f004e01540068011055a008c0109133005a44d4318863f12321eec816402f803e008c015800d002202fc899402d801200144c382ca804f001400f80470085001600f80090022005c02e802d004e002c0178563020a1484002402f870e1c5446d4005800a158c01883e6805b387c004402b803e00440069133005a3ea200fc033003e00ac00489ad0089007e0158009003e261c4d6848d005e03ba019c01f001200ac246803301de261c00b802f012601da017c017229e43dc5188011002e45342ff8fab005e188c20a91471192054c2f1875522a500ce01580090022387c0134031838e17c42ff81370ac5009e02281c70be217fc07981c10d3a0b9c139802702d21a1a013c61304e500260048011002e009c01a8031229a452c01990f702de278201ac0270012004400b800d229a3eac8a58203082a04d459b84a9118e2324252818b0f4a451c65c85e30aa61622013c009003f005c006912a8013007c00490830126001c81a401f806e3ec4004c009006a00dc00f802700463e92013c00d007e3e8a00fc05d00120f3c01a80371b063eb400581d68013010401c8035009a002402485e300463f7c00080271a62017c00f403f808e00fc02a404d806a00240268055001a00fc888404d801a011c8884041801201046c18034808300340c291168013002402e4039806a0104004803880931114024403980aa01740068039223d010601a800900aa360c02e804d0082445a026c00d007300840da863d007221da024c24104b101062f181a30d1e09b201ac037006a00440048fb2806b004402e8035223900de01b805d00320124008916b219201042a98005051a3daa020c9b91bee456201bc0190022447400c8035802200340119132803300b41018019082a01243f28037006a0e9c66d88590f7a207c4589109008215d465c8e3704ce11d4199834d060a210c48e8b6f010619a458940358406105435184b3096e031c71b88c711921efc3d2804119720c9401a4037805a080c20a80190fca012464f92ab1bce1c343e087a5096612dc3ab80410aea00d6091834d24a500b600c869b009200b42958035082a00348ea91b902d618c201ac02d00920132016c4a5082a12a41d3885910ea0aac00c841509520e9c34d923d001a44b42f186310bcd00660068035226a105400c84a9074e216443a82ab009e0064261841509520e9c91e803500920034028849f006e15442a983c7217e00b485e4037801a430c01b8555005a156c89f4051806a1bb4006912c809f00d4006804f079e44c2027c415003212a41d3885910ea0aac01a804904d60136006804d0aa644b2026c00d2169006601a84150092006425284a30a5613548e3804f18260132027c41500320e8c01a923d10b221d402884a50a56471c4588049009e17bc1058b890c8e0a2c6b9404f8c1200340c990b5094a004400691cf006e154c06f802d227d006601a8415001a0f44027875300323d7c02986470416001487a4019809e1d4c1e783d1006a105400680190c8e082c02b8f5b000a43ca02bc00d1c3e015402380051ea10066252852b0092231c45891c10b7e01344c380190949013e1e780350092013c46388b12382014c252852b0b7e01346fa801980324672029c8c723820146024800d00a5013e01a8049001a01448e0804f00a742ec252800d0a56154c2df913c809f0f3c1e484150092005c25284a30a56168c2df804f009900660068019217a430c3498551217d006600691cf0aa60062028c3cf006a012400685e7094a128c26a805100a6059c6b240538a5637d475e804c80a3128c26a84a50a56003485d85531d7a44f2027c5ef121e26ea01bc00d0aaa00da026c00d2276154c85c4035882a0124101804f006a01043df88c71c6e15bc410857519720d3419380cd009a1d6a01ac04f082a012424680351c6e231c464923d0f4a0e8c65c83cd064a014a01ac051014e00d2028c333082a01441d183cd00a7029c2b8811e80a3105491e80cc809f080c20a8049074e216491e87bd103e22c40208575197238dc1a680cd0666066c026c90d107a0c12024c04d00921fb2026c099127e178c83f404b852e12e444288328093003441d8011001a0c0c04c9085023232e402e8821247a387410b4019a2821a4c89f4011803200ac00c80170092123407781910022001c049818e8023003400c801700920114895801122a643dc3018fab0c4622641ce914e80930064019c0170409006600c8017001a00ec01990ed0087002c0aa81b1127e0ada019c05d000a00cc0de805c80670f446d9805d14aa002c02e801112363aac3ce80b880330044006817100ba00640119139006644c42f680430c6222bc459811901ce259c89b40438032008c006804307a23d640008fa9127e44b43ce80030fe9010e0068019004600cc89880111b66261c6b240338032008c0068011036a0f3c0268113225a3fa4633826d073247e4318826b117a))) (q (ReplayFast.packedGroup 4 0x2c4c42f88690ada1ecc8ed920b003a1b440bb81970a220b5c35383290095003600080150366008400c801707a210cc01283a3080e100400687fd18f61b440bb86a70652006c51c858f10be0b4c3d98951052e00740728ecd1d9248fc288843b1135006e1e88025074615b463d87fd0da2006c0d980d7032e20343db85b480371a9c0d98085003a1edc3d9880d10be0b340cb83b306a60b4c36f85050b2e007a006c43307a2005400b8019004a0e8c20384010ada11940d991a10f6a463c1d98a0b003a006c16681970a0a165c0688267004e0354207800c804f0004721402583660f4442b885d247a46843da918f23f2179c1d9801d032e1b440bb86a70a0a165c05780d105ae1b7c19484e510da0a5a00cc01707a2005400c872903663b843c38b5b10ae165c3da918f003a0b340cb850b01a20b5c1a986df003f139415e87af111d00660878014802f0f4400b8ee1002e0f4424c92ba802f12541e884911bb5004e000886a8023000403789471ca60512006c00122a9002670480012231001644e8001803e0004006800502e2017400980050002007c008817100ba005c88e4005803e01540068001000a002400885e3135a447488b8017803210347d288c3004d003600f8009000200140068e1b0022447400c803c801b000400f800d004a) (q (ReplayFast.packedGroup 3 0x11c0078b8114a21d6400380b321f900460008013001e003400280150022008403e80e506b205641cd8a2d130e01ea008c0170025003e000800f00320034002807d002a00840ac839b00da28b403d400f8002005400c81b300420034002801b001e215c42e923d231e47e42f382cd032e05dc0ac80e5073608d415681f922c607c44f480cb22c1003e0008015003200840068005001e011c00d801d02b203941cd916324a21b648d49161079212a40088162803b01f400c401b8002005400c8021022a01f200cc00d000a005402380f8802f005402380c8801b005402380550032005c1e88015036600344f28bd1041a) (ReplayFast.packedGroup 2 0x8023000500060048005000201ba002c00b000d000e00280010cca000c003c00110090016009800f00221f6c0028097000e0162002c015002e0084002800f1f721e4c7d940058002005c00a8021001a00140ac807c802f005c00a8047001e294400380291f41005e0068005002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41210 : (runProg 6 (evenMask 217) (s41210,get4 s41210 0) p41210).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 24] [63] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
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
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  intro h9 h25 h34 h50 h51 h53 h55 h66 h75 h89 h98 h117 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s41210 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3495,(R Z7175 u75 75),(R u66 (R u65 Z62 65) 66)⟩,⟨Z1102,Z5007,Z1102,Z1102⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5538,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u113 Z2615 113),Z6160,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z377,Z3708,(R (R (R Z7346 u25 25) u75 75) u89 89),Z377⟩,⟨(R u96 Z1241 96),Z5147,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2070 112),Z5680,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2879,Z6396,Z2879,Z2879⟩⟩,⟨⟨Z634,Z3864,(R (R Z7519 u25 25) u89 89),Z634⟩,⟨Z1482,Z5275,Z1482,Z1482⟩,⟨(R Z2241 u75 75),Z5792,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3052,Z6644,Z3052,Z3052⟩⟩,⟨⟨Z922,Z4864,Z7781,Z922⟩,⟨(R u96 Z1644 96),Z5389,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2385 112),Z5970,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3253,(R (R Z6890 u25 25) u89 89),Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R u66 Z180 66),Z3524,Z7202,(R u66 Z180 66)⟩,⟨Z1134,Z5041,Z1134,Z1134⟩,⟨Z1960,Z5562,Z1960,Z1960⟩,⟨Z2670,Z6216,Z2670,Z2670⟩⟩,⟨⟨(R u9 Z460 9),Z3761,Z7404,(R u9 Z460 9)⟩,⟨(R Z1354 u89 89),Z5175,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R (R Z2130 u97 97) u121 121),Z5707,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2950,Z6448,Z2950,Z2950⟩⟩,⟨⟨Z680,Z3883,(R (R Z7586 u25 25) u89 89),Z680⟩,⟨(R u32 Z1520 32),Z5298,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2279 112),Z5823,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3103,Z6719,Z3103,Z3103⟩⟩,⟨⟨Z980,Z4899,Z980,Z980⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),Z5411,(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨(R u48 Z2411 48),Z6022,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3322,(R (R Z6948 u25 25) u89 89),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3594,Z7259,(R (R Z272 u2 2) u5 5)⟩,⟨(R u55 Z1164 55),Z5066,(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨(R u55 Z1991 55),Z5581,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6264 u75 75),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z504,Z3810,(R (R Z7435 u25 25) u89 89),Z504⟩,⟨Z1395,Z5211,Z1395,Z1395⟩,⟨Z2169,Z5745,Z2169,Z2169⟩,⟨Z2991,(R (R Z6500 u25 25) u89 89),Z2991,Z2991⟩⟩,⟨⟨Z736,Z4754,Z7666,Z736⟩,⟨(R u96 Z1558 96),Z5332,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2329,Z5847,Z2329,Z2329⟩,⟨(R Z3131 u53 53),(R (R Z6782 u25 25) u89 89),(R Z3131 u53 53),(R Z3131 u53 53)⟩⟩,⟨⟨Z1016,Z4923,Z1016,Z1016⟩,⟨(R (R Z1813 u67 67) u97 97),Z5460,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u48 Z2465 48),(R (R Z6058 u25 25) u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3380,(R (R Z7042 u25 25) u89 89),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z320,Z3644,(R Z7308 u75 75),Z320⟩,⟨(R Z1200 u119 119),Z5105,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R Z2029 u119 119),Z5628,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R Z2784 u117 117),Z6320,(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨Z591,Z3831,Z7477,Z591⟩,⟨(R u32 Z1430 32),Z5248,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2209,Z5770,Z2209,Z2209⟩,⟨Z3018,Z6572,Z3018,Z3018⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4785,(R (R Z7712 u25 25) u89 89),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1600 96),Z5362,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2346,Z5870,Z2346,Z2346⟩,⟨Z3189,Z6827,Z3189,Z3189⟩⟩,⟨⟨Z1040,Z4970,Z1040,Z1040⟩,⟨Z1854,Z5503,Z1854,Z1854⟩,⟨(R u112 Z2484 112),Z6116,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3437,Z7098,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3501,(R Z7180 u75 75),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1113,Z5017,Z1113,Z1113⟩,⟨(R u34 Z1925 34),Z5543,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨Z2628,(R Z6172 u75 75),Z2628,Z2628⟩⟩,⟨⟨Z386,Z3716,(R (R (R Z7351 u25 25) u75 75) u89 89),Z386⟩,⟨(R u96 Z1247 96),Z5153,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2076 112),Z5685,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2891 u119 119),Z6404,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z654,Z3870,Z7532,Z654⟩,⟨Z1501,Z5283,Z1501,Z1501⟩,⟨(R u48 Z2248 48),Z5801,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3075,Z6662,Z3075,Z3075⟩⟩,⟨⟨(R u66 Z926 66),Z4874,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨(R u96 Z1648 96),Z5394,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2389 112),Z5984,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R Z3261 u119 119),Z6908,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨Z185,Z3533,Z7221,Z185⟩,⟨Z1142,Z5049,Z1142,Z1142⟩,⟨(R Z1972 u98 98),Z5566,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2674,(R Z6238 u75 75),Z2674,Z2674⟩⟩,⟨⟨(R u9 Z469 9),Z3765,(R (R Z7412 u25 25) u89 89),(R u9 Z469 9)⟩,⟨(R Z1358 u89 89),Z5183,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2136,Z5714,Z2136,Z2136⟩,⟨Z2958,Z6460,Z2958,Z2958⟩⟩,⟨⟨Z702,Z4734,Z7612,Z702⟩,⟨(R u32 Z1530 32),Z5303,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2287 112),Z5827,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3108,Z6742,Z3108,Z3108⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z4904,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1765,Z5415,Z1765,Z1765⟩,⟨(R u112 Z2431 112),Z6030,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3333,(R (R Z6971 u25 25) u89 89),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z287,Z3615,Z7264,Z287⟩,⟨Z1175,Z5072,Z1175,Z1175⟩,⟨Z2004,Z5585,Z2004,Z2004⟩,⟨Z2771,(R Z6276 u75 75),Z2771,Z2771⟩⟩,⟨⟨(R u9 Z515 9),Z3817,(R (R Z7439 u25 25) u89 89),(R u9 Z515 9)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5221,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R Z2183 u98 98),Z5750,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z2995 u121 121),(R (R Z6505 u25 25) u89 89),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z740,Z4762,(R (R Z7698 u25 25) u89 89),Z740⟩,⟨Z1572,Z5337,Z1572,Z1572⟩,⟨Z2333,Z5852,Z2333,Z2333⟩,⟨(R (R Z3152 u117 117) u121 121),Z6791,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z1021,Z4931,Z1021,Z1021⟩,⟨Z1818,Z5469,Z1818,Z1818⟩,⟨(R u112 Z2472 112),Z6072,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3388,(R Z7056 u75 75),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3651,(R (R (R Z7321 u25 25) u75 75) u89 89),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1210 32),Z5111,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2038 48),Z5647,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u55 Z2797 55),Z6340,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨(R Z614 u75 75),Z3847,Z7486,(R Z614 u75 75)⟩,⟨(R u96 Z1444 96),Z5253,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2217,Z5775,Z2217,Z2217⟩,⟨(R Z3025 u51 51),Z6592,(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4816,(R (R Z7717 u25 25) u89 89),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1604 96),Z5369,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2351 48),Z5879,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3206,(R (R Z6833 u25 25) u89 89),Z3206,Z3206⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4975,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R Z1867 u98 98),Z5514,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u113 Z2506 113),Z6124,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3454,(R (R Z7107 u25 25) u89 89),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3509,(R Z7186 u75 75),Z158⟩,⟨Z1122,Z5028,Z1122,Z1122⟩,⟨Z1932,Z5549,Z1932,Z1932⟩,⟨Z2648,(R (R Z6190 u25 25) u89 89),Z2648,Z2648⟩⟩,⟨⟨Z405,Z3733,(R Z7370 u75 75),Z405⟩,⟨Z1327,Z5164,Z1327,Z1327⟩,⟨(R u9 Z2087 9),Z5691,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R u49 Z2901 49),Z6416,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z667 u73 73),Z3875,(R (R Z7567 u25 25) u89 89),(R Z667 u73 73)⟩,⟨Z1508,Z5288,Z1508,Z1508⟩,⟨(R u48 Z2255 48),Z5811,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3081,Z6680,Z3081,Z3081⟩⟩,⟨⟨Z936,Z4879,Z936,Z936⟩,⟨(R u96 Z1652 96),Z5399,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2403 48),Z5996,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6920 u75 75),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z247,Z3566,(R (R Z7240 u25 25) u89 89),Z247⟩,⟨Z1146,Z5056,Z1146,Z1146⟩,⟨(R Z1976 u98 98),Z5571,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2678,(R Z6246 u75 75),Z2678,Z2678⟩⟩,⟨⟨(R u66 Z496 66),Z3773,Z7421,(R u66 Z496 66)⟩,⟨Z1369,Z5188,Z1369,Z1369⟩,⟨(R u34 Z2151 34),Z5723,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R Z2968 u50 50),Z6472,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z706,Z4743,(R (R Z7637 u25 25) u89 89),Z706⟩,⟨(R u32 Z1534 32),Z5308,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2313,Z5834,Z2313,Z2313⟩,⟨Z3115,(R (R Z6753 u25 25) u89 89),Z3115,Z3115⟩⟩,⟨⟨Z991,Z4912,Z991,Z991⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5423,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2435 112),Z6042,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3341,(R (R Z6986 u25 25) u89 89),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u66 Z291 66),Z3619,(R Z7294 u75 75),(R u66 Z291 66)⟩,⟨Z1186,Z5078,Z1186,Z1186⟩,⟨Z2016,Z5597,Z2016,Z2016⟩,⟨Z2776,Z6294,Z2776,Z2776⟩⟩,⟨⟨Z522,Z3822,Z7454,Z522⟩,⟨Z1413,Z5228,Z1413,Z1413⟩,⟨(R Z2187 u98 98),Z5760,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3000,(R (R Z6509 u25 25) u89 89),Z3000,Z3000⟩⟩,⟨⟨Z749,Z4768,(R (R Z7703 u25 25) u89 89),Z749⟩,⟨(R u32 Z1576 32),Z5345,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2338,Z5861,Z2338,Z2338⟩,⟨(R (R Z3157 u117 117) u121 121),Z6806,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z1025,Z4938,Z1025,Z1025⟩,⟨(R u34 Z1822 34),Z5478,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u112 Z2476 112),Z6084,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3394,(R Z7062 u75 75),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3661,(R Z7331 u75 75),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1218 32),Z5130,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2047 48),Z5652,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),Z6356,(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩⟩,⟨⟨(R u9 Z619 9),Z3854,(R (R Z7501 u25 25) u89 89),(R u9 Z619 9)⟩,⟨(R u96 Z1452 96),Z5264,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2227,Z5779,Z2227,Z2227⟩,⟨Z3033,Z6608,Z3033,Z3033⟩⟩,⟨⟨Z883,Z4824,(R (R Z7722 u25 25) u89 89),Z883⟩,⟨(R u96 Z1608 96),Z5374,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2361 48),Z5954,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3211,(R (R Z6838 u25 25) u89 89),Z3211,Z3211⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z4984,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1871,Z5526,Z1871,Z1871⟩,⟨(R u113 Z2552 113),(R (R Z6128 u25 25) u89 89),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3460,(R (R Z7122 u25 25) u89 89),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3515,Z7196,(R (R Z162 u2 2) u3 3)⟩,⟨Z1128,Z5035,Z1128,Z1128⟩,⟨Z1953,Z5557,Z1953,Z1953⟩,⟨Z2659,Z6204,Z2659,Z2659⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z3756,(R Z7386 u75 75),(R u9 (R u1 Z417 1) 9)⟩,⟨Z1333,Z5170,Z1333,Z1333⟩,⟨(R u9 Z2099 9),Z5702,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨(R Z2916 u25 25),Z6428,(R Z2916 u25 25),(R Z2916 u25 25)⟩⟩,⟨⟨Z676,Z3879,(R (R Z7581 u25 25) u89 89),Z676⟩,⟨(R Z1515 u89 89),Z5292,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2269 112),Z5815,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3093,Z6708,Z3093,Z3093⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4883,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1656 96),Z5406,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2407 48),Z6008,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6927 u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z267,Z3577,(R (R Z7245 u25 25) u89 89),Z267⟩,⟨(R u55 Z1152 55),Z5062,(R u55 Z1152 55),(R u55 Z1152 55)⟩,⟨Z1984,Z5576,Z1984,Z1984⟩,⟨Z2748,(R (R (R Z6251 u25 25) u75 75) u89 89),Z2748,Z2748⟩⟩,⟨⟨(R u66 Z500 66),Z3795,Z7428,(R u66 Z500 66)⟩,⟨Z1380,Z5200,Z1380,Z1380⟩,⟨Z2159,Z5733,Z2159,Z2159⟩,⟨Z2985,Z6492,Z2985,Z2985⟩⟩,⟨⟨Z721,Z4749,(R (R Z7642 u25 25) u89 89),Z721⟩,⟨(R u96 Z1548 96),Z5328,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2320,Z5839,Z2320,Z2320⟩,⟨Z3124,(R Z6764 u75 75),Z3124,Z3124⟩⟩,⟨⟨Z999,Z4916,Z999,Z999⟩,⟨Z1797,Z5436,Z1797,Z1797⟩,⟨(R u48 Z2457 48),Z6052,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3359,(R (R Z6991 u25 25) u89 89),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z300,Z3635,(R Z7301 u75 75),Z300⟩,⟨(R Z1196 u119 119),Z5083,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z2025,Z5614,Z2025,Z2025⟩,⟨Z2780,(R (R Z6306 u25 25) u89 89),Z2780,Z2780⟩⟩,⟨⟨Z531,Z3827,Z7460,Z531⟩,⟨(R u32 Z1420 32),Z5234,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2203,Z5766,Z2203,Z2203⟩,⟨Z3009,(R (R Z6524 u25 25) u89 89),Z3009,Z3009⟩⟩,⟨⟨(R Z773 u75 75),Z4777,(R (R Z7707 u25 25) u89 89),(R Z773 u75 75)⟩,⟨(R u32 Z1580 32),Z5357,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2342,Z5865,Z2342,Z2342⟩,⟨Z3179,(R (R Z6818 u25 25) u89 89),Z3179,Z3179⟩⟩,⟨⟨Z1036,Z4946,Z1036,Z1036⟩,⟨Z1850,Z5486,Z1850,Z1850⟩,⟨(R u112 Z2480 112),Z6100,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3432,(R (R Z7084 u25 25) u89 89),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z3670,(R Z7336 u75 75),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1232 96),Z5136,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2061 112),Z5669,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u55 Z2844 55),Z6378,(R u55 Z2844 55),(R u55 Z2844 55)⟩⟩,⟨⟨(R u9 Z625 9),Z3860,(R (R Z7514 u25 25) u89 89),(R u9 Z625 9)⟩,⟨Z1466,Z5270,Z1466,Z1466⟩,⟨(R Z2237 u75 75),Z5786,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R Z3047 u121 121),Z6624,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4860,(R (R Z7730 u25 25) u89 89),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1638 32),Z5380,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2375 112),Z5962,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u55 Z3229 55),Z6863,(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨Z1095,Z4996,Z1095,Z1095⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5533,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R Z2574 u98 98),Z6140,(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3467,(R (R Z7127 u25 25) u89 89),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3496,(R Z7176 u75 75),(R u66 (R u65 Z63 65) 66)⟩,⟨Z1105,Z5013,Z1105,Z1105⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5539,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u113 Z2616 113),Z6164,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z378,Z3710,(R (R (R Z7347 u25 25) u75 75) u89 89),Z378⟩,⟨(R u96 Z1242 96),Z5149,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2071 112),Z5681,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2887 u119 119),Z6398,(R Z2887 u119 119),(R Z2887 u119 119)⟩⟩,⟨⟨(R u9 Z637 9),Z3866,(R (R Z7520 u25 25) u89 89),(R u9 Z637 9)⟩,⟨Z1486,Z5277,Z1486,Z1486⟩,⟨Z2242,Z5793,Z2242,Z2242⟩,⟨Z3054,Z6648,Z3054,Z3054⟩⟩,⟨⟨(R u66 Z923 66),Z4865,(R u66 Z923 66),(R u66 Z923 66)⟩,⟨(R u96 Z1645 96),Z5390,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2386 112),Z5974,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R Z3258 u119 119),Z6892,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩,⟨⟨⟨(R u66 Z181 66),Z3525,(R (R Z7204 u25 25) u89 89),(R u66 Z181 66)⟩,⟨Z1137,Z5043,Z1137,Z1137⟩,⟨Z1966,Z5563,Z1966,Z1966⟩,⟨Z2671,Z6224,Z2671,Z2671⟩⟩,⟨⟨(R u9 Z463 9),Z3762,Z7405,(R u9 Z463 9)⟩,⟨(R Z1355 u89 89),Z5177,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z5709,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z2952,(R (R Z6450 u25 25) u89 89),Z2952,Z2952⟩⟩,⟨⟨Z694,Z3885,(R (R Z7587 u25 25) u89 89),Z694⟩,⟨(R u32 Z1521 32),Z5299,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2280 112),Z5824,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3104,(R (R Z6720 u25 25) u89 89),Z3104,Z3104⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4900,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z5412,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2428 112),Z6024,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3326,Z6959,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u66 Z284 66),Z3595,Z7260,(R u66 Z284 66)⟩,⟨(R u55 Z1167 55),Z5067,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u55 Z1993 55),Z5582,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6267 u75 75),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R u66 Z505 66),Z3811,(R (R Z7436 u25 25) u89 89),(R u66 Z505 66)⟩,⟨Z1404,Z5213,Z1404,Z1404⟩,⟨Z2172,Z5746,Z2172,Z2172⟩,⟨Z2992,(R (R Z6502 u25 25) u89 89),Z2992,Z2992⟩⟩,⟨⟨Z737,Z4758,Z7675,Z737⟩,⟨(R u96 Z1559 96),Z5333,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2330,Z5848,Z2330,Z2330⟩,⟨Z3135,Z6784,Z3135,Z3135⟩⟩,⟨⟨Z1017,Z4924,Z1017,Z1017⟩,⟨(R (R Z1814 u67 67) u97 97),Z5462,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u48 Z2468 48),(R (R Z6059 u25 25) u89 89),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3382,Z7045,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3645,(R (R (R Z7309 u25 25) u75 75) u89 89),(R (R Z321 u3 3) u5 5)⟩,⟨Z1201,Z5107,Z1201,Z1201⟩,⟨Z2030,Z5634,Z2030,Z2030⟩,⟨(R Z2785 u117 117),Z6322,(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨Z611,Z3832,Z7478,Z611⟩,⟨(R u32 Z1431 32),Z5249,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2211,Z5771,Z2211,Z2211⟩,⟨(R Z3020 u51 51),Z6576,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4789,(R (R Z7713 u25 25) u89 89),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1601 96),Z5363,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2347,Z5871,Z2347,Z2347⟩,⟨Z3191,(R (R Z6830 u25 25) u89 89),Z3191,Z3191⟩⟩,⟨⟨Z1041,Z4971,Z1041,Z1041⟩,⟨Z1863,Z5504,Z1863,Z1863⟩,⟨(R u112 Z2485 112),Z6118,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3439,Z7099,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3503,(R Z7181 u75 75),(R u66 (R u65 Z69 65) 66)⟩,⟨Z1114,Z5019,Z1114,Z1114⟩,⟨(R u34 Z1929 34),Z5544,(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨Z2645,Z6186,Z2645,Z2645⟩⟩,⟨⟨Z400,Z3719,(R (R (R Z7352 u25 25) u75 75) u89 89),Z400⟩,⟨Z1307,Z5155,Z1307,Z1307⟩,⟨Z2079,Z5686,Z2079,Z2079⟩,⟨Z2892,(R (R Z6405 u25 25) u89 89),Z2892,Z2892⟩⟩,⟨⟨Z660,Z3871,Z7533,Z660⟩,⟨Z1502,Z5285,Z1502,Z1502⟩,⟨(R u48 Z2249 48),Z5803,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3077,Z6664,Z3077,Z3077⟩⟩,⟨⟨Z927,Z4875,Z927,Z927⟩,⟨(R u96 Z1649 96),Z5395,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2390 112),(R (R Z5985 u25 25) u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R Z3262 u119 119),Z6916,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨Z186,Z3540,Z7226,Z186⟩,⟨Z1143,Z5052,Z1143,Z1143⟩,⟨(R Z1973 u98 98),Z5568,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2675,(R Z6240 u75 75),Z2675,Z2675⟩⟩,⟨⟨Z471,Z3767,Z7414,Z471⟩,⟨Z1359,Z5184,Z1359,Z1359⟩,⟨(R u34 Z2144 34),Z5716,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2959,Z6462,Z2959,Z2959⟩⟩,⟨⟨Z703,Z4737,(R (R Z7634 u25 25) u89 89),Z703⟩,⟨(R u32 Z1531 32),Z5304,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2295,Z5828,Z2295,Z2295⟩,⟨Z3109,(R Z6748 u75 75),Z3109,Z3109⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z4907,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1770,Z5416,Z1770,Z1770⟩,⟨(R u112 Z2432 112),Z6032,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3335,(R (R Z6983 u25 25) u89 89),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z288,Z3616,Z7265,Z288⟩,⟨Z1177,Z5074,Z1177,Z1177⟩,⟨Z2007,Z5586,Z2007,Z2007⟩,⟨Z2773,(R Z6284 u75 75),Z2773,Z2773⟩⟩,⟨⟨(R u9 Z516 9),Z3818,(R (R Z7441 u25 25) u89 89),(R u9 Z516 9)⟩,⟨(R (R Z1410 u75 75) u89 89),Z5225,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R Z2184 u98 98),Z5751,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R Z2996 u121 121),(R (R Z6506 u25 25) u89 89),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z742,Z4764,(R (R Z7699 u25 25) u89 89),Z742⟩,⟨(R u32 Z1573 32),Z5338,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2335,Z5857,Z2335,Z2335⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R Z6795 u25 25) u89 89),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z1022,Z4932,Z1022,Z1022⟩,⟨(R u34 Z1819 34),Z5472,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u112 Z2473 112),Z6074,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3390,(R (R (R Z7057 u25 25) u75 75) u89 89),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z335,Z3656,(R Z7323 u75 75),Z335⟩,⟨(R u32 Z1212 32),Z5113,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2039 48),Z5648,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u55 Z2807 55),Z6344,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨(R Z616 u75 75),Z3849,Z7488,(R Z616 u75 75)⟩,⟨(R u96 Z1445 96),Z5256,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2218,Z5776,Z2218,Z2218⟩,⟨Z3030,Z6596,Z3030,Z3030⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4818,(R (R Z7718 u25 25) u89 89),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1605 96),Z5370,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2352 48),Z5930,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3207,(R (R Z6834 u25 25) u89 89),Z3207,Z3207⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4977,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R Z1868 u98 98),Z5520,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),(R (R Z6125 u25 25) u89 89),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121)⟩,⟨Z3455,(R (R Z7119 u25 25) u89 89),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3510,(R Z7187 u75 75),Z159⟩,⟨Z1124,Z5029,Z1124,Z1124⟩,⟨Z1934,Z5550,Z1934,Z1934⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6191 u25 25) u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z3738,(R Z7371 u75 75),(R u9 (R u1 Z408 1) 9)⟩,⟨(R Z1328 u25 25),Z5165,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u9 Z2090 9),Z5692,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R u49 Z2904 49),Z6418,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z3876,Z7576,(R (R Z669 u69 69) u73 73)⟩,⟨Z1512,Z5289,Z1512,Z1512⟩,⟨(R u48 Z2259 48),Z5812,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3082,Z6684,Z3082,Z3082⟩⟩,⟨⟨Z941,Z4880,Z941,Z941⟩,⟨(R u96 Z1653 96),Z5402,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2404 48),Z6000,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z6921 u25 25) u75 75) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z261,Z3569,(R (R Z7241 u25 25) u89 89),Z261⟩,⟨Z1147,Z5058,Z1147,Z1147⟩,⟨Z1977,Z5573,Z1977,Z1977⟩,⟨Z2679,(R Z6248 u75 75),Z2679,Z2679⟩⟩,⟨⟨Z497,Z3774,Z7422,Z497⟩,⟨Z1377,Z5189,Z1377,Z1377⟩,⟨(R u34 Z2153 34),Z5728,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R Z2970 u50 50),Z6476,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z716,Z4744,(R (R Z7638 u25 25) u89 89),Z716⟩,⟨(R u32 Z1535 32),Z5309,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2315,Z5835,Z2315,Z2315⟩,⟨Z3117,Z6755,Z3117,Z3117⟩⟩,⟨⟨Z992,Z4913,Z992,Z992⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5427,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2436 112),Z6046,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3351,(R (R Z6987 u25 25) u89 89),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u66 Z292 66),Z3620,(R Z7295 u75 75),(R u66 Z292 66)⟩,⟨Z1188,Z5080,Z1188,Z1188⟩,⟨Z2018,Z5603,Z2018,Z2018⟩,⟨Z2777,Z6296,Z2777,Z2777⟩⟩,⟨⟨(R u9 Z524 9),Z3823,Z7455,(R u9 Z524 9)⟩,⟨(R u32 Z1414 32),Z5230,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2188 u98 98),Z5761,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3002,(R (R Z6510 u25 25) u89 89),Z3002,Z3002⟩⟩,⟨⟨Z764,Z4769,(R (R Z7704 u25 25) u89 89),Z764⟩,⟨(R u32 Z1577 32),Z5353,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2339,Z5862,Z2339,Z2339⟩,⟨Z3158,(R (R Z6807 u25 25) u89 89),Z3158,Z3158⟩⟩,⟨⟨Z1028,Z4939,Z1028,Z1028⟩,⟨Z1828,Z5479,Z1828,Z1828⟩,⟨(R u112 Z2477 112),Z6092,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3395,(R (R Z7071 u25 25) u89 89),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3663,(R (R (R Z7332 u25 25) u75 75) u89 89),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1219 32),Z5131,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2048 48),Z5658,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2840,(R (R Z6360 u25 25) u89 89),Z2840,Z2840⟩⟩,⟨⟨Z621,Z3855,Z7506,Z621⟩,⟨(R u96 Z1456 96),Z5266,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2229,Z5783,Z2229,Z2229⟩,⟨Z3035,Z6612,Z3035,Z3035⟩⟩,⟨⟨Z894,Z4828,(R (R Z7724 u25 25) u89 89),Z894⟩,⟨(R u32 Z1628 32),Z5376,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2362 48),Z5956,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u55 Z3222 55),Z6850,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z4985,(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5529,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2553 113),Z6134,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3462,(R (R Z7123 u25 25) u89 89),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3517,Z7199,(R (R Z164 u2 2) u3 3)⟩,⟨Z1129,Z5036,Z1129,Z1129⟩,⟨Z1954,Z5558,Z1954,Z1954⟩,⟨Z2662,Z6208,Z2662,Z2662⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z3758,(R Z7390 u75 75),(R u9 (R u1 Z421 1) 9)⟩,⟨Z1348,Z5172,Z1348,Z1348⟩,⟨(R u9 Z2102 9),Z5703,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z2946,Z6432,Z2946,Z2946⟩⟩,⟨⟨Z677,Z3880,(R (R Z7582 u25 25) u89 89),Z677⟩,⟨Z1516,Z5293,Z1516,Z1516⟩,⟨(R u112 Z2273 112),Z5816,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3094,Z6710,Z3094,Z3094⟩⟩,⟨⟨Z967,Z4885,Z967,Z967⟩,⟨(R u96 Z1657 96),Z5407,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2408 48),Z6012,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z6935 u25 25) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3579,(R (R Z7246 u25 25) u89 89),(R (R Z268 u2 2) u5 5)⟩,⟨Z1159,Z5063,Z1159,Z1159⟩,⟨Z1988,Z5577,Z1988,Z1988⟩,⟨Z2749,(R (R (R Z6252 u25 25) u75 75) u89 89),Z2749,Z2749⟩⟩,⟨⟨Z501,Z3797,Z7431,Z501⟩,⟨(R Z1381 u25 25),Z5202,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2165,Z5742,Z2165,Z2165⟩,⟨Z2988,(R (R Z6497 u25 25) u89 89),Z2988,Z2988⟩⟩,⟨⟨Z723,Z4750,Z7661,Z723⟩,⟨(R u96 Z1549 96),Z5329,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2326,Z5841,Z2326,Z2326⟩,⟨(R Z3126 u53 53),(R Z6766 u75 75),(R Z3126 u53 53),(R Z3126 u53 53)⟩⟩,⟨⟨Z1005,Z4919,Z1005,Z1005⟩,⟨Z1799,Z5453,Z1799,Z1799⟩,⟨(R u48 Z2458 48),Z6054,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3372,(R Z7037 u75 75),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z308,Z3639,(R Z7304 u75 75),Z308⟩,⟨(R Z1197 u119 119),Z5086,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨(R Z2026 u119 119),Z5616,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R Z2781 u117 117),(R (R Z6307 u25 25) u89 89),(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨Z567,Z3828,Z7468,Z567⟩,⟨(R u32 Z1424 32),Z5235,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2204,Z5767,Z2204,Z2204⟩,⟨Z3011,(R (R Z6528 u25 25) u89 89),Z3011,Z3011⟩⟩,⟨⟨Z774,Z4778,(R (R Z7709 u25 25) u89 89),Z774⟩,⟨(R u32 Z1581 32),Z5359,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2343,Z5866,Z2343,Z2343⟩,⟨Z3181,Z6823,Z3181,Z3181⟩⟩,⟨⟨Z1037,Z4950,Z1037,Z1037⟩,⟨Z1851,Z5487,Z1851,Z1851⟩,⟨(R u112 Z2481 112),Z6104,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3433,Z7093,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z353,Z3672,(R Z7337 u75 75),Z353⟩,⟨(R u96 Z1235 96),Z5137,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2064 112),Z5671,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u55 Z2847 55),Z6380,(R u55 Z2847 55),(R u55 Z2847 55)⟩⟩,⟨⟨Z628,Z3861,(R (R Z7515 u25 25) u89 89),Z628⟩,⟨Z1474,Z5271,Z1474,Z1474⟩,⟨(R Z2238 u75 75),Z5787,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R Z3048 u121 121),Z6628,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4861,(R (R Z7731 u25 25) u89 89),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1640 32),Z5381,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2376 112),Z5964,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3234,Z6884,Z3234,Z3234⟩⟩,⟨⟨Z1096,Z4998,Z1096,Z1096⟩,⟨Z1899,Z5534,Z1899,Z1899⟩,⟨(R u113 Z2603 113),Z6144,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3488,Z7143,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3498,(R (R (R Z7177 u25 25) u75 75) u89 89),(R u66 (R u65 Z64 65) 66)⟩,⟨Z1107,Z5014,Z1107,Z1107⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5540,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u113 Z2617 113),Z6168,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z379,Z3713,(R (R (R Z7348 u25 25) u75 75) u89 89),Z379⟩,⟨(R u96 Z1244 96),Z5150,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2073 112),Z5683,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2888 u119 119),Z6400,(R Z2888 u119 119),(R Z2888 u119 119)⟩⟩,⟨⟨Z647,Z3868,(R (R Z7521 u25 25) u89 89),Z647⟩,⟨(R Z1489 u25 25),Z5279,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2243 48),Z5794,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3055,Z6652,Z3055,Z3055⟩⟩,⟨⟨Z924,Z4866,Z924,Z924⟩,⟨(R u96 Z1646 96),Z5391,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2387 112),Z5980,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R Z3259 u119 119),Z6893,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3528,Z7209,(R u66 Z182 66)⟩,⟨Z1140,Z5045,Z1140,Z1140⟩,⟨Z1970,Z5564,Z1970,Z1970⟩,⟨Z2672,Z6228,Z2672,Z2672⟩⟩,⟨⟨(R u9 Z465 9),Z3763,Z7406,(R u9 Z465 9)⟩,⟨(R Z1356 u89 89),Z5179,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z5712,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z2953,(R (R Z6452 u25 25) u89 89),Z2953,Z2953⟩⟩,⟨⟨Z695,Z3886,Z7598,Z695⟩,⟨(R u32 Z1522 32),Z5301,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2281 112),Z5825,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3105,Z6735,Z3105,Z3105⟩⟩,⟨⟨(R Z984 u81 81),Z4902,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z5413,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2429 112),Z6026,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3328,(R (R Z6960 u25 25) u89 89),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u66 Z285 66),Z3613,Z7262,(R u66 Z285 66)⟩,⟨(R u55 Z1168 55),Z5068,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u55 Z1996 55),Z5583,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6270 u75 75),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R Z508 u73 73),Z3813,(R (R Z7437 u25 25) u89 89),(R Z508 u73 73)⟩,⟨(R (R Z1407 u75 75) u89 89),Z5217,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2178,Z5747,Z2178,Z2178⟩,⟨(R Z2993 u121 121),(R (R Z6503 u25 25) u89 89),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z738,Z4760,Z7680,Z738⟩,⟨(R u96 Z1560 96),Z5334,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2331,Z5849,Z2331,Z2331⟩,⟨Z3141,Z6787,Z3141,Z3141⟩⟩,⟨⟨Z1018,Z4928,Z1018,Z1018⟩,⟨(R (R Z1815 u67 67) u97 97),Z5463,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u48 Z2469 48),Z6066,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3384,(R Z7053 u75 75),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3647,(R Z7313 u75 75),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1206 32),Z5108,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2032 48),Z5635,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u55 Z2795 55),Z6328,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨(R Z612 u75 75),Z3839,Z7481,(R Z612 u75 75)⟩,⟨(R u32 Z1432 32),Z5250,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2212,Z5772,Z2212,Z2212⟩,⟨(R Z3021 u51 51),Z6580,(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4804,(R (R Z7715 u25 25) u89 89),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1602 96),Z5365,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2349 48),Z5872,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3192,(R (R Z6831 u25 25) u89 89),Z3192,Z3192⟩⟩,⟨⟨Z1042,Z4972,Z1042,Z1042⟩,⟨(R Z1865 u98 98),Z5505,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u112 Z2487 112),Z6120,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3451,Z7100,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u66 Z87 66) u98 98),Z3505,(R Z7182 u75 75),(R (R u66 Z87 66) u98 98)⟩,⟨Z1119,Z5020,Z1119,Z1119⟩,⟨(R u34 Z1930 34),Z5547,(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨Z2646,Z6188,Z2646,Z2646⟩⟩,⟨⟨Z403,Z3722,(R Z7363 u75 75),Z403⟩,⟨Z1322,Z5156,Z1322,Z1322⟩,⟨Z2083,Z5687,Z2083,Z2083⟩,⟨(R u49 Z2895 49),(R (R Z6407 u25 25) u89 89),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3873,Z7536,(R (R Z665 u69 69) u73 73)⟩,⟨Z1506,Z5286,Z1506,Z1506⟩,⟨(R u48 Z2253 48),Z5805,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3078,Z6668,Z3078,Z3078⟩⟩,⟨⟨(R u66 Z928 66),Z4876,(R u66 Z928 66),(R u66 Z928 66)⟩,⟨(R u96 Z1650 96),Z5396,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2401,(R (R Z5986 u25 25) u89 89),Z2401,Z2401⟩,⟨Z3264,(R Z6917 u75 75),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z187,Z3563,(R (R Z7227 u25 25) u89 89),Z187⟩,⟨Z1144,Z5053,Z1144,Z1144⟩,⟨Z1974,Z5569,Z1974,Z1974⟩,⟨Z2676,(R Z6242 u75 75),Z2676,Z2676⟩⟩,⟨⟨Z472,Z3769,Z7416,Z472⟩,⟨Z1360,Z5185,Z1360,Z1360⟩,⟨(R u34 Z2145 34),Z5720,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z2962,Z6464,Z2962,Z2962⟩⟩,⟨⟨Z704,Z4741,(R (R Z7635 u25 25) u89 89),Z704⟩,⟨(R u32 Z1532 32),Z5305,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2309,Z5832,Z2309,Z2309⟩,⟨Z3111,Z6750,Z3111,Z3111⟩⟩,⟨⟨Z989,Z4909,Z989,Z989⟩,⟨(R (R Z1786 u33 33) u51 51),Z5417,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2433 112),Z6036,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3337,(R (R Z6984 u25 25) u89 89),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z289,Z3617,Z7271,Z289⟩,⟨Z1180,Z5075,Z1180,Z1180⟩,⟨Z2010,Z5592,Z2010,Z2010⟩,⟨Z2774,(R Z6288 u75 75),Z2774,Z2774⟩⟩,⟨⟨Z518,Z3820,(R (R Z7442 u25 25) u89 89),Z518⟩,⟨(R Z1411 u75 75),Z5226,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2185,Z5757,Z2185,Z2185⟩,⟨(R Z2997 u121 121),(R (R Z6507 u25 25) u89 89),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z743,Z4766,(R (R Z7700 u25 25) u89 89),Z743⟩,⟨(R u32 Z1574 32),Z5339,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2336,Z5858,Z2336,Z2336⟩,⟨(R Z3154 u121 121),Z6797,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z1023,Z4933,Z1023,Z1023⟩,⟨(R u34 Z1820 34),Z5473,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u112 Z2474 112),Z6076,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3392,(R Z7059 u75 75),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z336,Z3658,(R Z7326 u75 75),Z336⟩,⟨(R u32 Z1215 32),Z5114,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2044 48),Z5649,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),Z6348,(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩⟩,⟨⟨Z617,Z3850,(R (R Z7490 u25 25) u89 89),Z617⟩,⟨(R u96 Z1446 96),Z5257,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2223,Z5777,Z2223,Z2223⟩,⟨Z3031,Z6600,Z3031,Z3031⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4819,(R (R Z7720 u25 25) u89 89),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1606 96),Z5371,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2359 48),Z5934,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3208,(R (R Z6836 u25 25) u89 89),Z3208,Z3208⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4979,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1869,Z5524,Z1869,Z1869⟩,⟨(R u113 Z2549 113),(R (R Z6126 u25 25) u89 89),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3456,(R (R Z7120 u25 25) u89 89),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3512,Z7189,Z160⟩,⟨Z1125,Z5030,Z1125,Z1125⟩,⟨(R u34 Z1943 34),Z5555,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6192 u25 25) u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z3739,(R Z7372 u75 75),(R u9 (R u1 Z411 1) 9)⟩,⟨(R Z1329 u25 25),Z5166,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u9 Z2093 9),Z5694,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R u49 Z2907 49),Z6420,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3877,(R (R Z7579 u25 25) u89 89),(R (R Z670 u69 69) u73 73)⟩,⟨(R Z1513 u89 89),Z5290,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u48 Z2260 48),Z5813,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3086,Z6688,Z3086,Z3086⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4881,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1654 96),Z5404,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2405 48),Z6004,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6923 u75 75),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z262,Z3572,(R (R Z7242 u25 25) u89 89),Z262⟩,⟨Z1148,Z5059,Z1148,Z1148⟩,⟨Z1978,Z5574,Z1978,Z1978⟩,⟨Z2680,(R (R (R Z6249 u25 25) u75 75) u89 89),Z2680,Z2680⟩⟩,⟨⟨Z498,Z3793,(R (R Z7423 u25 25) u89 89),Z498⟩,⟨Z1378,Z5192,Z1378,Z1378⟩,⟨Z2155,Z5729,Z2155,Z2155⟩,⟨(R Z2971 u50 50),Z6484,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z718,Z4745,(R (R Z7640 u25 25) u89 89),Z718⟩,⟨(R u96 Z1546 96),Z5312,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2316,Z5836,Z2316,Z2316⟩,⟨Z3118,Z6758,Z3118,Z3118⟩⟩,⟨⟨Z993,Z4914,Z993,Z993⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5429,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2437 112),Z6048,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3352,(R (R Z6989 u25 25) u89 89),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z293,Z3632,(R (R (R Z7296 u25 25) u75 75) u89 89),Z293⟩,⟨Z1191,Z5081,Z1191,Z1191⟩,⟨Z2021,Z5604,Z2021,Z2021⟩,⟨Z2778,Z6304,Z2778,Z2778⟩⟩,⟨⟨(R u9 Z525 9),Z3824,Z7456,(R u9 Z525 9)⟩,⟨(R u32 Z1418 32),Z5231,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2189,Z5764,Z2189,Z2189⟩,⟨Z3005,(R (R Z6512 u25 25) u89 89),Z3005,Z3005⟩⟩,⟨⟨Z765,Z4774,(R (R Z7705 u25 25) u89 89),Z765⟩,⟨(R u32 Z1578 32),Z5354,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2340,Z5863,Z2340,Z2340⟩,⟨Z3163,Z6809,Z3163,Z3163⟩⟩,⟨⟨Z1031,Z4940,Z1031,Z1031⟩,⟨(R u34 Z1834 34),Z5480,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u112 Z2478 112),Z6096,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3397,Z7073,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z3665,(R Z7334 u75 75),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1221 32),Z5132,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2050 48),Z5666,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u55 Z2841 55),Z6368,(R u55 Z2841 55),(R u55 Z2841 55)⟩⟩,⟨⟨Z622,Z3858,Z7509,Z622⟩,⟨(R u96 Z1457 96),Z5267,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2232,Z5784,Z2232,Z2232⟩,⟨Z3043,Z6620,Z3043,Z3043⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4848,(R (R Z7725 u25 25) u89 89),(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1635 32),Z5378,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2363 48),Z5958,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3223,Z6854,Z3223,Z3223⟩⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z4993,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5530,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2555 113),Z6136,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3463,(R (R Z7125 u25 25) u89 89),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3519,Z7200,(R (R Z165 u2 2) u3 3)⟩,⟨Z1130,Z5038,Z1130,Z1130⟩,⟨Z1958,Z5559,Z1958,Z1958⟩,⟨Z2663,Z6210,Z2663,Z2663⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z3759,(R (R Z7400 u25 25) u89 89),(R u9 (R u1 Z424 1) 9)⟩,⟨Z1349,Z5173,Z1349,Z1349⟩,⟨(R Z2104 u33 33),Z5704,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2947,Z6440,Z2947,Z2947⟩⟩,⟨⟨Z678,Z3881,(R (R Z7583 u25 25) u89 89),Z678⟩,⟨(R Z1517 u89 89),Z5294,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R u112 Z2274 112),Z5817,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3099,Z6712,Z3099,Z3099⟩⟩,⟨⟨Z969,Z4887,Z969,Z969⟩,⟨(R u96 Z1658 96),Z5408,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2409 48),Z6018,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6937,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3589,(R (R Z7247 u25 25) u89 89),(R (R Z269 u2 2) u5 5)⟩,⟨Z1160,Z5064,Z1160,Z1160⟩,⟨(R u55 Z1989 55),Z5579,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z2750,(R Z6260 u75 75),Z2750,Z2750⟩⟩,⟨⟨(R u66 Z502 66),Z3799,Z7432,(R u66 Z502 66)⟩,⟨(R Z1383 u25 25),Z5203,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2166,Z5743,Z2166,Z2166⟩,⟨Z2989,(R (R Z6498 u25 25) u89 89),Z2989,Z2989⟩⟩,⟨⟨Z724,Z4751,Z7664,Z724⟩,⟨(R u96 Z1556 96),Z5330,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2327,Z5845,Z2327,Z2327⟩,⟨(R Z3127 u53 53),(R (R (R Z6768 u25 25) u75 75) u89 89),(R Z3127 u53 53),(R Z3127 u53 53)⟩⟩,⟨⟨Z1014,Z4920,Z1014,Z1014⟩,⟨Z1808,Z5456,Z1808,Z1808⟩,⟨(R u48 Z2461 48),Z6056,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3375,Z7038,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z309,Z3641,(R Z7306 u75 75),Z309⟩,⟨(R Z1198 u119 119),Z5087,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R Z2027 u119 119),Z5621,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R Z2782 u117 117),(R (R Z6308 u25 25) u89 89),(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨Z588,Z3829,Z7472,Z588⟩,⟨(R u32 Z1425 32),Z5241,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2205,Z5768,Z2205,Z2205⟩,⟨Z3012,(R (R Z6532 u25 25) u89 89),Z3012,Z3012⟩⟩,⟨⟨(R Z775 u75 75),Z4779,(R (R Z7710 u25 25) u89 89),(R Z775 u75 75)⟩,⟨(R u32 Z1582 32),Z5360,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2344,Z5867,Z2344,Z2344⟩,⟨Z3182,Z6824,Z3182,Z3182⟩⟩,⟨⟨Z1038,Z4951,Z1038,Z1038⟩,⟨Z1852,Z5490,Z1852,Z1852⟩,⟨(R u112 Z2482 112),(R Z6106 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3434,Z7094,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z354,Z3675,(R (R (R Z7344 u25 25) u75 75) u89 89),Z354⟩,⟨(R u96 Z1236 96),Z5143,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2065 112),Z5678,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2866,Z6384,Z2866,Z2866⟩⟩,⟨⟨(R u9 Z630 9),Z3862,(R (R Z7516 u25 25) u89 89),(R u9 Z630 9)⟩,⟨Z1480,Z5272,Z1480,Z1480⟩,⟨(R Z2239 u75 75),Z5788,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R Z3049 u121 121),Z6632,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z920,Z4862,(R (R Z7732 u25 25) u89 89),Z920⟩,⟨(R u32 Z1642 32),Z5386,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2377 112),(R Z5966 u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3249,(R Z6885 u75 75),Z3249,Z3249⟩⟩,⟨⟨Z1100,Z4999,Z1100,Z1100⟩,⟨(R (R Z1918 u97 97) u117 117),Z5536,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u113 Z2604 113),Z6148,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3489,Z7150,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3500,(R Z7179 u75 75),(R u66 (R u65 Z66 65) 66)⟩,⟨Z1112,Z5015,Z1112,Z1112⟩,⟨Z1924,Z5541,Z1924,Z1924⟩,⟨(R Z2626 u119 119),(R Z6170 u75 75),(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨Z380,Z3715,(R (R (R Z7350 u25 25) u75 75) u89 89),Z380⟩,⟨(R u96 Z1245 96),Z5151,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2074 112),Z5684,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2890 u119 119),Z6402,(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z648,Z3869,Z7531,Z648⟩,⟨Z1500,Z5280,Z1500,Z1500⟩,⟨(R u48 Z2247 48),Z5798,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3056,Z6656,Z3056,Z3056⟩⟩,⟨⟨(R u66 Z925 66),Z4867,(R u66 Z925 66),(R u66 Z925 66)⟩,⟨(R u96 Z1647 96),Z5393,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2388 112),Z5982,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3260,(R (R Z6906 u25 25) u89 89),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u66 Z183 66),Z3531,(R (R Z7216 u25 25) u89 89),(R u66 Z183 66)⟩,⟨Z1141,Z5046,Z1141,Z1141⟩,⟨(R Z1971 u98 98),Z5565,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2673,Z6232,Z2673,Z2673⟩⟩,⟨⟨(R u9 Z466 9),Z3764,Z7408,(R u9 Z466 9)⟩,⟨(R Z1357 u89 89),Z5181,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z5713,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z2956,Z6458,Z2956,Z2956⟩⟩,⟨⟨Z697,Z4733,Z7610,Z697⟩,⟨(R u32 Z1523 32),Z5302,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2285 112),Z5826,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3106,(R (R Z6737 u25 25) u89 89),Z3106,Z3106⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z4903,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z5414,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2430 112),Z6028,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3331,Z6964,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u66 Z286 66),Z3614,Z7263,(R u66 Z286 66)⟩,⟨Z1169,Z5069,Z1169,Z1169⟩,⟨(R u55 Z1997 55),Z5584,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6272 u75 75),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R u9 Z513 9),Z3816,(R (R Z7438 u25 25) u89 89),(R u9 Z513 9)⟩,⟨(R Z1408 u89 89),Z5220,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2181,Z5748,Z2181,Z2181⟩,⟨(R Z2994 u121 121),(R (R Z6504 u25 25) u89 89),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z739,Z4761,(R (R Z7697 u25 25) u89 89),Z739⟩,⟨(R u96 Z1561 96),Z5336,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2332,Z5851,Z2332,Z2332⟩,⟨Z3147,Z6790,Z3147,Z3147⟩⟩,⟨⟨Z1019,Z4929,Z1019,Z1019⟩,⟨(R (R Z1817 u67 67) u97 97),Z5465,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u48 Z2471 48),Z6068,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3385,(R Z7055 u75 75),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3649,(R Z7320 u75 75),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1209 32),Z5109,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2035 48),Z5642,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u55 Z2796 55),Z6332,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨(R Z613 u75 75),Z3842,Z7482,(R Z613 u75 75)⟩,⟨(R u96 Z1440 96),Z5251,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2214,Z5773,Z2214,Z2214⟩,⟨(R Z3023 u51 51),Z6584,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4812,(R (R Z7716 u25 25) u89 89),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1603 96),Z5368,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2350 48),Z5874,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3193,(R (R Z6832 u25 25) u89 89),Z3193,Z3193⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z4973,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R Z1866 u98 98),Z5508,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z6122,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,⟨Z3452,Z7105,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3506,(R Z7185 u75 75),Z141⟩,⟨Z1121,Z5027,Z1121,Z1121⟩,⟨(R u34 Z1931 34),Z5548,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2647,(R (R Z6189 u25 25) u89 89),Z2647,Z2647⟩⟩,⟨⟨Z404,Z3724,(R Z7364 u75 75),Z404⟩,⟨Z1325,Z5160,Z1325,Z1325⟩,⟨Z2084,Z5689,Z2084,Z2084⟩,⟨(R u49 Z2898 49),(R (R Z6408 u25 25) u89 89),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3874,Z7546,(R (R Z666 u69 69) u73 73)⟩,⟨Z1507,Z5287,Z1507,Z1507⟩,⟨(R u48 Z2254 48),Z5807,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3080,Z6672,Z3080,Z3080⟩⟩,⟨⟨(R Z931 u81 81),Z4877,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1651 96),Z5397,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2402 48),(R (R Z5987 u25 25) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6919 u75 75),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3564,(R (R Z7239 u25 25) u89 89),(R Z192 u67 67)⟩,⟨Z1145,Z5055,Z1145,Z1145⟩,⟨(R Z1975 u98 98),Z5570,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2677,(R Z6244 u75 75),Z2677,Z2677⟩⟩,⟨⟨Z475,Z3771,Z7417,Z475⟩,⟨Z1368,Z5186,Z1368,Z1368⟩,⟨(R u34 Z2150 34),Z5721,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z2965,Z6468,Z2965,Z2965⟩⟩,⟨⟨Z705,Z4742,(R (R Z7636 u25 25) u89 89),Z705⟩,⟨(R u32 Z1533 32),Z5306,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2312,Z5833,Z2312,Z2312⟩,⟨Z3112,Z6751,Z3112,Z3112⟩⟩,⟨⟨Z990,Z4911,Z990,Z990⟩,⟨(R (R Z1787 u3 3) u33 33),Z5422,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2434 112),(R Z6040 u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3339,(R (R Z6985 u25 25) u89 89),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u66 Z290 66),Z3618,(R Z7293 u75 75),(R u66 Z290 66)⟩,⟨Z1185,Z5076,Z1185,Z1185⟩,⟨Z2014,Z5594,Z2014,Z2014⟩,⟨Z2775,(R Z6292 u75 75),Z2775,Z2775⟩⟩,⟨⟨Z519,Z3821,(R (R Z7443 u25 25) u89 89),Z519⟩,⟨(R (R Z1412 u75 75) u89 89),Z5227,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R Z2186 u98 98),Z5759,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2999,(R (R Z6508 u25 25) u89 89),Z2999,Z2999⟩⟩,⟨⟨Z747,Z4767,(R (R Z7702 u25 25) u89 89),Z747⟩,⟨(R u32 Z1575 32),Z5342,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2337,Z5859,Z2337,Z2337⟩,⟨(R (R Z3156 u117 117) u121 121),Z6800,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z1024,Z4935,Z1024,Z1024⟩,⟨(R u34 Z1821 34),Z5477,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u112 Z2475 112),Z6080,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3393,(R Z7060 u75 75),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z346,Z3660,(R Z7330 u75 75),Z346⟩,⟨(R u32 Z1216 32),Z5128,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2045 48),Z5651,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),Z6352,(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩⟩,⟨⟨Z618,Z3852,Z7494,Z618⟩,⟨(R u96 Z1450 96),Z5263,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2226,Z5778,Z2226,Z2226⟩,⟨Z3032,Z6604,Z3032,Z3032⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4822,(R (R Z7721 u25 25) u89 89),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1607 96),Z5372,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2360 48),Z5942,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3210,(R (R Z6837 u25 25) u89 89),Z3210,Z3210⟩⟩,⟨⟨Z1070,Z4981,Z1070,Z1070⟩,⟨(R Z1870 u98 98),Z5525,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u113 Z2550 113),(R (R Z6127 u25 25) u89 89),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3458,(R (R Z7121 u25 25) u89 89),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3514,(R (R Z7191 u25 25) u89 89),Z161⟩,⟨Z1127,Z5032,Z1127,Z1127⟩,⟨Z1948,Z5556,Z1948,Z1948⟩,⟨(R (R Z2652 u50 50) u51 51),Z6202,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z3741,(R Z7382 u75 75),(R u9 (R u1 Z415 1) 9)⟩,⟨(R Z1330 u25 25),Z5168,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u9 Z2096 9),Z5697,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R u49 Z2910 49),Z6424,(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨Z671,Z3878,(R (R Z7580 u25 25) u89 89),Z671⟩,⟨(R Z1514 u89 89),Z5291,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u48 Z2261 48),Z5814,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3092,Z6704,Z3092,Z3092⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4882,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1655 96),Z5405,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2406 48),Z6006,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6924 u75 75),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z263,Z3575,(R (R Z7243 u25 25) u89 89),Z263⟩,⟨Z1149,Z5061,Z1149,Z1149⟩,⟨(R u55 Z1980 55),Z5575,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨Z2734,(R (R (R Z6250 u25 25) u75 75) u89 89),Z2734,Z2734⟩⟩,⟨⟨(R u66 Z499 66),Z3794,Z7425,(R u66 Z499 66)⟩,⟨Z1379,Z5196,Z1379,Z1379⟩,⟨(R u34 Z2156 34),Z5731,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2984,Z6488,Z2984,Z2984⟩⟩,⟨⟨Z720,Z4747,(R (R Z7641 u25 25) u89 89),Z720⟩,⟨(R u96 Z1547 96),Z5313,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2318,Z5837,Z2318,Z2318⟩,⟨Z3121,Z6763,Z3121,Z3121⟩⟩,⟨⟨Z997,Z4915,Z997,Z997⟩,⟨Z1796,Z5430,Z1796,Z1796⟩,⟨(R u48 Z2456 48),Z6050,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3357,(R (R Z6990 u25 25) u89 89),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3633,(R Z7300 u75 75),(R Z297 u69 69)⟩,⟨Z1195,Z5082,Z1195,Z1195⟩,⟨(R Z2024 u119 119),Z5610,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2779,(R (R Z6305 u25 25) u89 89),Z2779,Z2779⟩⟩,⟨⟨(R u9 Z528 9),Z3825,Z7458,(R u9 Z528 9)⟩,⟨(R u32 Z1419 32),Z5233,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2199,Z5765,Z2199,Z2199⟩,⟨Z3006,(R (R Z6516 u25 25) u89 89),Z3006,Z3006⟩⟩,⟨⟨Z770,Z4775,(R (R Z7706 u25 25) u89 89),Z770⟩,⟨(R u32 Z1579 32),Z5356,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2341,Z5864,Z2341,Z2341⟩,⟨Z3176,Z6816,Z3176,Z3176⟩⟩,⟨⟨Z1035,Z4942,Z1035,Z1035⟩,⟨Z1843,Z5484,Z1843,Z1843⟩,⟨(R u112 Z2479 112),Z6098,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3399,Z7074,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z3668,(R Z7335 u75 75),(R Z350 u69 69)⟩,⟨(R u96 Z1229 96),Z5134,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2058 112),Z5668,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u55 Z2843 55),Z6372,(R u55 Z2843 55),(R u55 Z2843 55)⟩⟩,⟨⟨(R u9 Z624 9),Z3859,(R (R Z7513 u25 25) u89 89),(R u9 Z624 9)⟩,⟨(R u96 Z1458 96),Z5269,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2236,Z5785,Z2236,Z2236⟩,⟨(R Z3046 u121 121),Z6622,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4854,(R (R Z7726 u25 25) u89 89),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1636 32),Z5379,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2364 48),Z5960,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u55 Z3228 55),Z6861,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z4994,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5531,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2557 113),Z6138,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3465,(R (R Z7126 u25 25) u89 89),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z179 66),Z3521,Z7201,(R u66 Z179 66)⟩,⟨Z1131,Z5040,Z1131,Z1131⟩,⟨Z1959,Z5560,Z1959,Z1959⟩,⟨Z2669,Z6212,Z2669,Z2669⟩⟩,⟨⟨Z459,Z3760,Z7402,Z459⟩,⟨Z1353,Z5174,Z1353,Z1353⟩,⟨Z2110,Z5706,Z2110,Z2110⟩,⟨Z2949,Z6444,Z2949,Z2949⟩⟩,⟨⟨Z679,Z3882,(R (R Z7585 u25 25) u89 89),Z679⟩,⟨(R Z1518 u89 89),Z5296,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨(R u112 Z2275 112),Z5819,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3101,(R Z6715 u75 75),Z3101,Z3101⟩⟩,⟨⟨Z971,Z4888,Z971,Z971⟩,⟨(R u34 Z1723 34),Z5410,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u48 Z2410 48),Z6020,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3318,Z6940,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3591,Z7257,(R (R Z270 u2 2) u5 5)⟩,⟨(R u55 Z1161 55),Z5065,(R u55 Z1161 55),(R u55 Z1161 55)⟩,⟨Z1990,Z5580,Z1990,Z1990⟩,⟨Z2754,(R Z6262 u75 75),Z2754,Z2754⟩⟩,⟨⟨(R u66 Z503 66),Z3800,Z7433,(R u66 Z503 66)⟩,⟨Z1385,Z5206,Z1385,Z1385⟩,⟨Z2168,Z5744,Z2168,Z2168⟩,⟨Z2990,(R (R Z6499 u25 25) u89 89),Z2990,Z2990⟩⟩,⟨⟨Z735,Z4752,Z7665,Z735⟩,⟨(R u96 Z1557 96),Z5331,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2328,Z5846,Z2328,Z2328⟩,⟨(R Z3130 u53 53),(R Z6773 u75 75),(R Z3130 u53 53),(R Z3130 u53 53)⟩⟩,⟨⟨Z1015,Z4921,Z1015,Z1015⟩,⟨(R Z1812 u97 97),Z5459,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u48 Z2462 48),(R (R Z6057 u25 25) u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3378,Z7041,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z310,Z3642,(R Z7307 u75 75),Z310⟩,⟨(R Z1199 u119 119),Z5101,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z2028 u119 119),Z5624,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R Z2783 u117 117),Z6316,(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨Z590,Z3830,Z7473,Z590⟩,⟨(R u32 Z1426 32),Z5242,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2208,Z5769,Z2208,Z2208⟩,⟨Z3015,Z6570,Z3015,Z3015⟩⟩,⟨⟨Z777,Z4780,(R (R Z7711 u25 25) u89 89),Z777⟩,⟨(R u96 Z1599 96),Z5361,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2345,Z5869,Z2345,Z2345⟩,⟨Z3184,Z6826,Z3184,Z3184⟩⟩,⟨⟨Z1039,Z4957,Z1039,Z1039⟩,⟨Z1853,Z5493,Z1853,Z1853⟩,⟨(R u112 Z2483 112),(R Z6108 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3436,(R (R Z7096 u25 25) u89 89),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z366,Z3704,(R (R (R Z7345 u25 25) u75 75) u89 89),Z366⟩,⟨(R u96 Z1238 96),Z5146,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2067 112),Z5679,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2878,Z6392,Z2878,Z2878⟩⟩,⟨⟨(R u9 Z631 9),Z3863,(R (R Z7517 u25 25) u89 89),(R u9 Z631 9)⟩,⟨Z1481,Z5273,Z1481,Z1481⟩,⟨(R Z2240 u75 75),Z5789,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R Z3051 u121 121),Z6636,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R u66 Z921 66),Z4863,Z7774,(R u66 Z921 66)⟩,⟨(R u96 Z1643 96),Z5388,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2378 112),(R Z5968 u75 75),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3250,Z6889,Z3250,Z3250⟩⟩,⟨⟨Z1101,Z5001,Z1101,Z1101⟩,⟨(R (R Z1919 u69 69) u97 97),Z5537,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2605 113),Z6152,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3491,(R Z7173 u75 75),Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41210 ok41210)
