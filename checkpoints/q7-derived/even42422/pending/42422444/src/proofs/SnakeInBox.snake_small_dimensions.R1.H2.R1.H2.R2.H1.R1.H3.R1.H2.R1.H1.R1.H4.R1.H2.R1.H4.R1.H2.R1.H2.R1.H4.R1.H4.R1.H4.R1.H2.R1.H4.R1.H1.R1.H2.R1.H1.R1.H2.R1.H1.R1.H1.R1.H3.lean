import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s25336 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 5829873768000938803216) (lf 2113540) (lf 2113540)) (node (lf 97318524477583) (lf 9372080995515052818484) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728595) (lf 693629111150739464) (lf 1728595) (lf 1728595)) (node (lf 1144052860663513306) (lf 7748398205363540017174) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 1216014783430656015) (lf 7527046284777389129752) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12416639145) (lf 945844441561317384) (lf 12416639145) (lf 12416639145)) (node (lf 14564368537) (lf 78074720927756) (lf 14564368537) (lf 14564368537)) (node (lf 3227925) (lf 945847186716246054) (lf 3227925) (lf 3227925))) (node (node (lf 1270064576834289691) (lf 9371765730346996776988) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 17114325167) (lf 137447611514900) (lf 17114325167) (lf 17114325167)) (node (lf 8523604055) (lf 137448349712396) (lf 8523604055) (lf 8523604055)) (node (lf 3391821) (lf 1998898) (lf 3391821) (lf 3391821))) (node (node (lf 161631296618535) (lf 8855419026968287068190) (lf 161631296618535) (lf 161631296618535)) (node (lf 981897982156300482) (lf 141304022384690) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16980222125) (lf 747682203089190932) (lf 16980222125) (lf 16980222125)) (lf 3506559))) (node (node (node (lf 22541666230281) (lf 8855193839290336739344) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288702993) (lf 9372080996614564446262) (lf 3288702993) (lf 3288702993)) (node (lf 1744981) (lf 6125012661583527231496) (lf 1744981) (lf 1744981)) (node (lf 9445872513900345000124) (lf 9224281846451064619030) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7674638256168252850312) (lf 8855337958876459368472) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 103916399583387) (lf 945832893064945676) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357961242) (lf 9224047653772882788364) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522847) (lf 130853024677926) (lf 3522847) (lf 3522847))) (node (node (lf 33537051025421) (lf 8855364982673246896156) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105533) (lf 1157536165243994138) (lf 2105533) (lf 2105533)) (node (lf 778329) (lf 82472901722126) (lf 778329) (lf 778329)) (node (lf 3424599) (lf 8781596046065551425610) (lf 3424599) (lf 3424599))) (node (node (lf 1384615) (lf 8043618178033072422952) (lf 1384615) (lf 1384615)) (node (lf 44535523139655) (lf 1157555959674814538) (lf 44535523139655) (lf 44535523139655)) (node (lf 140203773452463) (lf 891806189405683732) (lf 140203773452463) (lf 140203773452463)) (lf 900827138327379996))) (node (node (node (lf 756688309946753156) (lf 7896107262643771342864) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 168229171789875) (lf 8855392028460266979400) (lf 168229171789875) (lf 168229171789875)) (node (lf 47834326425623) (lf 8781415865796572561416) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105593) (lf 91269800181786) (lf 2105593) (lf 2105593))) (node (node (lf 1237015) (lf 7526983236581629083676) (lf 1237015) (lf 1237015)) (node (lf 4094074909) (lf 747686058359308302) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956933029675210) (lf 765688905822715916) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3506477) (lf 9224263843047671382058) (lf 3506477) (lf 3506477))) (node (node (lf 86441664369572614550798350) (lf 7822176178857304195102) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 630789) (lf 945847192018108454) (lf 630789) (lf 630789)) (node (lf 1777873) (lf 891790796242960398) (lf 1777873) (lf 1777873)) (node (lf 3342703) (lf 16779214970) (lf 3342703) (lf 3342703))) (node (node (lf 102266259734699) (lf 9371909852132142661672) (lf 102266259734699) (lf 102266259734699)) (node (lf 122609439694991) (lf 1157562557281550418) (lf 122609439694991) (lf 122609439694991)) (node (lf 137455330025682) (lf 13288128532) (lf 137455330025682) (lf 137455330025682)) (lf 963877534855512118))) (node (node (node (lf 112710479126669) (lf 7822122132363240767512) (lf 112710479126669) (lf 112710479126669)) (node (lf 105015642742935) (lf 9372062999808240975958) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401685) (lf 1098989368880218120) (lf 5973401685) (lf 5973401685)) (node (lf 3383707) (lf 108861986488346) (lf 3383707) (lf 3383707))) (node (node (lf 963870386419851410) (lf 8043555121041219354652) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228341791) (lf 91270269943828) (lf 4228341791) (lf 4228341791)) (node (lf 14832853205) (lf 1098987170125365260) (lf 14832853205) (lf 14832853205)) (node (lf 3547567) (lf 1071965570347876402) (lf 3547567) (lf 3547567))) (node (node (lf 270353) (lf 7600878300367170224158) (lf 270353) (lf 270353)) (node (lf 4899528713) (lf 1157555957527330858) (lf 4899528713) (lf 4899528713)) (node (lf 16175128745) (lf 115458251046926) (lf 16175128745) (lf 16175128745)) (lf 3244411)) (node (node (lf 11879686285) (lf 9298059828740921819182) (lf 11879686285) (lf 11879686285)) (node (lf 5436448841) (lf 6272523563778688778248) (lf 5436448841) (lf 5436448841)) (node (lf 16712114361) (lf 6272586621870053474326) (lf 16712114361) (lf 16712114361)) (lf 963886881576763476)))) (node (node (node (node (lf 13020315780) (lf 7822122127965194256400) (lf 13020315780) (lf 13020315780)) (node (lf 131403384971407) (lf 7896107283534492270646) (lf 131403384971407) (lf 131403384971407)) (node (lf 185823505596499) (lf 891787497707831304) (lf 185823505596499) (lf 185823505596499)) (node (lf 1135045111048782010) (lf 9224137731262988501014) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 113260302041231) (lf 7379517368183718068248) (lf 113260302041231) (lf 113260302041231)) (node (lf 12416622745) (lf 10805641224) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 747674506507747340) (lf 1794139) (lf 1794139)) (node (lf 3408153) (lf 8781541983078813581350) (lf 3408153) (lf 3408153))) (node (node (lf 120409073885339) (lf 8043618171436002656284) (lf 120409073885339) (lf 120409073885339)) (node (lf 1056825) (lf 765700457405693974) (lf 1056825) (lf 1056825)) (node (lf 8523603999) (lf 1071934784021889038) (lf 8523603999) (lf 8523603999)) (node (lf 3195219) (lf 8781560015069509140550) (lf 3195219) (lf 3195219))) (node (node (lf 126455515512999) (lf 9298239963929923944478) (lf 126455515512999) (lf 126455515512999)) (node (lf 1679437) (lf 1071965573770756166) (lf 1679437) (lf 1679437)) (node (lf 16913105068) (lf 945840589646282772) (lf 16913105068) (lf 16913105068)) (lf 878288798419763216))) (node (node (node (lf 9740205152083120300036) (lf 7527055287578597376016) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 7583703057) (lf 8043708259921224646714) (lf 7583703057) (lf 7583703057)) (node (lf 12544200349672429731860) (lf 84671522357256) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 14093889002892771967038) (lf 9224317875248083648534) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 14161240211) (lf 8855401009271242670104) (lf 14161240211) (lf 14161240211)) (node (lf 138001528610971) (lf 1071945231396356108) (lf 138001528610971) (lf 138001528610971)) (node (lf 121510733439131) (lf 7305604284502109274124) (lf 121510733439131) (lf 121510733439131)) (node (lf 3326247) (lf 891806189405749290) (lf 3326247) (lf 3326247))) (node (node (lf 85837127663781805736230924) (lf 8855401011470265925660) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1450145) (lf 134151224377370) (lf 1450145) (lf 1450145)) (node (lf 1056857) (lf 8781343811501069385742) (lf 1056857) (lf 1056857)) (node (lf 3318163) (lf 130855440597066) (lf 3318163) (lf 3318163))) (node (node (lf 11879653513) (lf 9298059825442386935848) (lf 11879653513) (lf 11879653513)) (node (lf 61028197556239) (lf 17248632906) (lf 61028197556239) (lf 61028197556239)) (node (lf 1080995317645164718) (lf 134151827439636) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 878294296917508126))) (node (node (node (lf 900812294652559497) (lf 7600977371862391160848) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 33538661834773) (lf 9372026963314640552008) (lf 33538661834773) (lf 33538661834773)) (node (lf 119311441748119) (lf 891787497708077064) (lf 119311441748119) (lf 119311441748119)) (node (lf 3219847) (lf 1098971777901871130) (lf 3219847) (lf 3219847))) (node (node (lf 47832447049751) (lf 8043492070646436053020) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107741) (lf 88520215904270) (lf 8389107741) (lf 8389107741)) (node (lf 9224362949183415074970) (lf 1098971776962347020) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3309875) (lf 111062083518506) (lf 3309875) (lf 3309875))) (node (node (lf 122606218076303) (lf 9297915704756752678942) (lf 122606218076303) (lf 122606218076303)) (node (lf 47834058006599) (lf 11141390374) (lf 47834058006599) (lf 47834058006599)) (node (lf 1712289) (lf 134149948456974) (lf 1712289) (lf 1712289)) (lf 3457393)) (node (node (lf 1417261) (lf 7527055302971760164908) (lf 1417261) (lf 1417261)) (node (lf 131405532684431) (lf 1998881) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104933028053) (lf 13556596756) (lf 139104933028053) (lf 139104933028053)) (lf 918841538850160698))) (node (node (node (lf 774704907479523460) (lf 9371648634557661675544) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 101167352037526) (lf 9372081028500401651824) (lf 101167352037526) (lf 101167352037526)) (node (lf 5973385289) (lf 115457848393736) (lf 5973385289) (lf 5973385289)) (node (lf 3178765) (lf 9224317877447106904090) (lf 3178765) (lf 3178765))) (node (node (lf 84628054252200188107210760) (lf 7822203199355556839452) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8523341879) (lf 108862456250388) (lf 8523341879) (lf 8523341879)) (node (lf 14832804045) (lf 8781559983183671934988) (lf 14832804045) (lf 14832804045)) (node (lf 3227975) (lf 945866977925742642) (lf 3227975) (lf 3227975))) (node (node (lf 1319057) (lf 8043618172535514284062) (lf 1319057) (lf 1319057)) (node (lf 14027399367) (lf 11409825834) (lf 14027399367) (lf 14027399367)) (node (lf 16712081609) (lf 16375726094) (lf 16712081609) (lf 16712081609)) (lf 3375485)) (node (node (lf 1548461) (lf 9298086850338686091310) (lf 1548461) (lf 1548461)) (node (lf 5436416017) (lf 7748263089678137262088) (lf 5436416017) (lf 5436416017)) (node (lf 69827377979451) (lf 6272640665065582018582) (lf 69827377979451) (lf 69827377979451)) (lf 1144046259834699888)))) (node (node (node (node (lf 73733) (lf 6198817656675055681552) (lf 73733) (lf 73733)) (node (lf 8781505959783715651750) (lf 8855392018564662329398) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 133605361377491) (lf 1125974681820758024) (lf 133605361377491) (lf 133605361377491)) (node (lf 14020102025499227422780) (lf 10066739222) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1187857) (lf 9371765728147973521432) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 141296639574028) (lf 1531963) (lf 1531963)) (node (lf 67626206978123) (lf 909804095509004300) (lf 67626206978123) (lf 67626206978123)) (node (lf 3244315) (lf 7748542329347709157414) (lf 3244315) (lf 3244315))) (node (node (lf 981871590655615122) (lf 9371783744745506291740) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564861) (lf 17248206870) (lf 1564861) (lf 1564861)) (node (lf 14967070879) (lf 5682272792713718054926) (lf 14967070879) (lf 14967070879)) (node (lf 3342675) (lf 1098993771087544390) (lf 3342675) (lf 3342675))) (node (node (lf 26940786663433) (lf 7379481348182792060968) (lf 26940786663433) (lf 26940786663433)) (node (lf 12249052440094493458444) (lf 13288611910) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 69826572574767) (lf 91262820859924) (lf 69826572574767) (lf 69826572574767)) (lf 954870333050617872))) (node (node (node (lf 110510650499205) (lf 9297942718657935556624) (lf 110510650499205) (lf 110510650499205)) (node (lf 16174686383) (lf 8855419042361449857082) (lf 16174686383) (lf 16174686383)) (node (lf 120960776315090) (lf 7305658325498614562824) (lf 120960776315090) (lf 120960776315090)) (node (lf 1153061708313116862) (lf 1126034057328541718) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 46731190542357) (lf 9372026936926361485336) (lf 46731190542357) (lf 46731190542357)) (node (lf 1126004373065261210) (lf 17248124940) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 122610245066955) (lf 9224065668171392303116) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522857) (lf 134151827505194) (lf 3522857) (lf 3522857))) (node (node (lf 8117414157133615939724) (lf 9298140883638609985564) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630403) (lf 1125988427864424474) (lf 1630403) (lf 1630403)) (node (lf 1827033) (lf 7748380186566983991310) (lf 1827033) (lf 1827033)) (node (lf 3473761) (lf 1099009165055869010) (lf 3473761) (lf 3473761))) (node (node (lf 1384585) (lf 9298086847040151207976) (lf 1384585) (lf 1384585)) (node (lf 100949364644900102929432590) (lf 134154512769106) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577380161132323012656) (lf 111055640870932) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 900827139132686376))) (node (node (node (lf 42334217707533) (lf 9298122862643030704144) (lf 42334217707533) (lf 42334217707533)) (node (lf 16443220149) (lf 8855392031758801862734) (lf 16443220149) (lf 16443220149)) (node (lf 118211661586583) (lf 134149545803784) (lf 118211661586583) (lf 118211661586583)) (node (lf 3318163) (lf 909811792090644506) (lf 3318163) (lf 3318163))) (node (node (lf 118208171548823) (lf 9371657643955939688476) (lf 118208171548823) (lf 118208171548823)) (node (lf 16980091067) (lf 1071945231530573838) (lf 16980091067) (lf 16980091067)) (node (lf 8389369947) (lf 909804095509250060) (lf 8389369947) (lf 8389369947)) (node (lf 3522871) (lf 1099009162371514410) (lf 3522871) (lf 3522871))) (node (node (lf 8191075032088930599054) (lf 6715398556030482104350) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 118211393167559) (lf 93469293297706) (lf 118211393167559) (lf 118211393167559)) (node (lf 16242229442) (lf 108861181181966) (lf 16242229442) (lf 16242229442)) (lf 3252619)) (node (node (lf 1351112876781576204) (lf 7600878309163263246382) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 8781650092566125297806) (lf 141304023384186) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135043461982863572) (lf 1126015363751493652) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 1135014320964337722))) (node (node (node (lf 918828892453707908) (lf 7526983234382605828120) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3825655833) (lf 88519813005320) (lf 3825655833) (lf 3825655833)) (node (lf 5973286937) (lf 9224443968341068857352) (lf 5973286937) (lf 5973286937)) (node (lf 3244303) (lf 137449289236506) (lf 3244303) (lf 3244303))) (node (node (lf 1269787) (lf 6862999529118679597084) (lf 1269787) (lf 1269787)) (node (lf 12819325111) (lf 115457378631700) (lf 12819325111) (lf 12819325111)) (node (lf 14832738461) (lf 8781596011980690964492) (lf 14832738461) (lf 14832738461)) (node (lf 3490121) (lf 1126010965704917042) (lf 3490121) (lf 3490121))) (node (node (lf 12148121733) (lf 9371783745845017919518) (lf 12148121733) (lf 12148121733)) (node (lf 972891882211819656) (lf 111061479538738) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 136355549855944) (lf 765694402843820052) (lf 136355549855944) (lf 136355549855944)) (lf 3473789)) (node (node (lf 34637770743847) (lf 9298113871936450363438) (lf 34637770743847) (lf 34637770743847)) (node (lf 16174948559) (lf 6272532570977943535624) (lf 16174948559) (lf 16174948559)) (node (lf 1702428837122097210) (lf 7748380190965030502422) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 6420151563962208682000)))) (node (node (node (node (lf 9463472261) (lf 7526983229984559317008) (lf 9463472261) (lf 9463472261)) (node (lf 3288719405) (lf 9298140897932261146678) (lf 3288719405) (lf 3288719405)) (node (lf 8043744303020015894674) (lf 7453160220494521352200) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139105067245789) (lf 108861718052886) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 82209907429036952849072136) (lf 8043618169236979400728) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 32439015923739) (lf 765700456734605324) (lf 32439015923739) (lf 32439015923739)) (node (lf 67626072694859) (lf 1125976880844013580) (lf 67626072694859) (lf 67626072694859)) (node (lf 3391773) (lf 8781596026274342125606) (lf 3391773) (lf 3391773))) (node (node (lf 1286173) (lf 7896125283639350624284) (lf 1286173) (lf 1286173)) (node (lf 2105535) (lf 88521021210650) (lf 2105535) (lf 2105535)) (node (lf 17114587343) (lf 7305586271203111387150) (lf 17114587343) (lf 17114587343)) (node (lf 3473749) (lf 9224444002425929318470) (lf 3473749) (lf 3473749))) (node (node (lf 1333096279248805896) (lf 7822239234749645635624) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 14027432077) (lf 1126008767151816774) (lf 14027432077) (lf 14027432077)) (node (lf 1648386740299874350) (lf 134151558971412) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 900827138058944536))) (node (node (node (lf 92919001391241) (lf 8043618164838932889616) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879653521) (lf 9372026955618059157562) (lf 11879653521) (lf 11879653521)) (node (lf 134155184308437) (lf 9224119709167897591816) (lf 134155184308437) (lf 134155184308437)) (node (lf 1056889) (lf 7305658335394219212826) (lf 1056889) (lf 1056889))) (node (node (lf 10182836931263069331460) (lf 6346391615862070296604) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 4094124085) (lf 141296773791758) (lf 4094124085) (lf 4094124085)) (node (lf 138003407855819) (lf 7748380185467472363532) (lf 138003407855819) (lf 138003407855819)) (node (lf 3309867) (lf 7748524317148222898218) (lf 3309867) (lf 3309867))) (node (node (lf 52228882915351) (lf 9372080982320913285148) (lf 52228882915351) (lf 52228882915351)) (node (lf 696393) (lf 91270270042150) (lf 696393) (lf 696393)) (node (lf 1810649) (lf 7305676343195658960910) (lf 1810649) (lf 1810649)) (node (lf 3211631) (lf 137453047332946) (lf 3211631) (lf 3211631))) (node (node (lf 163830319906859) (lf 9298113868637915480104) (lf 163830319906859) (lf 163830319906859)) (node (lf 114912858267791) (lf 17248698450) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974449) (lf 409620) (lf 1974449) (lf 1974449)) (lf 963877534318641198))) (node (node (node (lf 9887797121271134789636) (lf 5829873772398985314328) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 34638307680295) (lf 9298239993616737894484) (lf 34638307680295) (lf 34638307680295)) (node (lf 999917878962176150) (lf 108860778528776) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3449251) (lf 10335174682) (lf 3449251) (lf 3449251))) (node (node (lf 819742003801809042) (lf 8043537106642709839900) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12684992669) (lf 17248141326) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 9395650572) (lf 6241820701) (lf 6241820701)) (node (lf 3440961) (lf 1126034058670719018) (lf 3440961) (lf 3440961))) (node (node (lf 1318945) (lf 7822230222052832739358) (lf 1318945) (lf 1318945)) (node (lf 1035945575462789314) (lf 1157536166317735978) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040911047) (lf 111060204470286) (lf 16040911047) (lf 16040911047)) (lf 3473785)) (node (node (lf 11611234445) (lf 9297996778346138517550) (lf 11611234445) (lf 11611234445)) (node (lf 5436465229) (lf 630578715964833800) (lf 5436465229) (lf 5436465229)) (node (lf 1135043461982617780) (lf 1998868) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 1135017070347386952))) (node (node (node (lf 43433863553039) (lf 9297870665461944008728) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825541145) (lf 747686057956655112) (lf 3825541145) (lf 3825541145)) (node (lf 16711885015) (lf 6272532573176966791180) (lf 16711885015) (lf 16711885015)) (node (lf 3457297) (lf 8781415882289246978086) (lf 3457297) (lf 3457297))) (node (node (lf 50031738740763) (lf 7600878299267658596380) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819292335) (lf 1318932) (lf 12819292335) (lf 12819292335)) (node (lf 6376087631) (lf 130851279847436) (lf 6376087631) (lf 6376087631)) (node (lf 3244363) (lf 1126015363751493682) (lf 3244363) (lf 3244363))) (node (node (lf 12081004676) (lf 9298059819944828796958) (lf 12081004676) (lf 12081004676)) (node (lf 181424653697099) (lf 1318962) (lf 181424653697099) (lf 181424653697099)) (node (lf 136355549610152) (lf 1071939182068416532) (lf 136355549610152) (lf 136355549610152)) (lf 3383707)) (node (node (lf 61026049777679) (lf 9298239972726016966702) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027432081) (lf 1098956383530893320) (lf 14027432081) (lf 14027432081)) (node (lf 139105067229403) (lf 9224119716864478986262) (lf 139105067229403) (lf 139105067229403)) (lf 7600743184681767469072))))) (node (node (node (node (node (lf 1204357) (lf 6420169578360718196752) (lf 1204357) (lf 1204357)) (node (lf 105015105904807) (lf 8043618185729653817398) (lf 105015105904807) (lf 105015105904807)) (node (lf 50033618231379) (lf 747672307484491784) (lf 50033618231379) (lf 50033618231379)) (node (lf 1144052860663513274) (lf 8781415873493153955862) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1216014783430770703) (lf 7600842268271616311320) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416639129) (lf 1071945231127920648) (lf 12416639129) (lf 12416639129)) (node (lf 16711885001) (lf 9224011624975863758860) (lf 16711885001) (lf 16711885001)) (node (lf 3277077) (lf 1071947978161668134) (lf 3277077) (lf 3277077))) (node (node (lf 87421711769747) (lf 7527109337371195686940) (lf 87421711769747) (lf 87421711769747)) (node (lf 17114325151) (lf 1157509776696098838) (lf 17114325151) (lf 17114325151)) (node (lf 6376054815) (lf 747675606019375118) (lf 6376054815) (lf 6376054815)) (node (lf 3359055) (lf 137455329034290) (lf 3359055) (lf 3359055))) (node (node (lf 161631833489447) (lf 9150566932148176764958) (lf 161631833489447) (lf 161631833489447)) (node (lf 113263389532354) (lf 909835987185123398) (lf 113263389532354) (lf 113263389532354)) (node (lf 16913400012) (lf 765696601867108372) (lf 16913400012) (lf 16913400012)) (lf 3539327))) (node (node (node (lf 40133852274697) (lf 6420241635954756255760) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703085) (lf 7822320309438543102010) (lf 7583703085) (lf 7583703085)) (node (lf 5704933397) (lf 6272586614173472079880) (lf 5704933397) (lf 5704933397)) (node (lf 2089087) (lf 8781596017478249103382) (lf 2089087) (lf 2089087))) (node (node (lf 7674638256168252833928) (lf 9298059816646293913624) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 138001394393243) (lf 945844441829752844) (lf 138001394393243) (lf 138001394393243)) (node (lf 104576584825608357357895706) (lf 6125012663782550487052) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211559) (lf 9224443984833743274022) (lf 3211559) (lf 3211559))) (node (node (lf 51129237069837) (lf 8043735265026314502172) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515697) (lf 945844442769276954) (lf 1515697) (lf 1515697)) (node (lf 778273) (lf 6125012664882062114830) (lf 778273) (lf 778273)) (node (lf 3473751) (lf 1098993771355979850) (lf 3473751) (lf 3473751))) (node (node (lf 11879653543) (lf 7600959370658021179432) (lf 11879653543) (lf 11879653543)) (node (lf 52232104534087) (lf 134153975898186) (lf 52232104534087) (lf 52232104534087)) (node (lf 131407143362735) (lf 909820588183601172) (lf 131407143362735) (lf 131407143362735)) (lf 918841536836894748))) (node (node (node (lf 900803498022609028) (lf 8043681215233716191248) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 168229171806259) (lf 9298113886230101524552) (lf 168229171806259) (lf 168229171806259)) (node (lf 12617996333166656897046) (lf 1098971776693911560) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 2105585) (lf 9224119719063502241818) (lf 2105585) (lf 2105585))) (node (node (lf 30238650343447) (lf 7600770212876601507868) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107765) (lf 1157516373229092878) (lf 8389107765) (lf 8389107765)) (node (lf 8191345281055680184474) (lf 7305676342096147333132) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3195187) (lf 7748542331546732412970) (lf 3195187) (lf 3195187))) (node (node (lf 86441664369572614550765582) (lf 7895963155152276619294) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 696325) (lf 1071947981584711718) (lf 696325) (lf 696325)) (node (lf 2105561) (lf 909805195020877838) (lf 2105561) (lf 2105561)) (lf 3375473)) (node (node (lf 11678351531) (lf 9298239969427482083368) (lf 11678351531) (lf 11678351531)) (node (lf 131405532717199) (lf 15973228654) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104933028083) (lf 1126008766681628692) (lf 139104933028083) (lf 139104933028083)) (lf 1135014320695902262))) (node (node (node (lf 112711552868493) (lf 7895909108658213191704) (lf 112711552868493) (lf 112711552868493)) (node (lf 855785096552431766) (lf 9372081014206750490710) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 5973401673) (lf 111059801817096) (lf 5973401673) (lf 5973401673)) (node (lf 3178761) (lf 9224263834251578359834) (lf 3178761) (lf 3178761))) (node (node (lf 1253401) (lf 9297933718055750565916) (lf 1253401) (lf 1253401)) (node (lf 8523341883) (lf 93469293232148) (lf 8523341883) (lf 8523341883)) (node (lf 14832853197) (lf 108861046964236) (lf 14832853197) (lf 14832853197)) (node (lf 3178821) (lf 134153706717234) (lf 3178821) (lf 3178821))) (node (node (lf 1319071) (lf 9297978755151535980574) (lf 1319071) (lf 1319071)) (node (lf 5436416009) (lf 134151828414506) (lf 5436416009) (lf 5436416009)) (node (lf 16711999689) (lf 9224317870850037137422) (lf 16711999689) (lf 16711999689)) (lf 3277179)) (node (node (lf 1450157) (lf 7896134300734210031662) (lf 1450157) (lf 1450157)) (node (lf 7583965261) (lf 630578717978099720) (lf 7583965261) (lf 7583965261)) (node (lf 1153058410180837560) (lf 693636809342795798) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 1135023667417153620)))) (node (node (node (node (lf 1089541) (lf 8043483056850111528976) (lf 1089541) (lf 1089541)) (node (lf 105015105872015) (lf 9371846809433940754486) (lf 105015105872015) (lf 105015105872015)) (node (lf 120410953392339) (lf 909801896485748744) (lf 120410953392339) (lf 120410953392339)) (node (lf 2072701) (lf 909809593067388950) (lf 2072701) (lf 2072701))) (node (node (lf 113261375783055) (lf 7600878297068635340824) (lf 113261375783055) (lf 113261375783055)) (node (lf 16711622837) (lf 1125988426656464904) (lf 16711622837) (lf 16711622837)) (node (lf 51133398278219) (lf 765688905285664780) (lf 51133398278219) (lf 51133398278219)) (node (lf 3424537) (lf 1098987171870195750) (lf 3424537) (lf 3424537))) (node (node (lf 120409073901723) (lf 8855274910680699322396) (lf 120409073901723) (lf 120409073901723)) (node (lf 401441) (lf 141297310908438) (lf 401441) (lf 401441)) (node (lf 14967070935) (lf 134149948211214) (lf 14967070935) (lf 14967070935)) (node (lf 3227987) (lf 1098989373040967750) (lf 3227987) (lf 3227987))) (node (node (lf 126456052383911) (lf 9372026940224896368670) (lf 126456052383911) (lf 126456052383911)) (node (lf 5167996941) (lf 1157555959406379078) (lf 5167996941) (lf 5167996941)) (node (lf 138554572898476) (lf 10334978068) (lf 138554572898476) (lf 138554572898476)) (lf 878294295977984016))) (node (node (node (lf 9740205152083657170948) (lf 7600842263873569800208) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11879702701) (lf 9298086856935755857978) (lf 11879702701) (lf 11879702701)) (node (lf 134704738771155) (lf 9224065665972369047560) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204578693311) (lf 130851950936086) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 115459056910483) (lf 9298122867041077215256) (lf 115459056910483) (lf 115459056910483)) (node (lf 138001260044443) (lf 134151224262668) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003542139083) (lf 8781343810401557757964) (lf 138003542139083) (lf 138003542139083)) (node (lf 3424553) (lf 909820588183666730) (lf 3424553) (lf 3424553))) (node (node (lf 121508719730843) (lf 9371909845535072895004) (lf 121508719730843) (lf 121508719730843)) (node (lf 2105521) (lf 141303619993626) (lf 2105521) (lf 2105521)) (node (lf 663585) (lf 84671925010446) (lf 663585) (lf 663585)) (node (lf 3375457) (lf 9224444004624952574026) (lf 3375457) (lf 3375457))) (node (node (lf 1450153) (lf 7822347321140702724136) (lf 1450153) (lf 1450153)) (node (lf 61028197523471) (lf 1126010966175072330) (lf 61028197523471) (lf 61028197523471)) (node (lf 1144046262788145326) (lf 11408850964) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 927848736225869854))) (node (node (node (lf 1155085) (lf 9298086833846011674640) (lf 1155085) (lf 1155085)) (node (lf 11363464596172608782356) (lf 9372081006510169096264) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 119311441649815) (lf 909801896485994504) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227907) (lf 93468823470106) (lf 3227907) (lf 3227907))) (node (node (lf 1252047979033067543) (lf 8855148809891132719132) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12685107381) (lf 891801246435426318) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956382669815962) (lf 93467883945996) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326259) (lf 9224281857446180896810) (lf 3326259) (lf 3326259))) (node (node (lf 122606218043535) (lf 6862963501421172195358) (lf 122606218043535) (lf 122606218043535)) (node (lf 179225630408775) (lf 17248337958) (lf 179225630408775) (lf 179225630408775)) (node (lf 9445732885817342951584) (lf 9529868302) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3482023)) (node (node (lf 26941055131661) (lf 8043618180232095678508) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092566125297862) (lf 1999009) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104933028021) (lf 1126010965704917012) (lf 139104933028021) (lf 139104933028021)) (lf 927848738104918074))) (node (node (node (lf 918820095555379332) (lf 6420178589958019465240) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 855785096552431766) (lf 9372081032898448162936) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8120901717) (lf 9224317867551502254088) (lf 8120901717) (lf 8120901717)) (node (lf 3244301) (lf 1099009161297772570) (lf 3244301) (lf 3244301))) (node (node (lf 84628054252200188107194376) (lf 8855220867485170778140) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228243487) (lf 111061479538708) (lf 4228243487) (lf 4228243487)) (node (lf 16980353237) (lf 1098989369148653580) (lf 16980353237) (lf 16980353237)) (node (lf 3260743) (lf 1071967769371164722) (lf 3260743) (lf 3260743))) (node (node (lf 12148121769) (lf 8855274911780210950174) (lf 12148121769) (lf 12148121769)) (node (lf 14564270279) (lf 17248370730) (lf 14564270279) (lf 14564270279)) (node (lf 16712081577) (lf 137448483930126) (lf 16712081577) (lf 16712081577)) (lf 3391869)) (node (node (lf 1417357) (lf 9371873826633658515502) (lf 1417357) (lf 1417357)) (node (lf 7583965201) (lf 8781280757807751200776) (lf 7583965201) (lf 7583965201)) (node (lf 68727731871803) (lf 747680004871340054) (lf 68727731871803) (lf 68727731871803)) (lf 1144052856904466556)))) (node (node (node (node (lf 1409392645) (lf 6346391609265000529936) (lf 1409392645) (lf 1409392645)) (node (lf 8781505959783715651726) (lf 9298113876334496874550) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 120410953375891) (lf 6124994647185017716744) (lf 120410953375891) (lf 120410953375891)) (node (lf 14020102025499227422780) (lf 1125982378402398230) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 9346855575561) (lf 7527109335172172431384) (lf 9346855575561) (lf 9346855575561)) (node (lf 33539064487979) (lf 725162012774154252) (lf 33539064487979) (lf 33539064487979)) (node (lf 67626206978075) (lf 945832893064839180) (lf 67626206978075) (lf 67626206978075)) (node (lf 3277083) (lf 1098989370893484070) (lf 3277083) (lf 3277083))) (node (node (lf 981886983952629915) (lf 8855337961075482624028) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564857) (lf 1157516374034399258) (lf 1564857) (lf 1564857)) (node (lf 14967038159) (lf 6124994650483552600078) (lf 14967038159) (lf 14967038159)) (node (lf 3375445) (lf 115462009143366) (lf 3375445) (lf 3375445))) (node (node (lf 31338833174537) (lf 7822203205952626606120) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027432139) (lf 17248600134) (lf 14027432139) (lf 14027432139)) (node (lf 62129856700463) (lf 891803990382395412) (lf 62129856700463) (lf 62129856700463)) (lf 963877532305375248))) (node (node (node (lf 92919001325701) (lf 7379517363785671557136) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879686313) (lf 9150566947541339553850) (lf 11879686313) (lf 11879686313)) (node (lf 1098999269854716114) (lf 7748380183268449107976) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2105473) (lf 137449020801046) (lf 2105473) (lf 2105473))) (node (node (lf 29138736029701) (lf 9372062965723380514840) (lf 29138736029701) (lf 29138736029701)) (node (lf 9224227824150619963546) (lf 1125988426924900364) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003676356819) (lf 6272640659568023879692) (lf 138003676356819) (lf 138003676356819)) (node (lf 3195179) (lf 11408916522) (lf 3195179) (lf 3195179))) (node (node (lf 990895282853224588) (lf 9371927859933582409756) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1663171) (lf 1157562553523453978) (lf 1663171) (lf 1663171)) (node (lf 1827025) (lf 91268994875406) (lf 1827025) (lf 1827025)) (node (lf 3490145) (lf 130855977467986) (lf 3490145) (lf 3490145))) (node (node (lf 1400875) (lf 9371873823335123632168) (lf 1400875) (lf 1400875)) (node (lf 114912858300615) (lf 134154512506962) (lf 114912858300615) (lf 114912858300615)) (node (lf 1657395039200477232) (lf 115454224252948) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 954870334661230632))) (node (node (node (lf 42334217805837) (lf 9298239956233342550032) (lf 42334217805837) (lf 42334217805837)) (node (lf 134153036562613) (lf 9371927887421373104206) (lf 134153036562613) (lf 134153036562613)) (node (lf 122609976533143) (lf 9127215112) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326211) (lf 945840589646479386) (lf 3326211) (lf 3326211))) (node (node (lf 118209782161559) (lf 6862945485923151052828) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685058221) (lf 1157555955648282638) (lf 12685058221) (lf 12685058221)) (node (lf 6241869853) (lf 945832893065084940) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 130853293113386) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140627843104918) (lf 7379481342685233922078) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8486466157489772093634) (lf 141298653085738) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1958119) (lf 9224263827654508593166) (lf 1958119) (lf 1958119)) (lf 3408249)) (node (node (lf 11879686315) (lf 7600896323561772761134) (lf 11879686315) (lf 11879686315)) (node (lf 8781650092566125265038) (lf 16778535034) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135043461982863540) (lf 134156391399444) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 927851487487967304))) (node (node (node (lf 1171471) (lf 7600770210677578252312) (lf 1171471) (lf 1171471)) (node (lf 8120639543) (lf 141296371138568) (lf 8120639543) (lf 8120639543)) (node (lf 8120901657) (lf 16375676936) (lf 8120901657) (lf 8120901657)) (node (lf 3293455) (lf 765703199473877030) (lf 3293455) (lf 3293455))) (node (node (lf 32437673631771) (lf 7822230220953321111580) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325103) (lf 141301337702420) (lf 12819325103) (lf 12819325103)) (node (lf 16980353181) (lf 115458116829196) (lf 16980353181) (lf 16980353181)) (node (lf 3539273) (lf 1071972167417741362) (lf 3539273) (lf 3539273))) (node (node (lf 12081004712) (lf 7600959365160463040542) (lf 12081004712) (lf 12081004712)) (node (lf 1663051) (lf 115459526115378) (lf 1663051) (lf 1663051)) (node (lf 136355549855912) (lf 82466727706644) (lf 136355549855912) (lf 136355549855912)) (lf 3506557)) (node (node (lf 25841409253391) (lf 9371900848231422787630) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027448465) (lf 639585917232857096) (lf 14027448465) (lf 14027448465)) (node (lf 1702429936633724986) (lf 8781397859094644441110) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 6715299469142098378768)))) (node (node (node (node (lf 1122437) (lf 8043492064049366286352) (lf 1122437) (lf 1122437)) (node (lf 3288719401) (lf 9298239977124063477814) (lf 3288719401) (lf 3288719401)) (node (lf 8929188018558074372242) (lf 7748308125674411048968) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980599005) (lf 9224263832052555104278) (lf 16980599005) (lf 16980599005))) (node (node (lf 82209907429036952849055752) (lf 9371783742546483036184) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 67623924949035) (lf 88520081686540) (lf 67623924949035) (lf 67623924949035)) (node (lf 50033349713947) (lf 6124994649384040972300) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490077) (lf 1098993768940060710) (lf 3490077) (lf 3490077))) (node (node (lf 15944730714125) (lf 8043699236229295472668) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548473) (lf 141297579343898) (lf 1548473) (lf 1548473)) (node (lf 14966972575) (lf 7453160223793056235534) (lf 14966972575) (lf 14966972575)) (node (lf 3490133) (lf 16376184902) (lf 3490133) (lf 3490133))) (node (node (lf 11879653543) (lf 8855256902879259574312) (lf 11879653543) (lf 11879653543)) (node (lf 14832738445) (lf 1157562556476244038) (lf 14832738445) (lf 14832738445)) (node (lf 140203907735783) (lf 11140382740) (lf 140203907735783) (lf 140203907735783)) (lf 963877532842246168))) (node (node (node (lf 110511187435657) (lf 9371783738148436525072) (lf 110511187435657) (lf 110511187435657)) (node (lf 16174686353) (lf 9372080998813587701818) (lf 16174686353) (lf 16174686353)) (node (lf 1761367) (lf 765686706799460360) (lf 1761367) (lf 1761367)) (node (lf 1056881) (lf 7453232287984164061210) (lf 1056881) (lf 1056881))) (node (node (lf 10182981046451145187332) (lf 6641539521041959993372) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 4094124077) (lf 725162012908371982) (lf 4094124077) (lf 4094124077)) (node (lf 120410684874907) (lf 8781397853597086302220) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326251) (lf 8781541985277836836906) (lf 3326251) (lf 3326251))) (node (node (lf 52228882915343) (lf 6420223629252828135454) (lf 52228882915343) (lf 52228882915343)) (node (lf 598021) (lf 891803996489564198) (lf 598021) (lf 598021)) (node (lf 1810641) (lf 7748398200965493506062) (lf 1810641) (lf 1810641)) (node (lf 3244399) (lf 16376512622) (lf 3244399) (lf 3244399))) (node (node (lf 163831125213227) (lf 9371900844932887904296) (lf 163831125213227) (lf 163831125213227)) (node (lf 122609439695047) (lf 1126015363751493665) (lf 122609439695047) (lf 122609439695047)) (node (lf 16846332147) (lf 137447141163028) (lf 16846332147) (lf 16846332147)) (lf 1135014320159031342))) (node (node (node (lf 86321394720901) (lf 6715317487938654404632) (lf 86321394720901) (lf 86321394720901)) (node (lf 30239992635415) (lf 9372081013107238862932) (lf 30239992635415) (lf 30239992635415)) (node (lf 972895731106496662) (lf 9224263824355973709832) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3482023) (lf 1125984577425653786) (lf 3482023) (lf 3482023))) (node (node (lf 963857191877664914) (lf 9297915703657241051164) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 16980091053) (lf 1125988427059118094) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 1125976880844259340) (lf 8389369933) (lf 8389369933)) (node (lf 3473729) (lf 137450362978346) (lf 3473729) (lf 3473729))) (node (node (lf 270367) (lf 8043591150937750011934) (lf 270367) (lf 270367)) (node (lf 1035945575865442498) (lf 945849391041364010) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911015) (lf 9224281842053018107918) (lf 16040911015) (lf 16040911015)) (lf 3506553)) (node (node (lf 1417387) (lf 9371783754641110941742) (lf 1417387) (lf 1417387)) (node (lf 5436465225) (lf 5534653800828964536328) (lf 5436465225) (lf 5436465225)) (node (lf 1693423836756377656) (lf 137455329034260) (lf 1693423836756377656) (lf 1693423836756377656)) (lf 963882483530252364))) (node (node (node (lf 43433863667727) (lf 9371657641756916432920) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639529) (lf 765700456466169864) (lf 8120639529) (lf 8120639529)) (node (lf 14564384921) (lf 639588116256112652) (lf 14564384921) (lf 14564384921)) (node (lf 3490065) (lf 93469628776486) (lf 3490065) (lf 3490065))) (node (node (lf 1270046982769180699) (lf 7896026204447548293148) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12819292319) (lf 2105364) (lf 12819292319) (lf 12819292319)) (node (lf 8523604059) (lf 9224443970540092112908) (lf 8523604059) (lf 8523604059)) (node (lf 3260747) (lf 134156391399474) (lf 3260747) (lf 3260747))) (node (node (lf 1368103) (lf 7600977379558972555294) (lf 1368103) (lf 1368103)) (node (lf 181425459003467) (lf 2105394) (lf 181425459003467) (lf 181425459003467)) (node (lf 16980517069) (lf 134150485098516) (lf 16980517069) (lf 16980517069)) (lf 3408255)) (node (node (lf 97318524510375) (lf 9372080992216517935150) (lf 97318524510375) (lf 97318524510375)) (node (lf 16174948553) (lf 78074452492296) (lf 16174948553) (lf 16174948553)) (node (lf 139105067032763) (lf 765694403380854806) (lf 139105067032763) (lf 139105067032763)) (lf 7822104113566684741648))))) (node (node (node (node (node (lf 1597573) (lf 6862891436130552741904) (lf 1597573) (lf 1597573)) (node (lf 96218744414351) (lf 9297996782744185028662) (lf 96218744414351) (lf 96218744414351)) (node (lf 185823237144659) (lf 765686706262409224) (lf 185823237144659) (lf 185823237144659)) (node (lf 9372081034555501002938) (lf 1098971777633435670) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 113811198828687) (lf 8855220865286147522584) (lf 113811198828687) (lf 113811198828687)) (node (lf 16711622839) (lf 134151224229896) (lf 16711622839) (lf 16711622839)) (node (lf 14564270233) (lf 675616911396077580) (lf 14564270233) (lf 14564270233)) (node (lf 3277079) (lf 11140481062) (lf 3277079) (lf 3277079))) (node (node (lf 102814874558611) (lf 7822257242551085383708) (lf 102814874558611) (lf 102814874558611)) (node (lf 516129) (lf 747686058896179222) (lf 516129) (lf 516129)) (node (lf 8523604047) (lf 78068681179150) (lf 8523604047) (lf 8523604047)) (node (lf 3457359) (lf 16778215474) (lf 3457359) (lf 3457359))) (node (node (lf 161631833538599) (lf 9298140884738121613342) (lf 161631833538599) (lf 161631833538599)) (node (lf 119860459299010) (lf 1157536168196784198) (lf 119860459299010) (lf 119860459299010)) (node (lf 16913399980) (lf 84665750994964) (lf 16913399980) (lf 16913399980)) (lf 878285499884830736))) (node (node (node (lf 40134926016521) (lf 7600833256674315042832) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288670225) (lf 8043681238323460374586) (lf 3288670225) (lf 3288670225)) (node (lf 5973385237) (lf 693629112761401352) (lf 5973385237) (lf 5973385237)) (node (lf 14093889002893577273406) (lf 1098993767866318870) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 10403111059) (lf 7896125281440327368728) (lf 10403111059) (lf 10403111059)) (node (lf 105015911211163) (lf 945832896219463692) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510733439179) (lf 6272586616372495335436) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227943) (lf 16375922726) (lf 3227943) (lf 3227943))) (node (node (lf 85837127663781805736280084) (lf 8855392004271011168284) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1515681) (lf 1157540563290570778) (lf 1515681) (lf 1515681)) (node (lf 761937) (lf 6272586617472006963214) (lf 761937) (lf 761937)) (node (lf 3391835) (lf 115462277578826) (lf 3391835) (lf 3391835))) (node (node (lf 12416524455) (lf 7896107275837910876200) (lf 12416524455) (lf 12416524455)) (node (lf 61028197556295) (lf 134153975636042) (lf 61028197556295) (lf 61028197556295)) (node (lf 1144046262788341966) (lf 945849385739436052) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 963877533110681628))) (node (node (node (lf 900812294115631236) (lf 8855337954478412857360) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1482805) (lf 8855401035659521736776) (lf 1482805) (lf 1482805)) (node (lf 12617996333166656798742) (lf 93467615510536) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 3162371) (lf 765696602404110362) (lf 3162371) (lf 3162371))) (node (node (lf 47830836387863) (lf 7822131141761518780444) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094009373) (lf 765700456868823054) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956933029675162) (lf 7453250294686092181516) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227955) (lf 8781559999676346351658) (lf 3227955) (lf 3227955))) (node (node (lf 87421577519247) (lf 8043537107742221467678) (lf 87421577519247) (lf 87421577519247)) (node (lf 1459212463857270788) (lf 1157555957258895398) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 1777825) (lf 945833992576712718) (lf 1777825) (lf 1777825)) (lf 3408241)) (node (node (lf 12483657899) (lf 9372026945722454507560) (lf 12483657899) (lf 12483657899)) (node (lf 131406606491847) (lf 17248927854) (lf 131406606491847) (lf 131406606491847)) (node (lf 136905641320629) (lf 945866977925742612) (lf 136905641320629) (lf 136905641320629)) (lf 1144021519950659638))) (node (node (node (lf 112710479093893) (lf 8043483061248158040088) (lf 112710479093893) (lf 112710479093893)) (node (lf 104465954168998) (lf 9372081016405773746266) (lf 104465954168998) (lf 104465954168998)) (node (lf 8120901719) (lf 9224281838754483224584) (lf 8120901719) (lf 8120901719)) (node (lf 3211529) (lf 111061009776666) (lf 3211529) (lf 3211529))) (node (node (lf 13745439023113) (lf 7527055294175667142684) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228309039) (lf 141298653020180) (lf 4228309039) (lf 4228309039)) (node (lf 16980353243) (lf 9224263826554996965388) (lf 16980353243) (lf 16980353243)) (node (lf 3342661) (lf 13288128562) (lf 3342661) (lf 3342661))) (node (node (lf 1319069) (lf 7527109338470707314718) (lf 1319069) (lf 1319069)) (node (lf 5973286921) (lf 141303620124714) (lf 5973286921) (lf 5973286921)) (node (lf 16711999657) (lf 1099009160492466190) (lf 16711999657) (lf 16711999657)) (lf 3309947)) (node (node (lf 11879686285) (lf 8043708253324154880046) (lf 11879686285) (lf 11879686285)) (node (lf 5436448785) (lf 7305541231908302716936) (lf 5436448785) (lf 5436448785)) (node (lf 2056315) (lf 84672461881366) (lf 2056315) (lf 2056315)) (lf 1135024766928781398)))) (node (node (node (node (lf 872488965) (lf 8855139796094808195088) (lf 872488965) (lf 872488965)) (node (lf 131404458745999) (lf 8855364996966898057270) (lf 131404458745999) (lf 131404458745999)) (node (lf 118211795902611) (lf 945830694041583624) (lf 118211795902611) (lf 118211795902611)) (node (lf 1711438235534573660) (lf 1071939182068645910) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 927837191354318991) (lf 8855256894083166552088) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416524441) (lf 725157614727577612) (lf 12416524441) (lf 12416524441)) (node (lf 67626206978131) (lf 76969169551372) (lf 67626206978131) (lf 67626206978131)) (node (lf 3490073) (lf 108862791794726) (lf 3490073) (lf 3490073))) (node (node (lf 120409073868947) (lf 9150422815860589019164) (lf 120409073868947) (lf 120409073868947)) (node (lf 1056817) (lf 141303619960854) (lf 1056817) (lf 1056817)) (node (lf 14967070927) (lf 9529622542) (lf 14967070927) (lf 14967070927)) (node (lf 3277139) (lf 111063962566726) (lf 3277139) (lf 3277139))) (node (node (lf 126456052433063) (lf 9372080983420424912926) (lf 126456052433063) (lf 126456052433063)) (node (lf 5436448781) (lf 134153707462726) (lf 5436448781) (lf 5436448781)) (node (lf 1957999) (lf 1125984577425457172) (lf 1957999) (lf 1957999)) (lf 878301992559493136))) (node (node (node (lf 84122371432581) (lf 7822203192758487072784) (lf 84122371432581) (lf 84122371432581)) (node (lf 11879702697) (lf 9371873833230728282170) (lf 11879702697) (lf 11879702697)) (node (lf 134705007206611) (lf 6272640657369000624136) (lf 134705007206611) (lf 134705007206611)) (node (lf 1153061709118423230) (lf 9224443976037650251798) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 15944596496389) (lf 9371909843336049639448) (lf 15944596496389) (lf 15944596496389)) (node (lf 855787295844155546) (lf 141303619878924) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 121510733373595) (lf 1098962980869193740) (lf 121510733373595) (lf 121510733373595)) (node (lf 3457321) (lf 945849385739501610) (lf 3457321) (lf 3457321))) (node (node (lf 846764701413228684) (lf 8855419025868775440412) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 2105505) (lf 10805788698) (lf 2105505) (lf 2105505)) (node (lf 106390194915959185433296928) (lf 9224065669270903930894) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3408225) (lf 16376217674) (lf 3408225) (lf 3408225))) (node (node (lf 12416524425) (lf 7896134297435675148328) (lf 12416524425) (lf 12416524425)) (node (lf 100948774286038799349235726) (lf 1157562556744679498) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1144045712428351662) (lf 1125993373518610452) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 963877533244899358))) (node (node (node (lf 24740957921293) (lf 8855391997673941401616) (lf 24740957921293) (lf 24740957921293)) (node (lf 1387141674337476628) (lf 9298113888429124780108) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 122609976631495) (lf 945830694041829384) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260675) (lf 9224137733462011756570) (lf 3260675) (lf 3260675))) (node (node (lf 87421443301523) (lf 9150296715071022415900) (lf 87421443301523) (lf 87421443301523)) (node (lf 12685107373) (lf 909815644944941070) (lf 12685107373) (lf 12685107373)) (node (lf 6241869909) (lf 9224137725765430362124) (lf 6241869909) (lf 6241869909)) (node (lf 3391797) (lf 1098993769208496170) (lf 3391797) (lf 3391797))) (node (node (lf 122608365592719) (lf 7527046288075924013086) (lf 122608365592719) (lf 122608365592719)) (node (lf 179226167279687) (lf 1125991177113255974) (lf 179226167279687) (lf 179226167279687)) (node (lf 1990887) (lf 1125977980355887118) (lf 1990887) (lf 1990887)) (lf 3506545)) (node (node (lf 33538124898317) (lf 9372080991117006307372) (lf 33538124898317) (lf 33538124898317)) (node (lf 8191291231262545068174) (lf 1998977) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905641074869) (lf 1071972167417741332) (lf 136905641074869) (lf 136905641074869)) (lf 963877535123947578))) (node (node (node (lf 918828891648401540) (lf 6862900447727854010392) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 104465886920854) (lf 725156514947497992) (lf 104465886920854) (lf 104465886920854)) (node (lf 5973385241) (lf 1099009160089813000) (lf 5973385241) (lf 5973385241)) (node (lf 3326221) (lf 130852219371546) (lf 3326221) (lf 3326221))) (node (node (lf 972878685320454294) (lf 9297942725255005323292) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8523341871) (lf 115454224113684) (lf 8523341871) (lf 8523341871)) (node (lf 14832803997) (lf 111060070252556) (lf 14832803997) (lf 14832803997)) (node (lf 3293511) (lf 134153975185458) (lf 3293511) (lf 3293511))) (node (node (lf 11611218053) (lf 9150422816960100646942) (lf 11611218053) (lf 11611218053)) (node (lf 13490512009) (lf 1125993376136511530) (lf 13490512009) (lf 13490512009)) (node (lf 16174882985) (lf 693636807732150292) (lf 16174882985) (lf 16174882985)) (lf 3416479)) (node (node (lf 1433647) (lf 8043735274921919152174) (lf 1433647) (lf 1433647)) (node (lf 14027448525) (lf 76974940848136) (lf 14027448525) (lf 14027448525)) (node (lf 69827243499579) (lf 7305658333195195957270) (lf 69827243499579) (lf 69827243499579)) (lf 5756068777307456864272)))) (node (node (node (node (lf 106501) (lf 6862900443329807499280) (lf 106501) (lf 106501)) (node (lf 8781505959783715618958) (lf 9371900852629469298742) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 133605361344659) (lf 6272568599774962565128) (lf 133605361344659) (lf 133605361344659)) (node (lf 1711438235534327868) (lf 8781541974282720559126) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 44531361882121) (lf 7822257240352062128152) (lf 44531361882121) (lf 44531361882121)) (node (lf 67624059232283) (lf 725164211797442572) (lf 67624059232283) (lf 67624059232283)) (node (lf 52232909905947) (lf 1071933684510261260) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293467) (lf 111061815083046) (lf 3293467) (lf 3293467))) (node (node (lf 981886983818403986) (lf 9298059818845317169180) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564849) (lf 765700457674129434) (lf 1564849) (lf 1564849)) (node (lf 17114587351) (lf 6272568603073497448462) (lf 17114587351) (lf 17114587351)) (node (lf 3391829) (lf 9224317901636362715206) (lf 3391829) (lf 3391829))) (node (node (lf 1333096279248805926) (lf 9297942731852075089960) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 14832738507) (lf 1126008766681628705) (lf 14832738507) (lf 14832738507)) (node (lf 69826438094895) (lf 945847186716147732) (lf 69826438094895) (lf 69826438094895)) (lf 1135014318145765392))) (node (node (node (lf 110511187370117) (lf 9297978747454954586128) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879686289) (lf 9298140900131284402234) (lf 11879686289) (lf 11879686289)) (node (lf 134154915848402) (lf 8781397851398063046664) (lf 134154915848402) (lf 134154915848402)) (node (lf 1056895) (lf 6272640667264605274138) (lf 1056895) (lf 1056895))) (node (node (lf 46732801155093) (lf 9372080980121890029592) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126003273486385306) (lf 1125976881314611212) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 138003676356811) (lf 747674507313201164) (lf 138003676356811) (lf 138003676356811)) (node (lf 3244331) (lf 1125993373518676010) (lf 3244331) (lf 3244331))) (node (node (lf 1302559) (lf 9298239962830412316700) (lf 1302559) (lf 1302559)) (node (lf 1728707) (lf 765703206922960934) (lf 1728707) (lf 1728707)) (node (lf 2105567) (lf 9224119712466432475150) (lf 2105567) (lf 2105567)) (node (lf 3514795) (lf 9224444009022999085138) (lf 3514795) (lf 3514795))) (node (node (lf 1342104577880981547) (lf 7896161319033439420456) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 114912858300559) (lf 141303620452434) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974511) (lf 130849266090004) (lf 1974511) (lf 1974511)) (lf 1135014319756378152))) (node (node (node (lf 9887797112474236461060) (lf 9372026932528314974224) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1499191) (lf 9298239990318203011150) (lf 1499191) (lf 1499191)) (node (lf 999917878962176198) (lf 1125974681821003784) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3350935) (lf 1071941381091901466) (lf 3350935) (lf 3350935))) (node (node (lf 118209782145171) (lf 7600815248872875294748) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058205) (lf 134151224279054) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 1071933684510507020) (lf 6241820749) (lf 6241820749)) (node (lf 3375425) (lf 9224443987032766529578) (lf 3375425) (lf 3375425))) (node (node (lf 8191210140627843104910) (lf 7527055295275178770462) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 963883583378350274) (lf 891806195512819754) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1892551) (lf 7748542316153569624078) (lf 1892551) (lf 1892551)) (lf 3424633)) (node (node (lf 11879686315) (lf 8043618181331607306286) (lf 11879686315) (lf 11879686315)) (node (lf 8781650092016033906830) (lf 17249026170) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1117027414004367540) (lf 15972810772) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 954873085252239432))) (node (node (node (lf 25840603766799) (lf 7822131139562495524888) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825639449) (lf 725162012505718792) (lf 3825639449) (lf 3825639449)) (node (lf 14564384981) (lf 1126034056389017608) (lf 14564384981) (lf 14564384981)) (node (lf 3375377) (lf 7305676356389798494246) (lf 3375377) (lf 3375377))) (node (node (lf 50029859676187) (lf 8043591149838238384156) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325087) (lf 16375881748) (lf 12819325087) (lf 12819325087)) (node (lf 1826911) (lf 9224317869750525509644) (lf 1826911) (lf 1826911)) (node (lf 3162443) (lf 134154512121906) (lf 3162443) (lf 3162443))) (node (node (lf 11544100996) (lf 7896107270340352737310) (lf 11544100996) (lf 11544100996)) (node (lf 50033081294923) (lf 16375881778) (lf 50033081294923) (lf 50033081294923)) (node (lf 131956832010408) (lf 891795194289242132) (lf 131956832010408) (lf 131956832010408)) (lf 3539325)) (node (node (lf 61026049810471) (lf 9298122879135705120814) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027432137) (lf 7453124191697502322696) (lf 14027432137) (lf 14027432137)) (node (lf 140204713140467) (lf 1098969578610147350) (lf 140204713140467) (lf 140204713140467)) (lf 7379382255796850196496)))) (node (node (node (node (lf 1155205) (lf 7379454313390888255504) (lf 1155205) (lf 1155205)) (node (lf 3288719377) (lf 9372026953419035902006) (lf 3288719377) (lf 3288719377)) (node (lf 8929206032956583854226) (lf 1098960781577469960) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16980598973) (lf 1098989369819742230) (lf 16980598973) (lf 16980598973))) (node (node (lf 79724190736521) (lf 7822320290746845429784) (lf 79724190736521) (lf 79724190736521)) (node (lf 67623924949019) (lf 891801246301208588) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626072694811) (lf 8781325796003048243212) (lf 67626072694811) (lf 67626072694811)) (node (lf 3359007) (lf 115459861659686) (lf 3359007) (lf 3359007))) (node (node (lf 33537051025429) (lf 9298077833243826683932) (lf 33537051025429) (lf 33537051025429)) (node (lf 1548465) (lf 891801247240732698) (lf 1548465) (lf 1548465)) (node (lf 17114587295) (lf 8781325797102559870990) (lf 17114587295) (lf 17114587295)) (node (lf 3539285) (lf 1126034060549767238) (lf 3539285) (lf 3539285))) (node (node (lf 12416524455) (lf 9297978760649094119464) (lf 12416524455) (lf 12416524455)) (node (lf 990906280989769868) (lf 945866983227408458) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140203907735759) (lf 1125991174495322132) (lf 140203907735759) (lf 140203907735759)) (lf 1135014318682636312))) (node (node (node (lf 110512261177481) (lf 7600959357463881646096) (lf 110512261177481) (lf 110512261177481)) (node (lf 32439284441139) (lf 8855365006862502707272) (lf 32439284441139) (lf 32439284441139)) (node (lf 48934106587207) (lf 7453250292487068925960) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105599) (lf 7748380193164053757978) (lf 2105599) (lf 2105599))) (node (node (lf 10182981059645284720644) (lf 6715326497336932417564) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 4094124061) (lf 725164211931660302) (lf 4094124061) (lf 4094124061)) (node (lf 138003407855771) (lf 91268860657676) (lf 138003407855771) (lf 138003407855771)) (node (lf 3391789) (lf 1098987172138631210) (lf 3391789) (lf 3391789))) (node (node (lf 52231030431771) (lf 7379454321087469649950) (lf 52231030431771) (lf 52231030431771)) (node (lf 696397) (lf 909818394999078950) (lf 696397) (lf 696397)) (node (lf 2105565) (lf 93468018163726) (lf 2105565) (lf 2105565)) (node (lf 3285391) (lf 1126034063234121838) (lf 3285391) (lf 3285391))) (node (node (lf 163831125229611) (lf 8855401018067335692328) (lf 163831125229611) (lf 163831125229611)) (node (lf 131405532717255) (lf 1126015366369067090) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662547) (lf 909835981346619412) (lf 16443662547) (lf 16443662547)) (lf 900827140072210486))) (node (node (node (lf 112709673787525) (lf 6862891440528599253016) (lf 112709673787525) (lf 112709673787525)) (node (lf 11437260579666835849238) (lf 9298239994716249522262) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 999917878962077846) (lf 7748542312855034740744) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3514795) (lf 8781541976481743814682) (lf 3514795) (lf 3514795))) (node (node (lf 963870386017198226) (lf 9371702679952213475356) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 16980091037) (lf 88520752545812) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 7453376395475658784780) (lf 6241755165) (lf 6241755165)) (node (lf 3506497) (lf 909835981346619442) (lf 3506497) (lf 3506497))) (node (node (lf 270365) (lf 6863008537417445982238) (lf 270365) (lf 270365)) (node (lf 1646665) (lf 945849388893880362) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 8781596013080202592270) (lf 15503777959) (lf 15503777959)) (lf 3187075)) (node (node (lf 12684992683) (lf 7600959373956556062766) (lf 12684992683) (lf 12684992683)) (node (lf 7583965263) (lf 5682227753418909384712) (lf 7583965263) (lf 7583965263)) (node (lf 1693423836756377656) (lf 16778215444) (lf 1693423836756377656) (lf 1693423836756377656)) (lf 1135019269370642508))) (node (node (node (lf 1215997190170869775) (lf 8855193843688383250456) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 8120639513) (lf 88519813251080) (lf 8120639513) (lf 8120639513)) (node (lf 14564368585) (lf 7453124193896525578252) (lf 14564368585) (lf 14564368585)) (node (lf 3522833) (lf 891803990382493734) (lf 3522833) (lf 3522833))) (node (node (lf 1270064574955225115) (lf 8855256896282189807644) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 17114325175) (lf 137447141023764) (lf 17114325175) (lf 17114325175)) (node (lf 6376087583) (lf 16375709708) (lf 6376087583) (lf 6376087583)) (node (lf 3293515) (lf 15972810802) (lf 3293515) (lf 3293515))) (node (node (lf 30239724216359) (lf 8043699237328807100446) (lf 30239724216359) (lf 30239724216359)) (node (lf 181425459019851) (lf 137449758998578) (lf 181425459019851) (lf 181425459019851)) (node (lf 16980517037) (lf 10066509844) (lf 16980517037) (lf 16980517037)) (lf 3441023)) (node (node (lf 97318524510351) (lf 9371765743541136310324) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027399313) (lf 9224011622776840503304) (lf 14027399313) (lf 14027399313)) (node (lf 140204578660539) (lf 7305676347593705472022) (lf 140204578660539) (lf 140204578660539)) (lf 7895891089861657165840))))) (node (node (node (node (node (lf 1597587) (lf 7600761199080276983824) (lf 1597587) (lf 1597587)) (node (lf 105015105904783) (lf 9371783759039157452854) (lf 105015105904783) (lf 105015105904783)) (node (lf 185823505580115) (lf 74770146295816) (lf 185823505580115) (lf 185823505580115)) (node (lf 1144052860663316666) (lf 93468555034646) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 95668115996815) (lf 9297942723055982067736) (lf 95668115996815) (lf 95668115996815)) (node (lf 12416622761) (lf 141303619846152) (lf 12416622761) (lf 12416622761)) (node (lf 16711884953) (lf 693631310173995020) (lf 16711884953) (lf 16711884953)) (node (lf 3375385) (lf 7748524314949199642662) (lf 3375385) (lf 3375385))) (node (node (lf 120407060603027) (lf 7896044218846057807900) (lf 120407060603027) (lf 120407060603027)) (node (lf 466993) (lf 1157516373765963798) (lf 466993) (lf 466993)) (node (lf 6375989279) (lf 909805195020632078) (lf 6375989279) (lf 6375989279)) (node (lf 3162451) (lf 7748542346939895201862) (lf 3162451) (lf 3162451))) (node (node (lf 100067236446375) (lf 9371927861033094037534) (lf 100067236446375) (lf 100067236446375)) (node (lf 119860593516738) (lf 945864784204152902) (lf 119860593516738) (lf 119860593516738)) (node (lf 16107798700) (lf 891797393312530452) (lf 16107798700) (lf 16107798700)) (lf 878287698908119056))) (node (node (node (lf 40134926082057) (lf 7379481334988652527632) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583703081) (lf 8043699252721969889338) (lf 7583703081) (lf 7583703081)) (node (lf 6241820693) (lf 8781343808202534502408) (lf 6241820693) (lf 6241820693)) (node (lf 115457138711704186097745982) (lf 115458787917846) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 14161207443) (lf 8855364980474223640600) (lf 14161207443) (lf 14161207443)) (node (lf 138001528610987) (lf 1157540562351046668) (lf 138001528610987) (lf 138001528610987)) (node (lf 138003542139091) (lf 693631311784656908) (lf 138003542139091) (lf 138003542139091)) (node (lf 3309863) (lf 137450094542886) (lf 3309863) (lf 3309863))) (node (node (lf 85837127663781805736280076) (lf 9298113862040845713436) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105529) (lf 1157555956453589018) (lf 2105529) (lf 2105529)) (node (lf 729169) (lf 693632411296284686) (lf 729169) (lf 729169)) (node (lf 3490139) (lf 9224317903835385970762) (lf 3490139) (lf 3490139))) (node (node (lf 11342766217) (lf 8855337967672552390696) (lf 11342766217) (lf 11342766217)) (node (lf 43435743043599) (lf 13557309514) (lf 43435743043599) (lf 43435743043599)) (node (lf 1144046262788341934) (lf 1071950177184858132) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 1135014318951071772))) (node (node (node (lf 900812294652502148) (lf 9298059812248247402512) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 31339638579221) (lf 9298239987019668127816) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441748167) (lf 9224137723566407106568) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195139) (lf 7305676349792728727578) (lf 3195139) (lf 3195139))) (node (node (lf 47832447000599) (lf 7895918118056491204636) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107757) (lf 1157518572252381198) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956933029609626) (lf 8781415867995595816972) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277107) (lf 1098989371161919530) (lf 3277107) (lf 3277107))) (node (node (lf 105014032031887) (lf 8855193846986918133790) (lf 105014032031887) (lf 105014032031887)) (node (lf 1630279) (lf 141303620091942) (lf 1630279) (lf 1630279)) (node (lf 2105553) (lf 1071934784022134798) (lf 2105553) (lf 2105553)) (lf 3441009)) (node (node (lf 12483674283) (lf 9372080988917983051816) (lf 12483674283) (lf 12483674283)) (node (lf 122609439662223) (lf 1157562559160598638) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104664576181) (lf 134153975185428) (lf 139104664576181) (lf 139104664576181)) (lf 900827140340645946))) (node (node (node (lf 112711552966797) (lf 8855139800492854706200) (lf 112711552966797) (lf 112711552966797)) (node (lf 104465954168982) (lf 9372063014101892137072) (lf 104465954168982) (lf 104465954168982)) (node (lf 5973401625) (lf 8781596009781667708936) (lf 5973401625) (lf 5973401625)) (node (lf 3326217) (lf 115459056353306) (lf 3326217) (lf 3326217))) (node (node (lf 84628054252200188107210772) (lf 7600842270470639566876) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228309023) (lf 10804936724) (lf 4228309023) (lf 4228309023)) (node (lf 14832853149) (lf 7748542315054057996300) (lf 14832853149) (lf 14832853149)) (node (lf 3211591) (lf 1126008766681628722) (lf 3211591) (lf 3211591))) (node (node (lf 1319065) (lf 7822257243650597011486) (lf 1319065) (lf 1319065)) (node (lf 12101460473106039095304) (lf 11408850977) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 15503794345) (lf 130851414065166) (lf 15503794345) (lf 15503794345)) (lf 3342715)) (node (node (lf 12684992653) (lf 9150512897748741242926) (lf 12684992653) (lf 12684992653)) (node (lf 7583965257) (lf 7453115184498247565320) (lf 7583965257) (lf 7583965257)) (node (lf 69827377979483) (lf 9224065673668950442006) (lf 69827377979483) (lf 69827377979483)) (lf 1144031966183538774)))) (node (node (node (node (lf 1409359877) (lf 9297861653864642740240) (lf 1409359877) (lf 1409359877)) (node (lf 7010555477762724118670) (lf 9298086854736732602422) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 120410819158163) (lf 9126969352) (lf 120410819158163) (lf 120410819158163)) (node (lf 1711438235534573628) (lf 134150485327894) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 113261375897743) (lf 9297978751853001097240) (lf 113261375897743) (lf 113261375897743)) (node (lf 16711622809) (lf 88520081440780) (lf 16711622809) (lf 16711622809)) (node (lf 51133398278171) (lf 891789696731086860) (lf 51133398278171) (lf 51133398278171)) (node (lf 3522841) (lf 9224263840848648126502) (lf 3522841) (lf 3522841))) (node (node (lf 837756402579759250) (lf 9297996768450533867548) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 96718788214909369626001440) (lf 10805755926) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587355) (lf 1125977980355641358) (lf 17114587355) (lf 17114587355)) (node (lf 3293523) (lf 9224281872839343685702) (lf 3293523) (lf 3293523))) (node (node (lf 1384489) (lf 6715398561528040243240) (lf 1384489) (lf 1384489)) (node (lf 6241755149) (lf 13288874054) (lf 6241755149) (lf 6241755149)) (node (lf 69826572574799) (lf 765703198936973332) (lf 69826572574799) (lf 69826572574799)) (lf 900827137522073616))) (node (node (node (lf 92918464454789) (lf 8855220860888101011472) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879702673) (lf 8043735281518988918842) (lf 11879702673) (lf 11879702673)) (node (lf 1098999269854716114) (lf 747672308289945608) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9445881521099197104318) (lf 16375791638) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 29139004497941) (lf 9298239960631389061144) (lf 29139004497941) (lf 29139004497941)) (node (lf 1126004373065261226) (lf 10805673996) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 138003542139035) (lf 84671790792716) (lf 138003542139035) (lf 138003542139035)) (node (lf 3506473) (lf 1071950177184923690) (lf 3506473) (lf 3506473))) (node (node (lf 990895282853224602) (lf 9150566931048665137180) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9445588753034933305504) (lf 17248239642) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827037) (lf 747675606824828942) (lf 1827037) (lf 1827037)) (node (lf 3440993) (lf 137452510462026) (lf 3440993) (lf 3440993))) (node (node (lf 1515689) (lf 8855364989270316662824) (lf 1515689) (lf 1515689)) (node (lf 100949364644900102929465358) (lf 134154512121889) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 108856349179924) (lf 1974385) (lf 1974385)) (lf 878297596123529256))) (node (node (node (lf 42333143965709) (lf 9298113855443775946768) (lf 42333143965709) (lf 42333143965709)) (node (lf 16443187381) (lf 9372081008709192351820) (lf 16443187381) (lf 16443187381)) (node (lf 122609976631447) (lf 1071931485487251464) (lf 122609976631447) (lf 122609976631447)) (node (lf 3293443) (lf 891797393312727066) (lf 3293443) (lf 3293443))) (node (node (lf 118207768879251) (lf 9297870667660967264284) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685107357) (lf 945844441963970574) (lf 12685107357) (lf 12685107357)) (node (lf 6241869901) (lf 891789696731332620) (lf 6241869901) (lf 6241869901)) (node (lf 3359031) (lf 115460130095146) (lf 3359031) (lf 3359031))) (node (node (lf 7010483411371519295630) (lf 8043555122140730982430) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 179226167328839) (lf 1157562554328760358) (lf 179226167328839) (lf 179226167328839)) (node (lf 1892547) (lf 8781541969884674048014) (lf 1892547) (lf 1892547)) (lf 3539313)) (node (node (lf 11068316686594672508940) (lf 7379517380278345973806) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 8781587041621250719886) (lf 2105588) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 139104664330421) (lf 14093533204) (lf 139104664330421) (lf 139104664330421)) (lf 981891933633462330))) (node (node (node (lf 918828892453732493) (lf 7379409281792660979736) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3825655849) (lf 725157614459142152) (lf 3825655849) (lf 3825655849)) (node (lf 8120901705) (lf 130851011411976) (lf 8120901705) (lf 8120901705)) (node (lf 3211535) (lf 16375824410) (lf 3211535) (lf 3211535))) (node (node (lf 972878685320454280) (lf 9371729701549977747484) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8523341855) (lf 115459526115348) (lf 8523341855) (lf 8523341855)) (node (lf 16980353229) (lf 9224281840953506480140) (lf 16980353229) (lf 16980353229)) (node (lf 3342663) (lf 13556596786) (lf 3342663) (lf 3342663))) (node (node (lf 12148088965) (lf 9297996769550045495326) (lf 12148088965) (lf 12148088965)) (node (lf 14027399305) (lf 1157562554597195818) (lf 14027399305) (lf 14027399305)) (node (lf 16711753897) (lf 747680004065902612) (lf 16711753897) (lf 16711753897)) (lf 3441021)) (node (node (lf 26941189349415) (lf 8855392014166615818286) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027448521) (lf 9224002615577585745928) (lf 14027448521) (lf 14027448521)) (node (lf 1702429936701104186) (lf 7453232285785140805654) (lf 1702429936701104186) (lf 1702429936701104186)) (lf 5829855753602429288464)))) (node (node (node (node (lf 172037) (lf 7379409277394614468624) (lf 172037) (lf 172037)) (node (lf 1450033) (lf 9298122883533751631926) (lf 1450033) (lf 1450033)) (node (lf 8929206034056162730178) (lf 675614714251886600) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16980599029) (lf 1098987170796453910) (lf 16980599029) (lf 16980599029))) (node (node (lf 82209907429036952849072140) (lf 7896044216647034552344) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 34638576115755) (lf 747686058225090572) (lf 34638576115755) (lf 34638576115755)) (node (lf 67626341195803) (lf 9395404812) (lf 67626341195803) (lf 67626341195803)) (node (lf 3326235) (lf 9224281855247157641254) (lf 3326235) (lf 3326235))) (node (node (lf 981886983952621714) (lf 7822338307344378200092) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564833) (lf 1157518573057687578) (lf 1564833) (lf 1564833)) (node (lf 14967038111) (lf 675618012786769934) (lf 14967038111) (lf 14967038111)) (node (lf 3424597) (lf 130855172161606) (lf 3424597) (lf 3424597))) (node (node (lf 10920724719606218145800) (lf 9371729708147047514152) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 13758980237) (lf 1126008769299300422) (lf 13758980237) (lf 13758980237)) (node (lf 1648379043718479918) (lf 1071947978161569812) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 878304192119652376))) (node (node (node (lf 110512261111941) (lf 9371765723749927010320) (lf 110512261111941) (lf 110512261111941)) (node (lf 16174686381) (lf 9371927876426256826426) (lf 16174686381) (lf 16174686381)) (node (lf 134155184283858) (lf 91268592222216) (lf 134155184283858) (lf 134155184283858)) (node (lf 1056893) (lf 747682203894595610) (lf 1056893) (lf 1056893))) (node (node (lf 46732801187861) (lf 6198817663272125448220) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126004372998013082) (lf 88520215658510) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 138003676356763) (lf 7305658327697637818380) (lf 138003676356763) (lf 138003676356763)) (node (lf 3260715) (lf 7453376411968333201450) (lf 3260715) (lf 3260715))) (node (node (lf 17044242358287) (lf 9372026939125384740892) (lf 17044242358287) (lf 17044242358287)) (node (lf 630857) (lf 1157518573862993958) (lf 630857) (lf 630857)) (node (lf 1826977) (lf 765690005334343694) (lf 1826977) (lf 1826977)) (node (lf 3539297) (lf 16376283218) (lf 3539297) (lf 3539297))) (node (node (lf 1342104577880981547) (lf 8855392010868080934952) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 131405666967751) (lf 14094180434) (lf 131405666967751) (lf 131405666967751)) (node (lf 1974481) (lf 16374972436) (lf 1974481) (lf 1974481)) (lf 954870335063883822))) (node (node (node (lf 9887797121270329483268) (lf 9372080975723843518480) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 31339772796967) (lf 9372081009808703979598) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191327264458147414166) (lf 1098987169856929800) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3416479) (lf 134150753763354) (lf 3416479) (lf 3416479))) (node (node (lf 118209782210711) (lf 7822176177757792567324) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091061) (lf 10805690382) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 134149814239244) (lf 8389369941) (lf 8389369941)) (node (lf 3408193) (lf 16375955498) (lf 3408193) (lf 3408193))) (node (node (lf 8191210140627843072142) (lf 6862999530218191224862) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1035941177416278210) (lf 909820594022334506) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1892519) (lf 1098989369282871310) (lf 1892519) (lf 1892519)) (lf 3449251)) (node (node (lf 12684992683) (lf 8855274920576303972398) (lf 12684992683) (lf 12684992683)) (node (lf 1712209) (lf 5239505895649074839560) (lf 1712209) (lf 1712209)) (node (lf 1135041812513849524) (lf 1126030756914511892) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 963880284506996808))) (node (node (node (lf 43432789811215) (lf 8043492068447412797464) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639541) (lf 725164211529007112) (lf 8120639541) (lf 8120639541)) (node (lf 14564384969) (lf 137448081276936) (lf 14564384969) (lf 14564384969)) (node (lf 3440913) (lf 7748398214159633039398) (lf 3440913) (lf 3440913))) (node (node (lf 50031738724379) (lf 7527091322972686172188) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325179) (lf 17248976916) (lf 17114325179) (lf 17114325179)) (node (lf 6376087639) (lf 1099009160358248460) (lf 6376087639) (lf 6376087639)) (node (lf 3195211) (lf 14093533234) (lf 3195211) (lf 3195211))) (node (node (lf 12080971908) (lf 8855337962174994251806) (lf 12080971908) (lf 12080971908)) (node (lf 1486237360290627659) (lf 17248976946) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 136354878521512) (lf 945838390622994452) (lf 136354878521512) (lf 136354878521512)) (lf 3359103)) (node (node (lf 61026049810447) (lf 9371927869829187059758) (lf 61026049810447) (lf 61026049810447)) (node (lf 16174948557) (lf 7748272096877392019464) (lf 16174948557) (lf 16174948557)) (node (lf 140204713140411) (lf 91269531746326) (lf 140204713140411) (lf 140204713140411)) (lf 7526956208386795044880)))) (node (node (node (node (lf 1122313) (lf 7600815242275805528080) (lf 1122313) (lf 1122313)) (node (lf 7583703087) (lf 9372062982216054931510) (lf 7583703087) (lf 7583703087)) (node (lf 8929206034056095482002) (lf 9224047651573859532808) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549821) (lf 111060741341206) (lf 16980549821) (lf 16980549821))) (node (node (lf 7674638256168252850316) (lf 7896107267041817853976) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 67623924883483) (lf 909815644810723340) (lf 67623924883483) (lf 67623924883483)) (node (lf 67626072629275) (lf 82472767504396) (lf 67626072629275) (lf 67626072629275)) (node (lf 3490079) (lf 9224317884044176670758) (lf 3490079) (lf 3490079))) (node (node (lf 51129237069845) (lf 7822347314543632957468) (lf 51129237069845) (lf 51129237069845)) (node (lf 1548449) (lf 909815645750247450) (lf 1548449) (lf 1548449)) (node (lf 778333) (lf 1098960781980123150) (lf 778333) (lf 778333)) (node (lf 3359063) (lf 137452242026566) (lf 3359063) (lf 3359063))) (node (node (lf 11342766217) (lf 9371765736944066543656) (lf 11342766217) (lf 11342766217)) (node (lf 1695823) (lf 1071967772794011722) (lf 1695823) (lf 1695823)) (node (lf 132507191861423) (lf 93461844148244) (lf 132507191861423) (lf 132507191861423)) (lf 878304192388087836))) (node (node (node (lf 110512261243017) (lf 7822320286348798918672) (lf 110512261243017) (lf 110512261243017)) (node (lf 168228903354419) (lf 9298086864632337252424) (lf 168228903354419) (lf 168228903354419)) (node (lf 52232641470535) (lf 7748398197666958622728) (lf 52232641470535) (lf 52232641470535)) (node (lf 2105597) (lf 8781397861293667696666) (lf 2105597) (lf 2105597))) (node (node (lf 10182981059645553156100) (lf 6862900449926877265948) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 8389107771) (lf 1157509776159227918) (lf 8389107771) (lf 8389107771)) (node (lf 138003407790235) (lf 9224119711366920847372) (lf 138003407790235) (lf 138003407790235)) (node (lf 3457325) (lf 108863060230186) (lf 3457325) (lf 3457325))) (node (node (lf 86441664369572614550798358) (lf 7600815249972386922526) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 5704884229) (lf 1157536166049300518) (lf 5704884229) (lf 5704884229)) (node (lf 1810593) (lf 9224137726864941989902) (lf 1810593) (lf 1810593)) (node (lf 3309935) (lf 137454926381166) (lf 3309935) (lf 3309935))) (node (node (lf 102816082665643) (lf 9298122875837170237480) (lf 102816082665643) (lf 102816082665643)) (node (lf 113813078204559) (lf 1126015364221583442) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315731) (lf 134153706717204) (lf 16846315731) (lf 16846315731)) (lf 954870335600754742))) (node (node (node (lf 95118293082253) (lf 7526974227183351070744) (lf 95118293082253) (lf 95118293082253)) (node (lf 101717107859607) (lf 9372026971011221946454) (lf 101717107859607) (lf 101717107859607)) (node (lf 999917328870719638) (lf 8781559980984648679432) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3547567) (lf 1098987171064889370) (lf 3547567) (lf 3547567))) (node (node (lf 963870386419859607) (lf 6862963500321660567580) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1564735) (lf 88521021014036) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 7748524300655548481548) (lf 8389369885) (lf 8389369885)) (node (lf 3522881) (lf 945864778902454322) (lf 3522881) (lf 3522881))) (node (node (lf 270361) (lf 7379517371482252951582) (lf 270361) (lf 270361)) (node (lf 5436416071) (lf 1071950180607967274) (lf 5436416071) (lf 5436416071)) (node (lf 16712081639) (lf 1098993767329447950) (lf 16712081639) (lf 16712081639)) (lf 3219847)) (node (node (lf 11611234445) (lf 8855337970971087274030) (lf 11611234445) (lf 11611234445)) (node (lf 5436465169) (lf 6124949611188743929864) (lf 5436465169) (lf 5436465169)) (node (lf 16712114393) (lf 6125012669280108625942) (lf 16712114393) (lf 16712114393)) (lf 963883583041880142))) (node (node (node (lf 1216014782356914191) (lf 9297915701458217795608) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12416639157) (lf 909815644542287880) (lf 12416639157) (lf 12416639157)) (node (lf 16711885013) (lf 8781289767206029213708) (lf 16711885013) (lf 16711885013)) (node (lf 3178773) (lf 909818389160411174) (lf 3178773) (lf 3178773))) (node (node (lf 1270064576834273307) (lf 9297978754052024352796) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12819226783) (lf 137449758998548) (lf 12819226783) (lf 12819226783)) (node (lf 6376054863) (lf 1126034056657453068) (lf 6376054863) (lf 6376054863)) (node (lf 3342667) (lf 1126030756914511922) (lf 3342667) (lf 3342667))) (node (node (lf 1324087980348211239) (lf 8855392005370522796062) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 120410416455883) (lf 137447611514930) (lf 120410416455883) (lf 120410416455883)) (node (lf 16174915757) (lf 1125982378402168852) (lf 16174915757) (lf 16174915757)) (lf 3473791)) (node (node (lf 131403519221931) (lf 8043618184630142189620) (lf 131403519221931) (lf 131403519221931)) (node (lf 16174948497) (lf 675614712372822024) (lf 16174948497) (lf 16174948497)) (node (lf 138005018534075) (lf 7453250300183650320406) (lf 138005018534075) (lf 138005018534075)) (lf 9297843639466133225488))))))
set_option maxRecDepth 524288 in
private def p25336 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc642de826b08b2404a810c5550ae51976346865d0eb6177280fcb07064e0c641318b0b1ed209da80ec5432037151c1b850198aa615ca80bc68b0eae19da809ca5f018e09da38dc65d0e353f467e890170c8618f40669013014a262c49b8b2f01e63d6451c46d18cbe1b4280bd0150c8618f43f48008968b07dc5a246cf8ef21b3a80ac543065a0c9c00c80eea02714f419683211fa202940974fd1865a0c9c2a180ec824f3f4409350118e6a1a325a3c21f0b6504a61648128943b2ddc5a3832706322c341318a1ca01f402c39546798d161d5c397465b8cb619e2806c74320171de434e50098aa6169a800d0010e2d401e0758689025140160d8817697a314b42ee8fd30e5d2ab65bd8f691695287e32186410aae069c2b94a1d84b609da50ac65f0cf91b66320863f0a8614f42e985d90b7a10c232cc30f0db219643aa85dc9417151c196832b007a028a34cc6430c82155c0d085728d131a643b68688940f196c3a449fd88e609f42b3499f8c8619042b9803f0ae1240600e80088f8b197c358446b84520fac04d42778c7a190450f85430a7a09dc3e2846b0862285241bc22907d616ca3e2c6430c7e160c2c2863d0a7a0cb419087c51202019c09947c58c7a190450f8643143a18fc51086330a860cb419384df059218542b3876b060e09ec13e8657133e22443a280ef0b6600fc1f38a0a8acf0b2426f85dd0c2a1d4c161c76d0ed509de31e8643143a09dc4cf82270c82287c13d86330a860cb419382c30bba149c23985b311221d1c0778659003e1aac0cc42c38c7a190c50e82270c82287c13d863f0b0616143198547065a0cac3aa87590cb2196c3a386ad0b6606641f5801f106e018c05142778c8618fc2c2864104ee16f40b585d284ef18f42b386430c7e161413b816b13f909de31e8641143e282c23786430c7e160c2c28a210c660b0c13b85dd0ea6195c3b5861509be24040338aac8acf18f43e28321063240142b385510b7e401c5e88a06a00f190c31f858503be2ab2802c5bd2007159c2a850018eae1dba347c65f0d1d00de01b80089fff089c2d94a07855e281a7fdc0f70bd62cca5e8cbd116ca0a6c5bb4ff98c8618fc2c24aad8c7a1f1429e832d06422ab40048af702663fe44804aad955a18f47fe8ffb12013ff629e832d064204ca7fdcffb0c7a150c19683270642029412980ed15ee27f405788909ff72cac08d8af69ff318f42a1832d064e3db400d8a1501de02c44484b9b97360e945e34ff788121c36000870d0e7a19327fac5591fd91d760a281108cc71d743314ff384b63dba7f8c4511fd93fbe054800891c7126420348df8c7a14642a542c7858e0afc15d88e2858f237c163890e9fdb0cc41ad4feb863214d40aa4105820a00227f4c2d502ca04ba7f3c2d502ca041c0974fe592e6130a435c07900ee21aa7f1c5bb0aa13f86373834c9fbf11f42194fdd89d20e727edc87300ea220a4eec6d7061d25ce20c841b0b7e131a4a9c97300f201dc4a9497392e601d44ee4fd984b6366a7ebc29b04853f5632f87369fa719643aa4fd18a5a1a643b6872c931f267c176898e8d7b1db435e4fcf82ca13c403381308e2b1db438a47338cba1ccc2964fcd8a620f327e5c6bf0e961dc23bbc7790eed1b363b686cc9f931c2c348c7510d213f1e2ae8550966b2cd459b832e9f8b155c2a84fc385e20ab27e0c73d0d6d2b961c4837895c72b8c572832e9eaf0de47ab81ba829f058c17a814e9f7f1be43854fbd9f721ba237bc37d03023d1437b4fbb8ab215427dcc7510ce13ede19983868c5318d428086288c930d2c37386490dee0de21a9c33106a53ed631a86289f670c3c3a4874b0db53ec638587618ea21d827d7c1d900d11c7e3bc871e9f5b1d0c7d5c7790e053ea67ab837a9f4f0c3c36b86570d7a0742342c73d0d093e96321863f0c7a295c2c88a54958f07d40fc8ac69f47151c196832b00c6027a376c7290dd93e860f981bc9f3f004c7cecf8900021aee7ad86908cab195435d46518d72193e00086510c9d3e6e1be8f5703791aa6354834f0caa1bba337c75f0cdd3dbe7b781849f3311440704f978dda1ca43534f958aa615c27c9cf7f069d3e4619a85bf1f1f154c2a84f7f8dce1d7c38446f98ea21be27b8c63f0c7a3dc47ac86069ee33dc47bf4f8b8dc61c1a7b8cf8b1ee22dda7c6c11b002601627b8cf710a9a18fc32085d10a8614f4218467f8eba19fa7c5cf71091218fc31e8f7f0a9a180c148870f17713e2608d80fe941b16542c88a0c8e1f1534320863f0e1e101c2108bcf8ba22f3a387c54d0c8218fc38786510d92090412285d3179d3de61208f79080d3e1e394870e9f0b1cf43864f7f9efe16ec5e74f8386fe160a7c0c1f503713dfe7b8853d0a6a130c7bec3330aa13dee20482431ef31c3c39486c89eef07e40c24f75978a0e945c94f738236004c05f4f718b7e18fc31e86031eb33d947ac4f6f8d46192436182429edb150c29e84389ed708fc36186490d46060a7b4c25b16213d9e2aa83ca9ecb190c31f81db0b0919a63ae86689ec7190c31f85829ec31cf43634f5f86f63d7600086f91eb71d443254f5986420c641564f578d723d5639486fc9ea73d3437b46e38eba1b8a7a8c1c903713d3e01a80ee9e9b1d7c37346b58ea21ad27a5c451083d3d260fa8f43030a3d1e3598f458ebe1a8a7a1c1f50379) (q (ReplayFast.packedGroup 6 0x1b8435887490e961d643208a6b0c6600f44e3803f116a11cc2ee405f807218cc2d9403d831e190c320819702f64064235403b88de1a6c00f863f0c7a1904535832d0a8e0cac04f803d0076271c45a827b02be11cc030852514b6149c4e6805f127202c4075858b8d1a1cd435781988a4f18fc32181c90b1514960668f6c80c318fc31e864114d611cc02580cd0a8614f40318061139a24e4162865d0162136450e43e3803e033431f863d0c8229ac01c832d0a8e150c29e832b0a4e14941f583e310ae293c04f803d0076018c030804b138e22d44e6893904f60b1450e86d98162197234dc0390c7e18f41138229138e00f442b467b9f2a11ae2a3853506560c64235465d8872296a235c3d3042a18fc31e8a57007227ec2c9863f0c7a295c32189fb0b5601e456943518e9a04c639a867a81a708a41f58096819b18fc31e864114d618cc19685430a7a14d419383210632033400f8a1f0cba0db423581331272057406988b504fa11cc2ee875b0e6a1a3407480c108ba09ac09840d38c7e18f429e832d019a034c32087eb0a860c9c1a8446b819a034c31f863d0c821fac19685430a7a0c9c23588b506a303b44cf854d06a21742235c04b019a007c31f863d0c8229ac01c863302be09f423985dd0eaa1d5c33b869b08d6215a34dc63f0c7a1904535847304fa033400f815f0c6617743ad87350d1a03a4060865d06da0cb42a18535063202740ab898d018a1174531465d819a11be3208643036215e2069c0cd0c7e18f43208a6b0072190c319865d149615e42378033005e22d442b827d01a5197631f863d0c8229ac01c8633006a00c445a885704fa11cc069c5dd0eaa1d5c3a38836819b18fc31e864114d618cc19685470a860c9c07788b50d36034c060865d06e2033400e863d0c7e22d43f5832d0a8614f4190868b025e24e40588a5b06a310c4111c0a70011034e34d863f0c7a1904535832d064e150c07788b504fa18cc23985dd0eaa1d5c3a387031136034c1a88a5700720f7436c863f0c7a18cc0b589cd044616ca069c63d0c7e0cb4193854301de034c45a4703a03a1a6a069c63f0c7a034a34dc63f0c82190c2bc85710a9a174c0b58ff88caf09ec13e89c7007e22d2069c0d3026304c4510412989be04a434d861488cb114406d40cd819a3fe2098c63f0c7a1c0c53140cd82620cc4320863f0c7a18cc2a1853d0a6a0cb41938321026620ec00480a50152244407688d110d222cc45a84df059218543b586570ea6033413b827308b2119445640cd864e0cc4098883b00120294066491182620cc441d8009014a0c9c18c8a39161609547b48b070aba062c477c16b0db123461908331026220ec00480a5015214f419681330c8218fc31e86330a8614d40698277018e11645318a6113fa24aa32ec15f04fa11cc32e80e68ee7137c1648615024a1a6e3b987350d350d6e198855506b5226e3218641204120ee0b886d88e07031c588413186420c6409882b104c70cc42dd8262826304c4330c1db038918463088933122203e4468461191de25c407a8a368c0b16f41d6c33104c715542a841318a7a0cc4320863f0a6a04c413184c50b7a174c2e8840f001205c47fc42638c7e18f42dd8602826304c431f863d0b761812098c53d06420cb4098863d0a8e0cac18c8a49131628dc1d6809f1fd620ec4b880f5157e01dc03a8f63145a1fa410983bd04c50eb631e898b146e14f4190832d026229242a18535064e0c641d68b33092a2c8424c8b2513ee03b40a98b0311363d644b8449586620efc1c343ad80e618f431f8a3b0592137c51b8347007218cc29a832d063203d44b8815313ee297c5e08611093612543b48bad0cc20efc3818a2d07ba0eb252fc49d154e046c57949f78662029c2de8f4a9317262c4fb829d053e2d4a524c63f0c7a24e449989110bd6262c4fbcb6f05322e02350c63f0c7a181a32fc65f0d41262e58b8b3305362c6a4c3cfb30b6523be07b80f3130d1fa631e87e911dd22c65a78b13166e215614f81ba8fd318fc31e89fb13ee3fec4ed46d781ee2cca131c53d0a8e0e7201cc6430c7a14f4196832104c600e4099893681a70c9c066c31904cd00e6321863d0072195c3b5863f14d20b2426f86330c2900e631e86430c82299c3198753007222c4239827d0bb900e62a1832d064e03b4131863d0c82190c2a3832d0656033442a80a3007200ec2bc40cd8c7a19043218a6701a6297c36b827b019a271236bc63d0c86034c52f863d0c8618cc3a9864114ce119623285dc819b0cb4193854301de18f4320864314ce1194396863f14d2137c0ae87e90c6600fc0198a4907d214b4281898b019a0022069c63d0c861b5c31f8a69059205743208a670c66034406780d3131609dc13982e7061e18f432186410a860cb419380ef1fa2401c42a80390af1401e321863d0fd208944e2803300113f46321863d007600fc42a822513893d660618a3984ce09da356c74b0d59035606a8fec943b057c80342638d32098a345c0a5001110363ab868a820714f41968321020604ba131c6430c7a1fa400e8263001202945978b7b1ee23d645ea829d1471098e00e863d0c863f4445887e9064e0c8480f8009143a094c32186410c7e18f42a18535064e0c6480982630ba209dc0638a5f081a116250ec6410c7e28742e990138c8618f42a18535064e) (ReplayFast.packedGroup 6 0x274c2f48bd48bb70c8418c82af005a154c38785350a8e01cc1e9832b041e190c31e898b13a6275c4ed858f0bb518ce32580008bd71c143a587228bb7154c5e2438789760e1a196c73d0ec509ce2aa82728567262c36c42738aae00b403986410c7a18cc2a385430a6a0cac193831908aa09942a983d3042a0acc3878b9316962dec5dc8bc50756278c4e889eb13ce10f421f825704b209cc2ed85e50eaa18943ab877c856700b403983190656154c10a85350a8e0f4c31f863d038e0a441598b93178a2d2c5ea83ab03f227ac4f48b7b065a2ee2159c02d00e60c641958553042a1bcc0e342778bd609dc5c542738c7e00b45b581f313d219044f3863d13d618cc190831917aa17a42f389d31f42279415981090d66239c3af86a31eee09cc2b3470f8e1e07cc0fc8b608e1f2d1459b45eb87520eac5c24277874e2e82016c5570aaa00b201dc0a9098100e62f5803b0c7e09dc2f585e9143100b601c802d0c7a153431f86030de70aac7b846bb8ea21cea2c8cf5d06f900ce1a48344805b2b6401c863f0a8614d4193831904ca154c5c9802d08aa00cc34e8aad0e8e285c18c832704ca09dc5e28bd516962dec5dc86bb04ee190c31f81ed0b22071c50d8291065b179c387403397aa2dec5dc8b2f093a0a74387402d97260c6419382650a8e150c29a802d015200cc22e86f307960cb235dc5e91edd0cb618c832704ca2ab413b863f17aa2f145a58b7b17520e9441485e9141d00ce2a7832d0a860c9c0a2800901b21aec01980ee8d77190c320832d0a860c9c7a78578805b00b40f68b930d760c6419382650a9e2f545bd8b2f10760a7455680a701ba00240709015001604d45588afb0236041235dc5350a8611745e2854f014e0024005843b06420c641588bd516f62cbc14e86bb073e1bf235dcbd50a9e21a41c386bb074a2ea2434c54d0c8218fc2058bce90af0614424c64f0d4d20ee5ea8b4b16f62cbc14e8f6e805b0c6419382650a9e15342a385430a6a0c840e382b1015200b422e86f3083e0f2c085808e9053190c7b78a0d04ed1fa60f68f6e8073155c01c4779800206f435a864a8ed7110437e403980722b642aa863d0a9a18fc30186010aa62f1419583190422190c2a38535064e0c8413282ad097e0f2c3588aad04ee28344e88f75175100e601c8b6a8e8f2ee42208b108de7153c2a684bb083d00b60a2802d010d00e62ab80388d3b02940a280e0807300e42a9832106320abc195821117aa1a745bd829b0de61b6234ec5530d391ce60528703828a045a37ec34f0dcf0004373875f0c8d1bce321863f0c7a276c4ec85e71f06275236cc6430c7a274c4ed89d70b1e2f1236bc75f1fc100e601c8b6a805b153c004832d0a860c9c06c802d01dd00e65d485570072154c56c85470a6a0cac18c82110aaa0f2c34e832706321ac41358f75155a2742358c145011d1aa63af87388d3b2f140fa8b4a8d371aa40c2467d88760d3a2f5c63f04ee280c2f38a04807717b42f5803a807300e45b58ba90aaa19f42a9853d0a6a131c19083190566151c1e5869b1eea1aea34dc29f165d19f62a9832106320acc321863f0656160c2c283891f9e07240dc86b90e521bf41bc869d0cfa2e6a01cc53d0a6a131c190831905661a6c5b78b59162e127c2a98b6100721b5c3588a288daf151c29a8f668d6300e431e8fa50bd2294a34dc1ed06420c6415986430c7e154c35885830b0a0e247e781c90d3a1bf439486b903761a6c0fa855711611ac629e8535098e2eb45908ba1053e07d401c8b3f0d621aee31f863d145228b42f38a2a8d63151c29a855b0aba0f2a357cfa903751a761b9853d0a6a131c1bd83790d3a1abc01cc5950b2600e2357c6430fd2163c4eb88eb0bda1b5a34ecb27093e2f1a34dcb27053e2f1a346c829109201ec40c467d8aba084233dc953107919e609b8671810600047ad86708ceb18ec7ff465d846a027a32bc59706f23d5439f45b18a1e18c2293c51508a914967a381b68a3b0fd4271854a88df18ec2d8413382ca04ca235c2c90c250f8e28e83030c6109ee23b851307de152a0a0c15b07b201ec097c52d201e050a082c0010d7603ea081c52d0cf2039a066c47b01d900ee1f1801d007601cc31f863d0fd600e4196853d0642033400f809d0012215c13d816104520fac04c89390cea04bc0828103020e1de40788a3b131a299434e82e109fa0502066c63d0c7e0cb4193854301de22d4066853d0872296c00e87eb06422a1c57b80b101ca24e4586868b025d0f8e31f863d1ffa24e413dc0cd0c7e18f42a1853d064e0c8421c8a5b04f602dc1298a0084f7033457b40618c82190c2b9403d840a071a01dc03b0c7e18f43208643065a151c195803d10ae02841b685550ae100f601d803d06da00f400d80910362011201ec0cd00c2007457b863f0c7a0f8c525832d064e150c07788b5019a14f401e827a87c718f431f832d064e150c07788b5019a008c54340618c7a18fc19683270a8603bc45a80cd0a7a0c84099806104f71b6449c403b8a8600ec80d863d0c7e151c195832d0076028442b86430c821a6433d4061952229cc0498ab880bf19f437086f2807b033431f863d0fd60cb42a1853d064e0c84077812f116a00240548fdf04a6296c05a8a00807718fc31e864114d611bc32b846f0d360f8c31e863f0076215c00f805f0e9e))) (q (ReplayFast.packedGroup 6 0x1a6401c432b831e29aa18cca0106f100e601c802d0c8618f419583190422083c1e485a4885f099c0c5432783f2060201ccb4b066200e429a43219eaa0dea159c0310145018616186dc80b7043c02d80868073226c321863f0b0a160c5a5863d0a8614f4190831916f60dcc1cb89d71eca00e42f285bf085e01841bf83bf0c0e3e8c15680f102660acc4f989ef11d227b441684d3167e13ec37884a285672ed42118af680c300e47b289d716f6226c5c080610bfe3eda030c6a1097e018415989d280c32d945bb8299165500e67b289d70c7e190c2c18b7b113616145a585a700c205b401c42b38c8618f447789da8073170434c832106320abc198832704ca0acc1bf8009014e2f54556803885670c8418c82af070e0aca4ebc63f0c86160c5bd8397170216145a580611416076c34c89d6941700b41df808b14160d5a4ebc32b064e0c8418c8ac715862cd2477c58f13ad226e31f86430b0a2d2c477889a9703169c5e24b7b8c8618fc2c285830a8e14f45b7c1eb07392dae424818296c30e943244b59801a194a561c1f703ea2b0a333c6670ddd2d4e006864e8eff281c3bf4b4f833e06225a5c02d0c8619042a385430ae215cc5a3c1b106e12d1614d877c8b4f00b4321863d0b4d2cfe11483eb0e9a16ca59bc1610e5a1cac32d840d01320c1c075428d89c2131a01fc03f051a03ba599c0a708352cbe2df84bd01521072373c6e706952c9e0478089164b08bc0514b218122015a495c1ed12552c6e1d28378962f0684531818b02ee09fc17c8266962705d40bb81c9048a1b1a588c2911619278e4f18a62961b19440dd4b0b823601643358632960f01e404c4b0383e63dba57dc3350aa12bce25e80a9145127960e489e48e971d2c0dd4ad9873e3fc2569c3351fdd2afe326869301f92ae60a9808e95630b4c115832e954f15641ab4aa3954e2a8c1974a91964a2c8c1974a878ca206e2539c45501b529ae122817694c7155c5314a679fa61772532c3f106ad298e0d0818894c306bc52fc24f02ed296e35c86c90ebd295e21d835894a7099406c4a0194021bfa527c2990ec5292e008863294933d843264a3b8c12180c17e85b0947300640234a37850a178a516c3b706d20d5a363c1bb04db1b1c120426984da0c4c1344a2b891210ec51444b3894e12cc2a54a298b7e107a510c557034a097c0c54a1f801e193250ec37d14333efc2034a178bc615e213bc2770d7128362f18572940b1c342024a018caa06e24fec4890e7127ee0f981848e0b1c1439649eb8026193a4f3c1f3037127960c7817493c7193c0f686b9037127661a68f7f08092756072800f01961a1432649d18c9e1b2411f49cd8ca6267e37f837889e7003c32942a3854613ca4c6c24f033a05da4c5c23f016a10124b9c3f9014113ce154832e85bb13cc16e813292e3066c0c44933801e193a495c255031924461be88d1887622ce1cf8fec9163126c1ab8359073e10ec1be8fbf081121ae0f681b88ee7126c20482990e163dec35a8255037a07b40c646198b761864304476d81260034319866b00ad1d7e14c8757848206ec3a8c2450e9707240bc473d866215647f1414185d6050239ac3310e691b5e36b86468e6f126c14c837d04861b2c37f4735803a1a2a204c49b081104a60ae81288acf18dc2b34731866a25ca1f1c63d07c51cbe0ae87728e5321ac7ed446b8c6e11aa393c63b168d177631c85dc824b057409246258c6a1892313c6350c4d183e31b860e8137058404d409782c2025a2d9c63b0b6503ae0af80ea81cf057c07340e982be03a230ac6370c29183631b860c8c2718dc30946f18e6a1c9a369c7350de11a7e39a869e8ca71b4c32946cb8da61b2a34bc6d30d2d19b6369866c8ccf1b4c33346958e521a52382c74b0e091afe3a586be8e431d5c39047178eae1c5a392c76d0e491c063b687008d271cf434946838e7a1a0a335c7510cd519963af86648a5b1cdc296472d8e6214b2395c72f0a591b76396852c8db71cac296430f8dba0c3a322c6db061d000632280008ca7194c00046478c8e000209fc15b027d02660b080988287056c0a143e787ce19d22d8c63d0b6119760b4865c819b059c06640d382c2034a41bc63b106d22b61fa8fdc90d300747d740a382d2028a050c1690141027e0b4809e825b0594096438386660e0a0abc16302ad054e0b1815288370cd420d4419866a106220bc335082d0d66198835886ab0cc41aa435786620d5a20ec3350839107e19a841e81df059c07740ed82ce03b21c0c33307010e1619983848c6318f431845e38c82178a0a8c16302a105560b181548c5f18f4317462d8c7a18b2310c63f0c4120ee2738fe690530b647e746ab8eae1aaa3bec2430d8e06ea36fc30f0a5a3f5436f46d58daa0c3a370c30f0dc21b7a3b1c243037a1b1e7e086c68eab051404447498ab20f247f643d5813a01b21e7c3d50a660f3a3a3c1ed038d1cee2de85508e470fac29687310e961d2441b470f866a1bce2df85508c9b193400046d9840a0632351c1ed0d6119ce00580088c97024c04045db893a101a29ac02d0aa109de394867280c300b40304273893a1022016c5571eca09cc2aa802c84e709cc2a6863f0c7a0c8418c86030c0212f4156402d805a154c38785350a8e01cc1e9832b0632083c139854f0c7e18f419082af0bb60e1c13b89eb13d2) (q (ReplayFast.packedGroup 6 0x24c413a856f8b9623d2125c16302ca044c815903f0c222324170887702b20a542f4829d0b92172c49188f504ea02d44ee86cd04950486090809a8247058c0b2892d01e62602090c11310ee05a40b3856b0ad201240908a890042009c421412182c6059446c80f31289026e04d904f1461026e0b1896902ca044c5e5902b207e184428486350f9e05a441c8167113224240ac822907d620dc3a6874f026204844d0856f144a008c238809b02461cca090c02104f2026c09086e0a09f05a441c8167113215ac2b489a1146701240108a88925f044c4978a328d5b089401082790c8a1ab40cc46418226058c0b28640a09b18b430841c183b60702825cf730cfe0002497c16302ca24ba824c16302ce000c06d45f58b6a3e3c80485f50b05411e1c5837aa08b16d42d250438c5a40262da9008a0830f0c7db503f8a6e0c5c316503d86520c5c107855b04254046114846e94070ccc7c74985872e0e12089c16302ca044c596498382ca05a400e806892db06c4020477f836205d2390c1ed010d04f61d481f7063104ee3478a150e4104e63bf862681a704e41f582290dbe0c3c08f812302624044069813701cd04e6114813d027604e418781312022260a3e7c7cf02c625a40b282ef05ce184450185450a6e0c5c81a8a368e4303ac08d809a88871cac3908442921b058c0b2896d01ea2432487c16302ca243a436c16302ca059c42e80f510d9260e069811b01cd24be49780f3130525be07984df130921de0b1816502ce21dc07988648dab1b54367825c8bd3058c0b285ed0bd219022f3c16302ca179c487c90f12dd40ee7d7854a8c33138c30c50398a9e0022144c289206f120407750358c5a2bdc318503388c613fc2964a39813e28e4050406780ce3d2a818c23501453fd67fa851d154d40be1ac83ef1fd909de13b81bca05b0e141f68fb6a05716ec30b8608a0530cd439d50278c9a1a0c7b080bf01ee0902812c3a90b211d76001875ca047006c004438786660e1a5b2c20703fa0cba500c3ed0b7e28042df8a2916ca1072810c423080d3ec62038fb10be116862dd86170c12180c2a883010b4216c280fc1a10ae94076001806aa03706840c55019864a058c18b816714a5405e2208b0ea02b110412d8f7aa02705a40b18088a01f05a40b183bf0111401e56784bb15793ffe1ae80429ffb0c9418f8329062e2a8c25d8a949ff72c741b08a7688cb058c0b380a708c93fe65aa836114f53fbe192831f06520c5c2118aa29fd700745574fe78a8a14dc2ae845c94db05a40b3818f004201245364fe18cca191a7efc28704fe062a7eec01d03d605e27edc1450e720294273c10f09ce04ca7eac36d06ad17162b9857509060a2c2e285e28cbb010402383fd0cb93f4e1d386fc9fa309fc0bb43f186620ccc2ce83f10795117e80b809888b7117c298845a9f9f141c28287ad06061f9a7e0c07505d6050a7d9c3e509aa1caa0a7c14f05ea05542278511083d3ebe23e847506b1079e0f481e3065d07860f081e7065d3ea61df83829f4b155c2ba4fa387860e0a7cac44108093e0e0cf801b0aae298c0bb80391eeb062c17c827f00593dc60408fb90dd20d2a0b7c16f03113d8e0fd81bf1ec53db62ab81a1050a062a7b1c1a1038607145e08173040609fc7b1453d83b214f27b4c1db0b0d3d9e00d81b1155b076c0ba453d83860714556853c9ecb37ac0528e369e9f0e0c7db83571fda1476285851c979f076c2c4453d803a076429e8bcf1e9e05e27b1c2cb065d287624c8a1c9eb307140e1817502f23d1c1658f589e9f0b2c7a74f5b838a070c7acc2f31e9f08b41974f4b89e204ca7a3c179050e05d25eac01b035a05d25e7c1d9003a14f414381788d2f1a5c37f4bc78036067c5e2c17505a605da5e0c1a10aae062a0ebc1d703892ee62ae818c976b03940154bad897228a25d4c1c7059a070a28ec4770a392e86271839c846715740e3818903860bc414082328a2f0bec06b851702ad0f3e17d851b079e0f440ab855d07de035c1ac423384660b341974b9b8342155c2bb4b93830e0bc40e34b8b82d2059c00d819f00812e160b48163170308140434b7b855e043a5bbc5850b0e0b5c277862096d715741ab4b6588ea2d2e289854a968f000c0058f4d0cca3d141a6802b030610ec071825501b92cfe17a85110216054a595c25b16d52bde2a98fe2832b1f14370825903292b1e243828f01dd2b0e23b848501b903b624380ec8d131a240734ab189720e12556c1c305e60712535c5530b6a15c42e58584941716d42a985a9060216922d4c5530b6a16a2500c4e309d210724f9c39b13db16d42c3402d805a2ac2259c02d09650a8e01682a28a3b00b428e427b805a09ea2a5c02d0a950cbe016832e856f0a6c14f8d84856b0ad418882b693b70b5412949d78912274e1cf8fb6929f3e1c20346418c822612487c0f5121d231e4f281b6917b2924121477f8efe11ba431c8c70186218a42dc8bd018a216a4a5c25302f123be05484bd0221226e45c894f01ee252a416c09d00851bc615581c48d4307b43b14699853e06f2321c35d0695190651a80f3126118fe228841e87ab00641ea463d834e08422d3c49b080d151e25d838484ef09dc0414543874e192229ec1d9003a05d229ac2c9024f013c09340398036067c0ba402d805a190c32085470a8615cc2b88b471eca) (ReplayFast.packedGroup 6 0x12fc7db48658d7206ea421c6b913cd20ee04e8068907335cc0528d84905b0a640dd481b83160624350c2550d4120562448f7a901739540528e0c900b063c02047cf86c20d2a3adc653204e1c44203475988821b5a3a9c49b09251d1e297853b07951cbe0fa8a868e4711047c98f948e2b0bfc0a9434d88820d32380c47508611b3e22883588d7f01a44b980708d5b000c1b680468cb305940b4806881430b541698659063a0b5416980a100d11a3e23a84388d0f0b4c16581c4885f20ec03841a3862a0c8c0d1842e8cb301c41fc80688c8b0bc41974641877611341ad463f86c20d32265c4cb1abd18e61568fc305e62ee2317cfb7205a2d2a308c52f0a6210e2307c53b0a8210e22fbc51102a117a6223836b0581179e24d837a8bbb0ef47db8ff50705173e14f8f428b930dac22583588b8b138427483848af712e45588a011f6d15be1b68358886f126c7af4435886e14e421a4567848614b60c284fd85221d1a27dc29d093a3dea272c4c50129134e14e849d1ef1134628e8fb68997108c68544c98e22176a24bc4411409124e3868406832b09bc0ca44738c761c8a237c1610d5911ae2a685c4822709bc089427d87b640ca094c2c90251092e2a9827c843f08a41254121843e0482140c2811fa10fc61018b92846708cc5dc4391803220b21a8c6370e5d0bbe27f8fce85db029c31f42e38ab228b216cc4df08d5019e16c806685c315747f642c78a320fc2162c5551fa90b062ae835885772e2c7c1428f88f228da076c28f01d900fe242803e8573122421d841e852b0cc47e3427d8b6a15ca13ac25102e5092e1f5809706a24042110c4cb0a5e13220e7c4e50c410566115820e8277057c13a89dc824700740f581748243164c237411385da119c063817d01d20974367868681f317dc81f40d380460fa409d852c8137137c30a40959796026c07c8121012a0b1416082c9139627fc51a85cf0b0228bc19e8a26812b026c0b1812112d205940898bcb205640fc30882ef012a24bc0b3889904fa11cc0b488390c72056406989cb04421962069c09b02420564089816312d205a441c80f902ce226404a892f0c7209f40b28bcb205640fc30882ef08e6034c51885090afa15fc3208a2709be18541f28060824303e404a809b125e044c43b847304fa04842b386408243044c04d8159012a24bc07c82bd10ee09f40b4816301e6206c0b28bcb205640fc30882e30242048c31c857b0afa25f444d806f009e08845598645053e1afc0e741218c7208a41f5898681f3025404d892f0c722f2c815811302d2058c0ac816502ce24244058865119211cc13e903f0c22142407c82bb057e0ae4470893111ea16042e7891b1246299c7d940f98242058c0b2809b1192044c5e5902b207e1844284890905c20254497816710ca09f42398169101618e40ac824b044208a407c88e1024619042bf860f12360b0c1f284db0db9092e31c81590cb104860b1816502262f2c815809b207e184448488c905c20254497816710ca09f4239863902b20a542f4865901f305940b4880b1212044c110822911c215f4091409b979640ac089853702c6059418b809b01f217b482640f98226026c07b816302ce059407c8859012a233413e84730c7205a44008bcb205614dc0ac8317024223041f284cf0bba1d643ad8a070e6620dc27d88cb0c2216d4317412182c6059c0b28859119a09f423985dd02ca05a40b188010ea61d641618a07058e233c2bd88371195026e04a811302d20594436890d08e609f404d88050242092c48185dd0ea61d641618a07106e242c2bd890f058f1344306424b82c6059445f84fd02d22014436827d08e618e40ac83e5099e2f42090c16302ca026c45f84fd02d22014089886d012a243413e84730c720564249812112060f945e841218226124c0b18165013622fc27e8169100a21b404a890d08e618e40ac81210ea61d6c161873307d6242c2bd857f121e0b1c30a4121822621b404a890d04fa11cc2ee409b822621b404a890d04fa11cc31c816902c6056407a84d3102a026c4878121093e125c12589650af61c8c4b5424b87ca013c36e8701072104860b18169102a2f2c815811302ca17743ac8a07106e25ac2bd857d00de259444d80511565026e089886d012a243413e84730acd02565e5902b0226058c0b2809b024221b412580f5207e184404a85e70ade259c0588afe8adf058c2e68957015e2bfa04ac16302ca044c8158121049603d481f861109f618d40b4881509a621b40ac85c90b96259c4ab846d016209d404a424b82260484436902b02d2058c0ac8165100a22fc81f84fd0c2218d412585c90b96241447884cd08da09d405a809595fe127c24e8aeb0852261438e8715151e1a3c36e809501d5092e0b28169100a21b40b3890f0bce13443068771140e20dc485856b0ad228cc4694121a056044c0b4816302ca059c07b80f91002216481f86110bda048446782bf0c1e1dc45038837119615ac2b48a33116d04860b1816702ca21642e485cb118a22ec05a8afe81372f2c81581130a6e05a40b18165062e026c43b8121024618ec316861105c6210c4058229106e092c3a7874505861f3c15f82b90ade24c2421c63b022621dc0b4816302b203cc15e881b045220dc3a787450dc20b0c13a895b0b9619044b786148f9f05640b2860f0dc2)))) (q (q (ReplayFast.packedGroup 6 0x41fa84ccbb71eb1425e7ee81231ed709140c78f6aa12b18e46e750939c0e02947255091860618c2847c29d20d1423614c9068929f0cf44a745199a06146430045a1800e16840e350558bae174c2e29054a113005432950818c3e17623b9c35d0ee60d1283ec0071fc518e62aa86389f933d64807907c9eef21247bb4d5f9f923e22681c6171abe40aa464c6170bad18e631c88c91efa25ac4ad8d0301822c5c83e4d038c7223247be895b1a0625ac0bd907d9eb2076c18b8329042a070a681c8c91a063f5605280071eb2076c4a58317063e07147f182b09f8f2be47ac4d03962e2c147ac4a57961e3d624adc5dd077a0c5c18f85370a8a3fb47db81db08b2071405285ff0561254609b81f912a1232631c88c90182295c7e1895b1b56001c6ea90631bba3f8c6ec4a578c72256c46480c1162e366a464c63912b618e4464896b000636ac6c58d0d05323e847e386b91eea3e1c0088343080a420452b48c98c7223244adc0170ca6108c00b87110dca4084202848908760e141ac838906ba0d12464c96b01aa363c4648fd51b2e033c68146398aaa41f431c895b002e41be12d8f7f800619347b08f7f1655256e4ad8dc8978f07b42d4495b8c7241f483f825b000e36ac067906f1bb237547f1895b1bb918e631c8e9520fe2f1c31c8007000639ec3a58ea721073f8c7524bc78c722f1a83fc00700063d640ed9083129541f62aa907d20fe422421180071e5a033c7f18c631e5e422e27984c8a113387c0528e64a0fb155483f8423002e1d4c83f801720f9421e1ba8344a0fb001c84380a51cde3f8c83e5087800e38bc7f190651c65421672080a51bed420e2a8853f0a9205e432c839d0b8e162283fcdc90aaa362c24d908311612f1e0038d99019e3f8c6018d9d00224192356c0070b6a41fa067cbc70ade06c406786aca10742040088910a1030db4607507f87921d2450585a508a640d283ed0651ce141ee244902aa0df3764607873d002241946ee4639800641bc31c50798b8e161231cc55d162e02940018d770a7e0c7c29b84c30c72025258bc003162d41de2618094a0eb06840ba5073862e0c7c15881c49297000c4a55071853641a2837c1a115593946001829b1ca141b653c8f5918591d2e2118499053640847bc870b048a1ad43a549f383d627ca4a5cf5903b60c7c192894a9f9f000c2da8fce90af096c0fa8856a0d700443274a19893628642f3506984b622f2525c29d093a2606525864d1fee1a447b08980a0cf0ecc1dd84ad0a95419624c89118ca62442570cae11eb124467fb86ff1221418e12d895aa0c3063c091505f853622f2110c221056a02546bb505d8b2a17ca4adc29b12b51c7e38f84449eb3000c0ed8f58945b0a6c516505b893241663869020a0af07d414d877893cf12644f344e5862e14fc18f82b109c912b61ca84ad0709409624c90249d2f126c74b505588fe10c2829c25b1d39240e4818df0a0a3373c0538d7ca09f127414e897d826e25f4326504d802a193a819ce59014a38426c5cd8b014a35f2813c1f70d31340e6c882991a06300c0088fd0a0231ad47fac1c910593f5657085dc81ab000c6bb8a6303420c5c194900f0316084c1de80d51f853f460fb87789f9f06842358176980335dc53183170652084a5ffcbff014a30026b6c64d0c9e35b25a7cb8b169d3f1e6ea8af90bb93ed67da81430cbf197c3c14e139c26029472d4f7583ea193c35386b91ee93f0e1de85dd1fda3ece29b854508b12f2e3858bcb0e213e4e12280bc9f071cf4778418383063dfe195823e9ef707d47bac1b913ca06027b7c29f14612f1e0d8836d178e1ab27a4c49f06f5394649986b90d921d5a705ce7716b635da591cb231aee38f26c4ca811aee30ca5e3c0ed0aed2d3e5e38b4f033e00e40c5817704560be47ef832e9b070efc1624d7794c606840bb8f7502e935b67b086b90ebd357e3008d0b85ee18c25e8c53d03b219625c2c25102f108ce5c2820504652f2e35a86cb0ebd2e4e6f28b6b84b639025a5c60b048a175a533c6b5149528d614c825b1e9128ce12d8856946319447a1477387120e1239bc29909361dcc21d8fed073e1cdc4958f9a945f39dc0538de8945b19447d04a2784b6274203fc48901fd01b61c4800300da01c4048811900fe0dd407e4a2583ee19e2500c3c70772152a435c1c910d5102624d87110dfe244420449ff8936279e1be89cb9f7e40824d0c119017d261e25f83849087193c421498182020324121497d8d2604024b9c36d11611fa60e182910fd125be14c8f4289a3403c268496b877e403c7a748999e9e2264119496984b6159a4b3c25b1eed14767db851d0705259614e8ec092b707d47b7451d86fe2dac28e82e089a33ea41df8b6b09a20b824abc3a70b21251670580a51ca124c66fd80a51c8924be6b780a71b2924b66b880a51b0523264648d6e924736540548d8092370a6c0de490f8192040247ac90f11ea029c6b6490f81e202a447a490d8e2e10a2485c653074e267a484c6ff1635240e0528e3c91eb35dc0528d888cfb0e7c33e48e18152334a46cce0f014a395a469c34d1efe3e52432c64f05322192467c015002e32622b3c6a70d92159a466c4231b5123260528d80917732140528c86916f065c3e2874e913719bc03f439188fa12041c8489983da0e7c33c4877875607dc09b827690db) (q (ReplayFast.packedGroup 6 0x3f8c12945678a4a005c0018d6d0ace03fc2928423002e100476b85bb0c2e4154122875a8acf000c5e889690ace2ffa4a5cb9712952ffe5578f58972f076c5b8c6170b092d2e2dd8e50926312248104567880203c429280ab0846005c08d904d0eb628143268567047a10ec3418255020a02ec09a80e301bd149607f80071f8e37642dd85510a4a155c6cd4525800e000c57b8dab1baa0a6429248c98aae3f8a269c55f0ba50cee2dd88c881ab0cec08f80d51dca03fc06a906f1d1a155c001907d09a524b60ed86f08a33185c2dd8f8f0a31047e4a28441023e2812463c12319c5047612d8ebf0532090c62c86c503621ad47fa817481ff047446380ff1ce2029471948c7823a231c6dd8423002e035424b8ee6918f231c49680170846125a496c11d118e0304001892d0d4e1b240c1895b1b39231e08e80d500062e5c6e180170db241bc747411d823a004400b801501fe231c5ff81b1024622ea463c11d0677004400b801501aa0d0c19d88d31812240c647411d81fe24c408e90328a4b07d4292474b83de1b7a30ac15d02be02ea08ec11d01fe18544638b4b014a1d2c7324b4b918e1854498811d1c3e1d2e001874a918f185407f88c7014a2d2c0018b2d0db239025a5c29b000628b429281ed03ea39b45708d2a918f24c430a88c714af256c6fb48c78536000c516852503da07d47158ae11a411496292824504821b0c3628f450d6a231c0c0452582ee05e40c781c90a4a060230ac93101fe424c52b80a50c29295e52b8931823a108c24b893095bb418466c4931926203547724931823a108c24b893092d339ec5a48f589263030406a893112b63a32498c0d520e224c475f4773a00a30da269ce8b171a35da08ec0ff1b1636e408e892d0d920304269829b0486096c3b945ef8c6a18dc2f7477392b6366a269c11d01fe1dcc269418384b6060a3b9c773125a25a23b9c7731b3d25a66d58969130a03044ad492d8dda3e1c1a683391f29134e49686151eb2029456e411d81fe035408e8daf0536134c060895b20d2364a08ec0d5023a3682269cd87014a35d207fc0ff09a6005c00888cf024606c460844d381fe3c142698b17800635b2570c3c30b5125161a1833b11a5134e07f89451db503fe2698ae101fe36e2570c4d3093a03c44ff86151b3d03fe21180fe930b2b846c744d3930a12740788b17084640842698711048a422430a8b399fba332a58bc0f10c2a36aa4ffc01720b1261624e80031796101c1a18d6c8db3155c6bb432d9ec20cb436c824092b7155c58b46d9969617c2102ce1912fa354201ec205175200f436c82f10561251607886159eb2076c839411f86721d6208ecae91eb103fe24e85db053e1c2c7d886910d6a3e2407f86990376047c08e82190c2a3f2c0e84931971e3d62481c1b10245236673087531e190356200855501a920e630b858289930e2c50c40d581aa132406080070aa220e483f44c981aa13240788fd5015522c621187528993001c06a85510c7213244a28fd51073256c58b8fc88ee72b9c7ac41dd83ba0a840e246ad87121622217c653081103562aa863901aa3aca110c985072e07ac2178fdc81ab132411080d50c7236e421180171dfa1ab43268001140a3e14371843b20420d64244877290170e241a246ad802e000c4058e7f019e1cbc3268c4b03921a0c0728f9302f1132631c8db9002e3c0483e864d1f0a408424c8f04844318e411080d501823f0c77742218c723acc31c80071b72005c21182e30b6a194c3278a050e221bfc35c843b20423fb41ac848909320e7c1b5837907120e2c2c381c9037206ec0f68291201217d404a88df13e6336a107c499204103562aa86391b721ab421180d51d62033c83e8c3b21163ad206ac20f044218e46dc801708461ab426480d51d0a000c7ba40d58c720354405c00316e235da264c6391df641f432984c91dfd1ab631c820f044236e400b800312622514405896b18023d943568d27014a345a356c0031086193c0e486a702ea063c19342218aaa18e41108423002e1d4c06788d920fa384c24c90210e2213cc60b80a51849088631c8db8841f088421185590c721ab40bd88391162083c0678902841f15642ee83bd12d60c5c194820f0b51240e7768c4b21163e0a458c559128a3f0c2ee80a5163120e631c82210846005c3a98559000e23642da907d12060e7c7f68a0b0b4a145481a46ad8c721ab441c8b390bba39fa356c2210ab218e435680f10156108c2ac86ad13fe22c450c839f07163fb423b845310722ce465a82e313e6152a41cc00721351ab600385511f9e3d92110c6391b3e08846c88639107203c42ac8db720fa36ec067829f01561ab46828c0714ce3e82591c1c91619088631c8559044203546d842218c7220e4078855900060dcc6db907d0441240e4ff89e71c251fa63f481c48c7318e484c89030c7205ec5919053212a005c7bf4e518c2e4152591c63916463b3a6c4c4211ee52c8e2aa89031646425400b863900063dd47994b239206425400b86391c4e3cdc83e86ad1e7228b46b049039206155431c8e77212a000c0678d891ca23a7c83e8e9a9207240c060855d162d240e4818b230c7239dc00190951c17005c6b64b23920618e42ae80031c16206e0d082991035240e31c80031206157459180a5162d426e7e78f8e8bf717ec2c44fc99f92) (ReplayFast.packedGroup 6 0x3f3c0b6857f0a8a0c945068fcf02da25b42bf8545064a152450b4fd5804e1fea7e7c53f0a9207ac292839c9f0f05a40b18f869f97025453cc111055919ee59d8a790cf62b0250bc55506e2285a7e4c5650ba520b67fc882d1ff53e4e7c98b509f8f043c262496d803605a40b3896c9f87005c00a8a8e9f2b025418f8317055d3e4e58c8b7d0ca22152538c011002e29c233dc3ab06c219ea541c5490a6e0f4c2a2837102d2058c5c48a8315a20d847c3c9530cf6209c03d88168cf705a40b1867a9f0712241488094882b0c7c18b84149eff299c0dc4f6b9ed62b44560831983ea0e9418c4f6b874e04f418c81f31685105605484150bff0ab404a410d8bfe151429b816302ca0c7c18b8167052a0ab408688ef14e50bfe7b5818d05fe0cba7b5c18b045a063223dc47b0902106a7b2c23901453a6e2ab818c8a5705ac2eb42fb85f603740a8415381ba054a291c3ed09470e74277858486cf0dd426786dd0e4a128a185c34906cd0c161a483b0827314ac18583050a46163c09c4e978b6a154c2ba4e9187ee0e72747c1c907ff006c0ba4107820e002211dc3ff0475074e0e981a902e91a0633586809cff15745a74223866a088a728c2d50265390e2168d869c77004c323464584fe1912136c29904da20b2709c1f5030125c610089709b3b185c81586030a1e1384261430f8a0e0c3c34f813e9b3340ec1e94d2b9a563a7c71e849f1d2134ae695849d093238ea695ce971c851e0e2e28d2a88ef36642118e9a88b7116c22c847706ad1b463688782847708ec04f4d8b83a607ec0e14d878b7a10726c1c2f904620cba6bbc0e5001e02f2310c119021d112e22580ef01b1161e2da85870b060b6c27586209acb15341c2841d083e13a4695c4750c5d305e0b5857498130bd41574bd3a05a237c7db4bb594920902532c36914ca15c2525c1f303ee3a62512c1f303f23aba325cfb90c95236606a88d9001614924c0c3bf10d9236608f88d91302289412d801f0c9e41a4353829b13f63c7c6a883c310da39820bfc17f0392063c0b9498191b2260442b8f16930323642aa896b1466215c0f98d6691b323644c08a258ab203042008fc291b323644c0c8991d7d236633988991da613ec69e48c796560cac513489984b6206e0ed87e88ce715544b545d980ca3d2a0a0c5070281068e2ab81a288e70584239405b8006016a2e4c3330de5033e2aa80ce8afb003c5da41298c6e04a2090c3dd024115de2aa85c88adf15542b740d382c2034a27dc1f91465134621d835d06a5025e0988096885f07d46b243fb82f23dac0ba43f18d2a296a1b6c1f31fe50b362dd8294858b0b34156403d8c2e180200fc11f003e00f400b8343068228645128dbc807b00f41b6855707f60cc47f18437018210041628557003e0fc42178c6287f7007c21b8f0c86db00f41b683310aaa3f8c1fd84378ea60cf421b43fb803e3a5400f9069053a3cba1b6c03d003e2362102c36d0aed00f660b801f823e0ccc06a8673003e13ec2ab88c717a200f410284d11496413c40d8eda840b13ec463801f018206842ab8a6303160be41338fdf1eda05cc5cd857307f615f41b8847d0bb100f627d88c717a2007c2ab80f1007a22640608204918f13ec2ab80c10802231c78d84d103460684531818b05f23f0c10948c789f60fc62ab80c10342062c1f882671fbe076c0b9452d8342048a27dc11f003e13ec00a8011144a2f9408e8c3089f714b427d8c088a5b0ccc29688c70aaa25ac7f180cd1d4e413c69948c7819a3a32296c0cd1d49047612d9096819b212412d852d20d1007e15d80d51ece03040d8801b1302005400f8a5f019a231a00fc01f1a2e04747454981803606c40608c0914be34ac066c5550ade0db4066804689f713ec695473787f611dc1b842c58aae0b142b7836d034e144c2bb847908b110be21782990e6e260424e8f2e885f10bc76448999496413c5e98898949735ac5258bfa97a30ccc464420581e20ccc7f18f1f007a127414e8204944b002c4b9c0d51a2d13ee2aa84fb1cf60a645128e95093626044b98c36944b0a645a4855517a212244b58fb70bba34cc1cf8a251d412f464be89811a66360c61b44fba11a13ec5e88421144e41a4122829d06763b6a27dd08d0aaa0cc427d8fe31db513ee846825b093a0a7427d897d087603fc69e4d6d83da0e7c2d448d99d1a03c446c8421144e41a4122829d06763c7a5e8d08d17a134ae746908d1d7d345e1988008982f3cb43a984231bb13026752908d1dad30060d8801b02ed16860f68a628acf001436c45258666002207fc3bf1fd9035629280d501fe159c2ab907d1801159e2b380170a4a035407f80070006421460085a12126191c3278f450d722bdc7bd894a8b4316847ac82ab1659300673780a51c5d2ffe30b858892d31c44498494b9cda0294715475b8b6a15c22b3c52501aa362a292c00701fe149407880030eb5088600182208a4b159c07f894b002e14940038bff12d22bdc7804bff8a4a3a124b4c0031eea3bf24a5c5251b711d6e200875b0155159e2b385251d65159e07f80f1080202ac00181db12963f542b081748a4b149400b80031ada159c2928423002e2f442b385250846005c4b44bd18ea63b224b4c753174e3d622cdc5830b3618022b3c003000e03fc20080f10156159c3adc6d90342155c510831f02ee))) (q (q (ReplayFast.packedGroup 6 0x17d603a807912f516ae1b086d68b4712ec25f846487a714fc2a48223073a01040b18165021e17ec1a743bd83d61962111c1eb130503d618f83170972025440282ac816702cc1de822301ea412420883d28447088c05944e5808201ba1dec0b3014e0c940b1831f062e059c04a83bd0562294c05984338b7e0f4e19a8fc4877b058c05980a702ca04421bbcf5306ed03d605980a72031036606a8bb0816703d45d880b3068e035406c40f581660d1c07a80a501b103d620a80b3068e0ef407a80d8877b151429b832502c60c5c0b3845504ca037a07ac007119102ce05980d507a502ce05980d98a8a14dc0b1816714e502ce05983d302c6059c80c80d901b610ec12a855d0662168c0b18165021e0444148881481672bd41e9816302ce02cc0528b8d0e6a2aac06c80db0026095421d8423080a1c4436582430522025405bc4891fed02ce594853f0a8a10cc1e9816902c6059418f831702ce03d45c680b3015e02dc08d8875155603cc43482ad112902ce29f8545086605a40b18165063e0ca418b81670846202446288610166124c244849b012a2e8c156900f10d23edc56a8aab077a01d404988e9150a2e2c10a40f5863e0c94129853f0a8a10cc211816302ca23cc4ac80f501e63de21e9c16302ce2e1c1e982550c7203621e9caef0c722ec41e9855d066213940b1816504860a4408785a39fc61052272c0171491119620a816302ca0c7c18b8b7a882b14dc27243d38c7240620acc16902c605641e9841500a6204c03d8822882b05a40b18165100601ec40043d382c605940288077009e22e20acc3d3009e05621e9c16902ca20940298806821b058c0b3810d111221bc064889e821b043450480c512bd043606380c312e90106020834f082a0f4c08685bf1f890436020834f02c6059453385ab021e04340884415882a07b40208b8b03922a247bf8b68882b0c5c19282671d3601020dac55d203504f60078fe0815b096c5bc4041815a05a40b1813d036a021c80985a3073e07b40208465064a059418f8329062e059c1a7870f14ce16ac06c80db021e044412a843b052212247cd8b350d362d520dac1b516910d3e416880514dd06d62328b8f027a0104056816902c6059418f8317010e02240f685a3073e06d47e585370a7e0d3c416870f09850d3e244816302ca043c1488f9b16122014148848916b640545a841b5827a05a40b18087015a02241cf85a303da010429b8325063e14fc00180070aa210540da8095091213047f1825302ee063c37b41b5864a0c7c09e816902c6021c05680890b46001c2a8841500060e7c0f681c9052229bc7f1825302ee063c0c086a70d4a1bb435a834f036a405c5ad4041827a05a40b18721167a2d5c7a886b30d723d140c0818f15d605a40b389330c9e29fc005804082b3058c0b288e700ea230a09ec4650a6e15241e6831702b216a4056c4650a6e0c940b48165063e1524194831702ce0f2c108901303d602b45ab8b5f166a2d545628a9912da07e4473882b0126013c53d854300363ffa056c1eb0a6e152423283cb20260ca418b8211039205a40b280ad027a17d45c48b4315a22aa41d381f30c8517d609e8329062e08440b4816512da17d45608a8d03ea190e473804f105517d61948317042205a40b28167142e06e4473888310561acc0278f4d1e8a2a5c54e81810c8629b2056c5370a920f2c0568b9e827b3dac565813d171102b60b2816717062cf456683ab03f2210c4738883015a2baa232c46517860c5c397807302b20cc429b85590bea15442df90428beb07ac1988a6f062e1cbc03981590a9214fc1ce85f494df14dc18f853f062e0abc26080948e5f11943978ad702d2058c1e480888e5f05a40b18329062e08440438ad08b5714dc18f853f062e16aa232c46503920ca418b858d042205a40b1872e900b058c0b2831f062e02a44778b7a8e5f021c5628ac1156e07d40dc86b31e8a1ae40b4816712661cbc7098a6f00162012232c5370a92163403983d10662151423285550aa229c42df84591fd929c629b816302ca0c7c29f8317055e025426084c7082a043a232c4652032299e29b831f0a7e0c5c05285aa942f0c9418f8329062e07dc0fc8b34941b05a40b2901c92db0e941d48aca8087010c8018040905b14dc29f84c71f2919ee29b816302ca14fc088810f055613022d5c2ad20ed0f4e2a2853702c6059c1988007066a29ca0b6c1db02d9061e29b85490aaa154c1e9416d83920e240b18165063e152429f831703d60e744b6816d06fe025453c809505220c940b48163063e0ca418b80d5030e02a45388a8115462d6c3b6864f159e1ae404381ed0369061e04a831f062e0ab20b6c96d063e0ca40f5853f0a920e740e48389064a05a40b1831702da03547db8089030e16ac25c8a81159e1db455145ab891214dc29f84c5014e29c42d58ac514de2af456d85d794ce21522d5c5810eda29ec5458a7714ea29f414d897c8b032a6454d8a93152a0a644be418781e202a48038ffd0eda2a020b6c96d063e07ac2bf85810a7e15241ce853702c6059418b8a0d0a4a3edc0b685bd0b760abc7e3416d9f6e05a40b1808902e205b4538833303920c9418b81670aa2175c82a85d3207a102c1c384b901b640fc2d58267030e3e4c81e85550ac62a0c33d8a171f0e193c35c882c942f2b1442b8aba941b) (ReplayFast.packedGroup 6 0x200c0378441171d01be02080b70709013601d8041130e200c1c28383015a122425c839f009a2b3c55e801f15910136401804d0ca61c4418b831f064a0ca4548902115bd013e01d804104460c9418f8329062e194c3888385091212e45519021151d01364be84fd0cf101060b48165009a013c0d98a9500de077c02041b3809e00ec192816302ca0c7c1948317055606cc4778a0d069d0aae027803b02d20594020806f17fe2aaa0d9c16302ca23bc33d4159848a2742057c2451769013e026803b009e0e2c58f80af00822ffc5d140af82c6059447780af0cf5013e026803b009e02b402086530dfe05645ff8b2882b302b40b1816511de056406a83d302210566809839f06f22e72027c03b009a013c32986ff036601045ff8b6317460de41bd839f0912056404a81ed04d70a443bc41b3807601344968b2c809f058c0b28abd009e0aac477810f01aa2b3a027c04117fe2b52026c03b100602cc192816302ca0c5c0b381b30c661a441e680ad08ca0e2c0268ab702361e8c460885f15aa03140618fe3123223dc7f3826a809b200c09b804d03b6013a232c80315d62b3408d80fb826e03ec7c180d8809b05a40b1816508ca2304026881888cb05a40b1816500a6014440043cd807601045ff81b31746422437f80f1063e0c5c2f89046836705a40b281b30bae0104232806f153e05a40b2806f01e20c7c18b85f5151a17c41e645f581e2200c18f831712fa17c624485fe836706cc23285d782d205944348aae836705a40b281b3053201040378a9a8b03006c3bf44e5802e2a3a232c16902ca139454c40d388e2034a207c49f1ebd0f360b481630ca61de437f81ed06fa0e7c046404f82d2058c0b2894d1172013c40941bf970e194458e40d9826e2afa01dc0d90076061e14886608077061c01d81bf0ca22e9a0dfc187007606fc2448bb713fe2be20dfc16302ca0e1408880a9015f03545ce403b807603640b48165155e077c037403b830e00ec12a80150716160201dc16901b2058c0c380150716103c5c083730076200c29b81650a921604232864f0d9209042eb80c31032230402680af129a06fc5dc8955079a17d455b45d782d2058c40180b302ca059c42f88710fee01340648881114a06fc7f3818c881f103c232cf5d08c9160631986f9117a11965be837b02c605942448499022202a45b9440f900641a45a68f5f02c605942448499022202a45a0403b8a6e058c0b2853f012a00ec08743f18c9618ca19fd00f1591061e18b831f0562198406cc545064a0c7c29f8317055e061c19f8253087203641f88b6302ca059c3918b2915ea046c482885d016a23c21f8c187155605a40b2872f00d5036618f80d9062e0abc0b18165021d0cfe0c38b7481b3061c18f8317055e02540018a0d01b202a42098b7507e20cfc57a43f18dee2a6219fc09509121c8c5948aab07e23e220c3c31f062e0abc1928329030e11945068699067e0d3e06a8aa2867f005419f81c901aa2ef45ad829b16190cfe04a848901aa2ef45ad865305361d9c2f8860b0b11061e18f8317055e058c0b28187021e0c7c18b82af02d205941a7840f067e160454c433f8e460cfc1118a94867f05a40b2833f156616067f5806a867f05a40b2833f039201bc557433f90060254244816710aa1df435c86950202030c064864f1126225c19f840b1129103e0b4816516fa2d4454d8b1900de19640e485d714f90d3e18f8317055e0254244834f16fa2d4458c8015053e3e74573434f905a0254244880302d2058c1a78b6d162a005414e897d158a403c5aa80890c9e0e7c31986c90d22090c48786fc869f02542448723069e2cc400a840f0c1617c43278764881f00545918588869f012c04a834f0392201442a904d0d710d3e391809509121624305834f009620121a7c5f1209a1d920c3c5bd066a154418f8317055e025420780a9141a16f424480b302d2058c0c38a9b152a2acc54c82991f860cb42c086b7151a1c840de4187869e0e0c18f8317055e025420980a91006058c0b28167030e2b9c5be8b511632046c14f86f2830f02542078413015228342de848902d2058c37b8723100a0cb435b81bd03da021c0c348058e4612244678b311f3a2bfa391c29905362cc237bc803064a058c0b2831f06520c5c0b38b6d15c62c5414e811b0de7217445f80c5120d194605486508d1b0d8437346598032196434645a382c605942d181108ca3058c0b286508cb305b432c465189760442056c6f30dee02b47f186510e462dd2056c0ad0de61bdc4024651815a1bcc32886f70166151429b85bf0086000c22e8bac8e4702b437986f70e4620162a6801b008705a40b380428e471bcc37b8fe302d2058c809839f170202cc4028b05167611dc3918b40900b1bcc37b8fe30ca2200c46c8bb08de70cc42aa8545015a15bc05985370de6116237bc3330ca102b60b4816317021bdc35386c9100620140568b48900b05a40b18b81100a0a440e381ed030a2d22402c24316f11bde37b8a88900702cc58746f78dee193a328c53702d2058c2a4865101111cd67f080288e5f012c7f546f7801a003c0b4816510d22a3a359c43b0dad02ce0598b788d3721240c0469981aa2dca346c16902ca00640354651810e08241e54643932a26c403d89488bf7194434c415982d2058c0b281590d1a17d44e4804d11c9)) (q (ReplayFast.packedGroup 6 0x22438c361074a1b9a434c011002a304c4818c9a81b308240e180d90115013e007804e8e2b15740c4448387ea120c1b846d18bda1662314c0890e2a022a26ec891019221ea26dcd7b0846389212ec2e904e2031c31486d104b90fa61f486dc89ab135426d84d709b2247226dc4d5122e137c52644d589aa136c26e89268f5f009401387848f531ea43c580750f5d0ec617583b090c7086c0108b068a0313fc28089b290bf263c17482e5132d20fe42f8fd5107d217e0128021113921761918172905b233476640e78162039a314c2e90c51176616a85d89057145401e482582463f740f5828713b601c201ec5bb0079208e2a99044903307ac1cc8bfe902b15842c248138a9a17521f7c3ef07fa02221cbc397083d0b3e31e8739059e04ca1dbc3c5076d199e33387ce900b15740c5818904aa07b4527480386820d0c50c480185361b1a3fbc1eb20e91e8e0088017181d19f6358867d0d391e0e0d581748eff0cd47c7477d802e00540088bd88ec3099c18882528ebb005c0088c0c8a8315047e647338126226c323472f826a10ec070472d883e1cae20d8fed205e14342708faf01f5184e2a085390739039e13880c701cd0f96309900108510cbe165832e824f0f9409345358c6e0f6429a47238a1a0fb407d47218906178a37bc3251f891bce009904a8db3045c08882cf1e950de61d4838b06f1062e2ae818a8d33076c55681c5038605e47a3822d0be90fce04383f3011d19160888645022907ee0e281c3054a0a840fd80f88d1312e420e4651801a1932092cd711ae60a6405884d90d1204922d1c3e90ca10c161ed83048207057c26c80b102050f9e1f38025116d0ec6284807b0b2a3ed2090c12100f60bac2d142e787ba164c0908fad0761050e17385070285008e011827108e203a233dc311063a084a33cc50d07a10ac615882b505e6070a2b3c5671fb235ba29ec3010c59117e652853d19610b4616880f886132cdc184830d01d7117c0754677802a124a32fc6770cb61034396830901d1026e164809a8cb314141ed873280c3057426f806105b10f1e2ef80fa86b70dc41e3835a8ca301d410e809887bf056c1ef80770c97141c097464585ea055a31ec75d0d1518be27485f987ea03ea06cc3f901b10c1627f8304839f15442fc81ce8bff34c45258e768beb0b2c17980f88be30e940fa8f9a87e70fcc7b245dd867e40b422881e7077e0eec20c85c50651175e24c829b143a101c38586b50ec241740de45a3a01a050a2c5c25b186d15ee14e8299188d159e12d8d7c827f0a5c2848299053604fc32f86248a970a6414d8e708a933b6c725829d17690ede1db80fa85f70bec0aa454587b20dd41d7453f8a7a336c14c8cb08a7b0a7c14d8ca68a6f13dc2018461121a1caa1b3c4f907b20d9a191c31d0646094a28ec50d06b513f62ae82e1205e143407d409581b60384240809489cb051406d44b382220b3c15744658d861c244c54459855a149222bc2551fad1056734829b1ca510461b088d287a7122420c43cd800a15421dec2cb01f1007e00f8d82872f007c3c1437f803e2f4a1a7c01f0c5d0cfe00f8d64865f007c3224329803e366217fc01f05fd0c9600f8566863f007c36c4317803e419a156c01f1eb10aae00f853c8547007c28e427b803e2802111c01f0af5079e00f85dc83c3007c0f041df803e079a0dfc01f16c906ce00f8f6282db007c7ad4169803e3d3a016c01f0059059e00f84b282cb007c1514163803e09ea086c01f11bd03ee00f854a81f3007c19740f584de031c010858b01cd036603190308173052459340b7874e1b9a059c1450d3a02b606d8095850603ba037c86311f501ae25c8fb6809b0e9c1bc40438b7e105a020c49906f500ee7aa8b1a803f01ac2a68041007619440788333100602cc2a28537064a152418b801f0006035402681bf08ae010c133837115020d84086401f803e05b4020803b0b46070c0b1816502220dfc0358329062e154c2ab9013042901ae03580410076194406a8bb680d701ac020803b0ca22edc401816302ca00ec088848913fe047c574406b808200ec00f816d02c605940268111021e168c1bf81c300d60104807801f02da0ca418b82e1042a16d42c280f90b4901ae020803b0ca202cc7d9404d808200ec32886390d3100ee0208333003e0c7c18b804d0aaa00ec2a8806b0b7e0ac404a837f08220d4a035c03b009a155405985450a6e11641ac403b808201342aa900f066600ec0358ad480770d74020801f072e3f0c1c4806f009a194c37283450aaa00ec056811b1fde40a455540ad808201342aa833300d62bd2037c04d0aaa01041998b2900d715447f185bd0829013e0728a1f0d0602e2026cb8f003e05b42c085490a8a0dc4059853708ba01341b08a88809b200c0598325062e099c08640418a9214fc00f839d003a14fc2a4801f077a0e7201dc8030c9a1a4c07d401f803e0054005816902ca01ac272401f8076200c18f83170082261c027804d00de02b405b82ad012a122406c811b10062b9c00f8aee816f03d401d40ad807601044c38b2c80df00ec020898710060c9418f8329062e01bc55e900f20262ac458e839f0ed62a42037c04d007601040b4816306520c5c0b38ab107060e7c0378acf201e3e8c5c386530dde0d2c1ae83611502012431e808680df0104401801f067e) (ReplayFast.packedGroup 6 0x1ca408180230aa2158c14585571f1e08a410e8079075a0f5c29983931a0608dc2fe808d025e29744fc8a1b131229a406483b0825f089c0b085b30e9a1b4c09c4079947e283c4f4884b024a295202fc5bb0c2e174406185510ac6160c2ef80eb018e040c011812f148e214c52e8a5913f211a41ed8025044a01e4185805f013104be2dd86170676174414580c30aa2155c7c782290ac60eb42c185df01d6031c0818023025e058209cc139043f164c03c8d0882c3211c428883510620d240be85931d1104be113810d0e9a1b4c3a18fab07ba04bc09cc9f113ea27842308025061504be1ee859300f20ebc10f8373025d044e304850f0c0504361ee85b2820715947f140eb8b763e3c11d40c787da1c8c086803c804716ec30b85d10bbe160c061833b0e520b4c14585e501d615441d68f8f0aae158c114823b0226180c01e821d0212216428583d707f2117406080c701a20bd407c8217004604e44dc89c71352267446d887f0c6a11a413889b10a0a040a09cc0e90136235a011c76f0ee2103450385b3134e21f441080231335044e2f283e31116145429380fb08ba2cbc1eb83f9018220a4063c0c70a3e044c3a282c30c1a26c428389488227044c283881f106e26ba089c9470e4e24ea063c0c711aa268c40f89af135626c426f846908e5031e08980c7138626540908948822725044c98121136d031e09c80e9018e1da4234900b127a26447e0881c81d7030c2dd86170ba203ac2b1855081d703ac2dd8617067617441458fa51d2e08a42c187290bca08dc15e83d707f2044c445813902c226b44a189a5136a26fc28382be82c3058427f8503127d05860b080f51362270c4d489950c860d241734161933225044c989ab078e26da09cc15b02c22042089c2bd07ae0a9c74b82370b76185c19d85d105163e9411485830e521794301821d0212217c09c8501022504e64d689c1134a26d44df89bd0272141415fc469018d0af674b86170b0608ec5b78728854f3a5c30b8583047616ec19d85d105161ca401e902b1a060bdc2998872847716ec31542378c2e160c2dd83e30c0600f442d8b33167d08a651d82f104c90876179802c825f012c1ce40eb8b76185c2e885df0b060e4c1ca80fb096a3eda062c15f09fe031c49a89f909b202c403c830880f71364058807b108a29145238a3d13be25dc31b82eb018a0f7a03dc63b01d6209c41e881707ba0bac03d884102be13fc062812e81d7089c13c802112a60fac07541c7914602c4521416b901a02c4426412d85b202c452c41278ffa1fb43fc87f511221ffa084c1091051049611483e6822704944da8999128203240894125824a18943bd878105861a7c07489bf133a252432189b10192050a092c9c1138e26cc4e288dd08c218dc1ee8060822726ec4a08993076226aa03ac8c3100e01d447340f588c2031a079c4cd0a6d03a626b860c818f18dc26b80c681cf138c26180d38a660e72063c6dd05861832061c33b0e520b4c2dd86170ba20a2c153823701f20b7c2b4856b0b6a15fc2ef81c702d60cd400383310bca048c09680c30c12180c51d850f058e222c2939091011e038411d80ed018e03cc06987970fa21f2c3e3879f0f9211c431b83d900c1034e06987950f221e343c287890f161e3c3c382bf08d209bc06480b10249034e26a80d30c6e0c3429487e30f6a1f0c3d3879d016203d2069c16101ce0b0c30687d90f761ed43e187a70fba1e74231821d04de0af4069812681cf03a407382bf0fb103ce17785030f5503a607387b108de1e62073c16108c60fa2063c4d50f5a1f6c3f287e10fbe1e4c3eb87cd0f4a056c28380f308d214d2061c729054e15fc30b816b06760b4c2dd85d10ad6048c09684d50dee0a2c11b80f90ad216dc2da85df038e0cd400383330bca0a4417b82f5065e0bcc01e848901ce130c27a850b0a1a038443787ef1472044c30687690ede402c20680c70f5a1ee43e0879301861e6a073c291066a001c1988333051614bc3a384550fde038411d80ed022618343b4876f2016103406387ad0f721f043c987e70f361424061c0c31f81031e06387d50f421ef43cc846101cd031e198833308c6137406385f10f52009c13c80e882271f643f587bb0f6a1f0c3f2879d0f5e044a153c5bb0c2e0cec2e8828b0e520ccc2a785830a56077c091857507ea0e74271861905ee00f20e3c2d303aa03e415386031116071a315c52f09c6340a1e3c0c9024105ae19d872905a616ec30b85d105160f1c2c1862b110605ac444488b860200b2444c00703be048c7a582f70606043a441c3330c2e16ec301803d0552138c439c1e1073918ae30b85bb0ba20cec145872905a60f1c2c183f50a9e305a1f3c26f02fa0f9a1e3c6170b7608dc0b280f90c12180c31584af0b6e0f1a42dc6170b76180c01e84e30a22042c261485989c6142c07d47ef811e022411785f48e53220c00286170b0a16ec2e8856b02e90ef601e902b0c560ef22f8c7290ff21fbc03d87f0818f346c68e8d131a3217c468a406f80de216c06480c710b121be24380ed01c2144407d44dd89ba0324063887310de2164448887889bb216c4498503018a1374444888b111e18d41ed8060912725844af8963112313fc1ed863700c1220e30b85850b7617442af8fe29103157c2a8487b893a357c2ed487583921602110c01d0442))))) (q (q (q (ReplayFast.packedGroup 6 0x71e005817502ee0724122880083333e8c82083c309c61ac4047814b098900b60fe8207005a17d40e24197830a0e7c351416b88761a720aec0a90445056e0ad815d01f9006600c852482c30bcc168403180620ff4051415f8b5227b41cf8ae482ab07cc34d414f86ba0e7c1a94131a05a04c41c2414d87561b9a0a1c3c101f504e614e8f9e82630e5407d40cb88ca032a097c12f1df2127c774412f89361274778412d873e1662094c0130c99049e10180f8824b287c3418d768243129407d411388420084416410d88960382084c53f08be330414e8ccc811b0424046410b89c23ebc27e41098a660d6a083c15f0cbd040e05385dc81eb367401040ed803a2092075c27f0ec103a600687328167029405940b98a6602e2073c557203d03261998220818f16fc34440c5803639fa061c0a509c902c62a9875a813f006c0e9409b80362d3a04cc3c9154d023623e862e80f7006c292407988f203ea03bc003063d01d614c877880df144c28a85a480c313e403040678b3a18c2031cc9f04b63362011c4ff004501862a284cf0e09017e0108dd8804b108c6d0402388c60d241ed871f0db5008601085bb0c2e174406188808043030c19d872905a616ec30b85d1051617942c185df01d6031c08180230aa20eb47c785570ac608a401086090c06044c1f1888b0b6203ec03182df07ae017c293845d08022cbc0608829013e01d40ae80770162019c2f8806100de0b64183826f0ee200943f9406180f221e44578061110d01de26c807b00f2023421487130e32402c50386751312286c0a1807710a50236290846912f2291c09089e080f713640ae806f05920b6413783e50ed21484234900b1066257c7e089ce80bf16ec30b833b0ba20a2c06185510aae3e3c114858301d6177c010811301f618241eb86030b620b7c39482d3018e222c03183e30ac60eb408180230bca017c033cac702e2011202fc08d0132017c0af827900ce01bc03c8139029a02c403d812f004e214c0628a5c80df18dc16482d90ee21dd450386e10cea086c112882e80cf01bc04f405f8be2017c03340998bb2041c414405f80be0894012877101d2026c430406780f221e4457888f1156221c06480618a0e048202fc1270ffa11843fd40218b76185c19d85d105161ca401082f703bd009632d8a07013219d401288a08043039c19d85bb0c2e1744145872900be07ac2c182d30bbe030c07580c7043a018c2a885571f1e08a42b18103004600f4076802107ae042c07d402180ce0a2c10e85e500c2089c33a80f50e9e1d1403987c5058604242f88279033220fc013802101d2211a085c4b5073901860308225043605ac3f840ed81da2b1c022800301160384084c51105ea042c0aa4061824a018408688ea80c309bc0be80611252248449b88670b2a0972030c1090ede1aac0cb883f016222a445788a709fe0182092c88d142202c447e40e7867616ec30b85d10e52177c0618f8f075a034401e850b08aa104c073410d93de02c44424109825a026c45740f58c7604a433a815d0e9a1d14161809b00f204e40e3814d0162136432c88b481cf05c4004407582720b643b487712016281c33a8074813f027c0738915101e24d4476812511fd034628a8d0a80bf030c2dd8f8f00be034401e85151a05034602f85bb0c2e174419d828b0e520b4c2c185df018603ac063821d00c615442ab8f8f0452158c1d681030046179442c850b0bfa04241eb845508ba10045978413018203d409880790272136408680d1029a10a438e8719142a281c33a885313f2218c457414d88da11a4451410d811a043209cca4314b2284c427812513e104360ae84d90272089c086874d0e3610a423489e1043e211a09cc989148e214c4fc8a6905d601dc23486350c9504c606084df05b21da43b7877120161c5c50381310cea01d4214852108d221144ef8fc112ed01d6528897f142201d4426413185ea03e40ea82c481eb030407a80d105ea053c07c8073042e04a44908935126e244c406892510ce1414234802509ae0c22094c5b30e861d343a2877702620b0c09c80e9025201e209cc809107e0262094c93911fe0ba4282858f0c4d03d6046809f01ce01e44078935043e23b2073c60d01d2147c492891f11d20484462409f8ed21dc48058a070cea248447e88cb101a01d603b814280bf16ec30b85d106760a2c39482d30b06177c06180eb018e08740318f8f00be027c29983930732340c08486170b0616ec2e885df018603ac063833b05161ca416980631f1e08dc0468d030aa2155c1148563075a040c0118389039203d46cd807506a203c42618fe50802000c8288dd51b7234343b680450b16254203ac08d00ea35447868f1703f20ea44734075811a039c7948d67074e01d2073c0e71ab20e945b08807124223e409288e681eb04a467c8cbd19c63204073c1f90756239a04fc7290c2e160c04f80c301d616ec2e885df01f612d425b816703d6039a04fc6170b0616ec2e885df018603ac19d828b0e5203ec1de81e5073a00f430b85830b7617442ef80c301d60dfa030c15d0c6e018407a84631481018e1fc823500c6027c07d80f9029a023a02fc33b0b76185c2e8828b0e52087406185510aae3e3c11485630b06177c07580c70206008c03c813901f613d402f41398c2e160c2dd85d10bbe030c07580c70676) (q (ReplayFast.packedGroup 6 0x9a411c82b500b2004400a823b04b605440848b03199508ee61b80191979054602c80190af625740a885f707763eda11cc05903ce12ec2a38221015208ec1c3823908320ecc1dd8328847708ec02c428f81820a120e7c3d700b301640e783310aaa1cec6ab41d995e612f41f641cf851e076411a8555079e0bec0e743cf80b2387a147c1d9079e08d4067855500b20cc414782ab09db16d40ed8f6905c6128a147c4ed051e080c39d8ec689db3b2c6328ef103e6004451941d983b2155402c8e1f05f63cb20ecc55500b20cc40ec828f8e763bb20ecc059019e0f3c14781d918be004406641d984b6259c0ec86a709da193a147c05909f20a3c70f44f980b2033c11a83cf09f213ec0088eef0406215c79544fb98ca080c62544f99d8a30f4755801109f50f3e02c83cf0c0a3a4a27ac017002a3242276c011002a2f9a11dc4470475139e2aa82fa89bb000c228902f0d9e3fc41dd81030976137409044e58e4215ca271c2a3077617a411b44e185323f4214ac29b1fa109de2df8294844b005c6c040e183e60a643b181bd04aa1ae40708695026a040413b8489073e0892267c4510add0f7e0088bf2878b005466c42db8022314a02cc0cf0f4601620bfc2911e850166302817f05b601641b9828f1a3d0b6e0bf80590ab21c3c1ef85bd039e347a169c6a70d723dea02cc235099e05fc16d80590662352407bc5550e75016608e86530c662cac5199069144e1bfc335818f03da0a4412281c102ee05cc00181c900b231fc641906318f10166148838b208e0164244811901ee04541698d2483b300740ec83fa85b70cc42ac85510b7a133c0bf83c51a9505fe11a837305b60a3c0bf84df8c0a38ba16dc55906621cec16d432783b60aac2918f6885b705fc2ac81cf1c5d05fe26782db02fe194c37f864f0d4e3bf41bc8add064d05fe267864f0d4e289c122825b1eee206c0bf8ed2876f210c4f2815485b70edc16d8f00876f133c2ac8331019a1544267864f0d4e096c2de89fb1dad05fe0f9817f10850b6e19885bd1f75073e7f88577014e114419885b5076e08e44f685870b060b6c0e782ea878b193c353825b165606140c781ed1d2e092c80485a906d6178c1e283130c59137624282d089b32ce46658245003a0904569829d1c950f4e21083d2879f033c0d081b5050a15540c485e9079d133e067855506e613540d085e9036a062414283cf94423fc417d82c30bc60f3c2cf8572850b06d42aa81a103120be40d1826704fe0a140b9824b03b6084a067c0cf099d135e1c58f4889ab15541a144cf8662408a1a1d0291d490c1e15d830685a70a64169406187b2018219cc3390685040e0818224811b11f404644cd8a1614721dac55507690bb627082ec85930cd4164422984fe08a2262c01110e109ee2de84b30e5a111c13d41a78aaa069a261c55514c90a3e2288555205e3fc40538679051e0f420d2c5e3146e06940c544b3815212ca25bcfd11a6512d623f80b0896712a472140cb8dd63d3434280ca894f2a8455289dc88e712f42378b2e845f08bc22d43af873e0eba238cdb708463bd2225c44b1de509ee2aa844d04f511be31e84ed059d08be0a2822e88db0a444fe446989d210c2232c3eb049511862d48ef288bf3e3c62044559f1e317a1f4c3a507d2384a068c60101a21822229c3311fc63cda225c4231b6911162d4886b13d910a60108c4288272ffc5b88389081b16bc32b43f98042185c456858287db40ac068803c87d717340104205874a08121f4cf970f9d0f9e04a841a87cb3e3c75743e19f1e3baa1efc3311f7503d62dd80f487bb108c6e343db87561bf21ebc5550b91019634580650c790f1e0f9867081b30f0c06c8fa2878303542924049812201221decf8f189d0ed62a98f1687631b2c11f42098412070a113c0a7044d0ebe1c48648873305841b6c5b50b090da614d905f12561de2102c6fd145616420d3c1a704090d6e83586c884f703ec1b4827a86a71c344714343868602da1a8c65312110d3e1b0857c867f2d1c323433b9092384a186c8230b523fb4037853c86170e2c02642fb88a20bea13dc27b06b10c260a980de860f155c0d085730e6e2e6a17dc5bd014e1cac4fb427b84f60d5a177c4a71c850bb6205870085d711440538418818f031c20c84bb05610ba614d8bb485b3118c16c40798a1601e208bc4b3022d0b9e18a831d055d0b7e273811684f7111c13d42d989fe0d2418285eb08890b4e14d81f31a590b4617d80da8593156c39d42c79f7e238a161c451014e02b215fc31d04290af61f0844282870ed40a140e1814e3e62056c0ad01c10ace4d08114854f029c04a423989c613a420c405d81f611e423f8730805f08e41fc805d005e028a13cc2791d5225947234279854e09e414f8ee6854f393c14d8e62851f107c20c85bd0c2109e614e82991d8109c600e8524844302a4110426f8c52028c5928315157108de1038131046e0e0a11dc23b04bb0c5c1c1423b872a0e4c42c834e846f0ecc09042358aaa1c3a117c68b0d62022411782b2844f16fc07d8167089e107a112c2ed08a215347f6410b8aba106c085841e844312ec19f421f880e3e2c1a2421b802a00445eb4217802a005c649412189620482103c395072603ea101c29b06d907e63c180f883cb0d5c7f684530bf1075612880f883a70a3c142872106b1) (ReplayFast.packedGroup 6 0x10762448644872f12ec13942338d263d8411942b389120aca139c5bd072e361a119cf8502030a7424e8273048608cc080430f806e18e203ec093040606e403e81cb061d010e2108042883303546a243ff828a043a144c33505110fc62ad870e81ef12bc0b280f687db008477143df893600842108a19080e0e24385901117fd0f76210802107b90f5e210802108e10f562208c9e879f0d8439a43bb8a76069a194c74706510ee679a8c6b074a1f3a1d9c39f01150d6e2ab897086ab13942ba40efa06e037201ac485006a03ba1a6c0850db10cfe24f90470d2e3e2219cd0211f0a04a2194c50d09810c761cf8202834f069c3584315866e2c6a188c36105f70e2c5b042b99fa60ae42c84267874e099c05b42eb86722872170c5310a26146c05641d986220c7410a8ba88243076409042db874e1a32147c6ef0f9d0196032828e81a316fc51480d108390b461c4839f07010b0e25d841d083e11d422e8513070d0b061108afa857f0cd4237841c856b0cd423940d181a213ac30b868e851f12ec0a286d90a8d0a362ab85c880cb0cd425d80648513155c39d41cf8c9e073a032c0650a8d0a1639284a084f710ec4ec4277930e12fc36c4271874a09a63738267866e273211cc0110d1908de1b08093075607dc7b8416b84aa05aa11ac1f3040502067de8080846709543974203801a0fc20e7c6b9053606f432681ed1ec2115c74d40cb84b60d3422080ca8353002c19f41a7964a1d520a1c143040e0e0a0d2c555122105262bb843b0165040e2da84a313d901be037810a81ff05141f940cd8932411a051c65307160e7c4cf409d806e1d547f680890292116a046c1551086063c747408788460a7443d4069803602740f58fdd07aa01a41cd8fe880b7200c21b4059a0a6389a01bc0cd014e114402c8103006e0efc07f8fa906aa1534046841a806f00dc08181a71e5900de1b98103034e00dc0bd805b1cde0dcc08181a7046a0334053833112021df40438f40811f005c00a8c86810f127c2aa8ad90b21016e02c80cd08a20cc40a2868b01861a741418265062a0be4178808f010e016c1dc80a2806f0dcc08181a71d4a0694066845105820b8405380590662002401b80350e2a021406d41a7846a0334053845100b216f44fb841b099a0a340a28094834b0334228805905c215dc5318085058504ae12a869c8207133c066404f8236013a07bc12b02290336066833101ee3c02066c0cd0206226426f417784b61fa2081c059019a08cc26a40cd80b208d40d28103046a3c1475980cd1d0a155477e80cf05b63dbc0bb8e58834b0f243a4844d0215040e02c81030e9211341e48235021716a429e8822820715540d381031c0e38ac0fa82351c66246c35c86b71eaa3d840d2810b1c5d0696719829b034a387c6f2849f0482411c1228fdd193d040e0d381a50aaa096c0e7823502062b4c085800b0351040e0818e6d211a00440678c6e839f15547648235039e042c76b41cf9db6392c24f80c7023a332a0d4c85720be3cf20d3c555019a39ec0d3810b1d49069e72081a51d2a08d4753849f018e32f40678c3720d6007452d41a58ce60162090c5bf15e612f4597868f0c360342081ca3520c639c2070c1a907fd0336066855d020603846f1810b1c1d03860818235019a1574070810b1c0a06840da825501d605cc0e48b451c6503866f080e11bcd040e2ae8103024205de0858f00824308d4081855d0bd2042c0d281a7034206d4075817303923b5c53181ed01c23dfc63a40e185360382085c0a904f60162081c0cd018a040c612895b036a09546c289d51cae10ec2de810a8207033402c855d018a08d40d081b514c6082c1338fdf02e607248148e4914c607b407081b905361ae46c689331855033627180cc81c306d43508a62819b09dc06681031e0a031416d80e08207068440240e18b4217ea066c2771db63b24759849f018e0314622835b09b1031e82390890dfd016606380590206029c2288555019e15dc26e902f0d9e190409082d105d60a2401f8176818f0334063805903ce08e469480cd018e08e46938d11050a2e4c02c8d2307ae34b4831881b1a49033606380f1050a01640f380cd1a8e34bc0e78d4d019e0f7c7b782691a6d0336063805903ce359c0638285019a34842f280f1018e01640f382691a66418c69e40cd818e0a1402c8d2107ae033c69a8bfd146a00440668d3e818f016419880c708a2029c0818236818f0164070820303ce0a1413480590976151c11080a9070e40b41dd864509e2076c07d81dd038a111c7d780c6846f002432084dd05a2153423d823684d3076c11dc1c3038a0bcc15f82b0840701640a8c2ad0445038607081510406016408186051cdd080e11c8de4820712ec08140e18406073c02c81e70476029c13880e104d23a1478283c5144a17ea134c6051d61038611d8059014e09c40f3820304d203847508cbd03ee005403a42698476139c76b423b82a2137a101c55d00b20a1426e831e82a308e40e7805903ce0a3c0a88e411cda392c73890631cb105460e7828f00b2079c0a8800304063bf47598e851b72005c7ba42038406005c11d42039b3636ac1018ddc82a3073c147805903ce054477e8eb31d0a3c1414f8a31078a006416d415180b2079c0a8823b8c9e1a9c11d908f12ce3cfa11dcea109c239ea0a8c1370182))) (q (ReplayFast.packedGroup 6 0x10842128427067a00847918baf176613141d0837b1e621b742d4872503da01d425040f399262bc45768dc521120e2c13486d70dfe1b94079414199e60d843d1908904721b941cf8f37004203c6210834507120e0a02fc7a300c2044c02f8141034e03c466c41a786c232346d8908907161b5c37f86e5034e0d120a0c3610f460cb4211814109e608e438886e520420d14244838906ea1104675414186c2108c4ec843d01961794844864d04721c44372868320420d1430a848907120dd41c7838106ce0a6403a811b028204121c0c44117490cb664b8361211208e436b87110dfe1b940d38407068a12241c483750882371a0d3c403067a0dec1ee405f80be108c329832c80bf325c1b0908904721c44372839f00be10840d3840682273b3c0308c4519960d843d183810226108c27982390e221b94810834506ea3b22089cda30716044c32983b98dca0d121c0c3611b56108c32890891f0a08e43729021073e069e1a2848907120e02030c0611dee018428187a3034e06641428c6b18ba0a6c82b82690ef235b46334285850a33d4673829b20ae09a43bc8d6d19e10a161b08e3b211208e436b8f4d0dfe1b941cf84ff049a2eec5df8f2707160ee41d0837b068a16a4212842703da1b7403a8284849b0a6c1268bb483331e8c1ea8c6b053628b45fb90690ef2306c0f681f50332319a1eaccf305e30d8484484fd0dca3ce4126c64f0d9238ec332829b1fae1de4586817d00561cd4028c0b500a20d120d3c7a3192630346e880b386c242243b3813a80c301843d18db9084602cc18d90890e2203c48108c550932312a078c42306c2422411c87110dca40841a283751ddd02ce3d18c5309963362030c0b30a061e8c20a80f10846092412381a70ca61934388868320421854030823306a6176c73242339856016c6324061940a10fc21e864f0d72194c3b386e506c208e41a2837507b23994178829914622eac7d08060834f03c43d188d9034e09345f78bdd04662f6a126cc29010e31da0d3c42306c2276421e84cb021232bc03a86531462193411c86e50e2207cc34183452042176c30a8ab500c103c63d181a7049a03c20d3c7a311b2303c0d38c8719323214119c2330c99069e1b090890ece04ec6ee40b38a06069c3d180b301e2108c1ea8be706a62fba1eac4232112193c24b8a050dca1b2421d83d518ca0e2c019826887ab28b41a98fd717ea04ac60c40f19816304426e8bd881671e8c1b0824d084627640788d010f4605ec14d8a2d016503c61b0842313b210fc21e80f121120acc32682390e221b943b38249048e1a0c81083450c2a0e2c1c682f117560d9a126c24d1922117464c424d86c2422411c86d70dfe1b943b3813b1b962c0457e838b01e70e841bd80f3068904ee32386650c9e1b2414d8fd70bde2ed43bc8b0d04b2095c0f7817d039a093401586cd0275069e28181a717da1e8c607842321120acc3268a050e221d9c12482470d0610f421f90210c2a12247db839f0dce0d7c63b82f18c9e1b2414d8fd7091a1de42f782590e950a0e60e82cf17f1069e3d18361034e108c2658d01053628b44ec817b016710ec1ea8c81028a02cc061869d012a0a0c242826505e2288a265c42321120cb64b48500834f325c3d1836111b2422411c86e50ece0e7c1c18fb707120e4c24483450842069c6ee864d05361de42f9832d03da07d4311854d0b5a37520d3c7a309b6376c0d38a2d0995140e2818ece832f3d347a281970f9d140e6658dab0846140c2828507988e13c461e45058f460d8432986e5068a0e2c76445039b561e8c21181291f0a40842448c450a03194c372836104720b461688344882b1e8c2808461176a0a6420a44618f463be46268e53053e08e43bc839f03da07d423045018f461404329864d0e221a0c6dc8423017e396408d85db19b514063d1854b176913f65da829b1e710c6e668835319b504662118245211219343888683204202fc244811906360452159c423211219345da87110d060a44159902089f70a6c6ee44f9884613c624c867689d72364703444d9c92310c76c8cc91d8e0e2c5ac844c89cf079c11d44e5802a00445f244e38c9a18cc14d8f610d6a1d5a270c499053606ec357894f0d71133624c829b04823de43648f55067a0102190c4cd14b6126c19e832089bf07ac7ee85b516ed13761c58499002a3d7a01dc03b05a510be0f9842e89b3033c62543ab9d2e1c8412540818756020226ac26318e5133e0f08174899b2f2c2d3434b80223dd218ac3a505a61bb47aa83150695130600a8f748947091460041f983be07e224fce4505a639521bbc3a506ee0d2a248c1ed0cf911ee17c81de88eb339462d8e1b1e32003442b447396a630aa237c39f14150c6e08882cb1811060e35386c9030503de18d80f6857f029415f43ff814a0ffa032c0a500c9118e2de877e88bb126431986530df21c441bd833d11c504fe1d481f31fa2215c32783c70e7e04fc2cc430d8b6a155418643418a860d0405b42eb874e0baa15ec3a7016e3f4c329859109ee118c37f8491057a0132040c7cf0126020222dc5bd1f1d115e01b8f1e88a314440ab444d8dfe3d22223c8551dfd0b062de82c085730e9c15c4441a0562ffc1488b2280d70e7c035443787561f3a041c6470cde194c3a083ab03ee3f443b58599027e020a171c2e30205) (q (ReplayFast.packedGroup 6 0xac028805f806e3afa028c0511d5a367c75481e70ce634dc0948a251f0a080c4eb902080a33b3c3d18ebf0aaa0c3c32686930ca61b94388864f0d9213ac2bb8dab084640845028489087612547f68359015a0e7c1ae8135068a03a41c48d3f04ba0404692404384ba0c5c1ca81e48057010c5f680430056017c028806b012e312c1c58f91189e07d418c83a50392104c62840978f46193c35c8089012e13044b78003040a399204bcf9118dd022605484bd1f220342035c5bf066a12e40358c0713d61ae4628902b02fe0ef2035c7a30c9e1ae40ae85bf066a30a44b78f8f18dd0146021805f0056022425c8c43085210b4215837f0079010e015805f0f46010c0358051012e33447c884c519a9025e1b086d708762bcc32786b9012e13147c88cf8812f39947c8896f19d101ae0288cc51f2202ca021c02b00be1e8c035809700a20d84021864f0c9a1b5c6d886a70d721a0c21d8eed1f222bcc0108eeb1cca10847c08e131ee6072405ac18f048a05ca04bc05106c2010c32786d70d9210ec5798e650532423403a8a5b0486000c0be8a29035212247cf8d7c80d700ac02f87a306c2014403580438716194c36b86ff0dca10ec82383450912010a035c3610b7e0cd46d185510ca6193436b8ec70dca1a0c21d861700422bcc2108e651ee60d1412283890ba6157c41c405180d608e2015c05f005601445f6808918a60cd43d190890c9e1bfc35c8097016a0e2c1348351073e039448d8f4903da16a461340b5866a31947328c610b9e16f422a4097a1121bbc19a809704d209c41cf80b501cb31d422d8c70816b193c35c891b03da16a463740978c9e1b24632829b145a3f5c834877917ea09542488c1881130cd43d18c3d07160d4462185bd08bd0146015805f0f46014405a80f1021202241b080e501e609a41a0864f161a1de45da83a10d920864124824303a205f436080970e6903ce643886500ea194c13881c903da1bfc0af8c9481e30cd40788cdb19a2335c2de8f8f19aa07d41d287cf051e1ba432a86f90d7606f4368837c81e302a41b087a30ca6193c11c86d70dfe1ae41cf843b01ca09c407885bd083e12241bd8389088a33e2078ccff19ee2f1c48d40e5866a33bc675829b0b7a3e3c05dc77903ea33a205ac0510056017c19a8cc5199216f47c780b3898a331a028c05106c200ac02f87a3016a02cc844864f0dae1bfc37286b9087602ec1c59047068a122421084170b7a3c0205dc3351de23994776829f1e8616f41f040b386c202ec844864f01661b9435c86c90006029c12688c70ebe379a05dc64f01e602cc0018a5a816b0144015805f016a02a41b087a321121b5c37f86e50876015477740b581521e8c059c36121121b5c37f86e508760154059824d1e5d02ce0598dca80a30d84015805f066a0144755838b1d622d842de83e480a30d843d180b50ca6193c36b80510dfe1b9421d844d0b7a02ec00180a7030638246ff84d71bc102ee02a841f1d9639942448138816b0d843d180a90ca61b5c37f86e508763b2402ac38b208e0f4c1a24051866a368c6d484c50b7a3e3c6d3402b80562fb4078802b00be0cd40288c55016a3094826829f00aa1ae42a68f43077902d61108055a0523142028c0550f46193c326869318520a6452d8003181e3e24244805080ab12ec054805184e631ca015c0f100be1e8c028802b19ae015408480898ef208e40f681f5073e16a466a4055880223841cb402b86c201540848c97195e01d4329864f0c8e08e45da86e50d9219941cf8243070605f41c480b50055015605484bb04e633f2028c7a300be03c402883610c9e08e436b86b9073e0e1c0838e5900aa3c042de80ba80ab046c319866b0c9a1a4c00183b71f6e0e0c24483891f3e03f402a829f026a02440448d4c8177046c11c84ff08761934349868321121b941b08401083e106c24484211f3e056c1a280bb053e0e341c780e508ce2dfc2214107866a36ec6db8d850b9e16f47c78db480a30d84844864f0c8e1b943648665020e0a64432908d00ea296c5da824302fa00ac0d4802900a235f205ac0b50689041e11c839f06c20e1c84486e501e6093473840f381663632078cccb188a017c3d18eb301e2029c001904d0306381a078c3610ca608e436b86e5073e10ec76b85bd01e2106a02fc05f01aa31a402f80d501e6050476740f380be0354083811318d2000c3d183b701aa0d8407982850832334c2308ee9098209a4779839f0172042a089c06100bd041e02f80d500c23bdc08381991819041e02f80d500c23bdc08381991925041e06a80030f46193c4638a5b05e223d2030c0d51d9d017e02f8c6900be044c030810717da303c21187a32112281438886e5204212240d383450692267c63141a787120e2c2208c60820f314c5f688d9181e108c3d190890c9a18cc50287110dca1a0c335843d087e408424481a706be0cdc1a4827718520a6403a811b091e02ec02a8105020e168a13bd0890e22408424488d906661e8c4c38277072a0acc09a8245078e2d2c14141a785a21b9a02fc11300c2017c0a0c14106c21e8c079832d19a6339c26282690746194c3278cf1073e1bfc37286b9088a069c405432d8f460d840a080f32112193c11c86d70dfe1b9435c84ff065a0d140d383d6865b0e241c58f2317fe20e40e485b51f023c820d3c39f0bca) (ReplayFast.packedGroup 6 0x6c00a84e3118e30041228bb505320cd4011801b005503c607884e281cb039407ec02301fa008c00d84e31a01039601180e501fb233c078c1b1038d039607880e481e72ed43a88b0c81e303540118c01048a2ed414d854b02323772072c0e5004503a600d81b118022f14129828b0495039679c829b019b21d458640b18786410457088230a1e14f201fcac7016200fc12540bb814a1492059ccab0d163272051c5bb079a185c5ff883902e2134a029c779176a2c340f781f1048e09247d3402b9c661a2c738402380a6008c01584d518b102661dd82ce80a7008c015809918aa30ec5f18c07189200dc62684f909b2079c62781f5180e00dc62687a30aaa19cc0298bf28133008c0158c59006e026461f8c47180a2f8404384231846141c46c804318290266015802318b202643d18c770aaa28b44b58bfa813300ac0118c59006e02645f48bd917de2f9c21184e1012e175c0e4838913da2faa04cc099181e318c1c5809718ed026601b8c68812f108c028c2c70081008e028802300563afc198855500fb3f8c76b4051804600ac0288ee504c63c02037c097133d014601187a300a20264051806f11b2191c337864f0d721a9c0f3867304c610bc03a877903020a5c14981931ad22f245e6807c81330264051c26319f902663d1806f0aaa0cc47f186530dca3cb46ec838b139a108c502839f09a20d12037c555006e114a028c02b19c6008c01587a300a21e8c03780990ca61c446e08f171e3640840fa8489016502661998af71e3501be32786b900de3c4c0ae8f1712de3982037c3331f222bdc78840518ca61bfc0378401013236f4823848900a236fa04cc6530e2201bc81084890132028c7848f0b03ea02ce135902a8147194c388902108461014000867f0c2a1b9432786b90d4e0e2c24589cd068a3c5c5c881f51c263e0413e8185032207340ca405180a2008204cc6530e2201bc81084890802154c04c8f0b0b6a008422083f90ae211fc23440998b1a194c38890210846101427b80010cfe1854372864f0d4e0e2c24589cd068a0d8c1b28b9104fa1b6c7d58305108605544fd81cd03960652037c06f1f22193c35c80991e1225bc0908e648133194c37f904709123c5c260800301a101be32986ff1e0e3c4482380210912014622080278c2611a2011c02b0f460144011802719b63234667803719a6108c18d81e719aa15540fa867318f6014e0798fd0804f1e8c6718027192e34040f3805311b2108c516829b0c9e194c3bc8a050d921c440fa843b1fae176c6558c7f02563272029c03719e5009e01b87a3004e324c64c8c9109320692013c0370f46014c0138cf519f633bc211813f10ae1d4c6418ca1140a05246584027806e0a6c01380ba80a734042ac8037145a009c63e8749079216d403740278536417c5da8b0d0ef2096412b82490432074435e905b094d008e028802b0f4602cc0118ee5006e194c37f80271b6636ec0668db0804f00dc01380531df23bc421185550716273404bc8d11409014e01b8ef708460d4c0838eea804f194c3728559004e108c502843b0e92014c1c589cd029e0d12029cd4301d20c32013c03701fa3ba2011c7a30046009c32986ff0c9e1ae402980971bae372c0fa885712de04fc82387791afe36342368d0e812f0a6c072405380a603f46e540538ca61bfc3278765053628b409d8b0d0ef20d740e481ed0132057c6834027800219fc32986e50c9e1ae4353830f006e014c04b80a30846281421d802703ea3cac1c589cd0aaa22ca051c6530dfe193c35c8f271e6a411c0fa885712de04fc24487791c5239a40808d62812f00dc0784053800219fc32986e50c9e1ae435380970212108c502843b0e92028c013c779030206140dc823d017a02fc01380530689028e0f681f31ab6028c2d44109806e3c9c07ec38b139a0e7c18640978ca61b9437f8037053628b404b824d161a1de41ae81c903da02640af8d5480471e8c32986ff0dca370407e810917322e547878f1d07162734823855320520e7c78a85a90846281424581ed068a28cc01141098f46194c37f829b161a1de40e481ed02be3c3207ec7a30ca61bfc32786b901fa3c3c23a8f19208e07d41a5896f027e12243bc80031cc6354c080c2910e0503f63d1829b0ef207d478b40b38f4602cc77281e7006e194c3888db902023be477f90210ce607d424480fd1a99040601b8ef70ca61c440f3902109121254080810783ea1de42aa80f28203351c0f980fd93a6080a079c6530e22193c39f84232042281421d85ed025a3fb2074c39f046902ce3d180b301d2079c01b80f11e72193c35c81e711b2108c502843b1e7e38cc4b785550aee39c418b8fec81e30a6c04b877903ea3cca021c5550aee010a074c1e709f603963bc81f51ba902ce3d18f1f053628b43bc8d5103da07d45708f16812f194c38890210846101427b80010cfe1854372864f0eca1b2414d8fd7049a12341208b0d0bde096412b836306ca09240e586de80a3332c01587a300a2025c75a8d9f1d563aa401b905b1d59025e028802b0f46025c19a80371b423b0475b838b0ca61bfc75e90471e9216f42448e471f1e02a42598ebb083e0de421d8d39059e02cc6fe409780a23b3c3d186530dfe1c4404b84231d92238c76d40b384b6275204bcdad019a368a035ceb91b423b041078eb680a3)))) (q (q (ReplayFast.packedGroup 6 0x1c44372836104723ce4083c423210e408207fc01d01fe041c6238bf105d630fa083c01709c60edc5fe40ff988a007400b84e3118e03cc3298c6b183e0a44388823312621ce2071c0b500660cd403885bd002e028407180ff003a13144638f8f1c0503fe050801700e216f419a801d0696138c4638f8f1c59038e00e80e3023a3052071c4e318ed02d605a8903006502d605a8033055631240078ee701c6416c76f40e39892007403885bd066a3aa4007864f05a63e3c77040b580660aac0198903006602d40718eb518763ab402d842305d6104472288e31a6e37ec3848f4d032e05ac31f40e3802e0074329864f0dfe0b4c09181eb031e1a6c0f6815f01c63bca05ac033016a03fc0508dfa81ff30ec1b080710b7a0cd40918f8f031e3abc2be83a50ccd02d601980a1002e00043318071003a193c16985bd066a048c7c783bd031e0d3c7064033816a3c3403880ff02ba00ca030c1af037d00ce08380ff016a01840388ccf02fa00cc754410781fe01c40ae80ff00e23e4405a8ccf071600840be8421004604842c08c011c9e0724122814881ff02d407f81071e3e13e47894107816a338a07fc0b5030a338c0158f1f03b6160419a80710b7a1544156838b00c20ed462c84f30252103c40d86ff048a398412d837902e6077470c8d51020e03fa0c2c0b51dc9041e2de81bf020e0612070c1df170a03820aec17d005502d60ae84f5030e02d4015418782ba3bba088c24f0221061612785e1102505760ae802b002e02d20aec3c519b20e2c1a88efd00e205740be810383b616d408183270a66042a0bec1db0042061407e415d878a008c0ae842302fa03c418d415d804603c40c1815c830b0ab40ed8b9705de3a445ff418388c601c20bfc2450de505f61c58a050ca6047c1a886ff0dca267c02682d9068905760588eac82b706b452f409f813e006c0e181c517aa17d40bc414f83ce076c33981c3038a0bcc10a822d10b901c60388699001602d478041499f1a1a047b941418976151c1a68386827f006c05d413b80262c2a09cc77d019e0182096cedf019e3132095c29d067d04a60c38bb4816b076c0e281c3052207b434d80b5176903a64f58cda80e301c407480c9005503a67588071019203a208cc0cf0045028619a80a080e33b5c08c801d00e23f7409181eb06460a1c12982d5025206c435f41299fba048c143825305960b5412281eb003a20ec3d18eed023a023473283ff1c390286053890080e304a408c812b024606c47ee8123050e094c00e80a11fba048c143825300e20b2c08e82d5003a04b41ff81351cbe0c847884135861e345a096ce2512e6385a038cfdd02460a1c12982cb023a0b540c7824503d600740388389007604b43d186530d361bfc0f6837b02be12244a581151cd504b652d808d1eaa179c3ae412b8232048c0d887a31fba048c143825305aa063c0f5801d00e20e24323864f139a3d14169839f030207b42d48efa825304a44818118825304640948fdd024607ac387828704a6158416b8584825300dc08c8123031e137c094812b1ba61e8c19d412b803a04ac00784e306963cf2095c01d18da0c5462b41298f46048c26f818f06763bea08cc0e900563ac2074c02300560f14074801b1ee903a6015802301d23bea089c01d099d04460d78172821312747324107857e051417683e68203006c81c40e181f2077c07040b3826a0fcc0b94033804600ac05980b10056008c00d86530c9e1b94169810101e23bac225838b04d200cc502410181e23bca059c01b1b5e3b7c76e80d5071602f41db8e4f1a8202cc77140b180560f14080802b0046006c058802300360f02058c64f05a63bcc1db80b11a890406015810119b63234669905b19a104060158ef71e0a3bbc27c8db881c7112c77f83531dd5018600a8017191d00ae01180cf0056018400a801719150186030802b0046038c32686831c9636ac0118c011dae09140108d891995038e2518548817b108c50c4061817a008c015801b0a4a2b4c03040bd8046006c569802b199600ac0118101003606c42c08c01048a3afc329864d0dfe1a0c0838dab084602f4071865c820f3b0c1858d3a820300ac011801b02f6040441684350362160460080e9178a078c129831305020844083800901aa3b32083c7b30f7e05f43db41018166029406a8c011c02091451340b3803606c42c08c0114c22f140ef814705be0aa410e82f70fde402419487471ca20442015c023019e00aa047c27b0d39023614c8bb480570404046802b0046006c2c08c0103920914136810702120cd40598017011e32540ae8315192102ce463864f05a602ca084c58103923004122826d0036042400b8217128a22ec64a83150a4a13d2084c58103923004122801b03622f141db826d118e193c36382d3052239b463f8fdb1939041e07880228203023401580150c9a3d840118c01048a08fc12a824105320a442c081c9003618cc35a90890e221bbc46384c1076e06e40f681011f2238ac6b38f910cfa39b2080c1ed00463004122801b002a231c0788e6d020235742178d0920f64082080c0150cfa388c6bc80d505650236671808d005503f60138bfe811b008c6008245003606c45e28015118e13045da8291053203c472e8e151fb602346a740f1980206c423280e8805700ac07e40e5803603c2015c0e50046) (q (ReplayFast.packedGroup 6 0x2f3c2c2856b072a42042188701206e14c40a980df0fd22e4c02c8063010e38ca019c071000e008c0bd802b007e00cc035c1e703b6070c0e282f30aaa19cc088816909ce076410a816d062e16e41b58574806701c40038023005600fc0198db8807f076c0e281c3172e2d2c118824f0be900ce0bd8071000e008c01581db0386071417981ed08b2002c04f82ad0222099401f804703b208ec10a803302da12b42dc842302e604cc7b4858507120e4c2e5857906ba0dc410f853115861072023c1ff073100fe0bd8023000e076c0e181c505e601c4088826500560a440f6809f055a03640fe81bf005a058413a82a1179e16140c7856b072a0e4c2d79081084240dc21887010a620374137839f03021a9c35280e90d76165c66a8ef310f63952019cedf19a6313477980811a8900ae0ed81c5055a16f4814822305820ac4343861f1f9209d2011c1190056008c00d80331b3e011c035803f1b6901ae2608c8c808f01c4011803b000e0f1402384b90079011e1608d9f1b760adc066403380e2008c01d80070066008401e84b9095610c4240847d003606c4023403d807a0bdc8154033806602c4759403b8036056c07040338046006c00380710b7a00cc6008581048a072401d8cc11c8a1bcc19e813a8077008c00380710036060c2c081c90b7a00cc00b803a807f01c405885bb1406001a01dc6330c9e1ad41698447093d00ce05d80a90585001e0198dc90076001c0358007066201c42aa8fe30076038c0678037055600740198d9f180e1e8c6d98dbb09320d2c2c8846f1b69001e038803b1fba093c0f5812302f60aac00e80330b0202fc05080070b76185c01080b517fe2dc481b84e90ac21c0483e8229023a03740798d74800f028405f8033007607ac2c08123031e3f7412282ab003a001c07887a3011e03fc3d183151b4a301424c835306c20cf41bb4007806607ac2c0807101c63f744f98a6b13da0db401f8a0b07ea171c0b183711f1e1504003820d20120c0c06d811d1af9028601d81eb024601c4050870f0ac22dc2050c033066a01c42de8f8f017e00ec0f585810246063c155801d01e204743d180a101ff138c6d040a1803a0284079cd71062a35e2078cdc31b5a375c1f48c10817f00cc01d81eb0b0201c40718123031e0aac6d78d9f180e0fa41b08db513da0ebc505408f9b4e13346e6403b806601c401d8347066200dc2aa8fe3011e040c09c806f1b9e37746ea90251a19023e08c803b806600ec6e0406f83b6044433081c303fa06fc016816104ea2f3c2c280270ad6420201dc0330076076c2c0807102fa040c64b8c0f06223752029c1db022219840e181fd037e058440a8274807700ac0198c8d1b5e00ec0ed838b00a619241b08581180d014e1d383a51a0a08246da403b806636bc64680711b3e008c2c081c907160c646da855301e240a405840338076014c0198037066201c415581db1dde33b4792817d1e5e021c73281dd038a0a942aa8551022203e40d585b900c311ac0b940538066033c198834700e215547f1803b055604e4081855500a6108c19880711fc60aac0308d0118ee0e2c279806e80c3108c155849911c61c2c38886f9208e13cc5f6405380a60cc403885551fc600dc79c81db055633cc6348f33071613cc20781290dfe399c122837903ba05cc6b080610385014e19880710aaa3f8c01b82ab1dee108c0298cdb18aa0e2c5ac806e80a70aac24c88e30e161be48238cd8807700ec019805300d7007409a405380e200ec071801d0066033c3d18973006e0d1c0968ead076e0d2c6a28ef30792282a01dc119006700ec78680330246063c7ee824503d60aac01d801d00d602fc0d887a301e6014c7928c6302aa02341fd842306c235647328255011d03ce019806b0076047470f40bf8066007409182ab007601c419a85bd03623e3c7648c6306963ca2035c03b1ddd014e764803b806601c402982ab017e00ec30b8021024607ac40c85850b1213a40d885610ada1c3c7f184310a623afc7698c4507960e941b087d2807701c401980bf003a298403580530c2e00847ee812303d616142c484e9031e06c42b08389206e1c3c83e870101e601c42dd817b007608a43d180dd165638aa079cf1706963162071c01d14c2078408981790356075205fc07100a602d4019406b8066014c03580bf1206312205fc07105563aa400e834b016a3b82035c03305563acc01980531206007403887a30ca6193c37282d300d602fc6278ef306c2108c1a280cb8c2e07ac35640bf80e202d630b81eb06d901ae7c88efc80a700cc15580331206032c02980330246063c0358ec10f4605546a9406b816a00cc00e80cb01c63afa029c033055600cc48180cb016a00cc02580f31fba09140358b99172a3b0478a87a30846023451380530926398c2368e1a80d700cc00e807114c202d406580f31fba09440fc824501c63ae43d18499084603540358f790e0e0a4413c867f028e188405f40f3803a028422b80e3023a37f2071c29b002e03ca065c033055600cc48180b50066007407180ff001e032c0838b6702420b6c69f4121801e416c5ae8d3b118e0af2083c00f003a138c1db84f31ac61c443728361020e08e2065c033016a038c07f800f003a04841b08ecf0846032c4ec843b06a638240f583fb04aa1d4c34e8e4c8243003c00e84e309e6) (ReplayFast.packedGroup 6 0xe03b80bb0006248c02387a3162e2612023c58118020724122826d1309000e05d80a3009e029405580170136000c3278a5b013641b474a80850c661a447dc804700d234cc09b890b03d601b2034c0a900d1011e1568e95196616040e480468157026c00180ab0f4602fc616815118720a745da82450ee502fe05587a3162e026a055c0170136000c2c081c910ca1a6473d409b815230840548225010a30041228b6b13a1013e05d80a3014a02a40558e4106c202fc02782ad1965013e0428003009e0cac04d40bf801e0214001886513ca026a055c0ab014902ee03b8e8481570214091818f06c2026a052c0370006029418f8e7c814f10841f640a5806e000c052831f1b25029603b80a9006e38e400186991cea0a640018a5b162624cc0d88c30814701dc0038d95002e021406080ab055a02fc03b80071d02000c00f84e31d3d021600380a3014e035403b8085014a38f4497800301761a6451740bb8006382a05cce4f14323b72051c00714ad018e0318dea813704f42be4049800e3a32013c0270aa6420a013c0710802007c75280271c7e012400f80d5023e377c20085bb0c2e008404d8bff09d210c4380848108fe037411485d28137100429281711695012600f8ca301ea3a54148838b074a03f40e481db1eae38d2013cea50042108465e802709923a52013c0d50802008421085bb0c2e125c6fb85250b8a2d2c00d8701049e08a4077401f800e007c75280070146007c013833310da12fc28c401f803e0d1c2ab804901360c9404b8fe318e63cb42628f3a8147007c1a380890aae14b4024809b064a025c7f1809d9df6335c776831118a102260038e84803f001c00f8e8d04c63a9200fc007003e155c296892d03420c9404b8fe3011221b402483bf01e1022666b8eed071606842ab809b1dc63bec0da871501e2074c0f680310ae60e7c20640678b6e0fbc07340498dee16ec024852d0aae068415d84bf10da261c089857f02ea05cc0018fdf02de17d4033408581aa3a02035c1570a5e04ca024c1e303362172013ce95004e0124752803b1d4a012481582910f462ed41228fdc80af365400b8021161a18cc0e486f917fe0e241cd8b1b017610c425a8e9880933a9425e80cd095e122400f85bb0042185c176843108fe12042e982450092365400b80571be2030c4ab8d3280af04942c88c33074e0e446994049897a033424484070e161be4065837a807b240c3d14027804e022475285bb0c2e03f401e81df049e17842e94027804e005474a801f091212bc25e80cd0716411c37a86fb0cd21b8c7c28ea5068a101c01080fd06ba0d846198431039206c4240804900ad009e00f802719721c3c6448af3087602a400b81010b562f7a013ce95003e100408f8c9b1d4a008407e81e303d201ac1338d331fb6009c0b280a314c100c601b8331013a02e41ab8fed07fa08ba00fc0e10aaa038400f83312105007e01880770aba0b3419889010342025c0da80df03a626044b8857309860e742bf80f701d2007a018c55d059a00c407485890c3a007a018c55d059a03b407181c903c607a4062895b0342025c0da80df14c60c7c12a81d303da2e6c2b980310b5e02741cf808505be0a4412186c30d8a1aa435a81b70b2e3b42062c0a503d203142ae809f0316067407940e181c23a32089c5570342039c241857280cf153436c81150a360b742c2811300ce181a089c2a90c0e0bf4180818c81c3038478d40fd81fa0082088c5890b0a0fdc5d040b1800e3a92057c1c505420a4405880c909ca3a94088816d015e05ca087c589070a182c2448fb0821b3db42b94109800e3a52083c0071cf9040e08a8451021d007e2ae81a1036a007c53140e383b603a40fd40db81c6036c00580b51a9635ac0e78d3c81b735a44c682bb02060aac0ed80db02f20a441228d4b04362ed2081c7f70576038c6a5821b1a7a138c6b540ff8342155c0c48a21178219ec00fc01f06a903c6078818a81e70bfc08640f18e2a0be410981e310b9037e2ae81a1016a06d453181d305f2037a074c19d1fbe05ca071c3250aae3f8c6b440e18b761bda01dc03d0075037e10985b90ae5036e6c581c103ae049a06cc2f3045a0852066c421004211da04fc25f013d02fe06a8e76817711f421840b583b6070c0d981c48163006c22c40a18342023a04fc26103bd025e37b81a10b76023e1258f6d075502062a6859a80e30054035c0171911018e6f680631bd201c4040806b029d02060388df900c637a46f680371be237bc24c82ab1936411c4e58d6e80e337b41318df480c737b40318def1bea01c40f38df310d20a6c7e886731a25018e4348ded1bea018c038c2631bf1018e01b8df100c60e2c64d801d09c5018e04b8d6e808f0e2c09d403386da21ac2d4402d89320422011c143094a04c2003c0070192001c038817b004600ac01f806b0046076c0e281c303da01c404f8111008e018c0168dc11baa325c60780811a1900b6011800700e2076c04f806303860714088817b05e609940158033055a07f40df802d02c209d41508bcf0b0a15ac1ca90810fd210c438090370ace14c41844063800e01c401181db03860714088804702f600cc22c800b00c607640b68173048a04a2031c007004605ec038802b007e076c01981c3038a04440bb82f304ca027c15681fd037e00b40b082750542))) (q (q (ReplayFast.packedGroup 6 0xfac010842b0076059c2db836f0af100a601485bf0dee02c2014c0350972028c4158028806b00d400987a3000e16fc23186f71d2a3a0c05f80b4806b008421586170176089c29988190052118c060840b02220a9c00f85bf00560f8c30182f5058900a6010842b0c2e0cd47f184b9040e020406040199e06395c2fd8eb0802f001c004c0170056006473c802b001230b40088361098a00a40a68d3280530424009802b066a02a40748065196638d46c7829d1f3e3a9424480ca8033005c023802900e200643d14029866a004c00b8029008e01541b980351a6602a407480a500ca0a6c00d8bdf1842300c08d805d90ca01d45da8105039207b412280b2806b0f6c14a843b0069015661a8581003204fc0e4807110ca38fa023c029002e3a5419a8047087602a4038863304e21b5c3358c3519760d7400d858103620e2c022c04503922c82023c0171d2a005c19a80a900e2005c1388ea5197616f406e80c68053005c19a801106c2194c37f86e50dae10ec0148e9504e201540548cba806b028c75340298022005c32986ef005234cc21b86330d220d8436b843b1d4a032416085bd00ee32ec71f807b02360a6403f402986e6004400b80010cc6193c35c836101d20a6c5da81bb0ef209140e481ed02e6063c014809107661b9a00bc013006e2884531801701b6008c03980351782113c22480d700ce03ea01ac01701b600d40098bc104aa298c0f6831f003a002c0d08557005601740578f7d013e16f40b98245047e1b2436286b51dae011c65782bb039e11ca02ec013002e036c01a803705762884531802300e6018c0a5843300b901ce0d082bb1782288429c853b06e22e6c2f1809f04e9017604d84c700f616f4307843900ba11f45cd4063815a025429c8531013500d60098bc104c20c7c00e82bb144200ac0a282b5018a12a403180c3015a00d42438b9a80c700dc183806700f1005e0098bc104c20c7c00581a114c6155c0158073042603fc118822b0b7a039c2b9817306ba173435980848027004c296801701c6004a00bc013002e023403181a101c203bc164808e81df00ac76486330df200ac1c58b1b1da503860098433002e0aec2ab808d00c60da47978c77071613140368f3e811b004c0468557051a0da41448f40811b004c079802b0b7a3b5a031c0630056332a031c64f0d72004c0d08bc104aa298c0f681b90392017e0ac8172807f034467240238402082c07c4017802e10cc0094009866a006c00440178056017c01b8f1f01a2004e0038013005639ea009c0ef00c6005c009806900460b047524023997a03840468e41053621dc6998015176a3a9412280cb007e12c4011408d9c7e0054432808d0c8e138c0e482450cca006c0b98c351b36063c1a740ef8192004e0098007002f00dc7464013802e001c009802b01de240c61640138056005c0778007185a006c74a8cb301ea3a9c00986530dfe135c5698e348027005c0158007002503d6003802b002e32cc07a80138026363a07ac0070056005c74a80bf1f2239e200bc0071d4a3a5407785bd08c6005c06f8c35120632ec06384890036138c01d8ea6802f005400b87a312063222077c1090162118c00380110b7a037c750406380c603bc084806301de00ac6ff80d108663882079c5571ef903be079828901dd03ce05780ef01e6034471840f380563812077c0071bed03b600d80a481d33a54070c0af1d4d018e015806301c2380c2318e0481c3018c07480e1039e03b42198e2c81db118c1f88e3080c703a4138806281d30384071c2bb0f450386003886900c63a9423182711be503460d081c7039d018e01b802b1bfa001c03180e10342071c06840e1800e018c01b802b1bfa073c068c4331c3502d601b81068057001c015405384be098407c402b816a00aa001c55d1fda40bc00183d0809304bc72d402b80563a940248ea7055605f2024c04900161a62024c0490056117474a40499d3a00dc0248ea51ece1e8c19a85bd0aa200ac74a805301a234ca06fc3a50b221bf421d80dd891201ea001c00305c10366001810281ab000c0a040d380060b7a02ac00300a9034600182b88197000c13940c58006045a060c00301a102fe00182048033000c00c40bb80060bba056c00301590176001805c815f000c11140ab80061b6204ac003012902a60018900814b000c29240a380062eb204dc0030e610216001841a80f7000c20f40098006002201fc0030b7a10ac2ea8479083500ae05a803f00563a9201fc03f016a3a7201fc0b5007d01060ce8557021900fe74282ab00f610040ed8041196e364c752803f1d4e02bc0438e3880f7000c155833320461e8c03d8389197a30dc6cd908906c2108c1dc407b870a122465e83391b3501de5018d9680df007c07a406d86e6193c4e686b9073e00cc222810b09de034a018c39f006101a62a9834280830104034800306e60cc4480803700de3a92034c6731d2901060ed8d33055601a40368e950022194c38886ff00f601dc378808507160de402084ed1d450216644820f197d01ee24d80c71162322203bce95006e328c06383791a5638fc39e8ea480db01a40e181e7038a0364148801102e609145da8e8480d301a474a800300f630da034cd3306e600dc0678ea509da03f461a8c3918060ea44f3404fa0f23df2001c0d5000e000a023c2990379) (ReplayFast.packedGroup 6 0x3bf404f800e800f0044004800d05761e8c1b083370c9e194c36486ff009a001c6268c5d1fae2f446354007857600341b087a318a6004432786c901063f5c6378c77064a2bda002c00b1e01000e00480010032004c0028003063e00740058cd28007002415d87a3000a002c0258ef5059a3be400a801b1dd2000c1c5840f1ca5001600280da800700ac19880a9003e298c0038002800b00ac00b83310152007c15d801514c6001c00d800385f219ec00280d30a2e000a00dca63006a11ec17140178576005c00580110aba1e8c6c2864f0ca636dc35c8409059a36c46dd81e7204e36d200bc00b002a00240158a6303da068409182bb0f46416400b802d0392012407e809701e10056015855d0342298c17c801480332f040004017950e0042009c0011782005c0098a630046094415d852d048a0d6c2fa82d501d6004453181ed034209543d183ff003600640108e568033002400c84710de636da00dca6303da32b466b8019949e004200bc0130342298c0b9820b03bd004e15d8bc1033a09fc0b981c90f46278c008400b863e002c0228010801f27b42da8112800f00ac17381a114c62f04179832f00320aba002c0d300d60362000c0010012003c0038ea5002600146ca8011000e3a5400b801b003e0f7c6c0401b800e3a547538499003600740638c888037138c0084017800e3642002c0071d2a001400f8263001a005c00d805b1c6d006e008801f07be390200bc011001201bc1488007003e3a5471e8e8110ca015c0e480fc800b00240038ea720b63a0400880090056001c00b8cb907160a6c0958e3d20be273406384e30ef201641cf8489000a01b404c85fe802f00440048007003a138c7404013801200440038ea5001e3a544818581180207241228013002e3a9c4008e8109f232d200bc009002216040e48b1100dd004e0088c01048a001c2c081c91b2203941368ea7003e3602007c03d0051000600b80c9005200040038d9a8003000400881e70192001c33980cf1a66006c012829b196a30bc0078012804b00443398d3303ce3f44750401b8012004474082951d31000600680071d0a002400880c9000e0a6c0008d3301da006c619836109c62c345da87790dce072412281ed073e05cc045802f0705006e008800701920004699829b0022108c08f8b0d20b237dc0e48489093a39040a280ab021d0006008829b000e193c17484e30d921d940008b0d0ef2091412482470036090c2f7867f039208641728173031e009408f84230c2a1b52012c009197230cc04983ce802f00240088333000e3a9475380170aa6032400f8029004a00c400680271d3232e471e8e810532046c25b8011053203b402e4031800e3a941318ea6804b16ec01283ad00190096004800701920ccc0138d94802300ac0128011063d00567be896b03ce084c2dc81e300c1004601280110aae001403e40118aae00dc5e081a1003a006c00a8011001a00c46228dab1d92108c2088e07013e00e40b985b9009d00c600a8edb09ba332a008c55714c607b400e801b001600540088423180a322c6d6803120ca368a008ca6303da155c00e801b002a00ec0088c3b1d6a330401884f11d5500ee00a8c05191636b401884f11b4500c64b582a3063a036a008c01d002a3b6c66580871c9600c47648043002100c62ab801d19962f0453182f904aa006c005838b0076005405e803080770684073804106ba077c1a281730dca09141d8403183da16bc11885b5042600540288ed51c9a00c432b40378012170437b4025800e39ea00ac0091d9d00460f3855d036a298c0d182f912d6084a006c037001a333c0038cb7004a338401f8009006e00346678cdf0022337401283df003e32a2006c009008e0054003800d1d4a00ec7538007001a004474a801509f2364a01dc00700223a54012801f07be38e2006c2bb001900560048f11002a00240038e87004a155c1928fe3039e3c52006c05300760034022802480a70024023c0111dbe3b741c580471dce13e46d740478012004476f801f014e02e201dcc49004a005462b8557064a073c7f18c5a806f001c2968e8c804b00ac75e800900563ae4012800900563ae40038e7500223adc2ab81a1064a3f8c0918ec109e2330a008c02b1d7e0044772400f801e07dc82c89d7040500461b98037000e004401d8c5b01a230c2008c0111d1a01162ab81a11782062412a8044807700ec745855703422f04052818904aa002c022c1ed004100ee0048bd10192007c0668b4b1b2632dc0bf8e38806f0aec00380ed1d2900d60d08f6d049500864e8864f048a1ae47a88172803307a40b9401786663f8a009c0071d0500260038013006e00247464013806e002400982891dc5004e18f800b002606845e08255013e017a004c019002e05ec01080088053001c03840178032001c7528463002d008616480a080330064010802901423bea014c01900420b2477e4021800e01a4741401981120aec01a80c90052008400c80db0512314411b8cd680330a243d1802b14c607b406a8018806b00d47774039813e09d402940358a5a00d466b82bb0b7a1e8c06f4035874a163400a82fb07160d744cf866d006a067c01c801b008900d6144809c805300ac0038e731d6216f416482bb0342155c7be8eaf1876048c755836105f63302010c029000e10cc0d88c011d4a)) (q (ReplayFast.packedGroup 1 0x1406d800900220954003800d05761e8c327814d016e1b9c35c839f001e002c7748ef3034200cc12585c31405003e00682bb0f461d6400582bb1c22) (ReplayFast.packedGroup 0 0x400980190006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25336 : (runProg 6 (evenMask 217) (s25336,get4 s25336 0) p25336).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 60] [63] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 60] [63] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6531 := (m.poolC false [24, 60] [63] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h59 h67 h69 h74 h82 h89 h98 h116 h117 h118 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s25336 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z4751,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1180,Z5652,Z1180,Z1180⟩,⟨Z2083,(R Z6749 u74 74),Z2083,Z2083⟩,⟨(R Z3152 u117 117),Z7336,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4957,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1444 96),Z6002,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2281 112),(R (R Z6899 u59 59) u123 123),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3415,(R Z7581 u89 89),Z3415,Z3415⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5137,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1607 96),(R Z6231 u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2407 48),(R (R Z7036 u59 59) u123 123),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3672,(R (R (R (R Z7730 u58 58) u59 59) u89 89) u123 123),Z3672,Z3672⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5303,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1919 u69 69),(R Z6532 u89 89),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u118 Z2780 118),(R Z7189 u74 74),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3885⟩⟩,⟨⟨⟨Z158,Z4795,Z158,Z158⟩,⟨(R u32 Z1215 32),Z5707,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2136,Z6780,Z2136,Z2136⟩,⟨Z3207,Z7376,Z3207,Z3207⟩⟩,⟨⟨Z404,Z5017,Z404,Z404⟩,⟨Z1500,Z6073,Z1500,Z1500⟩,⟨Z2318,Z6931,Z2318,Z2318⟩,⟨Z3467,(R (R Z7628 u59 59) u123 123),Z3467,Z3467⟩⟩,⟨⟨Z679,Z5168,Z679,Z679⟩,⟨(R u96 Z1651 96),Z6320,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2457 48),(R (R Z7066 u59 59) u123 123),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3719,Z7799,Z3719,Z3719⟩⟩,⟨⟨(R u116 (R u82 Z1019 82) 116),Z5368,(R u116 (R u82 Z1019 82) 116),(R u116 (R u82 Z1019 82) 116)⟩,⟨Z1978,Z6616,Z1978,Z1978⟩,⟨Z2831,(R Z7229 u74 74),Z2831,Z2831⟩,Z4152⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4862,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5770,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2204,Z6825,Z2204,Z2204⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7421 u59 59) u123 123),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z512,Z5064,Z512,Z512⟩,⟨(R u32 Z1531 32),Z6118,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2342,(R Z6971 u89 89),Z2342,Z2342⟩,⟨Z3533,Z7659,Z3533,Z3533⟩⟩,⟨⟨Z748,Z5201,Z748,Z748⟩,⟨(R u50 (R u34 Z1731 34) 50),Z6422,(R u50 (R u34 Z1731 34) 50),(R u50 (R u34 Z1731 34) 50)⟩,⟨(R u112 Z2481 112),(R Z7119 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3825,(R (R (R Z7852 u58 58) u59 59) u123 123),Z3825,Z3825⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5407,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z2018,Z6652,Z2018,Z2018⟩,⟨(R (R Z2942 u89 89) u123 123),(R (R (R Z7263 u59 59) u74 74) u123 123),(R (R Z2942 u89 89) u123 123),(R (R Z2942 u89 89) u123 123)⟩,Z4492⟩⟩,⟨⟨⟨Z288,Z4914,Z288,Z288⟩,⟨Z1403,Z5861,Z1403,Z1403⟩,⟨(R u48 Z2243 48),(R Z6860 u58 58),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3341,(R (R Z7459 u59 59) u123 123),Z3341,Z3341⟩⟩,⟨⟨(R Z564 u67 67),Z5097,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1575 32),(R Z6182 u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2375 112),(R Z7006 u58 58),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3620,(R Z7701 u89 89),Z3620,Z3620⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5250,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u34 Z1822 34),Z6480,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u116 Z2661 116),(R (R Z7156 u59 59) u123 123),(R u116 Z2661 116),(R u116 Z2661 116)⟩,Z3869⟩,⟨⟨(R u82 Z1133 82),Z5549,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u48 Z2041 48),Z6719,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u116 Z3093 116),Z7295,(R u116 Z3093 116),(R u116 Z3093 116)⟩,Z4652⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z4761,(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨Z1190,Z5666,Z1190,Z1190⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6755 u74 74),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z3156 u117 117),Z7342,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4992,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1451 96),(R (R Z6022 u59 59) u123 123),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2295,(R Z6904 u74 74),Z2295,Z2295⟩,⟨Z3433,Z7601,Z3433,Z3433⟩⟩,⟨⟨Z654,Z5143,Z654,Z654⟩,⟨(R u32 Z1638 32),Z6246,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2411 48),(R Z7049 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3699,Z7772,Z3699,Z3699⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5308,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1924,Z6586,Z1924,Z1924⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R Z7195 u74 74),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,Z3984⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4817,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u32 Z1221 32),Z5727,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2159 u58 58),(R (R Z6791 u59 59) u123 123),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R Z3236 u59 59),Z7382,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨(R u65 Z450 65),Z5043,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1508,Z6086,Z1508,Z1508⟩,⟨Z2328,Z6937,Z2328,Z2328⟩,⟨Z3506,(R Z7634 u89 89),Z3506,Z3506⟩⟩,⟨⟨Z697,Z5179,Z697,Z697⟩,⟨(R u96 Z1655 96),(R Z6338 u58 58),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2466 48),Z7078,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3756,(R (R Z7813 u59 59) u123 123),Z3756,Z3756⟩⟩,⟨⟨(R u82 Z1027 82),Z5380,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1993,(R (R Z6624 u59 59) u123 123),Z1993,Z1993⟩,⟨(R Z2836 u117 117),(R (R Z7235 u58 58) u74 74),(R Z2836 u117 117),(R Z2836 u117 117)⟩,Z4192⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4868,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1313,Z5785,Z1313,Z1313⟩,⟨Z2219,(R Z6830 u89 89),Z2219,Z2219⟩,⟨Z3320,(R Z7431 u58 58),Z3320,Z3320⟩⟩,⟨⟨Z531,Z5068,Z531,Z531⟩,⟨(R u32 Z1535 32),(R Z6126 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2346,(R Z6979 u58 58),Z2346,Z2346⟩,⟨Z3560,(R (R Z7665 u59 59) u123 123),Z3560,Z3560⟩⟩,⟨⟨Z765,Z5206,Z765,Z765⟩,⟨Z1770,(R (R Z6442 u59 59) u123 123),Z1770,Z1770⟩,⟨(R u112 Z2485 112),(R (R Z7125 u58 58) u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3829⟩,⟨⟨Z1095,Z5422,Z1095,Z1095⟩,⟨Z2022,(R (R (R Z6701 u58 58) u59 59) u123 123),Z2022,Z2022⟩,⟨Z2984,(R (R (R Z7270 u59 59) u74 74) u123 123),Z2984,Z2984⟩,Z4520⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4920,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1410 u89 89) u123 123),Z5871,(R (R Z1410 u89 89) u123 123),(R (R Z1410 u89 89) u123 123)⟩,⟨(R u48 Z2253 48),(R (R Z6867 u59 59) u123 123),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3372,Z7473,Z3372,Z3372⟩⟩,⟨⟨Z590,Z5108,Z590,Z590⟩,⟨(R u32 Z1579 32),(R Z6198 u74 74),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2385 112),Z7012,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3645,(R Z7705 u89 89),Z3645,Z3645⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5263,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u116 Z1850 116),(R (R Z6486 u59 59) u123 123),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2671 116),(R (R (R Z7170 u58 58) u59 59) u123 123),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3873⟩,⟨⟨(R u118 (R u82 Z1139 82) 118),Z5564,(R u118 (R u82 Z1139 82) 118),(R u118 (R u82 Z1139 82) 118)⟩,⟨(R u48 Z2048 48),Z6724,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3109,Z7320,Z3109,Z3109⟩,Z4720⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4768,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1196,Z5689,Z1196,Z1196⟩,⟨Z2121,(R Z6763 u74 74),Z2121,Z2121⟩,⟨(R Z3181 u58 58),(R (R (R Z7351 u59 59) u89 89) u123 123),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z353,Z5001,Z353,Z353⟩,⟨Z1466,(R Z6036 u74 74),Z1466,Z1466⟩,⟨Z2303,(R Z6909 u74 74),Z2303,Z2303⟩,⟨Z3445,Z7605,Z3445,Z3445⟩⟩,⟨⟨(R Z666 u69 69),Z5147,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1643 96),(R (R Z6288 u59 59) u123 123),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2431 112),Z7053,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3706,(R Z7779 u58 58),Z3706,Z3706⟩⟩,⟨⟨Z995,Z5330,Z995,Z995⟩,⟨(R Z1948 u54 54),(R (R Z6595 u59 59) u123 123),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2796,(R (R Z7216 u74 74) u89 89),Z2796,Z2796⟩,Z4024⟩⟩,⟨⟨⟨Z180,Z4824,Z180,Z180⟩,⟨(R u96 Z1236 96),Z5743,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2184 u74 74) u98 98),Z6809,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨(R Z3262 u123 123),(R Z7396 u58 58),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z472,Z5053,Z472,Z472⟩,⟨(R Z1515 u89 89),(R (R Z6096 u59 59) u123 123),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2332,Z6945,Z2332,Z2332⟩,⟨Z3515,(R (R Z7640 u58 58) u89 89),Z3515,Z3515⟩⟩,⟨⟨Z721,Z5185,Z721,Z721⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6346,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2473 112),Z7100,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3761,(R Z7827 u58 58),Z3761,Z3761⟩⟩,⟨⟨(R u116 (R u82 Z1031 82) 116),Z5395,(R u116 (R u82 Z1031 82) 116),(R u116 (R u82 Z1031 82) 116)⟩,⟨Z2002,(R Z6642 u58 58),Z2002,Z2002⟩,⟨(R Z2865 u52 52),(R (R Z7240 u74 74) u89 89),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z4276⟩⟩,⟨⟨⟨Z263,Z4892,Z263,Z263⟩,⟨(R u82 Z1351 82),Z5819,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2230,(R (R Z6836 u58 58) u89 89),Z2230,Z2230⟩,⟨Z3326,(R Z7436 u89 89),Z3326,Z3326⟩⟩,⟨⟨Z545,Z5072,Z545,Z545⟩,⟨(R u96 Z1549 96),Z6154,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2351 48),(R Z6984 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3579,(R Z7682 u58 58),Z3579,Z3579⟩⟩,⟨⟨Z772,Z5223,Z772,Z772⟩,⟨Z1796,(R Z6450 u89 89),Z1796,Z1796⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),(R (R Z7143 u59 59) u123 123),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117)⟩,Z3854⟩,⟨⟨(R (R Z1121 u18 18) u54 54),Z5524,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨Z2027,(R Z6708 u58 58),Z2027,Z2027⟩,⟨(R Z2993 u114 114),(R Z7277 u74 74),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4548⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4928,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1419 32),(R Z5962 u74 74),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2260 48),Z6880,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3385,(R (R Z7488 u59 59) u123 123),Z3385,Z3385⟩⟩,⟨⟨Z618,Z5116,Z618,Z618⟩,⟨(R u96 Z1599 96),(R Z6207 u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2389 112),Z7018,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3658,(R Z7711 u89 89),Z3658,Z3658⟩⟩,⟨⟨(R u82 Z926 82),Z5267,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R Z1866 u98 98),(R Z6502 u89 89),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u116 (R Z2675 u114 114) 116),(R Z7176 u74 74),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,Z3877⟩,⟨⟨Z1159,Z5570,Z1159,Z1159⟩,⟨(R u112 Z2064 112),Z6736,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7325,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4775,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1203 32),Z5700,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2131,Z6771,Z2131,Z2131⟩,⟨Z3190,(R (R Z7368 u59 59) u123 123),Z3190,Z3190⟩⟩,⟨⟨Z378,Z5007,Z378,Z378⟩,⟨Z1483,Z6054,Z1483,Z1483⟩,⟨Z2312,(R Z6916 u74 74),Z2312,Z2312⟩,⟨Z3452,Z7614,Z3452,Z3452⟩⟩,⟨⟨Z671,Z5159,Z671,Z671⟩,⟨(R u96 Z1647 96),(R Z6306 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2435 112),Z7059,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3712,Z7793,Z3712,Z3712⟩⟩,⟨⟨(R (R Z1015 u18 18) u52 52),Z5356,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨(R u118 Z1966 118),Z6599,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7224 u58 58) u74 74),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z4084⟩⟩,⟨⟨⟨Z184,Z4854,Z184,Z184⟩,⟨(R u96 Z1244 96),Z5749,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2188 u74 74) u98 98),Z6817,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7414,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z480 u9 9),Z5058,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u32 Z1520 32),(R Z6104 u74 74),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2338,Z6964,Z2338,Z2338⟩,⟨Z3524,Z7653,Z3524,Z3524⟩⟩,⟨⟨Z737,Z5192,Z737,Z737⟩,⟨(R u50 (R u34 Z1726 34) 50),(R Z6406 u89 89),(R u50 (R u34 Z1726 34) 50),(R u50 (R u34 Z1726 34) 50)⟩,⟨(R u112 Z2477 112),Z7109,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3820,(R (R Z7832 u59 59) u123 123),Z3820,Z3820⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5401,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z2010,(R (R Z6648 u59 59) u123 123),Z2010,Z2010⟩,⟨(R u118 (R u116 Z2879 116) 118),(R (R (R (R Z7246 u59 59) u74 74) u89 89) u123 123),(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩,Z4400⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4904,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1371,Z5848,Z1371,Z1371⟩,⟨(R Z2238 u123 123),(R (R Z6854 u59 59) u123 123),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3333,(R (R (R Z7442 u59 59) u89 89) u123 123),Z3333,Z3333⟩⟩,⟨⟨(R Z559 u67 67),Z5083,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1559 96),(R (R Z6164 u59 59) u123 123),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2361 48),(R (R (R Z6990 u59 59) u89 89) u123 123),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3616,(R Z7686 u58 58),Z3616,Z3616⟩⟩,⟨⟨Z777,Z5240,Z777,Z777⟩,⟨(R Z1815 u67 67),Z6464,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u113 Z2613 113),(R (R Z7150 u59 59) u123 123),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3862⟩,⟨⟨(R u82 Z1127 82),Z5540,(R u82 Z1127 82),(R u82 Z1127 82)⟩,⟨(R u48 Z2032 48),(R Z6714 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2998 u114 114),(R (R (R (R Z7290 u58 58) u59 59) u74 74) u123 123),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4584⟩⟩,⟨⟨⟨Z310,Z4935,Z310,Z310⟩,⟨(R u32 Z1430 32),Z5978,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2274 112),Z6889,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3395,Z7574,Z3395,Z3395⟩⟩,⟨⟨Z634,Z5130,Z634,Z634⟩,⟨(R u96 Z1603 96),(R (R (R Z6226 u59 59) u74 74) u123 123),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2403 48),(R (R Z7032 u59 59) u123 123),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3665,(R Z7717 u89 89),Z3665,Z3665⟩⟩,⟨⟨(R (R u82 (R Z934 u81 81) 82) u114 114),Z5275,(R (R u82 (R Z934 u81 81) 82) u114 114),(R (R u82 (R Z934 u81 81) 82) u114 114)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z6526 u59 59) u89 89) u123 123),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z7184 u74 74),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z3881⟩,⟨⟨Z1167,Z5582,Z1167,Z1167⟩,⟨(R u112 Z2071 112),(R Z6745 u58 58),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3137,Z7331,Z3137,Z3137⟩,Z4743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4754,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1185,Z5658,Z1185,Z1185⟩,⟨Z2084,(R Z6751 u74 74),Z2084,Z2084⟩,⟨(R Z3153 u117 117),Z7339,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4971,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1445 96),Z6014,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2285 112),Z6900,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3417,(R Z7584 u89 89),Z3417,Z3417⟩⟩,⟨⟨Z645,Z5139,Z645,Z645⟩,⟨(R u96 Z1608 96),Z6236,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2408 48),(R Z7040 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3680,(R (R Z7731 u58 58) u89 89),Z3680,Z3680⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5304,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6570,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R Z7190 u74 74),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,Z3886⟩⟩,⟨⟨⟨Z159,Z4799,Z159,Z159⟩,⟨(R u32 Z1216 32),Z5710,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u34 Z2145 34),Z6781,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3211,Z7379,Z3211,Z3211⟩⟩,⟨⟨Z405,Z5019,Z405,Z405⟩,⟨Z1502,Z6074,Z1502,Z1502⟩,⟨Z2319,Z6933,Z2319,Z2319⟩,⟨Z3500,Z7629,Z3500,Z3500⟩⟩,⟨⟨Z680,Z5173,Z680,Z680⟩,⟨(R u96 Z1652 96),Z6322,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2460 48),Z7069,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3721,(R Z7800 u58 58),Z3721,Z3721⟩⟩,⟨⟨(R u116 Z1022 116),Z5374,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1988,(R Z6618 u58 58),Z1988,Z1988⟩,⟨Z2832,(R Z7230 u74 74),Z2832,Z2832⟩,Z4156⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4863,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5772,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2212 u59 59),(R Z6826 u58 58),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7422,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z518,Z5065,Z518,Z518⟩,⟨(R u32 Z1532 32),Z6120,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2343,Z6973,Z2343,Z2343⟩,⟨Z3555,Z7660,Z3555,Z3555⟩⟩,⟨⟨Z749,Z5202,Z749,Z749⟩,⟨(R u50 (R u34 Z1732 34) 50),Z6434,(R u50 (R u34 Z1732 34) 50),(R u50 (R u34 Z1732 34) 50)⟩,⟨(R u112 Z2482 112),(R Z7120 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3826⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z5413,(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨Z2019,(R (R Z6694 u59 59) u123 123),Z2019,Z2019⟩,⟨Z2973,(R Z7264 u74 74),Z2973,Z2973⟩,Z4508⟩⟩,⟨⟨⟨Z289,Z4915,Z289,Z289⟩,⟨(R Z1407 u89 89),Z5862,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u48 Z2247 48),(R (R Z6861 u59 59) u123 123),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3351,Z7460,Z3351,Z3351⟩⟩,⟨⟨Z565,Z5100,Z565,Z565⟩,⟨(R u32 Z1576 32),(R Z6186 u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2376 112),(R (R Z7007 u59 59) u123 123),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3632,(R (R Z7702 u58 58) u89 89),Z3632,Z3632⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5256,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u34 Z1831 34),(R Z6482 u58 58),(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u116 Z2662 116),Z7157,(R u116 Z2662 116),(R u116 Z2662 116)⟩,Z3870⟩,⟨⟨(R u118 (R u82 Z1134 82) 118),Z5560,(R u118 (R u82 Z1134 82) 118),(R u118 (R u82 Z1134 82) 118)⟩,⟨(R u48 Z2044 48),(R Z6720 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3101 u123 123),(R Z7296 u89 89),(R Z3101 u123 123),(R Z3101 u123 123)⟩,Z4668⟩⟩⟩,⟨⟨⟨⟨Z35,Z4763,Z35,Z35⟩,⟨Z1191,Z5671,Z1191,Z1191⟩,⟨Z2110,(R Z6756 u74 74),Z2110,Z2110⟩,⟨Z3158,(R Z7345 u89 89),Z3158,Z3158⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4994,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1452 96),Z6026,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2300,(R Z6905 u74 74),Z2300,Z2300⟩,⟨Z3434,(R Z7602 u58 58),Z3434,Z3434⟩⟩,⟨⟨Z660,Z5144,Z660,Z660⟩,⟨(R u32 Z1639 32),(R Z6252 u89 89),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2428 112),(R (R Z7050 u58 58) u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3701,(R Z7773 u58 58),Z3701,Z3701⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5309,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u34 Z1931 34),Z6588,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u118 (R Z2786 u114 114) 118),(R (R (R Z7200 u59 59) u74 74) u123 123),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,Z3988⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4818,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u96 Z1229 96),Z5730,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2165,Z6792,Z2165,Z2165⟩,⟨Z3253,(R (R Z7393 u59 59) u123 123),Z3253,Z3253⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5045,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1512,(R Z6090 u58 58),Z1512,Z1512⟩,⟨Z2329,Z6942,Z2329,Z2329⟩,⟨Z3510,(R Z7635 u89 89),Z3510,Z3510⟩⟩,⟨⟨Z707,Z5182,Z707,Z707⟩,⟨(R u96 Z1656 96),(R Z6340 u58 58),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2469 48),(R (R Z7080 u59 59) u123 123),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3758,Z7814,Z3758,Z3758⟩⟩,⟨⟨(R u116 (R u82 Z1028 82) 116),Z5390,(R u116 (R u82 Z1028 82) 116),(R u116 (R u82 Z1028 82) 116)⟩,⟨Z1996,Z6627,Z1996,Z1996⟩,⟨(R Z2837 u117 117),(R (R (R Z7236 u59 59) u74 74) u123 123),(R Z2837 u117 117),(R Z2837 u117 117)⟩,Z4224⟩⟩,⟨⟨⟨Z247,Z4881,Z247,Z247⟩,⟨(R Z1330 u58 58),Z5788,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨Z2224,(R Z6831 u89 89),Z2224,Z2224⟩,⟨Z3321,(R (R Z7432 u59 59) u123 123),Z3321,Z3321⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5069,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1546 96),Z6134,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2347,(R (R Z6980 u59 59) u123 123),Z2347,Z2347⟩,⟨Z3561,Z7666,Z3561,Z3561⟩⟩,⟨⟨Z768,Z5211,Z768,Z768⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6444 u59 59) u123 123),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2487 112),(R (R (R Z7126 u59 59) u89 89) u123 123),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3830⟩,⟨⟨Z1098,Z5459,Z1098,Z1098⟩,⟨Z2024,(R (R (R Z6702 u58 58) u59 59) u123 123),Z2024,Z2024⟩,⟨Z2985,(R Z7271 u74 74),Z2985,Z2985⟩,Z4524⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4923,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1411 u123 123),Z5872,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u48 Z2254 48),Z6868,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3375,(R Z7483 u58 58),Z3375,Z3375⟩⟩,⟨⟨Z591,Z5111,Z591,Z591⟩,⟨(R u32 Z1580 32),(R Z6202 u74 74),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2386 112),(R Z7013 u58 58),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3647,(R Z7708 u89 89),Z3647,Z3647⟩⟩,⟨⟨(R u82 Z920 82),Z5264,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u116 Z1852 116),(R (R Z6488 u59 59) u123 123),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2672 116),(R (R Z7172 u59 59) u123 123),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3874⟩,⟨⟨(R u118 (R u82 Z1140 82) 118),Z5565,(R u118 (R u82 Z1140 82) 118),(R u118 (R u82 Z1140 82) 118)⟩,⟨(R u48 Z2050 48),Z6727,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3115,(R Z7321 u89 89),Z3115,Z3115⟩,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4769,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1198,Z5691,Z1198,Z1198⟩,⟨Z2122,Z6766,Z2122,Z2122⟩,⟨(R Z3182 u54 54),(R Z7352 u89 89),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z354,Z5003,Z354,Z354⟩,⟨Z1471,Z6038,Z1471,Z1471⟩,⟨Z2305,(R Z6910 u74 74),Z2305,Z2305⟩,⟨Z3446,(R Z7609 u58 58),Z3446,Z3446⟩⟩,⟨⟨(R Z668 u69 69),Z5153,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1644 96),Z6300,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2432 112),Z7055,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3707,(R (R Z7780 u59 59) u123 123),Z3707,Z3707⟩⟩,⟨⟨Z997,Z5333,Z997,Z997⟩,⟨(R u118 Z1953 118),(R (R Z6596 u59 59) u123 123),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2797,(R Z7218 u74 74),Z2797,Z2797⟩,Z4028⟩⟩,⟨⟨⟨Z181,Z4839,Z181,Z181⟩,⟨(R u96 Z1238 96),Z5744,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2185 u74 74),Z6811,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3264,(R (R Z7397 u59 59) u123 123),Z3264,Z3264⟩⟩,⟨⟨Z473,Z5055,Z473,Z473⟩,⟨Z1516,Z6098,Z1516,Z1516⟩,⟨Z2333,Z6959,Z2333,Z2333⟩,⟨Z3519,(R (R (R Z7641 u59 59) u89 89) u123 123),Z3519,Z3519⟩⟩,⟨⟨(R Z723 u74 74),Z5186,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6348,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2474 112),(R (R Z7105 u59 59) u123 123),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3762,(R (R Z7828 u59 59) u123 123),Z3762,Z3762⟩⟩,⟨⟨Z1042,Z5396,Z1042,Z1042⟩,⟨Z2004,(R Z6643 u58 58),Z2004,Z2004⟩,⟨(R (R Z2866 u52 52) u54 54),(R (R Z7241 u74 74) u89 89),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩,Z4288⟩⟩,⟨⟨⟨Z267,Z4899,Z267,Z267⟩,⟨(R (R Z1356 u74 74) u89 89),Z5831,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2233,(R (R (R Z6837 u59 59) u89 89) u123 123),Z2233,Z2233⟩,⟨Z3327,(R Z7437 u89 89),Z3327,Z3327⟩⟩,⟨⟨Z548,Z5077,Z548,Z548⟩,⟨(R u96 Z1556 96),Z6156,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2352 48),(R Z6985 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3613,(R (R Z7683 u59 59) u123 123),Z3613,Z3613⟩⟩,⟨⟨Z773,Z5225,Z773,Z773⟩,⟨Z1812,(R Z6452 u89 89),Z1812,Z1812⟩,⟨(R u116 (R u113 Z2602 113) 116),Z7144,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,Z3859⟩,⟨⟨(R u82 Z1122 82),Z5534,(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨Z2028,(R (R Z6710 u59 59) u123 123),Z2028,Z2028⟩,⟨(R Z2994 u114 114),(R (R Z7287 u58 58) u74 74),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4560⟩⟩,⟨⟨⟨Z300,Z4929,Z300,Z300⟩,⟨(R u32 Z1420 32),(R Z5964 u74 74),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2261 48),(R (R (R Z6881 u58 58) u59 59) u123 123),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3388,(R Z7567 u89 89),Z3388,Z3388⟩⟩,⟨⟨Z621,Z5120,Z621,Z621⟩,⟨(R u96 Z1600 96),(R Z6208 u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2390 112),(R (R Z7020 u59 59) u123 123),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3660,(R Z7714 u89 89),Z3660,Z3660⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z5269,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z1871,(R Z6506 u89 89),Z1871,Z1871⟩,⟨(R u116 (R Z2676 u114 114) 116),(R (R Z7177 u74 74) u89 89),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,Z3878⟩,⟨⟨Z1160,Z5571,Z1160,Z1160⟩,⟨(R u112 Z2065 112),(R Z6737 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7328,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4739⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4779,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u32 Z1206 32),Z5703,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2133,Z6772,Z2133,Z2133⟩,⟨(R u118 Z3192 118),Z7369,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z379,Z5011,Z379,Z379⟩,⟨Z1484,(R Z6058 u89 89),Z1484,Z1484⟩,⟨Z2313,Z6919,Z2313,Z2313⟩,⟨Z3456,(R Z7615 u58 58),Z3456,Z3456⟩⟩,⟨⟨Z676,Z5160,Z676,Z676⟩,⟨(R u96 Z1648 96),(R Z6308 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2436 112),Z7060,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3713,(R (R (R Z7794 u58 58) u59 59) u123 123),Z3713,Z3713⟩⟩,⟨⟨(R u82 Z1016 82),Z5359,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u118 Z1970 118),Z6600,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2818,(R (R (R Z7225 u59 59) u74 74) u123 123),Z2818,Z2818⟩,Z4100⟩⟩,⟨⟨⟨Z185,Z4858,Z185,Z185⟩,⟨(R u96 Z1247 96),Z5752,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2189,(R Z6818 u89 89),Z2189,Z2189⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7415,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z481 u9 9),Z5060,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u32 Z1521 32),Z6106,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2339,Z6967,Z2339,Z2339⟩,⟨Z3525,Z7656,Z3525,Z3525⟩⟩,⟨⟨Z739,Z5194,Z739,Z739⟩,⟨(R u50 (R u34 Z1728 34) 50),Z6414,(R u50 (R u34 Z1728 34) 50),(R u50 (R u34 Z1728 34) 50)⟩,⟨(R u112 Z2478 112),Z7111,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3821,(R (R (R Z7849 u58 58) u59 59) u123 123),Z3821,Z3821⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5402,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z2014,Z6649,Z2014,Z2014⟩,⟨(R u113 Z2924 113),(R (R Z7247 u74 74) u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4416⟩⟩,⟨⟨⟨Z284,Z4909,Z284,Z284⟩,⟨Z1374,Z5852,Z1374,Z1374⟩,⟨(R Z2239 u123 123),Z6855,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3335,(R Z7443 u89 89),Z3335,Z3335⟩⟩,⟨⟨(R Z560 u67 67),Z5086,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1560 96),Z6166,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2362 48),(R Z6991 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3617,(R (R Z7687 u59 59) u123 123),Z3617,Z3617⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5242,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1817 u67 67),Z6466,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u113 Z2614 113),Z7151,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3863⟩,⟨⟨(R u118 (R u82 Z1128 82) 118),Z5541,(R u118 (R u82 Z1128 82) 118),(R u118 (R u82 Z1128 82) 118)⟩,⟨(R u48 Z2035 48),Z6715,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z3077 u52 52) u59 59),(R (R Z7291 u58 58) u74 74),(R (R Z3077 u52 52) u59 59),(R (R Z3077 u52 52) u59 59)⟩,Z4600⟩⟩,⟨⟨⟨Z320,Z4936,Z320,Z320⟩,⟨(R u32 Z1431 32),Z5982,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2275 112),(R Z6890 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3397,(R (R Z7576 u59 59) u123 123),Z3397,Z3397⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5132,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1604 96),(R (R (R Z6228 u59 59) u74 74) u123 123),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2404 48),Z7033,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3666,(R (R Z7727 u58 58) u89 89),Z3666,Z3666⟩⟩,⟨⟨Z936,Z5277,Z936,Z936⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z6528 u59 59) u89 89) u123 123),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u118 Z2774 118),(R (R Z7185 u58 58) u74 74),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3882⟩,⟨⟨Z1175,Z5586,Z1175,Z1175⟩,⟨(R u112 Z2073 112),(R (R Z6746 u59 59) u123 123),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3141,(R Z7332 u89 89),Z3141,Z3141⟩,Z4744⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4757,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1186,Z5661,Z1186,Z1186⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6752 u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3154,(R Z7340 u58 58),Z3154,Z3154⟩⟩,⟨⟨Z346,Z4975,Z346,Z346⟩,⟨(R u96 Z1446 96),(R Z6018 u58 58),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2286 112),(R Z6901 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3427,(R (R (R Z7586 u59 59) u89 89) u123 123),Z3427,Z3427⟩⟩,⟨⟨Z650,Z5141,Z650,Z650⟩,⟨(R u32 Z1630 32),Z6242,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2409 48),(R (R Z7042 u74 74) u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3684,(R (R (R Z7732 u59 59) u89 89) u123 123),Z3684,Z3684⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5305,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6572,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R (R Z7191 u74 74) u89 89),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,Z3976⟩⟩,⟨⟨⟨Z160,Z4805,Z160,Z160⟩,⟨(R u32 Z1218 32),Z5712,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u34 Z2151 34),(R Z6782 u89 89),(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R Z3234 u59 59),(R Z7380 u58 58),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨(R u65 Z443 65),Z5023,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1506,Z6075,Z1506,Z1506⟩,⟨Z2326,Z6934,Z2326,Z2326⟩,⟨Z3501,(R (R (R Z7630 u58 58) u59 59) u123 123),Z3501,Z3501⟩⟩,⟨⟨Z694,Z5174,Z694,Z694⟩,⟨(R u96 Z1653 96),Z6324,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2462 48),Z7070,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3735,(R (R Z7801 u59 59) u123 123),Z3735,Z3735⟩⟩,⟨⟨(R u116 Z1024 116),Z5376,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1989,(R Z6619 u58 58),Z1989,Z1989⟩,⟨(R Z2834 u117 117),(R Z7231 u74 74),(R Z2834 u117 117),(R Z2834 u117 117)⟩,Z4168⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4864,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1307,Z5775,Z1307,Z1307⟩,⟨(R Z2214 u59 59),(R (R Z6827 u59 59) u123 123),(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3317,(R Z7423 u89 89),Z3317,Z3317⟩⟩,⟨⟨Z519,Z5066,Z519,Z519⟩,⟨(R u32 Z1533 32),Z6122,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2344,Z6974,Z2344,Z2344⟩,⟨Z3557,Z7663,Z3557,Z3557⟩⟩,⟨⟨Z761,Z5203,Z761,Z761⟩,⟨(R u34 (R Z1734 u33 33) 34),Z6436,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u112 Z2483 112),(R Z7121 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3827⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z5414,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨Z2020,(R (R Z6696 u59 59) u123 123),Z2020,Z2020⟩,⟨Z2976,(R Z7265 u74 74),Z2976,Z2976⟩,Z4512⟩⟩,⟨⟨⟨Z291,Z4916,Z291,Z291⟩,⟨(R (R Z1408 u89 89) u123 123),Z5868,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨(R u48 Z2248 48),Z6862,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3352,(R (R Z7466 u59 59) u123 123),Z3352,Z3352⟩⟩,⟨⟨Z567,Z5106,Z567,Z567⟩,⟨(R u32 Z1577 32),(R Z6188 u74 74),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2377 112),Z7008,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3641,(R (R (R Z7703 u59 59) u89 89) u123 123),Z3641,Z3641⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5259,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u34 Z1833 34),(R Z6484 u58 58),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u116 Z2663 116),(R Z7167 u58 58),(R u116 Z2663 116),(R u116 Z2663 116)⟩,Z3871⟩,⟨⟨(R u118 Z1137 118),Z5561,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u48 Z2045 48),Z6722,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3105,(R (R Z7305 u59 59) u123 123),Z3105,Z3105⟩,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4764,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1194,Z5683,Z1194,Z1194⟩,⟨Z2113,(R Z6757 u74 74),Z2113,Z2113⟩,⟨(R (R Z3179 u54 54) u58 58),(R Z7349 u89 89),(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨(R Z351 u67 67),Z4998,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1456 96),Z6030,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2301,(R (R Z6906 u74 74) u89 89),Z2301,Z2301⟩,⟨Z3437,(R (R Z7603 u59 59) u123 123),Z3437,Z3437⟩⟩,⟨⟨Z663,Z5145,Z663,Z663⟩,⟨(R u32 Z1640 32),(R Z6284 u58 58),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2429 112),(R (R (R Z7051 u59 59) u74 74) u123 123),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3703,(R (R Z7774 u59 59) u123 123),Z3703,Z3703⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5312,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u34 Z1937 34),(R Z6590 u58 58),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨Z2787,(R Z7201 u74 74),Z2787,Z2787⟩,Z4004⟩⟩,⟨⟨⟨Z178,Z4819,Z178,Z178⟩,⟨(R u96 Z1232 96),Z5731,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2168,Z6806,Z2168,Z2168⟩,⟨(R Z3260 u123 123),Z7394,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z470,Z5046,Z470,Z470⟩,⟨(R Z1513 u89 89),(R Z6092 u58 58),(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨Z2330,(R Z6943 u58 58),Z2330,Z2330⟩,⟨Z3512,(R Z7636 u89 89),Z3512,Z3512⟩⟩,⟨⟨(R Z718 u74 74),Z5183,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1657 96),(R (R Z6342 u59 59) u123 123),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2471 48),Z7081,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3759,(R (R (R Z7815 u58 58) u59 59) u123 123),Z3759,Z3759⟩⟩,⟨⟨(R u82 Z1029 82),Z5391,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1999,Z6628,Z1999,Z1999⟩,⟨(R Z2839 u117 117),(R Z7237 u74 74),(R Z2839 u117 117),(R Z2839 u117 117)⟩,Z4232⟩⟩,⟨⟨⟨Z261,Z4885,Z261,Z261⟩,⟨(R (R Z1333 u18 18) u58 58),Z5800,(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨Z2226,(R Z6832 u89 89),Z2226,Z2226⟩,⟨Z3323,Z7433,Z3323,Z3323⟩⟩,⟨⟨Z539,Z5070,Z539,Z539⟩,⟨(R u96 Z1547 96),Z6138,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2349 48),Z6981,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3564,(R Z7670 u58 58),Z3564,Z3564⟩⟩,⟨⟨Z770,Z5213,Z770,Z770⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6446,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2512 113),(R Z7127 u89 89),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3831⟩,⟨⟨Z1103,Z5508,Z1103,Z1103⟩,⟨Z2025,(R (R (R Z6703 u58 58) u59 59) u123 123),Z2025,Z2025⟩,⟨Z2988,(R Z7274 u74 74),Z2988,Z2988⟩,Z4532⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4926,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1412 u89 89) u123 123),Z5954,(R (R Z1412 u89 89) u123 123),(R (R Z1412 u89 89) u123 123)⟩,⟨(R u48 Z2255 48),(R Z6878 u58 58),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3380,(R (R Z7484 u59 59) u123 123),Z3380,Z3380⟩⟩,⟨⟨(R Z614 u74 74),Z5113,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1581 32),(R Z6205 u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2387 112),(R (R Z7014 u59 59) u123 123),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3649,(R (R Z7709 u58 58) u89 89),Z3649,Z3649⟩⟩,⟨⟨(R u82 Z921 82),Z5265,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u116 Z1854 116),Z6490,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2673 116),(R Z7173 u74 74),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3875⟩,⟨⟨Z1148,Z5567,Z1148,Z1148⟩,⟨(R u112 Z2058 112),(R (R Z6729 u59 59) u123 123),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3121,Z7323,Z3121,Z3121⟩,Z4733⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4773,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1199,Z5692,Z1199,Z1199⟩,⟨Z2128,Z6767,Z2128,Z2128⟩,⟨(R (R Z3184 u54 54) u58 58),Z7366,(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨Z366,Z5005,Z366,Z366⟩,⟨Z1476,Z6042,Z1476,Z1476⟩,⟨Z2308,(R Z6913 u74 74),Z2308,Z2308⟩,⟨Z3447,(R (R Z7610 u59 59) u123 123),Z3447,Z3447⟩⟩,⟨⟨(R Z669 u69 69),Z5155,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1645 96),Z6302,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2433 112),Z7056,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3708,Z7781,Z3708,Z3708⟩⟩,⟨⟨(R (R Z1011 u18 18) u52 52),Z5338,(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨(R u118 Z1958 118),Z6597,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2807,(R Z7220 u74 74),Z2807,Z2807⟩,Z4044⟩⟩,⟨⟨⟨Z182,Z4847,Z182,Z182⟩,⟨(R u96 Z1241 96),Z5745,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2186 u74 74) u98 98),Z6814,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7411,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z475,Z5056,Z475,Z475⟩,⟨(R Z1517 u89 89),Z6099,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨Z2335,(R Z6960 u89 89),Z2335,Z2335⟩,⟨Z3521,(R Z7642 u89 89),Z3521,Z3521⟩⟩,⟨⟨Z724,Z5188,Z724,Z724⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6402,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2475 112),Z7106,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3763,Z7829,Z3763,Z3763⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5397,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z2007,(R Z6644 u58 58),Z2007,Z2007⟩,⟨(R u118 (R u116 Z2867 116) 118),(R (R Z7244 u74 74) u89 89),(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩,Z4308⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4900,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1360,Z5833,Z1360,Z1360⟩,⟨(R Z2236 u123 123),(R Z6838 u89 89),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3328,(R Z7440 u89 89),Z3328,Z3328⟩⟩,⟨⟨Z554,Z5080,Z554,Z554⟩,⟨(R u96 Z1557 96),(R Z6158 u58 58),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2359 48),(R Z6988 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3614,Z7684,Z3614,Z3614⟩⟩,⟨⟨Z774,Z5226,Z774,Z774⟩,⟨(R Z1813 u67 67),Z6458,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z7145,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3860⟩,⟨⟨(R u118 Z1125 118),Z5537,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z2029,(R (R Z6712 u59 59) u123 123),Z2029,Z2029⟩,⟨(R Z2996 u114 114),(R (R (R Z7288 u59 59) u74 74) u123 123),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4564⟩⟩,⟨⟨⟨Z308,Z4930,Z308,Z308⟩,⟨(R u32 Z1425 32),Z5966,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2269 112),(R Z6882 u58 58),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3392,Z7569,Z3392,Z3392⟩⟩,⟨⟨Z622,Z5122,Z622,Z622⟩,⟨(R u96 Z1601 96),(R (R Z6222 u58 58) u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2401,Z7021,Z2401,Z2401⟩,⟨Z3661,(R (R Z7715 u58 58) u89 89),Z3661,Z3661⟩⟩,⟨⟨(R (R u82 (R Z932 u81 81) 82) u114 114),Z5271,(R (R u82 (R Z932 u81 81) 82) u114 114),(R (R u82 (R Z932 u81 81) 82) u114 114)⟩,⟨Z1873,(R (R Z6522 u58 58) u89 89),Z1873,Z1873⟩,⟨(R u116 (R Z2677 u114 114) 116),(R Z7179 u74 74),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,Z3879⟩,⟨⟨Z1161,Z5575,Z1161,Z1161⟩,⟨(R u112 Z2067 112),Z6740,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3132,(R Z7329 u58 58),Z3132,Z3132⟩,Z4741⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4789,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u32 Z1209 32),Z5704,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2134,(R Z6776 u58 58),Z2134,Z2134⟩,⟨(R u118 Z3193 118),(R Z7374 u58 58),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z380,Z5014,Z380,Z380⟩,⟨Z1485,Z6066,Z1485,Z1485⟩,⟨Z2314,Z6928,Z2314,Z2314⟩,⟨Z3460,(R (R Z7616 u59 59) u123 123),Z3460,Z3460⟩⟩,⟨⟨Z677,Z5163,Z677,Z677⟩,⟨(R u96 Z1649 96),Z6314,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2437 112),Z7064,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3715,(R Z7795 u58 58),Z3715,Z3715⟩⟩,⟨⟨(R u82 Z1017 82),Z5361,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R Z1972 u98 98),Z6602,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2821,(R Z7226 u74 74),Z2821,Z2821⟩,Z4116⟩⟩,⟨⟨⟨Z186,Z4860,Z186,Z186⟩,⟨Z1255,Z5764,Z1255,Z1255⟩,⟨Z2191,Z6821,Z2191,Z2191⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7416,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z483 u9 9),Z5061,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u32 Z1522 32),Z6110,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2340,(R (R Z6969 u59 59) u123 123),Z2340,Z2340⟩,⟨Z3528,(R Z7657 u58 58),Z3528,Z3528⟩⟩,⟨⟨Z740,Z5198,Z740,Z740⟩,⟨(R u50 (R u34 Z1729 34) 50),Z6418,(R u50 (R u34 Z1729 34) 50),(R u50 (R u34 Z1729 34) 50)⟩,⟨(R u112 Z2479 112),(R (R Z7116 u59 59) u123 123),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3823,(R Z7850 u58 58),Z3823,Z3823⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5404,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z2015,Z6650,Z2015,Z2015⟩,⟨(R u113 Z2927 113),(R Z7257 u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4476⟩⟩,⟨⟨⟨Z286,Z4910,Z286,Z286⟩,⟨(R Z1385 u59 59),Z5858,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R Z2240 u123 123),Z6856,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3337,Z7457,Z3337,Z3337⟩⟩,⟨⟨(R Z562 u67 67),Z5087,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1561 96),(R Z6170 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2363 48),Z7001,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3618,(R Z7697 u89 89),Z3618,Z3618⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5247,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1818,Z6467,Z1818,Z1818⟩,⟨(R u113 Z2617 113),Z7154,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3866⟩,⟨⟨(R u118 Z1130 118),Z5543,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u48 Z2038 48),Z6716,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3078 u52 52) u58 58),(R (R (R Z7292 u59 59) u74 74) u123 123),(R (R Z3078 u52 52) u58 58),(R (R Z3078 u52 52) u58 58)⟩,Z4616⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4948,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1432 32),(R Z5986 u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2279 112),Z6893,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3399,(R Z7579 u89 89),Z3399,Z3399⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5134,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1605 96),(R Z6229 u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2405 48),(R (R (R Z7034 u58 58) u59 59) u123 123),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3668,(R (R (R Z7728 u59 59) u89 89) u123 123),Z3668,Z3668⟩⟩,⟨⟨Z941,Z5280,Z941,Z941⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6530 u89 89),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u118 Z2775 118),(R (R (R Z7186 u59 59) u74 74) u123 123),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3883⟩,⟨⟨Z1177,Z5597,Z1177,Z1177⟩,⟨(R u112 Z2074 112),Z6747,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3147,Z7334,Z3147,Z3147⟩,Z4745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4760,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1188,Z5662,Z1188,Z1188⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6753 u74 74) u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z3155 u117 117),(R (R Z7341 u59 59) u123 123),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4977,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1450 96),(R Z6020 u58 58),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2287 112),(R Z6902 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3432,Z7598,Z3432,Z3432⟩⟩,⟨⟨Z651,Z5142,Z651,Z651⟩,⟨(R u32 Z1636 32),Z6244,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2410 48),(R Z7045 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3697,Z7769,Z3697,Z3697⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5306,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6574,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R Z7193 u74 74),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,Z3980⟩⟩,⟨⟨⟨Z161,Z4816,Z161,Z161⟩,⟨(R u32 Z1219 32),Z5720,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u34 Z2154 34),Z6789,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z3235,(R (R Z7381 u59 59) u123 123),Z3235,Z3235⟩⟩,⟨⟨(R u65 Z447 65),Z5032,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1507,Z6076,Z1507,Z1507⟩,⟨Z2327,(R Z6935 u89 89),Z2327,Z2327⟩,⟨Z3505,(R (R Z7632 u59 59) u123 123),Z3505,Z3505⟩⟩,⟨⟨Z695,Z5176,Z695,Z695⟩,⟨(R u96 Z1654 96),Z6336,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2465 48),(R Z7071 u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3739,Z7802,Z3739,Z3739⟩⟩,⟨⟨(R u116 Z1025 116),Z5378,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1990,(R (R Z6622 u59 59) u123 123),Z1990,Z1990⟩,⟨(R Z2835 u117 117),(R Z7234 u74 74),(R Z2835 u117 117),(R Z2835 u117 117)⟩,Z4184⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4866,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1310,Z5784,Z1310,Z1310⟩,⟨Z2217,Z6828,Z2217,Z2217⟩,⟨Z3319,Z7425,Z3319,Z3319⟩⟩,⟨⟨Z522,Z5067,Z522,Z522⟩,⟨(R u32 Z1534 32),Z6124,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2345,Z6978,Z2345,Z2345⟩,⟨Z3559,(R Z7664 u58 58),Z3559,Z3559⟩⟩,⟨⟨Z764,Z5204,Z764,Z764⟩,⟨Z1765,(R Z6440 u58 58),Z1765,Z1765⟩,⟨(R u112 Z2484 112),(R Z7124 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3828⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z5417,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨Z2021,Z6700,Z2021,Z2021⟩,⟨Z2979,(R (R Z7269 u58 58) u74 74),Z2979,Z2979⟩,Z4516⟩⟩,⟨⟨⟨Z293,Z4917,Z293,Z293⟩,⟨(R (R Z1409 u89 89) u123 123),Z5870,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨(R u48 Z2249 48),Z6865,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3359,(R (R Z7472 u59 59) u123 123),Z3359,Z3359⟩⟩,⟨⟨Z588,Z5107,Z588,Z588⟩,⟨(R u32 Z1578 32),(R (R Z6190 u74 74) u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2378 112),Z7009,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3644,(R Z7704 u89 89),Z3644,Z3644⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5261,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1843 u52 52),(R (R Z6485 u59 59) u123 123),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2664 116),(R (R Z7168 u59 59) u123 123),(R u116 Z2664 116),(R u116 Z2664 116)⟩,Z3872⟩,⟨⟨(R u82 Z1138 82),Z5563,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u48 Z2047 48),Z6723,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3108,Z7306,Z3108,Z3108⟩,Z4692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4766,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1195,Z5685,Z1195,Z1195⟩,⟨Z2116,(R (R (R Z6762 u59 59) u74 74) u123 123),Z2116,Z2116⟩,⟨(R (R Z3180 u54 54) u58 58),(R (R Z7350 u58 58) u89 89),(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5000,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1458 96),(R Z6034 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2302,(R Z6908 u74 74),Z2302,Z2302⟩,⟨Z3439,Z7604,Z3439,Z3439⟩⟩,⟨⟨(R Z665 u69 69),Z5146,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u32 Z1642 32),(R (R Z6286 u59 59) u123 123),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2430 112),(R Z7052 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3704,Z7775,Z3704,Z3704⟩⟩,⟨⟨Z989,Z5328,Z989,Z989⟩,⟨(R u34 Z1942 34),(R (R Z6594 u59 59) u123 123),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨Z2795,(R Z7215 u74 74),Z2795,Z2795⟩,Z4012⟩⟩,⟨⟨⟨Z179,Z4822,Z179,Z179⟩,⟨(R u96 Z1235 96),Z5733,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2183 u98 98),(R Z6807 u89 89),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3261,(R (R (R Z7395 u58 58) u59 59) u123 123),Z3261,Z3261⟩⟩,⟨⟨Z471,Z5052,Z471,Z471⟩,⟨(R Z1514 u89 89),(R (R Z6094 u59 59) u123 123),(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨Z2331,(R (R Z6944 u59 59) u123 123),Z2331,Z2331⟩,⟨Z3514,(R Z7639 u89 89),Z3514,Z3514⟩⟩,⟨⟨(R Z720 u74 74),Z5184,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1658 96),(R (R Z6344 u59 59) u123 123),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2472 112),(R Z7096 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3760,(R (R Z7817 u59 59) u123 123),Z3760,Z3760⟩⟩,⟨⟨(R u116 (R u82 Z1030 82) 116),Z5393,(R u116 (R u82 Z1030 82) 116),(R u116 (R u82 Z1030 82) 116)⟩,⟨Z2001,(R Z6641 u58 58),Z2001,Z2001⟩,⟨Z2840,(R (R Z7239 u74 74) u89 89),Z2840,Z2840⟩,Z4260⟩⟩,⟨⟨⟨Z262,Z4887,Z262,Z262⟩,⟨(R u82 Z1348 82),Z5816,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2228,(R Z6835 u89 89),Z2228,Z2228⟩,⟨Z3325,(R Z7435 u89 89),Z3325,Z3325⟩⟩,⟨⟨Z542,Z5071,Z542,Z542⟩,⟨(R u96 Z1548 96),Z6142,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2350 48),(R Z6983 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3572,(R (R Z7671 u59 59) u123 123),Z3572,Z3572⟩⟩,⟨⟨Z771,Z5217,Z771,Z771⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6448,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2513 113),Z7141,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3832⟩,⟨⟨(R Z1119 u54 54),Z5522,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z2026,(R (R (R Z6704 u58 58) u59 59) u123 123),Z2026,Z2026⟩,⟨Z2991,(R (R (R Z7276 u59 59) u74 74) u123 123),Z2991,Z2991⟩,Z4536⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4927,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1418 32),Z5958,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2259 48),(R (R Z6879 u59 59) u123 123),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3384,(R (R (R Z7486 u58 58) u59 59) u123 123),Z3384,Z3384⟩⟩,⟨⟨(R Z617 u74 74),Z5114,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1582 32),(R Z6206 u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2388 112),Z7015,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3651,(R (R (R Z7710 u59 59) u89 89) u123 123),Z3651,Z3651⟩⟩,⟨⟨(R u82 Z923 82),Z5266,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨(R u116 Z1863 116),Z6492,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2674 116),(R Z7175 u74 74),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3876⟩,⟨⟨Z1149,Z5568,Z1149,Z1149⟩,⟨(R u112 Z2061 112),Z6730,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3127 u53 53) u57 57),Z7324,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩,Z4734⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4774,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1201,Z5696,Z1201,Z1201⟩,⟨Z2130,(R Z6768 u89 89),Z2130,Z2130⟩,⟨(R u118 Z3189 118),(R Z7367 u58 58),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z377,Z5006,Z377,Z377⟩,⟨Z1477,Z6050,Z1477,Z1477⟩,⟨Z2311,(R (R (R Z6915 u59 59) u74 74) u123 123),Z2311,Z2311⟩,⟨Z3449,Z7611,Z3449,Z3449⟩⟩,⟨⟨(R Z670 u69 69),Z5158,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1646 96),Z6304,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2434 112),(R Z7057 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3710,(R (R Z7792 u59 59) u123 123),Z3710,Z3710⟩⟩,⟨⟨(R Z1014 u52 52),Z5339,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u118 Z1960 118),Z6598,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7223 u74 74),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z4080⟩⟩,⟨⟨⟨Z183,Z4848,Z183,Z183⟩,⟨(R u96 Z1242 96),Z5746,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2187 u74 74) u98 98),(R (R Z6816 u59 59) u123 123),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7412 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z478,Z5057,Z478,Z478⟩,⟨(R Z1518 u89 89),(R Z6102 u74 74),(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨Z2337,Z6962,Z2337,Z2337⟩,⟨Z3522,Z7652,Z3522,Z3522⟩⟩,⟨⟨Z735,Z5189,Z735,Z735⟩,⟨(R u50 (R u34 Z1724 34) 50),Z6404,(R u50 (R u34 Z1724 34) 50),(R u50 (R u34 Z1724 34) 50)⟩,⟨(R u112 Z2476 112),(R Z7107 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3764,(R (R (R Z7830 u58 58) u59 59) u123 123),Z3764,Z3764⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5399,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z2009,(R (R Z6646 u59 59) u123 123),Z2009,Z2009⟩,⟨(R u118 (R u116 Z2878 116) 118),(R (R (R Z7245 u58 58) u74 74) u89 89),(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩,Z4396⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4903,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1362,Z5837,Z1362,Z1362⟩,⟨Z2237,(R Z6853 u58 58),Z2237,Z2237⟩,⟨Z3331,(R (R Z7441 u58 58) u89 89),Z3331,Z3331⟩⟩,⟨⟨Z557,Z5081,Z557,Z557⟩,⟨(R u96 Z1558 96),(R (R Z6162 u59 59) u123 123),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2360 48),(R (R Z6989 u58 58) u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3615,(R (R (R Z7685 u58 58) u59 59) u123 123),Z3615,Z3615⟩⟩,⟨⟨Z775,Z5236,Z775,Z775⟩,⟨(R Z1814 u67 67),Z6462,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z7149 u58 58),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z3861⟩,⟨⟨(R u82 Z1126 82),Z5538,(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨Z2030,Z6713,Z2030,Z2030⟩,⟨(R Z2997 u114 114),(R Z7289 u74 74),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4568⟩⟩,⟨⟨⟨Z309,Z4932,Z309,Z309⟩,⟨(R u32 Z1426 32),Z5970,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2273 112),(R (R Z6883 u59 59) u123 123),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3394,Z7571,Z3394,Z3394⟩⟩,⟨⟨Z628,Z5129,Z628,Z628⟩,⟨(R u96 Z1602 96),(R (R Z6224 u58 58) u74 74),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2402 48),(R Z7031 u58 58),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3663,(R (R (R Z7716 u59 59) u89 89) u123 123),Z3663,Z3663⟩⟩,⟨⟨(R (R u82 (R Z933 u81 81) 82) u114 114),Z5273,(R (R u82 (R Z933 u81 81) 82) u114 114),(R (R u82 (R Z933 u81 81) 82) u114 114)⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z6524 u58 58) u89 89),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u116 (R Z2678 u114 114) 116),(R Z7181 u74 74),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,Z3880⟩,⟨⟨Z1164,Z5580,Z1164,Z1164⟩,⟨(R u112 Z2070 112),Z6741,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3135,(R (R Z7330 u59 59) u123 123),Z3135,Z3135⟩,Z4742⟩⟩⟩,⟨⟨⟨⟨Z141,Z4791,Z141,Z141⟩,⟨(R u32 Z1210 32),Z5706,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2135,Z6778,Z2135,Z2135⟩,⟨(R u118 Z3202 118),(R (R Z7375 u59 59) u123 123),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z403,Z5015,Z403,Z403⟩,⟨Z1486,Z6070,Z1486,Z1486⟩,⟨Z2315,(R (R Z6930 u59 59) u123 123),Z2315,Z2315⟩,⟨Z3465,Z7617,Z3465,Z3465⟩⟩,⟨⟨Z678,Z5165,Z678,Z678⟩,⟨(R u96 Z1650 96),Z6318,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2456 48),(R Z7065 u58 58),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3716,(R (R Z7796 u59 59) u123 123),Z3716,Z3716⟩⟩,⟨⟨(R u82 Z1018 82),Z5362,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1977,Z6614,Z1977,Z1977⟩,⟨Z2823,(R (R Z7227 u74 74) u89 89),Z2823,Z2823⟩,Z4148⟩⟩,⟨⟨⟨Z187,Z4861,Z187,Z187⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5766,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2200,Z6822,Z2200,Z2200⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7419,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z484 u9 9),Z5062,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1523 32),Z6112,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2341,Z6970,Z2341,Z2341⟩,⟨Z3531,(R (R Z7658 u59 59) u123 123),Z3531,Z3531⟩⟩,⟨⟨Z747,Z5200,Z747,Z747⟩,⟨(R u34 Z1730 34),Z6420,(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨(R u112 Z2480 112),Z7117,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3824,(R (R Z7851 u59 59) u123 123),Z3824,Z3824⟩⟩,⟨⟨Z1070,Z5406,Z1070,Z1070⟩,⟨Z2016,Z6651,Z2016,Z2016⟩,⟨(R u113 Z2936 113),(R (R Z7262 u58 58) u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4488⟩⟩,⟨⟨⟨Z287,Z4912,Z287,Z287⟩,⟨Z1394,Z5859,Z1394,Z1394⟩,⟨(R Z2241 u123 123),Z6859,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3339,(R Z7458 u58 58),Z3339,Z3339⟩⟩,⟨⟨(R Z563 u67 67),Z5091,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1572,(R Z6174 u74 74),Z1572,Z1572⟩,⟨(R u48 Z2364 48),Z7002,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3619,(R Z7698 u89 89),Z3619,Z3619⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5248,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u34 Z1819 34),Z6478,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u116 Z2659 116),(R Z7155 u58 58),(R u116 Z2659 116),(R u116 Z2659 116)⟩,Z3868⟩,⟨⟨(R u118 Z1131 118),Z5547,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u48 Z2039 48),Z6718,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u116 Z3092 116),Z7294,(R u116 Z3092 116),(R u116 Z3092 116)⟩,Z4628⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4950,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1440 96),Z5998,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2280 112),Z6897,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3412,(R Z7580 u89 89),Z3412,Z3412⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5136,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1606 96),(R Z6230 u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2406 48),(R Z7035 u58 58),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3670,(R Z7729 u89 89),Z3670,Z3670⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5294,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1899,(R Z6531 u89 89),Z1899,Z1899⟩,⟨(R u118 Z2776 118),(R Z7187 u74 74),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3884⟩,⟨⟨Z1178,Z5603,Z1178,Z1178⟩,⟨(R u112 Z2076 112),(R Z6748 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3150,Z7335,Z3150,Z3150⟩,Z4749⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25336 ok25336)
