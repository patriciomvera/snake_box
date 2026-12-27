import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s37659 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 3490121) (lf 111063828348996) (lf 1171593)) (node (lf 7315234829) (lf 783713205037154334) (lf 7315234829) (lf 7315234829)) (node (lf 130306960629963) (lf 1135023662786642004) (lf 130306960629963) (lf 130306960629963)) (node (lf 68726792233005) (lf 7231871349203642138632) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 26939175854093) (lf 3408249) (lf 26939175854093) (lf 26939175854093)) (node (lf 846777897163456660) (lf 918826691416653864) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 119311307530437) (lf 882794047046451212) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 81373390077966) (lf 2023543) (lf 2023543))) (node (node (lf 3959660571) (lf 9298086833846011674640) (lf 3959660571) (lf 3959660571)) (node (lf 12685107381) (lf 8855337970971087274030) (lf 12685107381) (lf 12685107381)) (node (lf 16711884953) (lf 738675003700289562) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792886373586534460) (lf 945837291111366676) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1315079681447624741) (lf 7895918118056491204636) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 47834058006599) (lf 1116992771602710582) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967070879) (lf 1157552660871446598) (lf 14967070879) (lf 14967070879)) (node (lf 3359007) (lf 7305649328194964455450) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13490069641) (lf 3539285) (lf 129755928952906) (lf 13490069641)) (node (lf 1433647) (lf 8043699237328807100446) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 141300398063649) (lf 43435743043599) (lf 43435743043599)) (node (lf 1080994218401956012) (lf 8560181037701221892104) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 679957) (lf 3359103) (lf 679957) (lf 679957)) (node (lf 104465954168998) (lf 1116985075021316136) (lf 104465954168998) (lf 104465954168998)) (node (lf 9003002018649834406084) (lf 9529729038) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136356019618006) (lf 7453178238191565750286) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 1286173) (lf 6198817661073102192664) (lf 1286173) (lf 1286173)) (node (lf 4228309039) (lf 8855401021365870575662) (lf 4228309039) (lf 4228309039)) (node (lf 138003542139035) (lf 1044925280483049505) (lf 138003542139035) (lf 138003542139035)) (node (lf 115457138711704186634616894) (lf 111060607123476) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 161631833538599) (lf 783712105525526556) (lf 161631833538599) (lf 161631833538599)) (node (lf 44535120453701) (lf 1080966173606936634) (lf 44535120453701) (lf 44535120453701)) (node (lf 2105567) (lf 1157560358258262098) (lf 2105567) (lf 2105567)) (node (lf 3326247) (lf 137449289236506) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1207006484530167821) (lf 3162467) (lf 135256305746036) (lf 1207006484530167821)) (node (lf 3288719377) (lf 9298239963929923944478) (lf 3288719377) (lf 3288719377)) (node (lf 7583965263) (lf 9127075848) (lf 7583965263) (lf 7583965263)) (node (lf 140753663525040) (lf 81373255860236) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 117110136348821) (lf 7895909104260166680592) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639157) (lf 9150395803058917769260) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415315) (lf 1157560353694859278) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905641238745) (lf 111060204470286) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8117414157133615939732) (lf 7600842268271616311320) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 401441) (lf 7822338320538517733428) (lf 401441) (lf 401441)) (node (lf 6241869909) (lf 1157562554328760358) (lf 6241869909) (lf 6241869909)) (node (lf 3482023) (lf 1044919782924828694) (lf 3482023) (lf 3482023))) (node (node (lf 57727112224777) (lf 7896134290838605381660) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502109321) (lf 981894678385999944) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 9224002615577585745928) (lf 15503777959) (lf 15503777959)) (node (lf 3506485) (lf 7231871364596804927524) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1216014782356914191) (lf 3244399) (lf 9224434995226674561094) (lf 1216014782356914191)) (node (lf 16174686353) (lf 7379517376979811090472) (lf 16174686353) (lf 16174686353)) (node (lf 12470512453668972429395) (lf 1157559253780561928) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 66528305913909) (lf 111060070252556) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 47832447049751) (lf 7822203192758487072784) (lf 47832447049751) (lf 47832447049751)) (node (lf 137451705696443) (lf 7600878309163263246382) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973401625) (lf 1125988427461771284) (lf 5973401625) (lf 5973401625)) (node (lf 13946297033705831219258) (lf 9002920913168100835342) (lf 13946297033705831219258) (lf 13946297033705831219258))) (node (node (lf 122608365592731) (lf 927825094578389016) (lf 122608365592731) (lf 122608365592731)) (node (lf 2105521) (lf 918834387998048310) (lf 2105521) (lf 2105521)) (node (lf 14832803997) (lf 17248977012) (lf 14832803997) (lf 14832803997)) (node (lf 3408145) (lf 13288128534) (lf 3408145) (lf 3408145))) (node (node (lf 8560081976655523119240) (lf 8043537107742221467678) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 119860593524939) (lf 8855401038958056620110) (lf 119860593524939) (lf 119860593524939)) (node (lf 136905372803241) (lf 909801896485765128) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522881) (lf 107763280150566) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1630351) (lf 3244363) (lf 134153572876356) (lf 1630351)) (node (lf 130304007577765) (lf 7379517371482252951582) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793800333) (lf 9298276023513268551766) (lf 121509793800333) (lf 121509793800333)) (node (lf 1639378441399271468) (lf 107761266884616) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 82208726765350394861289480) (lf 3506553) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1098981675319459988) (lf 9150512894450206359592) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 134705007206611) (lf 1157536164304470028) (lf 134705007206611) (lf 134705007206611)) (node (lf 69827109511223) (lf 738668406630432782) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 6107160603) (lf 9298239956233342550032) (lf 6107160603) (lf 6107160603)) (node (lf 12685058221) (lf 7896125293534955274286) (lf 12685058221) (lf 12685058221)) (node (lf 67626072694859) (lf 17248239642) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067049149) (lf 84672327663636) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1315079681447624741) (lf 7379454319987958022172) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 179226167279687) (lf 900822188511789114) (lf 179226167279687) (lf 179226167279687)) (node (lf 778333) (lf 1157560357452955718) (lf 778333) (lf 778333)) (node (lf 3490079) (lf 91269800181786) (lf 3490079) (lf 3490079)))) (node (node (node (lf 92919001391241) (lf 3359067) (lf 127557442535506) (lf 92919001391241)) (node (lf 385063) (lf 8855364983772758523934) (lf 385063) (lf 385063)) (node (lf 5302181903) (lf 141303082745889) (lf 5302181903) (lf 5302181903)) (node (lf 8523751471) (lf 8707773004689676255240) (lf 8523751471) (lf 8523751471))) (node (node (lf 1220629) (lf 3473791) (lf 1220629) (lf 1220629)) (node (lf 1107989974287311014) (lf 8855220876281263800364) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1761367) (lf 882794047180668942) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 9224065669270903930894) (lf 2039929) (lf 2039929))) (node (node (lf 33537051025421) (lf 7895918115857467949080) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341871) (lf 8855419035764380090414) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356811) (lf 11141390374) (lf 138003676356811) (lf 138003676356811)) (node (lf 1056889) (lf 134150351650836) (lf 1056889) (lf 1056889))) (node (node (lf 12282306727) (lf 7822239228152575868956) (lf 12282306727) (lf 12282306727)) (node (lf 57729796874311) (lf 9298077857433082495048) (lf 57729796874311) (lf 57729796874311)) (node (lf 1810593) (lf 1157562558757945448) (lf 1810593) (lf 1810593)) (node (lf 3522857) (lf 9076680874462378754074) (lf 3522857) (lf 3522857)))) (node (node (node (lf 112711552966797) (lf 3309923) (lf 9224416979728653418564) (lf 112711552966797)) (node (lf 3288670225) (lf 6641602578033813061672) (lf 3288670225) (lf 3288670225)) (node (lf 5436448785) (lf 882794046778015752) (lf 5436448785) (lf 5436448785)) (node (lf 8255348851) (lf 891789696731103244) (lf 8255348851) (lf 8255348851))) (node (node (lf 116560313385109) (lf 7526983229984559317008) (lf 116560313385109) (lf 116560313385109)) (node (lf 12416622761) (lf 8043618180232095678508) (lf 12416622761) (lf 12416622761)) (node (lf 135804116164807) (lf 738671705165406228) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 134149948997646) (lf 2056315) (lf 2056315))) (node (node (lf 17044242358287) (lf 7600878297068635340824) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564857) (lf 963869284760207412) (lf 1564857) (lf 1564857)) (node (lf 6241820749) (lf 13288874054) (lf 6241820749) (lf 6241820749)) (node (lf 3178761) (lf 11006148630) (lf 3178761) (lf 3178761))) (node (node (lf 101716168335525) (lf 954848891365916700) (lf 101716168335525) (lf 101716168335525)) (node (lf 1044945627757707400) (lf 9298276015816687157320) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 66528037642281) (lf 7453124191697502322696) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359035) (lf 111061680865316) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11745239183) (lf 3408241) (lf 9076843030437243453514) (lf 11745239183)) (node (lf 64324987297813) (lf 9297978760649094119464) (lf 64324987297813) (lf 64324987297813)) (node (lf 14631469267) (lf 1157562552315494408) (lf 14631469267) (lf 14631469267)) (node (lf 13724918087124272185396) (lf 134149814779916) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 84628054252200188107210760) (lf 9297978747454954586128) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 137451705688218) (lf 9297978763947629002798) (lf 137451705688218) (lf 137451705688218)) (node (lf 8120901705) (lf 1318934) (lf 8120901705) (lf 8120901705)) (node (lf 138555311341754) (lf 8707809036785230168078) (lf 138555311341754) (lf 138555311341754))) (node (node (lf 999903581619609742) (lf 963853891597418520) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 46734412161093) (lf 9150512902146787754038) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087639) (lf 1157533969039278148) (lf 6376087639) (lf 6376087639)) (node (lf 3522833) (lf 15838576662) (lf 3522833) (lf 3522833))) (node (node (lf 3959808045) (lf 6641602572536254922782) (lf 3959808045) (lf 3959808045)) (node (lf 1679437) (lf 9150666037728258162766) (lf 1679437) (lf 1679437)) (node (lf 1117024664621465768) (lf 7305604282303086018568) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3227973) (lf 127554489745446) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 22541666230281) (lf 3391821) (lf 115462009143366) (lf 22541666230281)) (node (lf 130303739076749) (lf 8043618172535514284062) (lf 130303739076749) (lf 130303739076749)) (node (lf 990904631520952460) (lf 9298239996915272777818) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104127639757) (lf 127552476479496) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 79724190736521) (lf 3277179) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424767508519) (lf 8855401018067335692328) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470319253) (lf 1157559254048997388) (lf 134704470319253) (lf 134704470319253)) (node (lf 65428660084791) (lf 891790796242731022) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 120407194837147) (lf 5829873772398985314328) (lf 120407194837147) (lf 120407194837147)) (node (lf 16980091053) (lf 7896134300734210031662) (lf 16980091053) (lf 16980091053)) (node (lf 104575551798932480008470554) (lf 1157552657918656538) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9445872513900345131196) (lf 90169885884436) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12080971941) (lf 8043537106642709839900) (lf 12080971941) (lf 12080971941)) (node (lf 13893181639) (lf 927843786276061242) (lf 13893181639) (lf 13893181639)) (node (lf 761937) (lf 1157552661139882058) (lf 761937) (lf 761937)) (node (lf 3227941) (lf 107762474844186) (lf 3227941) (lf 3227941)))) (node (node (node (lf 900812294652559497) (lf 3318163) (lf 137453047332946) (lf 900812294652559497)) (node (lf 4228243471) (lf 8855392005370522796062) (lf 4228243471) (lf 4228243471)) (node (lf 122609439694991) (lf 1157502079175065608) (lf 122609439694991) (lf 122609439694991)) (node (lf 201218144714798) (lf 9002956938666584981512) (lf 201218144714798) (lf 201218144714798))) (node (node (lf 5704687637) (lf 6420151563962208682000) (lf 5704687637) (lf 5704687637)) (node (lf 3825655833) (lf 6862999537914772619308) (lf 3825655833) (lf 3825655833)) (node (lf 65426781003847) (lf 909815644944941070) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445950943288) (lf 7453223274187839537166) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 85837127663781805736280076) (lf 6715371531134182948888) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819325087) (lf 9298239972726016966702) (lf 12819325087) (lf 12819325087)) (node (lf 120410684874907) (lf 1157533967026012198) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105585) (lf 9224254823753788719124) (lf 2105585) (lf 2105585))) (node (node (lf 15503581351) (lf 9297996768450533867548) (lf 15503581351) (lf 15503581351)) (node (lf 99135754527527676485877768) (lf 9298086864632337252424) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2900082) (lf 1157562559563251828) (lf 2900082) (lf 2900082)) (node (lf 3260715) (lf 9224263834251578359834) (lf 3260715) (lf 3260715)))) (node (node (node (lf 112161730035853) (lf 3228009) (lf 9224471022924181962820) (lf 112161730035853)) (node (lf 11879702697) (lf 7379481348182792060968) (lf 11879702697) (lf 11879702697)) (node (lf 1728595) (lf 909815644542287880) (lf 1728595) (lf 1728595)) (node (lf 8255332435) (lf 84671790792716) (lf 8255332435) (lf 8255332435))) (node (node (lf 3691192343) (lf 7379454313390888255504) (lf 3691192343) (lf 3691192343)) (node (lf 16711622825) (lf 8855364991469339918380) (lf 16711622825) (lf 16711622825)) (node (lf 1108007568621101266) (lf 17248190484) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 68727732068443) (lf 7748515294555805351950) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 52231030431771) (lf 819738703521300504) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548473) (lf 1116991672091082804) (lf 1548473) (lf 1548473)) (node (lf 6241755165) (lf 17248632906) (lf 6241755165) (lf 6241755165)) (node (lf 3178765) (lf 11140382742) (lf 3178765) (lf 3178765))) (node (node (lf 128104447402121) (lf 9298140883638609985564) (lf 128104447402121) (lf 128104447402121)) (node (lf 50033081294923) (lf 927853681880711244) (lf 50033081294923) (lf 50033081294923)) (node (lf 1621357445551554600) (lf 81372987424776) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3506491) (lf 134151425392676) (lf 3506491) (lf 3506491)))) (node (node (node (lf 113811198713999) (lf 3506545) (lf 9224480033421971603530) (lf 113811198713999)) (node (lf 93091568025198314593222676) (lf 7527172394363048755240) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 46734814781461) (lf 141296639590412) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641074869) (lf 8707754992490189996044) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 828750302635262088) (lf 7822320286348798918672) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 4094124061) (lf 7600896323561772761134) (lf 4094124061) (lf 4094124061)) (node (lf 14564384969) (lf 111061479538710) (lf 14564384969) (lf 14564384969)) (node (lf 2072701) (lf 8707908115977032499214) (lf 2072701) (lf 2072701))) (node (node (lf 270361) (lf 6346391615862070296604) (lf 270361) (lf 270361)) (node (lf 178126521434181) (lf 9298113876334496874550) (lf 178126521434181) (lf 178126521434181)) (node (lf 6376054863) (lf 1157554859760517188) (lf 6376054863) (lf 6376054863)) (node (lf 3473689) (lf 1044943972181000214) (lf 3473689) (lf 3473689))) (node (node (lf 19998916654) (lf 8043555122140730982430) (lf 19998916654) (lf 19998916654)) (node (lf 59929625469003) (lf 1135020364251758670) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846266603) (lf 9076491713382424199176) (lf 16846266603) (lf 16846266603)) (node (lf 3211591) (lf 137450094542886) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1188989886728896521) (lf 3293523) (lf 135253218738246) (lf 1188989886728896521)) (node (lf 1062946280693858444) (lf 7896107270340352737310) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 44535523139655) (lf 1117024657439916144) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507057627309) (lf 137448081276936) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 792721505079378056) (lf 3441021) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 11437512784544570728470) (lf 8855419032465845207080) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 134705007206597) (lf 141296773808142) (lf 134705007206597) (lf 134705007206597)) (node (lf 13798732086116386258998) (lf 1062927584632946702) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 119857371906203) (lf 7600761203478323494936) (lf 119857371906203) (lf 119857371906203)) (node (lf 4228341815) (lf 927837189206294574) (lf 4228341815) (lf 4228341815)) (node (lf 138003542139091) (lf 1157562553523453978) (lf 138003542139091) (lf 138003542139091)) (node (lf 8523833463) (lf 7748380189865518874644) (lf 8523833463) (lf 8523833463))) (node (node (lf 1324087980348211239) (lf 7600842270470639566876) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 127008023109831) (lf 9150566947541339553850) (lf 127008023109831) (lf 127008023109831)) (node (lf 663585) (lf 1157560357721391178) (lf 663585) (lf 663585)) (node (lf 3211559) (lf 127553684439066) (lf 3211559) (lf 3211559)))) (node (node (node (lf 42334217707533) (lf 3473761) (lf 137454523727976) (lf 42334217707533)) (node (lf 104465417232526) (lf 8855419026968287068190) (lf 104465417232526) (lf 104465417232526)) (node (lf 122059683872910) (lf 88519813021704) (lf 122059683872910) (lf 122059683872910)) (node (lf 7584194641) (lf 7453124193896525578252) (lf 7584194641) (lf 7584194641))) (node (node (lf 46732801187861) (lf 5829873768000938803216) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639541) (lf 7822230229749414133804) (lf 8120639541) (lf 8120639541)) (node (lf 65426780905495) (lf 1157552657113350158) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775554793) (lf 7453232281387094294542) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 121506572230805) (lf 756688308737998872) (lf 121506572230805) (lf 121506572230805)) (node (lf 516145) (lf 819754096684089396) (lf 516145) (lf 516145)) (node (lf 8191345281055680184474) (lf 1157552658723962918) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3318163) (lf 747682203089190934) (lf 3318163) (lf 3318163))) (node (node (lf 26940786663461) (lf 900805695837372444) (lf 26940786663461) (lf 26940786663461)) (node (lf 110514274869385) (lf 9150548940839411433544) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257863) (lf 630578716099051528) (lf 15638257863) (lf 15638257863)) (node (lf 3457325) (lf 9076861018447473901594) (lf 3457325) (lf 3457325)))) (node (node (node (lf 43432789811215) (lf 3244397) (lf 9076707920249398837318) (lf 43432789811215)) (node (lf 11879686289) (lf 8855220874082240544808) (lf 11879686289) (lf 11879686289)) (node (lf 7718215763) (lf 1044923633363648520) (lf 7718215763) (lf 7718215763)) (node (lf 68727329415253) (lf 7748371178268217606156) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 47832447000599) (lf 6641602564839673528336) (lf 47832447000599) (lf 47832447000599)) (node (lf 11585104751533025091610) (lf 1116987274044571692) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1777753) (lf 945844442366623764) (lf 1777753) (lf 1777753)) (node (lf 69827243696187) (lf 8560181040999756775438) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 86441664369572614550798350) (lf 7822338305145354944536) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1515697) (lf 8855337975369133785142) (lf 1515697) (lf 1515697)) (node (lf 16980353243) (lf 17248878696) (lf 16980353243) (lf 16980353243)) (node (lf 3211535) (lf 1044926379994693654) (lf 3211535) (lf 3211535))) (node (node (lf 128105521160357) (lf 1134992876461064220) (lf 128105521160357) (lf 128105521160357)) (node (lf 120410416455883) (lf 1080976069211586636) (lf 120410416455883) (lf 120410416455883)) (node (lf 136904835915977) (lf 693629111150755848) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408193) (lf 8560172045895129923620) (lf 3408193) (lf 3408193)))) (node (node (node (lf 113811198828687) (lf 3211639) (lf 9224471044914414518380) (lf 113811198828687)) (node (lf 103915996881045) (lf 8855337967672552390696) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135043605) (lf 9395511308) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982617780) (lf 9224317869750525509644) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1269787) (lf 9298059812248247402512) (lf 1269787) (lf 1269787)) (node (lf 8389107765) (lf 9150422825756193669166) (lf 8389107765) (lf 8389107765)) (node (lf 16711885013) (lf 141302814277654) (lf 16711885013) (lf 16711885013)) (node (lf 68727329235005) (lf 693635708220522516) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1319065) (lf 6862900449926877265948) (lf 1319065) (lf 1319065)) (node (lf 13691846853) (lf 963870384271835190) (lf 13691846853) (lf 13691846853)) (node (lf 6375989279) (lf 909835987185123398) (lf 6375989279) (lf 6375989279)) (node (lf 3440925) (lf 1107996566926999574) (lf 3440925) (lf 3440925))) (node (node (lf 4094009381) (lf 7600842271570151194654) (lf 4094009381) (lf 4094009381)) (node (lf 100344827939109294114897932) (lf 981901275455766612) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941613) (lf 7305649318299359805448) (lf 1941613) (lf 1941613)) (node (lf 3375433) (lf 9076689888258703278118) (lf 3375433) (lf 3375433)))))) (node (node (node (node (node (lf 1368201) (lf 3539273) (lf 115461874925636) (lf 1368201)) (node (lf 59926403915789) (lf 6862999530218191224862) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793849485) (lf 9150666042126304673878) (lf 121509793849485) (lf 121509793849485)) (node (lf 1639378441600868428) (lf 7305658325498614562824) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 44531361898509) (lf 3424633) (lf 44531361898509) (lf 44531361898509)) (node (lf 1098981675520925860) (lf 7822347321140702724136) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134704738771155) (lf 1157532865769537548) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827109511283) (lf 7305577264003856629774) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 6107144219) (lf 927820696531877904) (lf 6107144219) (lf 6107144219)) (node (lf 12685107373) (lf 9150485876150976970798) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 10335035418) (lf 1794139) (lf 1794139)) (node (lf 139105067245805) (lf 1107966880112623636) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 160531650773029) (lf 8043492070646436053020) (lf 160531650773029) (lf 160531650773029)) (node (lf 1468220762757857351) (lf 1135007170112225334) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967038159) (lf 1062958374515998790) (lf 14967038159) (lf 14967038159)) (node (lf 3408159) (lf 7748371185964799000602) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11342651529) (lf 3359063) (lf 134153975529546) (lf 11342651529)) (node (lf 401455) (lf 918821193858514974) (lf 401455) (lf 401455)) (node (lf 6375989323) (lf 141300532297761) (lf 6375989323) (lf 6375989323)) (node (lf 1135037413930401964) (lf 9076689871766028861448) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 221207) (lf 3383707) (lf 221207) (lf 221207)) (node (lf 1107989974287311014) (lf 1134999473530830888) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8117540287063797563540) (lf 10805690382) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136356019617974) (lf 8559982882616152113166) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 15944730714125) (lf 6420178589958019465240) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228309023) (lf 9150548926545760272430) (lf 4228309023) (lf 4228309023)) (node (lf 122610245066955) (lf 1157552658589745188) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105473) (lf 115458653700116) (lf 2105473) (lf 2105473))) (node (node (lf 100617059377319) (lf 6862999529118679597084) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933166964805) (lf 1116994970625966138) (lf 48933166964805) (lf 48933166964805)) (node (lf 1826977) (lf 1157554862176436328) (lf 1826977) (lf 1826977)) (node (lf 3408169) (lf 7305793443383040573466) (lf 3408169) (lf 3408169)))) (node (node (node (lf 95118293082253) (lf 3195235) (lf 137455329034356) (lf 95118293082253)) (node (lf 7583703087) (lf 1080950780444147742) (lf 7583703087) (lf 7583703087)) (node (lf 5436465169) (lf 10805641224) (lf 5436465169) (lf 5436465169)) (node (lf 140753663492272) (lf 9224038646573628030988) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 98966516727957) (lf 8855139796094808195088) (lf 98966516727957) (lf 98966516727957)) (node (lf 12416639145) (lf 9297969755648862617644) (lf 12416639145) (lf 12416639145)) (node (lf 135804250415303) (lf 1157562552718147598) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812229816) (lf 115458251046926) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8117414157133615939724) (lf 7822203197156533583896) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1056817) (lf 918833288486420532) (lf 1056817) (lf 1056817)) (node (lf 6241869901) (lf 13154656324) (lf 6241869901) (lf 6241869901)) (node (lf 3514795) (lf 1062934181702746134) (lf 3514795) (lf 3514795))) (node (node (lf 89464347826477860678582280) (lf 9298086840443081441308) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128106595131529) (lf 9150666034429723279432) (lf 128106595131529) (lf 128106595131529)) (node (lf 1108013067185733798) (lf 78074452492296) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3359031) (lf 7305658340891777351716) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1216014783430656015) (lf 3285391) (lf 8707809069770579001418) (lf 1216014783430656015)) (node (lf 8855234388183685070992) (lf 7896026211044618059816) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 120410953392339) (lf 1107974028146950152) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727329169461) (lf 115458116829196) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1253401) (lf 8855220860888101011472) (lf 1253401) (lf 1253401)) (node (lf 1126004373065261210) (lf 7822239238048180518958) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973385289) (lf 141297579147286) (lf 5973385289) (lf 5973385289)) (node (lf 139105067163867) (lf 9076707889463073259534) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 855771900802187406) (lf 7896161310237346398232) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 2105505) (lf 7822347328837284118582) (lf 2105505) (lf 2105505)) (node (lf 16980353229) (lf 17248993398) (lf 16980353229) (lf 16980353229)) (node (lf 3440913) (lf 13556596758) (lf 3440913) (lf 3440913))) (node (node (lf 8560118005452542083208) (lf 9297915704756752678942) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128656686547147) (lf 9150548944137946316878) (lf 128656686547147) (lf 128656686547147)) (node (lf 132506789159081) (lf 1062924286098063368) (lf 132506789159081) (lf 132506789159081)) (node (lf 3547567) (lf 108862791794726) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1630375) (lf 3260747) (lf 135253084520516) (lf 1630375)) (node (lf 130304007577741) (lf 7822239229252087496734) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 1117010363788755030) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091627) (lf 108860778528776) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 82209907429036952849072140) (lf 3187075) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9002857885867424645268) (lf 9298086847040151207976) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510330785941) (lf 1157540562351046668) (lf 121510330785941) (lf 121510330785941)) (node (lf 66528440148023) (lf 747675606019391502) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 50031738740763) (lf 1080943083862753296) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058205) (lf 9298077843139431333934) (lf 12685058205) (lf 12685058205)) (node (lf 50033349713947) (lf 1157532866709061658) (lf 50033349713947) (lf 50033349713947)) (node (lf 139104664527037) (lf 7305604288900155785236) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 99517413531813) (lf 7600815248872875294748) (lf 99517413531813) (lf 99517413531813)) (node (lf 179226167328839) (lf 8043699252721969889338) (lf 179226167328839) (lf 179226167328839)) (node (lf 778329) (lf 1157562556476244038) (lf 778329) (lf 778329)) (node (lf 3522847) (lf 7748380193164053757978) (lf 3522847) (lf 3522847)))) (node (node (node (lf 110511187435657) (lf 3391835) (lf 129756465823826) (lf 110511187435657)) (node (lf 516143) (lf 927828393113272350) (lf 516143) (lf 516143)) (node (lf 6375989263) (lf 141303619682337) (lf 6375989263) (lf 6375989263)) (node (lf 7583948847) (lf 9076707886164538376200) (lf 7583948847) (lf 7583948847))) (node (node (lf 1946361877) (lf 3506559) (lf 1946361877) (lf 1946361877)) (node (lf 135252682399910) (lf 9297942734051098345516) (lf 135252682399910) (lf 135252682399910)) (node (lf 65426915254355) (lf 1157532865903755278) (lf 65426915254355) (lf 65426915254355)) (node (lf 66528440393833) (lf 6125057700878335901710) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 51129237069837) (lf 8043492068447412797464) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341855) (lf 9298140893534214635566) (lf 8523341855) (lf 8523341855)) (node (lf 122610245001371) (lf 17248337958) (lf 122610245001371) (lf 122610245001371)) (node (lf 1056881) (lf 135249863294996) (lf 1056881) (lf 1056881))) (node (node (lf 127005875314855) (lf 7896026204447548293148) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259986953) (lf 918844283602698312) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105561) (lf 1157559260491448428) (lf 2105561) (lf 2105561)) (node (lf 3162411) (lf 7748524308352129875994) (lf 3162411) (lf 3162411)))) (node (node (node (lf 94568470151309) (lf 3342691) (lf 9076861041537218084932) (lf 94568470151309)) (node (lf 7583703081) (lf 7822194198753371848744) (lf 7583703081) (lf 7583703081)) (node (lf 7583965257) (lf 1157532865501102088) (lf 7583965257) (lf 7583965257)) (node (lf 7852679251) (lf 909804095509020684) (lf 7852679251) (lf 7852679251))) (node (node (lf 116560313417877) (lf 7822131135164449013776) (lf 116560313417877) (lf 116560313417877)) (node (lf 12416622745) (lf 7527172396562072010796) (lf 12416622745) (lf 12416622745)) (node (lf 135804653068487) (lf 747686058761961492) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827377979507) (lf 135249460641806) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 52228882915351) (lf 7822239225953552613400) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564849) (lf 8855419039062914973748) (lf 1564849) (lf 1564849)) (node (lf 8389369941) (lf 13288611910) (lf 8389369941) (lf 8389369941)) (node (lf 3211529) (lf 882795691481792534) (lf 3211529) (lf 3211529))) (node (node (lf 92919941079177) (lf 963856090620674076) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044953874296258696) (lf 1117002667207360584) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 62129453998121) (lf 8559928836122088685576) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391803) (lf 115459727441956) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13892722831) (lf 3441009) (lf 9076861044835752968266) (lf 13892722831)) (node (lf 11363464596172608667668) (lf 819747499614322728) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14631485651) (lf 725157614727577612) (lf 14631485651) (lf 14631485651)) (node (lf 13724936101522781667380) (lf 135249326424076) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 84628054252200188107194376) (lf 819734305474789392) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1548349) (lf 819750798149206062) (lf 1548349) (lf 1548349)) (node (lf 5973286937) (lf 2105366) (lf 5973286937) (lf 5973286937)) (node (lf 138555311210682) (lf 9002956941965119864846) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 1318945) (lf 1080947481909264408) (lf 1318945) (lf 1318945)) (node (lf 1459212463857270853) (lf 9298086854736732602422) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376087631) (lf 1157536168062566468) (lf 6376087631) (lf 6376087631)) (node (lf 3375385) (lf 16375513110) (lf 3375385) (lf 3375385))) (node (node (lf 163831125229612) (lf 6862963501421172195358) (lf 163831125229612) (lf 163831125229612)) (node (lf 59928820162635) (lf 9298239990318203011150) (lf 59928820162635) (lf 59928820162635)) (node (lf 1080992019110232232) (lf 7748326140072920563720) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3293509) (lf 129753513033766) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 40133852274697) (lf 3457357) (lf 127556637229126) (lf 40133852274697)) (node (lf 130304812884109) (lf 9297996769550045495326) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062970472097464460) (lf 1080983765792981082) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 130307900154029) (lf 129751499767816) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 97316511015053) (lf 3375485) (lf 97316511015053) (lf 97316511015053)) (node (lf 34638307581975) (lf 9150548923247225389096) (lf 34638307581975) (lf 34638307581975)) (node (lf 134704738771141) (lf 1157560353560641548) (lf 134704738771141) (lf 134704738771141)) (node (lf 69826975031351) (lf 909805195020648462) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 120409073885339) (lf 6420169582758764707864) (lf 120409073885339) (lf 120409073885339)) (node (lf 16980091037) (lf 8855364992568851546158) (lf 16980091037) (lf 16980091037)) (node (lf 104576584825608357357961242) (lf 1157559254988521498) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513900345000124) (lf 7305649324896429572116) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12081004709) (lf 9297915703657241051164) (lf 12081004709) (lf 12081004709)) (node (lf 127008023060679) (lf 8043735281518988918842) (lf 127008023060679) (lf 127008023060679)) (node (lf 1056861) (lf 1157554860163170378) (lf 1056861) (lf 1056861)) (node (lf 3309861) (lf 108861986488346) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1155085) (lf 3375457) (lf 129757942218856) (lf 1155085)) (node (lf 855780697969049742) (lf 9298113863140357341214) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122059683872966) (lf 725157614459142152) (lf 122059683872966) (lf 122059683872966)) (node (lf 201219084238894) (lf 9224317867551502254088) (lf 201219084238894) (lf 201219084238894))) (node (node (lf 29139004497941) (lf 7526956208386795044880) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639543) (lf 7379508371979579588652) (lf 8120639543) (lf 8120639543)) (node (lf 47834326425623) (lf 1157536164438687758) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445950812216) (lf 91268994875406) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85837127663781805736230924) (lf 7379454317788934766616) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819292335) (lf 1080959576537169966) (lf 12819292335) (lf 12819292335)) (node (lf 138003407855771) (lf 909818394999078950) (lf 138003407855771) (lf 138003407855771)) (node (lf 3187075) (lf 7748542319452104507412) (lf 3187075) (lf 3187075))) (node (node (lf 15503646887) (lf 837755301054070812) (lf 15503646887) (lf 15503646887)) (node (lf 99135754527527676485861384) (lf 927851482857455688) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925351) (lf 1126035157578367094) (lf 1925351) (lf 1925351)) (node (lf 3309867) (lf 8560235090792355086362) (lf 3309867) (lf 3309867)))) (node (node (node (lf 918828892453732493) (lf 3309929) (lf 9224480030123436720196) (lf 918828892453732493)) (node (lf 11879702673) (lf 7600842277067709333544) (lf 11879702673) (lf 11879702673)) (node (lf 50033618231379) (lf 1157536164036034568) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 90169349013516) (lf 2007157) (lf 2007157))) (node (node (lf 5838675991) (lf 7895963147455695224848) (lf 5838675991) (lf 5838675991)) (node (lf 16711622809) (lf 927836089694666796) (lf 16711622809) (lf 16711622809)) (node (lf 1108004270019068102) (lf 1157532866306408468) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 68727732068411) (lf 8560172033800502018062) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 34636696838159) (lf 8043618169236979400728) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548465) (lf 8855274924974350483510) (lf 1548465) (lf 1548465)) (node (lf 8389369885) (lf 14094180434) (lf 8389369885) (lf 8389369885)) (node (lf 3244301) (lf 882796790993436694) (lf 3244301) (lf 3244301))) (node (node (lf 97318121808009) (lf 981870489130188828) (lf 97318121808009) (lf 97318121808009)) (node (lf 181424653697099) (lf 954875279644983372) (lf 181424653697099) (lf 181424653697099)) (node (lf 1621361843598065704) (lf 7305577260705321746440) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3522875) (lf 135250937036836) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11745353871) (lf 3539313) (lf 8707908153360427843666) (lf 11745353871)) (node (lf 101716973625493) (lf 7600959370658021179432) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135158293) (lf 738667307118895116) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664330421) (lf 9224263826554996965388) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 972878685320454292) (lf 7896107262643771342864) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 8389107771) (lf 7896044228741662457902) (lf 8389107771) (lf 8389107771)) (node (lf 16711885015) (lf 141300800765974) (lf 16711885015) (lf 16711885015)) (node (lf 68727732084845) (lf 9076842997451894620174) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 270353) (lf 6420178592157042720796) (lf 270353) (lf 270353)) (node (lf 178126521466949) (lf 954863185017077814) (lf 178126521466949) (lf 178126521466949)) (node (lf 8523604055) (lf 1157559257807093828) (lf 8523604055) (lf 8523604055)) (node (lf 3490073) (lf 1062958370958917654) (lf 3490073) (lf 3490073))) (node (node (lf 1417261) (lf 774706005782396958) (lf 1417261) (lf 1417261)) (node (lf 59928551710733) (lf 8855401042256591503444) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726091) (lf 9224065665972369047560) (lf 15906726091) (lf 15906726091)) (node (lf 3227975) (lf 7305793449980110340134) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1188989886728962057) (lf 3391829) (lf 137452242026566) (lf 1188989886728962057)) (node (lf 1062952877965025420) (lf 8043681222930297585694) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 44535523106831) (lf 1135039055949430896) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104127393965) (lf 7453367386077380771848) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 792721505079361672) (lf 3473789) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 93696104730989123407757334) (lf 9150566937645734903848) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510330671253) (lf 738678859104550926) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775440087) (lf 1107963581577740302) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 981886983952629915) (lf 7895909108658213191704) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228341807) (lf 7896161322331974303790) (lf 4228341807) (lf 4228341807)) (node (lf 121510733439131) (lf 1157533966891794468) (lf 121510733439131) (lf 121510733439131)) (node (lf 8523833439) (lf 9224119715764967358484) (lf 8523833439) (lf 8523833439))) (node (node (lf 1324087980348211239) (lf 7822203199355556839452) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14430101703) (lf 9298140900131284402234) (lf 14430101703) (lf 14430101703)) (node (lf 106390194915959185433296928) (lf 1157562556744679498) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3227943) (lf 129752707727386) (lf 3227943) (lf 3227943)))) (node (node (node (lf 42334217805837) (lf 3490145) (lf 134156257230956) (lf 42334217805837)) (node (lf 855780697969049742) (lf 9150566932148176764958) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122059683840142) (lf 141296371154952) (lf 122059683840142) (lf 122059683840142)) (node (lf 62129722695729) (lf 8559928838321111941132) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 99516339658901) (lf 6198808649475800924176) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825541145) (lf 7896017206044386557996) (lf 3825541145) (lf 3825541145)) (node (lf 103367511432038939215052822) (lf 1062938032275816462) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775554777) (lf 7748380186566983991310) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 121506572230797) (lf 6641602569237720039448) (lf 121506572230797) (lf 121506572230797)) (node (lf 499761) (lf 8043618184630142189620) (lf 499761) (lf 499761)) (node (lf 9224371956933029675162) (lf 1157554857747251238) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3350935) (lf 10334978070) (lf 3350935) (lf 3350935))) (node (node (lf 22542605918217) (lf 7822338307344378200092) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906183) (lf 9298122893429356281928) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257831) (lf 76974940848136) (lf 15638257831) (lf 15638257831)) (node (lf 3506477) (lf 9076897047244492931098) (lf 3506477) (lf 3506477)))) (node (node (node (lf 43433863553039) (lf 3309933) (lf 8707809067571555745862) (lf 43433863553039)) (node (lf 16174686381) (lf 9150368779262130241576) (lf 16174686381) (lf 16174686381)) (node (lf 6107619411) (lf 1157552656710696968) (lf 6107619411) (lf 6107619411)) (node (lf 64329148440629) (lf 91268860657676) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 3691241495) (lf 774698309201002512) (lf 3691241495) (lf 3691241495)) (node (lf 138001394393243) (lf 1135001672554086444) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973401685) (lf 1157552657516003348) (lf 5973401685) (lf 5973401685)) (node (lf 69827243499579) (lf 7748542316153569624078) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 86441664369572614550765582) (lf 918817895323631640) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1515681) (lf 9150485880549023481910) (lf 1515681) (lf 1515681)) (node (lf 14832853149) (lf 15839010924) (lf 14832853149) (lf 14832853149)) (node (lf 3244303) (lf 1107976775717404694) (lf 3244303) (lf 3244303))) (node (node (lf 128104447385737) (lf 6715371534432717832222) (lf 128104447385737) (lf 128104447385737)) (node (lf 129206509478091) (lf 1117004866230616140) (lf 129206509478091) (lf 129206509478091)) (node (lf 136904835915945) (lf 747672307484508168) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440961) (lf 8560181053094384680996) (lf 3440961) (lf 3440961)))) (node (node (node (lf 927837191354318991) (lf 3252619) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 134702859460773) (lf 9150485872852442087464) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762089264516544363790356) (lf 10805673996) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136355885252788) (lf 8707908114877520871436) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 2080612379) (lf 900799098767605776) (lf 2080612379) (lf 2080612379)) (node (lf 4094009373) (lf 9297996778346138517550) (lf 4094009373) (lf 4094009373)) (node (lf 14564368537) (lf 141303082745878) (lf 14564368537) (lf 14564368537)) (node (lf 114852675792889672658419804) (lf 747678904554274836) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319057) (lf 7526983236581629083676) (lf 1319057) (lf 1319057)) (node (lf 14228717765) (lf 981884782781349942) (lf 14228717765) (lf 14228717765)) (node (lf 8523603999) (lf 1157536168196784198) (lf 8523603999) (lf 8523603999)) (node (lf 3473693) (lf 1062977062656868374) (lf 3473693) (lf 3473693))) (node (node (lf 3020201997) (lf 7822203200455068467230) (lf 3020201997) (lf 3020201997)) (node (lf 121509793849541) (lf 9298239993616737894484) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727060930637) (lf 7748371176069194350600) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408201) (lf 8560235097389424853030) (lf 3408201) (lf 3408201)))))) (node (node (node (node (node (lf 1630345) (lf 3162443) (lf 127556503011396) (lf 1630345)) (node (lf 90673421238059478307602444) (lf 8043591150937750011934) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130305886871693) (lf 9298239994716249522262) (lf 130305886871693) (lf 130305886871693)) (node (lf 1639378441600868396) (lf 7748380183268449107976) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 26939175837705) (lf 3449251) (lf 26939175837705) (lf 26939175837705)) (node (lf 1098981675520925844) (lf 7896134297435675148328) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 119311307530389) (lf 891801246301208588) (lf 119311307530389) (lf 119311307530389)) (node (lf 66528440377431) (lf 7453151216593801478158) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 50031738724379) (lf 954842294296150032) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107357) (lf 9298059828740921819182) (lf 12685107357) (lf 12685107357)) (node (lf 51133398278219) (lf 10805788698) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067180253) (lf 6051225691885624573972) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 160532187643941) (lf 711654511487467548) (lf 160532187643941) (lf 160532187643941)) (node (lf 1468220762757857351) (lf 8043681238323460374586) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967038111) (lf 1157554859894734918) (lf 14967038111) (lf 14967038111)) (node (lf 3440927) (lf 8707601877799440515098) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13490135177) (lf 3424599) (lf 135253487173706) (lf 13490135177)) (node (lf 3288719399) (lf 7822347315643144585246) (lf 3288719399) (lf 3288719399)) (node (lf 5302214671) (lf 141300800765985) (lf 5302214671) (lf 5302214671)) (node (lf 1135039063399170220) (lf 7748542312855034740744) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 679959) (lf 3408255) (lf 679959) (lf 679959)) (node (lf 135252682408119) (lf 6641611587432091074604) (lf 135252682408119) (lf 135252682408119)) (node (lf 9003002018649834406036) (lf 9530515470) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136356019486902) (lf 9002704740385986658318) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 33537051025429) (lf 7600770210677578252312) (lf 33537051025429) (lf 33537051025429)) (node (lf 8523341879) (lf 9298122879135705120814) (lf 8523341879) (lf 8523341879)) (node (lf 138003676356819) (lf 1157559255659610148) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056895) (lf 127553281785876) (lf 1056895) (lf 1056895))) (node (node (lf 11745435815) (lf 8043591149838238384156) (lf 11745435815) (lf 11745435815)) (node (lf 57729259987013) (lf 8855355999663247949896) (lf 57729259987013) (lf 57729259987013)) (node (lf 1810649) (lf 1157559260223012968) (lf 1810649) (lf 1810649)) (node (lf 3424553) (lf 7748515301152875118618) (lf 3424553) (lf 3424553)))) (node (node (node (lf 112710479126669) (lf 3228003) (lf 137455463252086) (lf 112710479126669)) (node (lf 3288702993) (lf 1116979577463177246) (lf 3288702993) (lf 3288702993)) (node (lf 5436448841) (lf 9127862280) (lf 5436448841) (lf 5436448841)) (node (lf 1153054011597586608) (lf 693631310174011404) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 116558702772373) (lf 6346391609265000529936) (lf 116558702772373) (lf 116558702772373)) (node (lf 12416639129) (lf 810742499382820908) (lf 12416639129) (lf 12416639129)) (node (lf 122609976631495) (lf 88520618328084) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445854497302006923448) (lf 127552879132686) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 8117414157133615890572) (lf 7895990173451506008088) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 96718788214909369626001440) (lf 8855364995867386429492) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369947) (lf 17248583748) (lf 8389369947) (lf 8389369947)) (node (lf 3547567) (lf 1098962979258581014) (lf 3547567) (lf 3547567))) (node (node (lf 89464347826477860678565896) (lf 927827293601644572) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1044953874296258756) (lf 9298239987019668127816) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1908841) (lf 7231763262812585050120) (lf 1908841) (lf 1908841)) (node (lf 3424567) (lf 107763145932836) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1216014783430770703) (lf 3309935) (lf 9076743951245441122378) (lf 1216014783430770703)) (node (lf 1482805) (lf 8855256902879259574312) (lf 1482805) (lf 1482805)) (node (lf 119861130461395) (lf 1157560353292206088) (lf 119861130461395) (lf 119861130461395)) (node (lf 13724936103172250681428) (lf 127552744914956) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 13745439023113) (lf 9297942718657935556624) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126004373065261210) (lf 7896026214343152943150) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8120901717) (lf 141298250317846) (lf 8120901717) (lf 8120901717)) (node (lf 138004481663163) (lf 9224281842053018107918) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 999903581619609754) (lf 954846692342661144) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 9445588753034933305504) (lf 7896134305132256542774) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832738461) (lf 17249026170) (lf 14832738461) (lf 14832738461)) (node (lf 3457297) (lf 14093533206) (lf 3457297) (lf 3457297))) (node (node (lf 8560118009301034123400) (lf 756691607272882206) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128657491853515) (lf 963883578411368526) (lf 128657491853515) (lf 128657491853515)) (node (lf 136904835670185) (lf 1125974681820774408) (lf 136904835670185) (lf 136904835670185)) (node (lf 3178821) (lf 111061815083046) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 108862792384648) (lf 3293515) (lf 137452107808836) (lf 108862792384648)) (node (lf 103915460010125) (lf 8043600158137004769310) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629901) (lf 1135024762298269782) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057873101) (lf 111059801817096) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 82209907429036952849072136) (lf 3219847) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1499191) (lf 927833890671411240) (lf 1499191) (lf 1499191)) (node (lf 134704470319301) (lf 1157552656979132428) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826975260759) (lf 9529638926) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 6107389979) (lf 1116971880881782800) (lf 6107389979) (lf 6107389979)) (node (lf 16980091061) (lf 918829989951537198) (lf 16980091061) (lf 16980091061)) (node (lf 67626072694811) (lf 1157533966220705818) (lf 67626072694811) (lf 67626072694811)) (node (lf 139104127525053) (lf 8559982885914686996500) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 98967590600869) (lf 7822176177757792567324) (lf 98967590600869) (lf 98967590600869)) (node (lf 118211393167559) (lf 918836587021303866) (lf 118211393167559) (lf 118211393167559)) (node (lf 778321) (lf 1157540566511796298) (lf 778321) (lf 778321)) (node (lf 3178789) (lf 9076545766473557393434) (lf 3178789) (lf 3178789)))) (node (node (node (lf 110512261177481) (lf 3490139) (lf 134154512400466) (lf 110512261177481)) (node (lf 385039) (lf 7896161313535881281566) (lf 385039) (lf 385039)) (node (lf 122609439695047) (lf 141303753916449) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523472943) (lf 8560235080896750436360) (lf 8523472943) (lf 8523472943))) (node (node (lf 3557007381) (lf 3539327) (lf 3557007381) (lf 3557007381)) (node (lf 3825655861) (lf 783720901618548780) (lf 3825655861) (lf 3825655861)) (node (lf 65426915254295) (lf 891801246435426318) (lf 65426915254295) (lf 65426915254295)) (node (lf 66528440295481) (lf 90169483231246) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 85835946946058649289785356) (lf 8855148807692109463576) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12819325111) (lf 981880384734838830) (lf 12819325111) (lf 12819325111)) (node (lf 138003676356763) (lf 1157532867514368038) (lf 138003676356763) (lf 138003676356763)) (node (lf 2105597) (lf 137448886583316) (lf 2105597) (lf 2105597))) (node (node (lf 15503532199) (lf 819740902544556060) (lf 15503532199) (lf 15503532199)) (node (lf 57729259970569) (lf 8855365006862502707272) (lf 57729259970569) (lf 57729259970569)) (node (lf 1777825) (lf 1157560360003092588) (lf 1777825) (lf 1777825)) (node (lf 3195179) (lf 8707755000186771390490) (lf 3195179) (lf 3195179)))) (node (node (node (lf 112160656195725) (lf 3178857) (lf 9224434994127162933316) (lf 112160656195725)) (node (lf 7583703057) (lf 6715398561528040243240) (lf 7583703057) (lf 7583703057)) (node (lf 5436416017) (lf 891801246032773128) (lf 5436416017) (lf 5436416017)) (node (lf 8255365235) (lf 1044912086343401484) (lf 8255365235) (lf 8255365235))) (node (node (lf 954862087519273109) (lf 8043492064049366286352) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16711622837) (lf 900814491930394668) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061571270) (lf 1157516373631746068) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827377979483) (lf 137448483930126) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 34636696870927) (lf 8855256894083166552088) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564833) (lf 981883683269722164) (lf 1564833) (lf 1564833)) (node (lf 6241820701) (lf 17248600134) (lf 6241820701) (lf 6241820701)) (node (lf 3293449) (lf 891802890870751254) (lf 3293449) (lf 3293449))) (node (node (lf 128104447402149) (lf 8855419025868775440412) (lf 128104447402149) (lf 128104447402149)) (node (lf 1044953874296242312) (lf 1135017065716875336) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 66527500509225) (lf 8707502788712033533960) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440955) (lf 127554355527716) (lf 3440955) (lf 3440955)))) (node (node (node (lf 96217938927759) (lf 3457393) (lf 9224434997425697816650) (lf 96217938927759)) (node (lf 11363716799950966136868) (lf 8043618178033072422952) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1744981) (lf 1157503178955145228) (lf 1744981) (lf 1744981)) (node (lf 139104933028053) (lf 137448349712396) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 119307280490633) (lf 8043618164838932889616) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094124085) (lf 7379535394676855488558) (lf 4094124085) (lf 4094124085)) (node (lf 8120901657) (lf 108856349040662) (lf 8120901657) (lf 8120901657)) (node (lf 1135045110511911098) (lf 9076743918260092289038) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 270367) (lf 1116976278928293912) (lf 270367) (lf 270367)) (node (lf 1459212463857270853) (lf 927841587252805686) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523604059) (lf 1044942876494856260) (lf 8523604059) (lf 8523604059)) (node (lf 3408153) (lf 16509747222) (lf 3408153) (lf 3408153))) (node (node (lf 19998818348) (lf 7527046288075924013086) (lf 19998818348) (lf 19998818348)) (node (lf 59928551710789) (lf 1080977168723214414) (lf 59928551710789) (lf 59928551710789)) (node (lf 1117020816129196200) (lf 8559982879317617229832) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3342661) (lf 134151559610406) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 40134926016521) (lf 3490125) (lf 129755660517446) (lf 40134926016521)) (node (lf 846773498580074636) (lf 837756400565698590) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1062970472097415308) (lf 1117012562812010586) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104396091597) (lf 134149546344456) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 720655664502898824) (lf 3391869) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 65425170161703) (lf 9298122875837170237480) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311307415701) (lf 725160913396727822) (lf 119311307415701) (lf 119311307415701)) (node (lf 13798732086666477846614) (lf 945833992576483342) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 120409073901723) (lf 6715317487938654404632) (lf 120409073901723) (lf 120409073901723)) (node (lf 9298010295745849426076) (lf 9150512897748741242926) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 104576584825608357357895706) (lf 1107970178647597082) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513899808129212) (lf 91269397528596) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1368103) (lf 756690507761254428) (lf 1368103) (lf 1368103)) (node (lf 14430052551) (lf 963872583295090746) (lf 14430052551) (lf 14430052551)) (node (lf 729169) (lf 1157559258209747018) (lf 729169) (lf 729169)) (node (lf 3326245) (lf 111061009776666) (lf 3326245) (lf 3326245)))) (node (node (node (lf 24740957921293) (lf 3408225) (lf 134155988795496) (lf 24740957921293)) (node (lf 104465417232550) (lf 954849990877544478) (lf 104465417232550) (lf 104465417232550)) (node (lf 999912930287337614) (lf 1157503178686709768) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1974385) (lf 78074720927756) (lf 1974385) (lf 1974385))) (node (node (lf 46731190542357) (lf 7600743184681767469072) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825639465) (lf 7527082324569524437036) (lf 3825639465) (lf 3825639465)) (node (lf 65426781003799) (lf 945844441963970574) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955258445145505848) (lf 7231871352502177021966) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 86322065875085) (lf 7895963151853741735960) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819292319) (lf 1116988373556199470) (lf 12819292319) (lf 12819292319)) (node (lf 138003407790235) (lf 1157536166049300518) (lf 138003407790235) (lf 138003407790235)) (node (lf 3219847) (lf 9224416953340374351892) (lf 3219847) (lf 3219847))) (node (node (lf 1035927981531660455) (lf 7600959364060951412764) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 119310502125765) (lf 954873080621727816) (lf 119310502125765) (lf 119310502125765)) (node (lf 1917158) (lf 1157562559697469558) (lf 1917158) (lf 1917158)) (node (lf 3326251) (lf 8707809043382299934746) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1171471) (lf 3342697) (lf 8560199086184591867974) (lf 1171471)) (node (lf 16174686383) (lf 7822203205952626606120) (lf 16174686383) (lf 16174686383)) (node (lf 63228026200147) (lf 945844441561317384) (lf 63228026200147) (lf 63228026200147)) (node (lf 68727597867123) (lf 7305649320498383061004) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 30238650343447) (lf 756683910691487760) (lf 30238650343447) (lf 30238650343447)) (node (lf 1531963) (lf 981879285223211052) (lf 1531963) (lf 1531963)) (node (lf 1108007568621101254) (lf 1157533965818052628) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 68727731871803) (lf 8707745986390446866446) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 52231030431767) (lf 7822320290746845429784) (lf 52231030431767) (lf 52231030431767)) (node (lf 1548449) (lf 837769594705231926) (lf 1548449) (lf 1548449)) (node (lf 14832853205) (lf 17248698450) (lf 14832853205) (lf 14832853205)) (node (lf 3293453) (lf 891803990382395414) (lf 3293453) (lf 3293453))) (node (node (lf 128104984289445) (lf 1080949680932519964) (lf 128104984289445) (lf 128104984289445)) (node (lf 181425459003467) (lf 981896877409255500) (lf 181425459003467) (lf 181425459003467)) (node (lf 136905372803303) (lf 7453151213295266594824) (lf 136905372803303) (lf 136905372803303)) (node (lf 3350935) (lf 137449960325156) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13892837519) (lf 3178869) (lf 9003074072938827055186) (lf 13892837519)) (node (lf 134702591025317) (lf 7896107275837910876200) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610181) (lf 747686058225090572) (lf 64327403610181) (lf 64327403610181)) (node (lf 138555110105300) (lf 8707773006888699510796) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 972878685320454280) (lf 8043681215233716191248) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094074925) (lf 8043618181331607306286) (lf 4094074925) (lf 4094074925)) (node (lf 14564384921) (lf 115459526115350) (lf 14564384921) (lf 14564384921)) (node (lf 68727732084797) (lf 9224416950041839468558) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1319071) (lf 6641539521041959993372) (lf 1319071) (lf 1319071)) (node (lf 117111747322053) (lf 8855401025763917086774) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376054815) (lf 1157560357318737988) (lf 6376054815) (lf 6376054815)) (node (lf 3375389) (lf 945866977925742614) (lf 3375389) (lf 3375389))) (node (node (lf 3288703013) (lf 6862972508620426952734) (lf 3288703013) (lf 3288703013)) (node (lf 59928551661581) (lf 9298122900026426048596) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846250187) (lf 90169080578056) (lf 16846250187) (lf 16846250187)) (node (lf 3293511) (lf 7453376409769309945894) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 10268844169) (lf 3424597) (lf 115462277578826) (lf 10268844169)) (node (lf 1062952877763625100) (lf 9298059819944828796958) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 52232104534087) (lf 1135043453995942008) (lf 52232104534087) (lf 52232104534087)) (node (lf 1135039063399416012) (lf 7453376393276635529224) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 188437) (lf 3506557) (lf 188437) (lf 188437)) (node (lf 135802102669479) (lf 9298239969427482083368) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206549) (lf 747686058359308302) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905775308983) (lf 84671925010446) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 119859250954395) (lf 8043483061248158040088) (lf 119859250954395) (lf 119859250954395)) (node (lf 4228341791) (lf 9298113871936450363438) (lf 4228341791) (lf 4228341791)) (node (lf 138003542139083) (lf 909817295487451172) (lf 138003542139083) (lf 138003542139083)) (node (lf 8523800671) (lf 107762072190996) (lf 8523800671) (lf 8523800671))) (node (node (lf 161631296618535) (lf 7895990175650529263644) (lf 161631296618535) (lf 161631296618535)) (node (lf 1035945575865450695) (lf 981886981804605498) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1827037) (lf 1044950573076250706) (lf 1827037) (lf 1827037)) (node (lf 3260711) (lf 134150754304026) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1206988891270283277) (lf 3514795) (lf 135255768875116) (lf 1206988891270283277)) (node (lf 104465350049934) (lf 9298140884738121613342) (lf 104465350049934) (lf 104465350049934)) (node (lf 5436465229) (lf 725164211529007112) (lf 5436465229) (lf 5436465229)) (node (lf 111225898279994892218925104) (lf 8707502790911056789516) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 117108525703317) (lf 6420169578360718196752) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120639529) (lf 8043591158634331406380) (lf 8120639529) (lf 8120639529)) (node (lf 103367511432038389123694614) (lf 1157554856136638478) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905775456473) (lf 107761669537806) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 121508719730843) (lf 7527046284777389129752) (lf 121508719730843) (lf 121508719730843)) (node (lf 499745) (lf 7527172400960118521908) (lf 499745) (lf 499745)) (node (lf 9224371956933029609626) (lf 1157559255793827878) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3416479) (lf 891797393312530454) (lf 3416479) (lf 3416479))) (node (node (lf 57727112241189) (lf 8043699236229295472668) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147913) (lf 8855419050058031251528) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781959) (lf 7453115184498247565320) (lf 16577781959) (lf 16577781959)) (node (lf 3391797) (lf 9224470999834437779482) (lf 3391797) (lf 3391797)))) (node (node (node (lf 43433863667727) (lf 3342701) (lf 9002956972751445442630) (lf 43433863667727)) (node (lf 11879653521) (lf 9297942731852075089960) (lf 11879653521) (lf 11879653521)) (node (lf 7718232147) (lf 1062938031873163272) (lf 7718232147) (lf 7718232147)) (node (lf 68727597867093) (lf 107761535320076) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5838725143) (lf 7379481334988652527632) (lf 5838725143) (lf 5838725143)) (node (lf 138001528610971) (lf 7600869301964008489006) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973401673) (lf 1157554856539291668) (lf 5973401673) (lf 5973401673)) (node (lf 67627683373115) (lf 8560199055398266290190) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 105014032031887) (lf 7896134288639582126104) (lf 105014032031887) (lf 105014032031887)) (node (lf 2105529) (lf 9298059833138968330294) (lf 2105529) (lf 2105529)) (node (lf 14832804045) (lf 17248911468) (lf 14832804045) (lf 14832804045)) (node (lf 3293455) (lf 1125991174495322134) (lf 3293455) (lf 3293455))) (node (node (lf 6789194545579406164104) (lf 7379454321087469649950) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 129207314784459) (lf 1135019264740130892) (lf 129207314784459) (lf 129207314784459)) (node (lf 128108608430249) (lf 9126985736) (lf 128108608430249) (lf 128108608430249)) (node (lf 3473729) (lf 8707755005684329529380) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1187857) (lf 3277175) (lf 1187857) (lf 1187857)) (node (lf 134702859460757) (lf 9298059825442386935848) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762974726248130400632852) (lf 9396297740) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 138554908508340) (lf 5682263785514463297550) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 32437673631771) (lf 918813497277120528) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107757) (lf 837765196658720814) (lf 8389107757) (lf 8389107757)) (node (lf 16711885001) (lf 141303619682326) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792889672658288700) (lf 9932292116) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1351717) (lf 7600770212876601507868) (lf 1351717) (lf 1351717)) (node (lf 14228750533) (lf 9150666024534118629430) (lf 14228750533) (lf 14228750533)) (node (lf 14967070935) (lf 1157540566243360838) (lf 14967070935) (lf 14967070935)) (node (lf 3490077) (lf 90170288537626) (lf 3490077) (lf 3490077))) (node (node (lf 7315234853) (lf 8043564129339985739806) (lf 7315234853) (lf 7315234853)) (node (lf 130305886871749) (lf 1080980467258097748) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930605) (lf 8560027915313891016712) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424585) (lf 9076743931454231822374) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 1368207) (lf 3195211) (lf 129755526299716) (lf 1368207)) (node (lf 97318390243469) (lf 810734802801426462) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629957) (lf 1080981566769725526) (lf 130306960629957) (lf 130306960629957)) (node (lf 1639371844329504812) (lf 9076545756577952743432) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 44531361882121) (lf 3473785) (lf 44531361882121) (lf 44531361882121)) (node (lf 1098979476296204436) (lf 8855364989270316662824) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 121510330785989) (lf 1157533965281181708) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827109511255) (lf 693632409685639182) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 3959676955) (lf 9298122862643030704144) (lf 3959676955) (lf 3959676955)) (node (lf 16980091067) (lf 900815591442022446) (lf 16980091067) (lf 16980091067)) (node (lf 52232909905995) (lf 10335821850) (lf 52232909905995) (lf 52232909905995)) (node (lf 139105067180221) (lf 6125012668180596998164) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 160532187676709) (lf 6715371533333206204444) (lf 160532187676709) (lf 160532187676709)) (node (lf 179225630408775) (lf 8855337977568157040698) (lf 179225630408775) (lf 179225630408775)) (node (lf 14966972575) (lf 1157559257941311558) (lf 14966972575) (lf 14966972575)) (node (lf 3473695) (lf 9076536759274302636058) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13490266249) (lf 3539287) (lf 137452510462026) (lf 13490266249)) (node (lf 3154436111) (lf 8043708244528061857822) (lf 3154436111) (lf 3154436111)) (node (lf 6375989319) (lf 141302814277665) (lf 6375989319) (lf 6375989319)) (node (lf 8523751503) (lf 8560199052099731406856) (lf 8523751503) (lf 8523751503))) (node (node (lf 679963) (lf 3441023) (lf 679963) (lf 679963)) (node (lf 135252279746726) (lf 7600842279266732589100) (lf 135252279746726) (lf 135252279746726)) (node (lf 9003002018649834291348) (lf 17248141326) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 135805122822326) (lf 9076491716680959082510) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 51129237069845) (lf 7822131139562495524888) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228243487) (lf 963865986225324078) (lf 4228243487) (lf 4228243487)) (node (lf 122610245066907) (lf 1157560355171254308) (lf 122610245066907) (lf 122610245066907)) (node (lf 1056893) (lf 129752305074196) (lf 1056893) (lf 1056893))) (node (node (lf 127005338443943) (lf 7379517370382741323804) (lf 127005338443943) (lf 127005338443943)) (node (lf 40136939708425) (lf 9150503904843137646664) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105565) (lf 1157560359734657128) (lf 2105565) (lf 2105565)) (node (lf 3457321) (lf 8560172040397571784730) (lf 3457321) (lf 3457321)))) (node (node (node (lf 112711552868493) (lf 3260771) (lf 9076843027138708570180) (lf 112711552868493)) (node (lf 7583703085) (lf 1134993975972691998) (lf 7583703085) (lf 7583703085)) (node (lf 7583965261) (lf 17248092168) (lf 7583965261) (lf 7583965261)) (node (lf 7986913395) (lf 9395421196) (lf 7986913395) (lf 7986913395))) (node (node (lf 954862087519273109) (lf 7379409277394614468624) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16711622839) (lf 819749698637578284) (lf 16711622839) (lf 16711622839)) (node (lf 135804653068499) (lf 725164212334313492) (lf 135804653068499) (lf 135804653068499)) (node (lf 9445854496202495295672) (lf 129751902421006) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1302559) (lf 8855220865286147522584) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 927840487741177908) (lf 1564861) (lf 1564861)) (node (lf 6241869853) (lf 13288128545) (lf 6241869853) (lf 6241869853)) (node (lf 3383707) (lf 1125984577425457174) (lf 3383707) (lf 3383707))) (node (node (lf 97318121824421) (lf 7896161312436369653788) (lf 97318121824421) (lf 97318121824421)) (node (lf 972888033719779464) (lf 1080973870188331080) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 66528037642313) (lf 7305550239107557474312) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522871) (lf 108862657576996) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10671497359) (lf 3342703) (lf 9224317903835385970762) (lf 10671497359)) (node (lf 64325524299813) (lf 9150404808059149271080) (lf 64325524299813) (lf 64325524299813)) (node (lf 14363033811) (lf 1125988426656464904) (lf 14363033811) (lf 14363033811)) (node (lf 13724936103172250681396) (lf 129751768203276) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 84628054252200188107210772) (lf 810727106220032016) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 137451571470490) (lf 9150404811357684154414) (lf 137451571470490) (lf 137451571470490)) (node (lf 5973385241) (lf 141298384551958) (lf 5973385241) (lf 5973385241)) (node (lf 138555311341786) (lf 8560235084195285319694) (lf 138555311341786) (lf 138555311341786))) (node (node (lf 8191210140627843104910) (lf 8855401009271242670104) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1613893) (lf 8855364996966898057270) (lf 1613893) (lf 1613893)) (node (lf 1826911) (lf 891820489163980868) (lf 1826911) (lf 1826911)) (node (lf 3490065) (lf 15570108438) (lf 3490065) (lf 3490065))) (node (node (lf 8560118009301034107016) (lf 6420241643651337650206) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128657491869899) (lf 981897976920883278) (lf 128657491869899) (lf 128657491869899)) (node (lf 1117024664621465800) (lf 84671522357256) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3195205) (lf 115459861659686) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1122313) (lf 3342667) (lf 111063962566726) (lf 1122313)) (node (lf 130304812884133) (lf 819742002056183838) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062970472097464516) (lf 9150666044325327929434) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057873069) (lf 115457848393736) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 82209907429036952849055752) (lf 3244411) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 31339772698647) (lf 954855488435683368) (lf 31339772698647) (lf 31339772698647)) (node (lf 117112149942421) (lf 1157554856002420748) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826975260727) (lf 882783596853772302) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 102815008792731) (lf 1134986279391297552) (lf 102815008792731) (lf 102815008792731)) (node (lf 12684992669) (lf 7822347324439237607470) (lf 12684992669) (lf 12684992669)) (node (lf 67626072629275) (lf 1044923634571608090) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445872513900345131228) (lf 9002704743684521541652) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11544101029) (lf 7895963154052764991516) (lf 11544101029) (lf 11544101029)) (node (lf 127007486189767) (lf 8855364999165921312826) (lf 127007486189767) (lf 127007486189767)) (node (lf 761945) (lf 1044946175029739594) (lf 761945) (lf 761945)) (node (lf 3195173) (lf 9224119719063502241818) (lf 3195173) (lf 3195173)))) (node (node (node (lf 110512261243017) (lf 3539291) (lf 135254024044626) (lf 110512261243017)) (node (lf 3154436111) (lf 8043735266125826129950) (lf 3154436111) (lf 3154436111)) (node (lf 113813078204559) (lf 725156514947497992) (lf 113813078204559) (lf 113813078204559)) (node (lf 201219084517422) (lf 8707809033486695284744) (lf 201219084517422) (lf 201219084517422))) (node (node (lf 5704491029) (lf 5829855753602429288464) (lf 5704491029) (lf 5704491029)) (node (lf 3825655849) (lf 6715425585324827770924) (lf 3825655849) (lf 3825655849)) (node (lf 65427317907539) (lf 1157533965415399438) (lf 65427317907539) (lf 65427317907539)) (node (lf 113643749955258445950943320) (lf 7305649321597894688782) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 85837127663781805736280084) (lf 9297870665461944008728) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819325103) (lf 9150666020136072118318) (lf 12819325103) (lf 12819325103)) (node (lf 138003407855819) (lf 891803996489564198) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105593) (lf 9076680871163843870740) (lf 2105593) (lf 2105593))) (node (node (lf 12282355879) (lf 8043618171436002656284) (lf 12282355879) (lf 12282355879)) (node (lf 99135754527527676485877828) (lf 9150512912042392404040) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1153043565163249824) (lf 1157560360539963508) (lf 1153043565163249824) (lf 1153043565163249824)) (node (lf 3244331) (lf 9002902905366661087258) (lf 3244331) (lf 3244331)))) (node (node (node (lf 112161729937549) (lf 3211625) (lf 9076897070334237114436) (lf 112161729937549)) (node (lf 11879702701) (lf 6862972514117985091624) (lf 11879702701) (lf 11879702701)) (node (lf 7583965201) (lf 1157533965012746248) (lf 7583965201) (lf 7583965201)) (node (lf 7986896979) (lf 1062926485121318924) (lf 7986896979) (lf 7986896979))) (node (node (lf 2080579607) (lf 711647914417700880) (lf 2080579607) (lf 2080579607)) (node (lf 12416524441) (lf 918828890439909420) (lf 12416524441) (lf 12416524441)) (node (lf 999917878962176198) (lf 10805739540) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 69827377979451) (lf 7305793436785970806798) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 52228882915343) (lf 9297978751853001097240) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105535) (lf 1080962875072053300) (lf 2105535) (lf 2105535)) (node (lf 8389369933) (lf 13557309514) (lf 8389369933) (lf 8389369933)) (node (lf 3326217) (lf 945846087204503574) (lf 3326217) (lf 3326217))) (node (node (lf 128105521160359) (lf 9150566931048665137180) (lf 128105521160359) (lf 128105521160359)) (node (lf 1663051) (lf 8855365009061525962828) (lf 1663051) (lf 1663051)) (node (lf 1621361844068098120) (lf 5682263782215928414216) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3473723) (lf 129753378816036) (lf 3473723) (lf 3473723)))) (node (node (node (lf 113810124972175) (lf 3482023) (lf 9076897073632771997770) (lf 113810124972175)) (node (lf 11363716799950966136852) (lf 837761898123837480) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 64327135158341) (lf 1157506477490077708) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028021) (lf 7453376395475658784780) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 119309428007061) (lf 7600959357463881646096) (lf 119309428007061) (lf 119309428007061)) (node (lf 4094124077) (lf 7527109347266800336942) (lf 4094124077) (lf 4094124077)) (node (lf 14564384981) (lf 141300532297750) (lf 14564384981) (lf 14564384981)) (node (lf 138004414546106) (lf 9224317870850037137422) (lf 138004414546106) (lf 138004414546106))) (node (node (lf 270365) (lf 1134990677437808664) (lf 270365) (lf 270365)) (node (lf 178125984563269) (lf 7896161326730020814902) (lf 178125984563269) (lf 178125984563269)) (node (lf 6376087583) (lf 1157552660737228868) (lf 6376087583) (lf 6376087583)) (node (lf 3424537) (lf 16778215446) (lf 3424537) (lf 3424537))) (node (node (lf 19998916652) (lf 7600833264370896437278) (lf 19998916652) (lf 19998916652)) (node (lf 42336231399437) (lf 1117005965742243918) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664621220008) (lf 9002704737087451774984) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3162439) (lf 135251071254566) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 40134926082057) (lf 3277139) (lf 134153707094086) (lf 40134926082057)) (node (lf 1062952877965025444) (lf 7600959365160463040542) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1695823) (lf 9298276037806919712880) (lf 1695823) (lf 1695823)) (node (lf 139104396091565) (lf 135249057988616) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 792721505079378060) (lf 3416479) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 65424633159703) (lf 963862687690440744) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771093) (lf 88520215674894) (lf 134704738771093) (lf 134704738771093)) (node (lf 13798705064518622036022) (lf 1044913185855029262) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 102265185861787) (lf 7526974227183351070744) (lf 102265185861787) (lf 102265185861787)) (node (lf 1564735) (lf 9298086850338686091310) (lf 1564735) (lf 1564735)) (node (lf 121510733439179) (lf 1107970179386490906) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872510601273245884) (lf 7305658332095684329492) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 30239724216359) (lf 6641602571436743295004) (lf 30239724216359) (lf 30239724216359)) (node (lf 15503794375) (lf 8855419042361449857082) (lf 15503794375) (lf 15503794375)) (node (lf 729121) (lf 1107996569813041226) (lf 729121) (lf 729121)) (node (lf 3162407) (lf 115459056353306) (lf 3162407) (lf 3162407)))) (node (node (node (lf 42333143965709) (lf 3440993) (lf 135255500439656) (lf 42333143965709)) (node (lf 96768768655502) (lf 8043744273325080887326) (lf 96768768655502) (lf 96768768655502)) (node (lf 113813011087502) (lf 1157506477221642248) (lf 113813011087502) (lf 113813011087502)) (node (lf 7584194665) (lf 7305550241306580729868) (lf 7584194665) (lf 7584194665))) (node (node (lf 46732801155093) (lf 7822104113566684741648) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639449) (lf 7600869300864496861228) (lf 3825639449) (lf 3825639449)) (node (lf 65427317907479) (lf 1044923633766301710) (lf 65427317907479) (lf 65427317907479)) (node (lf 113643749955257345633878072) (lf 7305658328797149446158) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 103914386186389) (lf 9297915701458217795608) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819226783) (lf 1135002772065714222) (lf 12819226783) (lf 12819226783)) (node (lf 9224371956933029675210) (lf 1157540564095877158) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3252619) (lf 738675003700232214) (lf 3252619) (lf 3252619))) (node (node (lf 1384489) (lf 7896107269240841109532) (lf 1384489) (lf 1384489)) (node (lf 128106595147973) (lf 8855401035659521736776) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577798375) (lf 5239505895649074839560) (lf 16577798375) (lf 16577798375)) (node (lf 3391789) (lf 9224416956638909235226) (lf 3391789) (lf 3391789)))) (node (node (node (lf 25840603766799) (lf 3178861) (lf 9002920943954426413126) (lf 25840603766799)) (node (lf 11879686313) (lf 7895990182247599030312) (lf 11879686313) (lf 11879686313)) (node (lf 6107603027) (lf 1157540562082611208) (lf 6107603027) (lf 6107603027)) (node (lf 66528306159669) (lf 7453223273088327909388) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 47830836387863) (lf 6420241635954756255760) (lf 47830836387863) (lf 47830836387863)) (node (lf 8254873627) (lf 1080958477025542188) (lf 8254873627) (lf 8254873627)) (node (lf 1108007568553951430) (lf 1157536164841340948) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69827243696219) (lf 7748524301755060109326) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 86441664369572614550798358) (lf 900803496814116888) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105533) (lf 7896107283534492270646) (lf 2105533) (lf 2105533)) (node (lf 14832853197) (lf 15570575464) (lf 14832853197) (lf 14832853197)) (node (lf 3326221) (lf 945847186716147734) (lf 3326221) (lf 3326221))) (node (node (lf 101716168319113) (lf 1116978477951549468) (lf 101716168319113) (lf 101716168319113)) (node (lf 181425459019851) (lf 9298239989218691383372) (lf 181425459019851) (lf 181425459019851)) (node (lf 132506789404873) (lf 9076464691784659927048) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375425) (lf 7305793448880598712356) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13892968591) (lf 3277173) (lf 9224435001823744327762) (lf 13892968591)) (node (lf 134702591025301) (lf 8043681228427855724584) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327672045637) (lf 1157516373094875148) (lf 64327672045637) (lf 64327672045637)) (node (lf 138555110105268) (lf 8707809035685718540300) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 7969822190145161560200) (lf 8855337954478412857360) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4094074909) (lf 8855274920576303972398) (lf 4094074909) (lf 4094074909)) (node (lf 14564368585) (lf 127554154201110) (lf 14564368585) (lf 14564368585)) (node (lf 68727329366077) (lf 9224434964440348983310) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319069) (lf 6715326497336932417564) (lf 1319069) (lf 1319069)) (node (lf 116561924391109) (lf 9298122883533751631926) (lf 116561924391109) (lf 116561924391109)) (node (lf 8523604047) (lf 1157562556342026308) (lf 8523604047) (lf 8523604047)) (node (lf 3391773) (lf 1062960569982205974) (lf 3391773) (lf 3391773))) (node (node (lf 7315267629) (lf 7379481342685233922078) (lf 7315267629) (lf 7315267629)) (node (lf 100344827939109294114947140) (lf 963886876946251860) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 137454793089226) (lf 7231862342004387381256) (lf 137454793089226) (lf 137454793089226)) (node (lf 3342663) (lf 7748524314949199642662) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 11342585993) (lf 3490133) (lf 127556905664586) (lf 11342585993)) (node (lf 8707709976289488437388) (lf 900806795349000222) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5302214727) (lf 88520082333708) (lf 5302214727) (lf 5302214727)) (node (lf 1135039063399415980) (lf 7748524298456525225992) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 221205) (lf 3539325) (lf 221205) (lf 221205)) (node (lf 135802505322663) (lf 1080956278002286632) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470204565) (lf 1157516373229092878) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805189939383) (lf 7305604285601620901902) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 119859250970779) (lf 702645113209454616) (lf 119859250970779) (lf 119859250970779)) (node (lf 8523341883) (lf 954858786970566702) (lf 8523341883) (lf 8523341883)) (node (lf 121510733373595) (lf 1157536165915082788) (lf 121510733373595) (lf 121510733373595)) (node (lf 8523800639) (lf 108861583835156) (lf 8523800639) (lf 8523800639))) (node (node (lf 161631833489447) (lf 9297942725255005323292) (lf 161631833489447) (lf 161631833489447)) (node (lf 1646665) (lf 9298239979323086733370) (lf 1646665) (lf 1646665)) (node (lf 1827033) (lf 1157559258746617938) (lf 1827033) (lf 1827033)) (node (lf 3309863) (lf 135250265948186) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1207006484530069517) (lf 3539297) (lf 137454792163436) (lf 1207006484530069517)) (node (lf 3288719401) (lf 981871588641816606) (lf 3288719401) (lf 3288719401)) (node (lf 5436465225) (lf 1157516372826439688) (lf 5436465225) (lf 5436465225)) (node (lf 140753663525096) (lf 9224011624975863758860) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 117110136316053) (lf 7600761199080276983824) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120639513) (lf 8855247897879028072492) (lf 8120639513) (lf 8120639513)) (node (lf 119311441748167) (lf 1157559254183215118) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775456441) (lf 108861181181966) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 121506572181645) (lf 7822194189957278826520) (lf 121506572181645) (lf 121506572181645)) (node (lf 466993) (lf 900818889976905780) (lf 466993) (lf 466993)) (node (lf 1810525) (lf 1157560355305472038) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 945840589646282774) (lf 3449251) (lf 3449251))) (node (node (lf 57727112241161) (lf 918820094346887196) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906181) (lf 9298140907827865796680) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 7748263089678137262088) (lf 16577781927) (lf 16577781927)) (node (lf 3424565) (lf 91270471270436) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1215997190170869775) (lf 3211631) (lf 9224317901636362715206) (lf 1215997190170869775)) (node (lf 16174686377) (lf 783718702595293224) (lf 16174686377) (lf 16174686377)) (node (lf 7718264915) (lf 1157554855733985288) (lf 7718264915) (lf 7718264915)) (node (lf 68727597867061) (lf 108861046964236) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5838921751) (lf 7600842263873569800208) (lf 5838921751) (lf 5838921751)) (node (lf 104466222637210) (lf 810743598894448686) (lf 104466222637210) (lf 104466222637210)) (node (lf 8120901719) (lf 1157559254585868308) (lf 8120901719) (lf 8120901719)) (node (lf 13946306041455445950522) (lf 8707773007988211138574) (lf 13946306041455445950522) (lf 13946306041455445950522))) (node (node (lf 122606218076303) (lf 8855364980474223640600) (lf 122606218076303) (lf 122606218076303)) (node (lf 1450145) (lf 900819989488533558) (lf 1450145) (lf 1450145)) (node (lf 16980353237) (lf 16375881844) (lf 16980353237) (lf 16980353237)) (node (lf 3326223) (lf 13153894422) (lf 3326223) (lf 3326223))) (node (node (lf 8560118009301034123428) (lf 7895963155152276619294) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1053962173398221003) (lf 7896161339924160348238) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 136905372803273) (lf 891787497707847688) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506497) (lf 8707809048879858073636) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9346855575561) (lf 3375481) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322458773) (lf 900812292907139112) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400518164) (lf 17248124940) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1135043461982617780) (lf 6124985643284297842702) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 50029859676187) (lf 7822347307946563190800) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107741) (lf 7600959373956556062766) (lf 8389107741) (lf 8389107741)) (node (lf 14564270233) (lf 141303753916438) (lf 14564270233) (lf 14564270233)) (node (lf 114852675792889672121417788) (lf 891794094777614356) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 29140078370853) (lf 7822131141761518780444) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 1080963974583681078) (lf 1630279) (lf 1630279)) (node (lf 14967070927) (lf 1044943976006484038) (lf 14967070927) (lf 14967070927)) (node (lf 3522845) (lf 7231862351899992031258) (lf 3522845) (lf 3522845))) (node (node (lf 7315365933) (lf 8855220868584682405918) (lf 7315365933) (lf 7315365933)) (node (lf 112713566560397) (lf 1117009264277127252) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722466349) (lf 91268592222216) (lf 62129722466349) (lf 62129722466349)) (node (lf 3457353) (lf 108864805060676) (lf 3457353) (lf 3457353)))))))
set_option maxRecDepth 524288 in
private def p37659 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cbc39685a706c20d5c10a8625082234948dac49f0ce934968da8d2496ab1cbc396835d06ae2d5433a828296ab17c42f9872d1706169c2d08357069e02fc0608951135a471c172853d16aa2dec08286d51a3146d63978b810e5a2e0c1ae83572369471e3978b8109da0afc05481710e5a2e0c4d6855305fe03e409787770e7a1db4075800f106a1cc45bf872306c60d848e3861316c2013422380990b3601ac0338b6d0af2283a8e3c00f0e621cb42d5836106ba18948d9840b079a079c5af801714d5470e8e180a9006617e43978b810e622dfc3968b8302fa08445638193048e0bf410287b90e821dec6b0865d16e602fc0608951135a05c48e2c5530265470e01985f90e5e2e043988b7f0e5a2e0c39185ab0b4e47040be8211158e189412382fd040a102c3dc84a70e822dcc44d865d0a961c028e0c72f17021cb45c1835d06ae0a2c8dbcb390cbe35828d9d1b300661714054872f17021cb45c187310e462b1c30f862505fa16cc2f883e90816179c351839f236e46fc33a8677017e03044a889ad02e20afc27685530d6e04cc89a8880a37f36bc6b98db10c9a46f61b791bb8b621f948dcc88b108146de3978b810e5a2e0c1ae83570ca646d632f8283167146ce3978b810e5a2e0c39885a706c20d5c10a861f0c4a16cc2f985e708220dd433a8b730cba34928d8c73116fe16841b0834f047210e48d7caeb0c562db2055ccdf06ae169c1b18145135a46b40558950a35b16ac1b1835d01e53496648836106ae349410a81fb158d46ae1148d3aa353107c6c550bb87de42ea3a4c88b0e91469e39686e7234b14cc86d51078f42441c1c451a386c20d3c0058009046546861348186a33f0c8415683448ad3151c2b49168a33b095c0c581dca3371ca426f85690b35466626f872905660c843459197868a1ad48b687daa2d345a409951958b4210ea8c9c34f0b42059a8c8c59b0e422284419518f8f7a09c28b7c33322dd463623385389247016c02c8922a317093c10d518986ea0f1a8c3c4f70949285e2bf9183142e16bc1ec8c8389ee0df2640cc8119060d928c2c3750aba1042322c7310c89460e2aa855706f946064928057128145fe3ec8344a11316c484481eca2fb18dc318517781c2252250bd1770b5d27de50b805b00b227da50bca1700ae2bfa8bdc18b03cd44fe89f86a2a2f31df416c87430fa145de1da8434a2eb44fc35051738bee16d28b8c745107d45be0d182a0a2db1cfc44151698b361ddc44b8834949b29ac1948a4c8a8315042b49168a2d705dc2b28049028545a626d84530b3611ec41a9167912e206a41dc7431076166a40ac54f0c0208141fc87bb107a2052450c8a31141459644b87bca2c7079400583caa2c317c4311515f8bca1b1a89cd1390f7145762f88620a2b7095c184818b042945660bc91410b560d928abc13304e21de48aac8850f7d454e0c5915186120a0a8a7c5bb0b6903c60bc80f082c705d40b1514d86ea0f32666c5f10b69332e6658ccd06c9452e1399149839206428a3c0c3019613ec8a0514587a642de85b81eea28705e427f80f4a28305e407a47598eb22234403513f8b7e16f400650e58b6243940ce513d80ca1d6c3f9513785fe44da89dc0650f361d6e43d875a8f93228c3e4513990de1dea89bc7270aa60d1409987d9226b225c3bb5133868a21b443787dca2631c9c3958604a25f123c234512d912e21a2447c87b111d44ae2cd8829114620ca894c3b70739208e4518822a24f1eac42bc88b10ad449685b83d4a2471ccc42b8602a24309fc0c9511f8e621cb45f8862917d52c2e3968aab16154476398872d166e2ccc2fd8b0ca23719242d847f5a1fe0e1a3d7c8310fe91cde39b87aea233089c0f85117833a061487cd0cf0f2d1ed6398872f21f11cee39d87b4a22b1ed41b791138e761fb2888c3d7216e07c2887d0ad070d44360d0910b8e761e82884c7a10716441e39d87f6a20b22343ac5103884242f2880c7310e5e179c2f4839f036e0e1c0ce90ff8fea20c43cf50fd873e0e941bc8d74a1f70eac0008c6496fb1cc439785cb0b9a2df287cc5cb0b9a300a85ed0bd0b61202643d8808a1ef1cec3ca50e38e621cb487150f587fe0df2879c1fd21e3061c877d0cf0f5543b62db85b91b5e12c46c34b678c5a18a45b3481990622062875c5b1108e205e4318816a1d308a40f650e78b6243963cc888d1085438e1fe861ca1c308bc0d050df883e362286ec3a5070d436e68490d9814633aa86bc72f06ba0d3c86ac2a10d45434e398872f0b5616e41e385eea1a3123433a50cf91161e32866c88b0ea1432e24780caa1931ce41ea50c7a10e2022862c72f0e5a124433a50c380420262860c693166942fe3458beea17b2124850d0b507ad2aae398872d21422aaa85dc3d5217342a41b750b78f6642d6418880c8e7320342d88739109142ce114909f20fd42c61eb90af871642b684a8806a1570f541b990a9900a429e44587e4a14b1cbc26486a0a14706dc0ce50a18e621cb42ff860116612aae55585fb1551427e3d687350f32067284ec297033d426e1f68372a13316c41c590979086425644687f08f5f1ebc0f750938b6242240f8509190f61eba847c8450b6142366c3841f1b29422e2d890898f5e421e43d8844a10b41fc0d090838f5a42064468798a0ff08a40f8507d8452068283dc41f07ad) (ReplayFast.packedGroup 6 0xe248f2c37123c7429c3f751cf857a0afc535802f12a130a60558c5f1b460ef41e1873116fe47648ef886b0e7e220c3b78c290e5e2e043968b830e4616ac2d386b70d6a194c32f91cf094e2ce407480bf12a1477e055873116fe1c8c2d385a10c7a111c220844f16c22db44758415012210ea8ecc24b049a29ac01688eaa39f1a0405585ab0b42368c1de8d8509aa12e45bc51b781561cc45bf872d17060dd45b085fb18be0f0c6d1433f81f202ac3978b810e622dfc3968b830e4616ac2d3836306ae02a425381410ca626b435b91c30246220c2fe85fb0e7e2b1c5b08763082a011c475824d044b113c04740ab81561cbc5c087310e5a16ac2d3861d044a0cfc27284e909da2dcc5af895106ea128425180bf0ced2dee126863c867f0894398872d015618748db85f90e5e2e045c187230b56169c2d091cf01520cfc329865d0cbe2dcc59c84a1017e03041b383fd06ea25444d68b5f02e2154c17f91d90e7a1ddc44a812f0dfe03e429c8b7b0a1a143c6c651d98e622dfc225872f17020afc0b887230b5616843b687fb1102039c1d786b509721a042688b78867f473c05491b70bf21cbc5c0873116fe1cb45c1872306c60d848ec89ad02de154c17f91c30e020cfc15e82bf112a227453589510e7a1d0c434877d0c7a04cc225844f00662d7c475802f013547668e780a90e621cb4055861d0c3e46dc2fc872f17022dfc39191d90d6e220444188890e7a1cfc3a1889510d61dcc8ef895102e203ac00791d111d64786126844f0c79477e3968b830e4602f405d8b731672152c8eec2f90e01476615f82b912a202ec59c51cf844a1cc439680ab0c3a187c2d3836306ae473c8ec91db935a01240a251d9a36e17e43978b810e622dfc3968b830e4616ac1b1835d0aa60bfc38091c3112a0cfc15e82bf0e7a29ac4a8886901ee18f4017844b16bd473e3978b810e5a2e0c2d585a70ca619742528b72a3870bfc2a986b70e0222042ccc89711290896398872d0156187430f91b70bf21cbc5c08b7f17061c8c2d3836306ae089453582bd0496166405491cf23b21adc44088830e7a1cfc44a886b0c7a1644227870111d60bfc02391c2a3b31664054872f170216ac1b1835d23af13b48eac0f312a1473e2cc80a90e5a1cbc5c08b8306ba0d5c329865f050a2ce2669d08b03dd16663978b81044a29ac15e84510e621cb4055861d0c3e46dc5c187230b560d8c1ae91cf16e6334c8ea91d70d6e197c59c859923b24744475801112a202fc07b51d186c60d848e851d98e621cbc61b8c5b091e434e86985e88b331cc45bf824b0e5e2e0415e91b70bf21c8c00781c50f4a1e9c39f874110d61dc431e85990896113c0758b5f11d600ac4a851d78e461cb45c1872f170246dc228822514d60af48e78cd316e61cc45bf824b015618742fc85ab0b2a137c274863d16f22d7c43583750e7e16d43d28393038a003c1e351d58e622dfc125872f17020af439680ab0c3a187c8db85f90e460d8c1b08883110e1cfc3a0886b0f4e18f40e2844f001e23ac8e8c0470135473e32e84e50a961adc8dfc47d22ce2202669c2250e621cb4055861d07d2187c0f991b70e5e2e045c18b7319a6336c248848f1b4a35bc32f911ba39e0dca669cb730e5e2e041f4872d17061cc42f485b70bde0e7c1ba8cd304ca197c33b91a7237d334e8e88cd3218a469c6b98d77223621048e9c7330f1a061a8e8c36b239f1fb487b8186844b1cc439680ab0c3e1cbc1ae8357044a19dc862818b0501470687c819ea2271e4c3cac8310fd508968e087310e5a02ac30f835d044a473a0c0cd231ade06043ca911306e508963978b8116be13a43988b7f08961cb48db85f917061c8c1b0834f0cbe0ae46d286b70bce16ec4418d3d0e7e21ac31e8225046a2baa8e0c0ab238217742da51c181561cc4396861f0c3a47048db872f17022e0c1ae8da50cbe473e8a98b38a3831cbc39685ab0cea16d41ba85dd238146de055872f17021cc45bf872d0b5617142e485c714d62d7c8db861f0c3a19d48d891cd86ea0f128e5c5c10b6946de3978b810e5a2e0c3988b7f0b9229ac1ae80ab0c3e454c8db51c7910a22628e1c145135947061e291b18e5e1cb41b0835d0b6a19dc2e08b558316077a055c35701560d745aa872f0e5a4704140867681572d541ae8357238602ac3dcc653050902ae055817d0be616cc2fc873116fe1cb45c187230b5600cc1088ac70c4a471c12382fd040a102c3db87b90e7a1d04434889b0e02164431e91b10b8a00041e640aba3862d542f985b30bf21cbc5c0873116fe1cb45c187230b4e0d8c1ab8145135a154c17f8701112a1cf443480ab0cea471c8c2862516c2062c2238a6b0496172431e51c396aa1cbc5c0872d17062ce433b865f238602aa5aac5f90e5e2e043968b830e4602a45aa817d23962ce40c9865f05f20ae4309827116c21efc2a7873f11321c028e5cb552366470c2f985b30e5e2e043988b7f0e5a2e0c6b0865d16e6471c8c28625031629ac2f491c98b9235628e3c72f17021cc45bf8b5f0bce171c6ac51b38e5e1cb4692c27f0ced2d5605485f90e5e2e043968b830e4634945aa8b390cbe0be415c91b30c262d842a7870111321cfc3df826ea3671cbc5c0872d170634945aa8b390cbe19dc2d986a30be21cc45bf862523660fa42058da50b8e46fa692c5f30e62)) (q (ReplayFast.packedGroup 6 0x2de432f8b39044a2d842fd8da3042e1cc4397818b0bdd29ae1b380a9094d08963978b810cfe254415f817103322d7c274873116fe112c8c78a6b0066012402389ad11d6093411287610ec61d9439e873f0e821ddc3b787dd107205540744a6ba31e1cbc5c0872d17062de432f8b390cfe254415f873116fe06645af85c709d2112c05585a706c20d5c20a821f06ce05f40c583b314d6200c12581c50f531d143d44b798e5e2e0433f8951057e06043988b7f03322d7c2e384e9089602ac3968b830e46169c6d586b70bf6221c5b087410ffe463c1d98b7906ce10528c7c67f12a206645af800f00264744475467f867e1cc45bf872f170206645af85c709d202ac3968b830e460d841ab91af236e46b405480bf017a2ce44d682f905721adc33f8881043e1cf40be918ea36f0cfc3978b810e5a2e0c32f8c29167146be0c0833f0e622dfc3978b8103322d7c2e380ab0e5a2e0c2d5836306ba0d5c56385fd1b4636ac32f8b39017e0a2c07b8cdb83b6063a0c0c33f0e622dfc3978b8103322d7c2e384e908961cb45c187230b560d8c1ae86530cee060456382470bfa0bf431e886910d61cf439f889511061c0435b8553057e26b44a880c101e506060c0872f0e5a1cc40cc85e70cee16ec2f78653067e02ac1b0835d06ae46740c5800f043e2de44a88c29817e46b25bcc0330e622dfc3978b8103322d7c2e384e908961c8c15f86b711061cfc33f81710ec626b402188eb049a023a33fc0330e622dfc3978b8103322d7c2e384e90e5a2e0c39191c3185217ec475804716c10606329833f08da1cc45bf872f170206645af85c709d202ac3968b830b4e368c2fe85fb158e2d8433f84150066011c02488eb135a30a415e82b914d62ce40c581808cff1cc45bf872d170602ac3978b8103322d7c2e38da30bf62d842fe8ac70ca60cfc27485ab06c60d7424f867f0066011c02488eb135a30a415f91d48cff1cc45bf872f170206645af85c719b61cb45c180ab1b4617f456385ab0b4e0d8c1b0835d06ae087c0a289ad23aa05f43988b7f0e5e2e040cc8b5f0b8e13a439182bf01661adc59c888703161d0453587a70496005c0e2433f83320dec3968b830e5e2e045b9865d0e622dfc0cc8b5f0b8e02ac2d585a706ba0cfc5b0841500660db46d585fd158e011c02488eb135a46dc15e82bf14d625440119140867f17ec1b48d70833302ac3978b810e622dfc3968b8303322d842fd833f16e6197433a8daa867f1cc45bf819916c2111c3968b830bf6153c19f800f01561cbc5c087230b56169c1b1835716f20d9c33f83cb0b8a46bc475824d0c7a21a439e881107f200cc01b89ad028a030424f8b390cbe36aa8d7c73116fe0cfc007836306c20264034806b235d473e0c5828a96f30cfc00785ab078e19fe3988b7f0e5a2e0c0cc8b610bf60cfc00780ab0b420d8c1b0835d06ae0d3c004839502d2456467d8b79141e035c4a84199867e003c2d5836306c20d741ab834f033229ac33f9189001202648ac88eb0022254233fc73116fe0664535833f001e1cb45c185ab06ba19fc2fe8ac723a223ac00891de8cff1cb45c1872f17022dcc32e80ab06da36aa0ccc67f0156473c6d5819906db1cbc3968674833302ac33f81b707d20cfc007839f0b5611b41ba91891ae20db43f287e70e661cd43cb874b0331475e0728cfa83330cfc1cf80ab0012002c1c88019197a34ec5b6805b0331473e19f800f01561cbc5c0872d170616ac2d3836306c20d74329865d0cbe2dcc59c83752312129c06084150012002c04c919d009519fe19f800f01561cbc5c0873116fe1cb45c185ab0b4e0d742fe91cf158e4744475867f082a0f341e38033009217144d691d71852197c59c800b2339475e3978b8109be0e545bc4c298e5a2e0c17f85530e622dfc227824d02e61cbc5c0872306c630a28dbc72d17060bfc2a9873116fe113c12681730e5e2e0439183630cba1394614c6b71102220c39e873f0eee1d8c41b81310116166c07c814f00aa464c507467f8e622dfc3968b830bfa2b1c8e7833f001e1cbc5c087230b56169c1b1835d06ae0d9c1ba8b730cba13942a5867f0b8a1adc440873d103611fc05480f712a202d48ed467f8e5a2e0c1ba8b730e5e2e0432e873116fe0cfc00785fd158e0d841ae81e7031619fc31b8da4867f02ac3978b810e622dfc3968b830b560d841ae833f0b8a17245358c2918be0f340f385fd0bf62b1c5b0818b06ea2ce433f865f18c130a63988b7f0e5e2e0419f85c9004e29aa0aac72d17061c8c2d08363069e154c17f859b02620d140aa80f902ca283a19fc0ab0e5e2e043988b7f0e5a2e0c2d585a706c60d7461485fd0bf62b1c5b091cf23b246dc20a8033008e012447589ad02e609342a982ff044a1d8439e8777026204cc05491d7067d473e3978b810b560d7415f91cf23bf45044a851d98e5e2e045b9872d170619748ec867518c147663978b8116e613943968b830cba1c8c35b88870e821e9c441873f0ec61cc45bf8c290bf62d842fe8ac70156169c1b0835723b2089420a821f078605f46d281c50cfe062c53542258066011c4758173044930a6055872f17021cc45bf872d17061c8c62f8da3077a0f0c8ec91df10d61cfc44191cf18522dcc32e84e50d6d30a63978b810156317c8e78da3077a0f0c6b88d85073e11b461484df23cf) (q (ReplayFast.packedGroup 6 0xbc4ad84ed01d529ae2e285ab079a0df424f86371b5528d62d5836106ba009c8b14887801607923d3c67f0e5e2f6c3988bd90462171c5d585c915021ac447e85950e5a2f742d3836306ae2b3c2fe8c8f1b5600d44df9121028919fe3978bdb0e622f6411885c71756172454086b111fa16543968bdd0b4e0d8c1ab865f0cba2d0c5e9818b159e19fc4df80c102891ac61b18361005a026a118c5950e5e2f6c3968bdd0e622f642d3836306ae1ac45a182310f4e062c51a8acf137e17f40a28dab018219745e947a78b2a0d841ab821b031d08c66ac87350d622d0c0be872f17b61cc42d3836306ae194c13f8145137e28d454085ef057a1cb45ee83570b4e0d8c0a289bf05fe154c0b785ab06ba1e9c47e8231001e00443d1c0f712b508c63988bd9089e092c3968bdd0e460d841a781c50f461e9439e873f112a1d8c3ed8701011a0d1402a8231047644723d3c73117b2092c3978bdb0e460d8c1b0809b001e00ac0e2895b0f4e13b43a088870d6d28d63588b431ab216543968bdd0e622f641b183610316076c567809b0cfe23f239ac7310e5e16ec0e685e88d631cbc39682650cee1cb45ee872f17b60ae417c865f04ca35640be872304da1ef43df873d0e7e220444c86b70d62163c27486fd175619342d881910bba210c39a87f10f32210439987e50e5e2f6c3968bdd0cbe30ac17c8d590e622f641b183610bd2179c0db81db039a0e7c04d8d3d11fa06740cf824d06de46646b98389076e361a503c6e91b5125462d890c707a516563978bdb0e622f6439686250b2a254430e85b322b617a44f9d1c9150125462ca872d0e5e2f6c5ee836306c22d0c19f865f1922236c0c889510396026c63088fd13cb01fc0038cbe92a30d841a782351a7a08a458648db8e5a1cc4312836106ae085246ac36f2226060a2cac72d0e6216545ec85a106c20d3c30e85f3000208e421c8b0d0c562f42467c777112e1db22cac72f17b61cb45ee873117b2165432f8b43119e23542e48a808b2b1cb4398862504221cbc5ed8bd906c20d7446d81e7150217246d285950ced236e39687310c4a00cc2fc8bd90e4616841b0834f0b8a18742f885f311b626fc02188fd02e60934227863d10e21d0c3b3808b00aa08e421c8b0d00b62f4246dc72d17ba1c8c2d385a106ae0d3c0b7855305fe1c0444e87430efa04c407c82e50a7a2e340828bd48b2b1cb439886250bf21cbc5ed8bdd17b21c8c15e824b0b92236c02189bf0aa60bfc8e187010b2a226c31e88eb8e8221b246dc72f17b61cc45ec85c904960af42fc87230b560d8c1ae88fd009a113c31e886b0e7e220c35b84e509da2f4c4ad80c101ed235639687310c4a084401985f90e5e2f6c5ee8bd90e460d8c1b0835d06ae194c32e828b17a602a406080bf137e256c0b7855305fe04cc27682bf0eee1cf43b6886901d6233c540824b002218f447e8441013201ac5e848cf8e5a2f743978bdb0cba2f4c1ae87310c4a08441ab8653051603041b18361233a01343ffc00701311fe627691c28df30d841ab82168cff04840f985fd006a014c64742258e621cbc3968c1d18322b642fd804717b5055605580d5044a02a415887310e5e1cb439185a706c60d5c0aa86530cfe291c5218a450b8e470c35b89851106051439f886b0c7a091c12689f30086233a33fc5a106c60d3c33f81688deb313c62583a518b519fe0008c46876721bc3ff433f8e5e1cb433b41558156035411280d9015216841b1834f02aa0ecc19f816887670e7c05487310e5e1cb41ae8357148e290c5228a350b8e197405b8c611b4a281c2f781db05150cfe05580a901aa03641128155073e1cbc0008009000e313c61f829706f6319462586a3074a16dc62d42258e6216841b1834f0896113421f8a4312162fb4037816882ab16ac2d384a7094a0ac439885a106c60d841a78155044a05a4521824b049a2794467801f0131089639882251486090c1268a0100d2233a112c5ab0b4e129c1b387310e5e08941d987ff0e82221c19f8c190486093459a806d12190cfe2d585a10e621c8c35b86b50d020cfc603800909a90cfe3968243048e092c126833f0cbe243c0368b36867f0d741ab833f00da239c46d91cf11a90cfe1ae835715be2ab48e78a5e82ab0d9c2d08363069e0cfc0aa8168867f1cc43978723148629142e383b30c7a1ff4442886a82ab01542288367056205c4398872f0e5a1c8c2d08363069e059407c822507661fe43fe87ff0e8e1cfc3a088290ec621ac443808d0c7a242c60d8c19180e055403786b708c61bd437c8bed182615ac28942258e62171411285c70b9a066454f42258b8a1cc43978c190b962a840ccc00703030d841ae800103c9055602a82b102e21cc439187630fb602341a2890b064201b459940ab8e621cbc39687230b56169c5c18b7f170206645af844b09d2171c19f81810cfe25440b882bf044a2b1c12385fd0c7a21ac39f876f0ffa02ac0758a6b076502ae05580330cfe25440cc8b5f06c60d840078013013623aa055c73116fe06645af844b0e5e2e042e3872d1706089456385fd0e46091c31e886d0e8220e43ee886b0e7e1dbc434873d0f6e1ddc0c080ab1b56197c59c82fd0cfe254415f8171067e13a41ae8357040a05f414580a90182039c0aa89ac844b1cc45bf872f170206645af85c701561cb45c1836106ae) (ReplayFast.packedGroup 6 0x2f54522857917b310cc5f74bd58b560d7408880c517a700948a047518e5e16842b5856f17de291403a843488f7152c054872f0e46169c2d08751182a14e429e84510d9211ec37f8baba38e20723a8c72f0b420d8c1a7856f02ca29122a0c54b01521cbc39185ab0b4e168441a873d1036225423d86ff08a21b2429b8c1508a6133c605410f8e5e152c39185ab0b420d5c17f82f305fa275c5d18ad922d6044c0878c15148a15bc20e859b0a8220d4605873d103611ec22884ce883b1cbc3988c190b4211042278bef121a01ac21a433d88da2e0420583fd06ce0fa42a580a90e5e1cb4391865d09ca11fc40d881d0e7a1cfc41a88990e020cf417f82fd0cea1c8c6c38d95192210741e98733900a1ccc3a88040883b106420e859a970311b41be82250e5a1cc4118872f0b4218742d985f308662eac32e8bef17a62e046b4841f1ad52f4e398872f0b5617a42f38bd1804e0f1a5d5c5a1086616ac6c38d731b2a0da420f8bb3078a0f1c0e88d3d045244025c6c6b50d0213525c0c72f0b560d9c1b483c517952de607588cf026521e6446887896c3072c0c84a6b8dea0eb453547f98b560f1c398872f0e5a17bc69289be8df31cc439686f90ff2306a5afc18504ca19da5a1c5cd153d2ce68d981e6961b35d41f68d989503172453f40bd8e5e1cb405e80bb0cf1255e2d583cd0e621cbc4b5896d1502255a56dc01518b508964f98224958f1a2c603495b8e5e1cb460e868b18191fe62ff8ada844b1fe4000800500061cb41128731183616841b0834f047610ec4ad48db84fe030c01181908ff308941ae87f904fe451a3fcc231158e013446d87f8958f1cb43988c1b06c60d8404c806900d6256e59b862b17e11fe6396873118360d8c1b083570136087c4878adb007217fc647422586c20d741ab834f044a0314065827f22b208c41b08357003a013446d87f8844b089419f47f9843e357437cc7310df115a61b0835d06ae0d3c0019158844b12444ad865304621cbc2d585a106c20d741a7827f017e08942b4800b000e133c8ba82a501561fe44df81e68ff316ac1e387310e5e1c8c2f787d90bf6288c1598a8114fe26e43fc89569503171c37a8d6f14d70e9c6c04a238e621cbc2d583c70bde2f2c4b68aa1002e1bd22b4c7310e5e16ac1b0835d03ba15a486983cc8ad30d741b081dd0e621cbc2f787d90bf6288c5e5896d1542172c2b44a2386ba0d840ee87d90e621cbc2f78723144629fc4dc8957057a1fe62e487f894470d741b081dd0e4613a42e38d231a72316c0dd899512720afc8e147d98e621cbc2f78c1912d62a7c5e385cd0ad3005c62d422592b602a411887310e5e1cb41b0835d06ae000c535822503be288c3ec85e6844b000c1ae834f054202ac39780050b56168426786a51ac600041b1816904621cc439687230b4e0d840188097006601440f982251aba18742f885f3047610ec29b8a81088e2b1c3458bcb12da275c60a84eb02e20bfc2b44ac7964e18ac5f24a818e621cbc3918c19180e290c4ea8bc71826137c0b682ff088a15a2112c7310e5e17bc2fd8225180e290c54f8bc701c2173467c4a6b800a08c4398872f0e5a16ac1b08357004e00841e285e9009a1f662d9861d1aba087c37cc5fb0c022b5a118c7310e5a2f645ee859504621f642fe86f9159d288e3ff804d13e71cbc396836d018219da4dfc7310e5e16ac1b0835d03ba0f1c2dd85e692b7127c1b647ff86c60d841ae801f0ffe077247ec65f05f209bc35b87bd112e22023ecc5951ab91ede1e1837883a31cc439785bb03a217a23d3c2310b2a1cb45ee873117b20d841ab821f159e17f46ae47a38e8a1da2358c2a1015509b60088c5a846308c4540872f0e620d841ae834f04da1cd42f485b7046a0a8c58680ab032e34aa33fd0970b6109b63978bdb0e622f644f98231846200cc0be872f17b61cb45ee873117b21c8c33f8bab09d2112c2e386b1159e062c5a1865f05f20ae435b826d11011ac612385fd05fa081431e912d0f6d19fe118803302fa1cb45ee873117b21ac4007802d11fa05cc126844f011e1d8439e87b70cfe2d0c0c58acf0bfa0bf4102467f8d6200bc4ad872f17b61cb45ee865f0cfd1ac611885950e5e2f6c3968bdd0e622f642d5836306ba1ac432f865d16862f4c0c58acf0bfa317c02880c10f4d1ac6118803302fa1cbc5ed872d17ba16ac1b1835d0d6223f43ec89bf00a2154c17f818b16860ae451180a901661e8a511c16f22ad1f661b182310b2a1cb45ee873117b216ac1ae8043159e17f46d58c5f032609fc3d3c0f719ba475c4ad46b1846201f4358818b009d1ac63988bd9089e09340b98231006605f43978bdb0e5a2f7439185ab06c60d745a182f9057219fc4ad80f7015209c43de87bf0e7a1cfc3b087d90ef2022c1a286b1238a26fa358c0550e5e1cb41b18135017a464c33c8a23029a344a33fc72f17b60ae43968bdd05f205f4276867f04db1cf43de826c8cff1cbc5ed82b90e46220435b85c5146908c60be85950e5e2f6c3968bdd0e622f642d585a706c60d741ab82310b8e17245d58a810d6223f433f81730f4e062c5a182f914d605144df8ac701ee256c059863719b92b1e15c800f005e256c27680b301d609c48b2876c94d71cbc5ed82b90e5a2f7417c873117b2172454085c71756165405482710f7a1cf43b68a6b001e)))) (q (q (ReplayFast.packedGroup 6 0x21b43a087dd233e0aa405543418b560f1c2dd8247069e0d8411a886909d20d0456f87f9074e08a461f47f9845234b21a0c5c50e460ae447e4247869e0d8411a872f17962cfc583865f045234f2088c5ab034e0f1c20e80bb01521cc4397836306c21bd45e38bcb176a0d046138da50cbe2cfc06080bf1372255c15f824714fe092c08888fb01360264019913700ce01a450f8327160d091e0d386f50b560f1c3978bcb083a0d046d2865f167e1cc4396836106ba079c13682470c3d0d060d3841d0b560f1c37a872f17961cc4396836106ba0cf40f381e50682091c30e861f23a209b410888fb167e197c4f28c90848f02ec2d581a7078e2ed43978bcb083a16842f984331766091c59f865f2119091e0be8731178e02a439685a70182062c4dc8625159a05bc2a982ff0822091c019820522721ffa1a0c72f17960cf4398872d06ae0d3c630865f0d562cfc632818b0b7e2b3430f86a30be2068c1708b0703d22e220d3c7310e5e16ac1b1836106ba0d041e5837907fa102c04d81a718322f2c48687f915420794522896d189e1cbc2d089cb17b125b639780130ad225b2522c35d06c21cbc3988c190b560f2c5e58363013624343fc8aa103ca316c646807f10d7001c65c47f98b962b6a0d3c5ab06820f2c1bc83fd0b4210cc20e83410b560f2c1bd836106c60de4205809b10d60ff4398872f06ba1fe40f288e7148a2f1c3158b07034e068c535841f1b0e1aac3518d8894d71cbc6ca86ab0d463662522c7310b8e242c4e587311b0e313c32f8013169e02fc4b549cb8756107c62948e79b02107c6c8486b8e622ecc5f689030b8e316c6d280130cbe258405f8b468ff316ac1e5833d1b02316c6c8841f17662a3400a890286831074398872f0b5616841b0835d069e0d041bc837b0bce17bc08783fd091e16ec2db8433233a133411a87f910d221ac473862b178e0e0460348e797ca2d1c32f90ed1b3d21ae5838b1907022c9a434c34f06c208d46c38d310cbe08a456f47f98e621cbc60c8bef0c562cd21a0c0bb0e621cbc39685ab0b4e16841b0834f068230645ff9189091e08c430e85f10be610cc29b8bef182a0f446bd84290c5632cc59a8595800e08d21a0c5c501761cc439185ab06c60d841ae87f906821654205918901362ff45fb8905089e093431e886b0e7e220c47389cb057e21a24e5c7230b5616845c648e78b560d742768869a28225921a0c5c506ce1074398872f0e5a169c2d0836306c20d5c1f4862506fa187424785b30be217cc21985e90a6e111c535873d10d20d044e5809b042a456c39a88e70cbe361c6ca8d3d0452107c88048e78e621c8c4738b7b169d272e2a780a90e4616ac2d0803307f2204c3a0877b1136288c3ff84cf169203044e547ff85fe04ca1a0c5a108661cc439183411846309431e841f17d91fe605d85c506ce1cc4397872d0b56169c2d0836306c229148c4848f0462189430e854f0b6617c42f984330bd214dc2238a6b0e7a20d443487f9013608443ff47f989be1cc439187f90ae2166c0b983410c7a242a3fccbe7120605cc3fc4a6b888e153c3918811112a288c53583f907ee00cc1e8915b168d111e3988447087a2fb2535c73118262d34223915b00660fe2522c4a901521cc439687230b4e16841b1836117fa0df41fe840b013624140b9844f049a18f4434886d0e7a1d043bb88390ff22fe423385370a7217c437480f9022627242a982ff025d288e32f91dc8ff315148cd441d8e5e1cb48da872f0b560f1c3fc86f5083a2f2a37aca6b0dea35a41d58d6e883b1fe41b0835d167216ac1e387f9083902ee05d865d08da0db46b047518bce009c2f4441d9ab20cf6398833d0b8e2d0a19ec73115022f1a136c36106ba45ea088c5c904d9043e398872f0e5a179c2d9861e8177043c5c0854b08da1cc439785ab18320cf405d896d09ce0314064841d022200cc2028049008a04d456c890d048e291400080070ea20f1c51181810b66179a522c72f0e4616841b19193086a29145f7857900b2166c0458bd51071044620e872f0e46169c1b1836106ae10440a185f301f21d448ca809707ce2fbc4868111022629145d1857900b20c742cd815913af11ec41947518e621cb41ae8001000e288c8ce861e883b1cbc3988c1906c60d84220844f083a2fbc486840500d6025a288c76f110a20da05dc33d0e5e043c5c0854b015202ec4eb82ff0a221d425eac7410ec914461b0835d06ae0d3c8ac872f17a629144eb85a100022f545f7843507b2101408c851097a716ac2d0836306ba0d3c8a0800102d114462d38411079e1cbc5e98a4517b62fbc1ec8c1501fe15bc685812f08de1dfc2888bdd8e8a20ba5edc36106ba0d5c1a7915917ab1cbc3988c19003a00040128023121a2f2c55085ef00b2172c65c4bd38b420d8c1a781648ea31cbc087846d0e5a19d43a840bb8e5e02f405d8b510cc61d466c38d730b561d4401283c68ea31cc43978bcb074e0e946308da5004617ba19ec72f02de05c44eb896d017a02ec615866316a1043e5c0846d0e5e0d8c1b0840b06f60cf4087817102e625b4486802b0135043e397833d08da0dec2d5835d021e139c5e9896c8a831e040ac447b91461e02087c33d17020ff41b3854b01521c8c087854108f610742cd447b81522e041b383fd067a043c236837b08f61cbc2d08751182a) (ReplayFast.packedGroup 6 0x10e05d80450e62242c021872f183225b44b582bf09da05c43968c1b0e46169c1b1835d06ae28d42e2890d00aa001c0448bed08861d945998073148615e42c68339048a2b5c8ce8b4f0cbe02cc35b89d510fe05043a380f90a8116363978731183225b44b582bf09da05c4019872306ba0d3c04587630e821cfc191858c8ecb1cbc3988c1912da25ac15f84ed02e200cc391835d069e090404587630e821cfc190858d910602ac35a868105510226486800700aa02ec51a85c50e6225b44b5890b067601143978c19057e13b40b880330e5a306c39185ab00ea01dc5218b33064e09043a0808b0112163422480e50462056c8c4878117fa1d1c32e887f0d6d1d06397873118320afc27681710e5a306c391835d0ec61d9439f874111061f7435b83450cbe0bf45a7919d15ad2436398896d12d6242c05d833b0b560f1c4f29195084f02ec398890b0e5e30644b6896b09da05c4019872d18361c8c5f6890d1666016c1208caf0116109c20f876519661d041ff88390462153c2cd490d86c20d3c2c8c1a504750cee398872f0b420d8c1b0835d069e0024005816903ca290c2dc8a810bce301c1c880d717da016464c40bb8e62242c4b6896b02e200cc54f8011049202ec3ec833b0e7e1d8c0478089088601545f6839113c90cee12480110e5e1cc460c82bf09da05c439185ab0ede1e9444180e902a60f2c2e281c30d6a0654340857482a71cc42d08363069e0e440048bed186a05a402c8a4281771cc44858a9f049225b44b580110e5e306415f84ed02e200cc2d0836306ba0d3c0008005000605a452180bb011e1d8c39f876f0d6203a205dc7310b42110c21d8bec808b3344021c72f0e6230644b6896b057e13b4019872d18360d741ab80a9008a0cec17f82f905fa27545a78ad7026a03048b580430462242c2248773001e004c0088bc7153e28d48ce818b06fa002c4df404581521cbc3988c1912da25ac15f84ed00661cb460d872306c602ec2c885530a96153c4ea8bfd046204d40608049008a2d3c56b890b0cbe091448691931486054c35b85c50ee6004c0088bc7146a2a7a3b9c17101d6023c3b788850ec5054e0b8888311121cfc3a187630fb61dcc045834502a6039a486c72d0e62306c3978c1901822d3c32f896b0b5600240009189178e27cc0098c6081771cbc3988c1912da25ac15f84ed0e4602ec0048001000e24342e28a450d6a1adc34086530aea29aa522c0a90e5e1cc460c896d12d60afc276817100661cb460d85a106c60d741a7888111121cf43a187770ee61ffc07389d5026a059452186b181aa1ac250fcbfd01822d3a486c5ab06c20d740f283cb0fb115d639885ab0b420d741a784d50552301c06c80aa817702a43978731183225b44b584ed02e200cc39185ab0b4e16841b1834f02d2290c2ba890d143e035c6038a81086a133c26a8bed0d02431405d8a4508c6123c609840f04620f442238d93196645a437c805913aa010c4854a4592da1cb43988c1b0e5e30645fe80c50cba04d46898149197d02ee054872f0e6230644b6896b057e13b40b880330e5a306c39185f9021e02ec0078a4517f9287e054872f0e6230644b6896b057e13b40b880330e5a306c39185a70b4233cc0738a6b0eda194c39e8777112a1ffc37e89d50d9204d429e8ce30a1e304a486c7310b420d3c1b18169148602a43978c1912da25ac15f84ed02e21cb460d872314fe0ffc50f8c0701ae32640738a6b0eda1dbc329873d0e7e24343ed89d5026a01240228ce315ae242c0a682450689287e39885a1069e0d8c0b48a4301521cbc60c896d12d60afc27687230b562a0426784d508a21a0450f865309221acc8df8bfc903f1d0c40f4a1f8b421cc44b6896b069e0d8c0b48a43150229fc2028a1f232a2b62522c0eb10d21db432f8a4495b31cb43988c1b06c20d3c5f683e70bea08e4599805d197e32f43798cc295031cc41b18361073600141ca8bed01322f1c485801300b230d253fc7310b420d3c1b18169148625b44b5872f06c20d741128a6b01ae301c53f83e107c6287c2d9800500160e543ec85e703c929fe2d0839b087529ae054872f0e6230644b6896b057e13b40b880330e5a306c67e80e70cba197c3b68bfd148b2d3c39e80c10eee1ffc4ea4a1f8e6216841a7836302d2290c3968c1b0e5e30642d584cf08c614c45fe865d1a2632fc0a48cfc8aeb1cc42d0834f06c605a4521872d18361cbc60c85ab0ade15e42ba8c1317da301c1cd84cf086a118c29883d917fa089432e8d13029e32fa4f2c73106c20d8c04c890b0b561684221844d08922fb45e38231086a0ffc1e349cb8e5a1cc460d872f1832197432f8bfd017e2d3a3e3c7450f8d1f0e45187c292db0d841ae8357069e456401987310e5a306c3978c190b560d8c1ae80f30152008c0128bd3003a000454f85ef067a290c48582bd184e33e465c824902a6052489b8d11026a27524abc53b0d921bf2486c7230b4e1ddc44a87ff0e0200cc47ec5f9082923ee6c38cfd0e6216ac2d08d9f099e21b62598c0690d30afc35980eb1112107641e87728683090c31e42478ff204441d281a7845234e2088c2291a61043e05487310e5e1cb439185ab06c20d741a7841d034e0f1c08885c50bce17bc08785b30b7616dc30e919d046a47441238341183224345a88b35089605cc12682f90c7a)) (q (ReplayFast.packedGroup 6 0xd8c0b487310e5e16ac5e98009000e25ac26786a10ae9111e1ab834f05c1043e2fc810e884f0d741a782a10b7e0a920a0c5030e5a109a034c7310e5a16841b1834f02ca290c0348c1301fe050468c84278bea1b9a0a0c72d0e62306c1ab834f0d921b541718ba080d31cb43988c1b05fe154c0b780430e4616ac2d3836306ba0504213896b01e602a44e5812f1a261df41128743113a1c0403488fc884f0114398834f0b420d8c0b280cf14850a2e398834f0b4201141b18165148616ac06b80d5180e02ac23184d10d3e16d20a0c0a3008901a617f85530e46169c2d086530176255a022c73100860d841ab804500d2085456b40698e5a1cc460d855302de050439e877706ba0114391872f1832225403485f914462d3c1ab82ff0e02194c14580a90ffe010c1b18361006a242c04b8001013501a60218c7119f61cc4021835706c2011410f8ad704063392022c1410e7a225440887770e5a1cc460d82ff0aa61cbc60c87230b56169c2d08427008a1d042fc87010dfe194c32e8bfd0eca08c430e85f300d2129c1b383b90866111c1fc80370042242a034c6c90e5a1cc460d82ff0aa605bc2d385a106ae0d3c054812f05c203e45d0853d00d11d96398872d18361cbc60c82ff02821cf444a85530e461d042fc87010cba2ff437f86c90ca601143bb816f0b56169c1ab834f06ea129c05482e1025e0b5c5d04741808a050439e881b0e5a1cc460d855300861cbc60c85ab0b4e0d8c1ae8741082a0d9c1ba8bfd0cba139423f8747815202d4079896a8e8308c40218c710d63010c398836106ae00ec10d8ad6808b050439e88950e5a1cc460d82ff0aa6010c3978c190e46169c5e3804517fa197438085f906f6105411883690df235cc33c818b0d610ae620986f90461011639882b901521ac40228b4f016646b44b546b18e621cbc60c833d0bde33e2022c4270e62062c0e58ad700021cc4021836306c2025c485803518ee011463642b9884e05f40a0873d0f7a1ddc396873118360bfc2a9816f00861cbc60c836306c21ffc1388b4f057214364858001012d0ae6398807d006a143456b42718cbe0ae4138450d831630a4018442782821cf43bb872d0e62306c2a9816f00861cbc60c836306c2026c485858d17fa1434329865f169e1ac43ff803515ae062c2138bc70fb202fc3a0442780861cc41b083630136242c3968c1b0aa605bc0a0873d0eee1434329872f1832197c5a786b10ffe00dc3d3858d17fa16ac213914c8d631cc42c68bfd06c20d8c021809b121620443bb872d1836154c2d585a706ba02a435880f7094e25ac1b38375046200dc224874707f1143639881410e7a16345fe836106c6010c04d890b112a1ddc3968c1b05fe154c39185ab06ba1bf438085f90a1a02a407b896b01662d3c3588427079a0dd411880370e8f1be4618818b00222a7a358c73106c60d742d580a901ee25ac0598b4f06c2010c04d890b178e1f64358818b006a2b5a286c6c90e620d841b180430136242c3968c1b05fe154c0b785a70b421ffc097803701f21e9c20a8375178e1d0424f848f0a76367c2868c128e831cc41b083630086026c48585ab06ba03dc61b801312d51636398836106c6010c04d890b112a206c3bb872d18360bfc2a9816f0e5e306439185a70cba139438085f90b1a1ffc23f803706ce10543d3458d8e6216ac1b1835d015202d42c646b18e620d841b180430136242c3968c1b05fe154c0b785ab06ba04cc61880a90026163607b896a884f1cc41b083630086026c48581410e7a1ddc3968c1b05fe154c0b7842706ea08c401b90d90261109e398836106c6010c04d890b02821cf444a872d1836154c3978c190e4616ac2d383c70b7217a46388035006e2b5c3d3818b082a2d3c2fc8a2282831cb43988c1b05fe05bc021872f18321c8c2d585a706c60d843b6888102822d3c213896b09da0afc07480e7001e02a405a809b17fa242c0088013153e2f1c358817d03162b5c01a8741079a16342534741848a0d9c1ba823108922052358c72306c20d741ab828b03ce163632985c50d6d109e3988141169e1cbc39685ab06c60d7407989cb017e19d467e41418eda1cc43978c19084e25ac0a084e9178e0d841ae8357069e00948ac41418e5e1cc460c82b90e5a306c32f872311021acc340876d084e25ac0a091ac8a83301c34580aa82831cb43988c1b0e5e306432f826506ba0d3c67e86790922050405585690541109e15c816f09da02cc073433982e22de20a0c72f0e6230642d585a119fe134456340bb8e5e1cb48684089910a1dba039c7db068901a636a8c12808b1cc41b0834f00aa089c04440438e6225b44b58043008a001c0348b3300e608a467340738e62010c4b6896b008a019c521800706ba0d3c35840458e5e1cc460c85a106c60d841ae834f0132000c010801f02d20cf42f78a430d6233e2021c73106c20d3c48580bb0086003c00080050006009c5e3844d008a1714039808984762cca039c7310b420d3c1b1816914861cbc60c896d12d60afc276817100661c8c1208057011e32643b185750e7e1a0444186b4808b1cc4021800306c20d3c000890b0176009c5e3844d04662ccc0029195084e091a021c0bb0e62242c4b6896b0676010c5e38013008a30d462787310b4210ec2148bec808b1cc43978007030230ec2ba85b70bcd) (q (ReplayFast.packedGroup 6 0x16362de90a48aeb1da43f18802896f14c426641558b420d3c0aa8003000a0d8421d823b096d05563968155179a0d8c2d585a106c20d741a78099121e15d400580f502d225bc5238013186a015c11d8b368aeb010c396872f183a05545e685c70b42163465c8d810aea364421a842117e116361b081550e621cbc2d0834f0bde10ec2c884b78e5a2fc425b80428aeb1cb41b083630132243c021872f183a05545e685c71972316c37a807f06f20ffc64641558aea1cb40aa8bf08ad320f43b341af86c60d8486141558e5a010c39785ab0b420d841a7862b166e08ec2b481af0006002c4b78b83227e05522bac5a1072210ea2a0c24d089e022a286c72f0b6e1a820aac4d502a912de3158b3686db16dc2da433b8b4210e2145c1fd1a4509c62a987ff04da1c020aac72d12b60554606426d913a089641e877c82ab036467f406980d2274c4d9810b130901a60348a1501fe2e720a9c3750829050668482d71ac9043e3a2878a819b44cc31e40bd80861cbc5d185c914dd01a608280fd147d011616b81ee808701a4002872f0e6230641ab80430b4e0d8c02289d5028a02a40a080cd017a25ac0b88069001e1c8c27688690d0216ac2d0835d069e000c15484d50a8101a6066806900861cc402289d506ae169c1b181450e5a306c39780bd02aa19e424f841502a6043a0aac731008a27541ab80430b4e0d8c0a280c106d9054e398896b06c20d8c021809b12160cec54f87d90022054a066c1411ac101a61ab80430b4e0d8c398804513aa0514112814119220d8404d890b18c201fc65f872d18360334087806882830d5c02185a706c61cc402289d5028a1cb460d872f1832197432f8a1e819b1cc41b083630086026c4858c6100fe002465f40698b4e010c1ab83630e6201144ea8145044a32441188dab07ea35cc1be848f001223ea022c0430e5a1cc460d872f18320d8c1b0835d06ae0d3c022814101364564485896b00d208c401b8c3101ca00446378a9f044a324432f8b4f22b6189437c8c8e80d31cbc3988c1906c20d3c1ab835d028245644b582bf09da0d8c021809b121601a43968c1b05fe154c0aa80cd0cba197c5fe8b4f051646145e387d9002630c415c80350152473c56b40cd82aa010c03485a7082617e4397873118320d841a7835706ba01140a0915912d60afc27683630136242c090872d18361c8c63091c31922039400980110b8a00d466f8bc7153e2b5c8c2826d0199055602180690b4e104420985f90e5e1cc460c8361069e0d5c1ae8045028245644b582bf09da0d8c04d890b0e5a306c17f855302de1c8c2d585a10ca602ec38088950e7a20d444086b30d02134460384b5096e322c62b80870b35050603480450e5a1cc460d82ff0aa6010c3978c190e46169c1ae834f001e05045fe828b04e225ac27682bf05721634329850d0f4e46142098bc70bf2055438088950e7a2204359868100060aa2286c36106c6010c398816f0e5a306c2a982ff001e05045fe828b0aea04c401b850c8b1b1cb43988c1b0aa60bfc007814117fa0a2c138896b0e5e306427682bf057202a40598b4f06ba0d5c14245758e62003c0a08bfd04e225ac3968c1b0aa60bfc145872f183213b415f82b901662d3c054835d06ae1ee43be8743113a1cc43968c1b0aa60bfc02187230e0231fc02180690b4e17e420986b104610ae60b785dc84e30a2c034872d0e62306c17f855302de010c3978c190e4616ac2d3836306c20d741ab80f3139602fc0548b4f025e1de43be873f0e861efc44e82710e0205f42fc821f05710a2e03480430e6216ac2d385a106c60d741a780f902ca290c07e80ff1742304c29e85390dca0a2c4b580f3139643142478c911ae6365420883ef04610506034872d0e62306c17f85530e5e306439185ab0b4e16841b1835d069e1974272814101f2059452180ff182614f429c86c908a21bf444c873f103a1d1c23e41418e5e1cc460c84e50e5a306c32e806905fe154c0b780430e4616ac2d3836306ba1a7c4b580f3015204bc3bc877d0e7e1d0c40e889d08fe1c041b38411046208941fa8c9080d31cb43988c1b05fe154c3978c190b560d8c1ae806901f215d4007814117fa1a7c4b5858d01e51a7e272816f057e02d42eec0eb119e04ba2c6c72f0e6230640a08bfd09ca1cb460d865d0aea01a407c82ff0aa605bc0908723015204bc06287770046009439e8a9f067a220415e86b6828315d403487310282304c29880f9008a1cb460d82ff0aa605bc02187230b56169c2c684a3094202a43298225025e10543be85f90e862274380458d8e6216ac2d0836306ba0d3c000800502d2133c5218c0701ae25ac07989cb093e23ea2bac73100d203e42c6857517f91636397873118320d841a7835706ba45644b582bf09da0d8c021809b12161cb460d82ff0aa605bc39185ab0cba02d42c6812f0e7a1de43b688810e7e03ac35b881d0026171423f8bc706ce0f322bac73106c20d3c1ab835d008a45644b583630086026c48580690282304c29885ab0b421a7c3a08011153e28d419d85dd099e15d460380d714851d06398836106c6010c04d890b0b5630c40a9803723121e9a34fc73106c20d3c1ab835d22b225ac1b180430136242c2d585a1178e1f64009833b18ae133c4368c4e888f1f941b941418a0601a4090811d0282111a2bac5a1069e) (ReplayFast.packedGroup 6 0x21ec4308632921b24345338d88921b24344ea480d94c23562213cbef162a18a45f440bd8e6220345884027869e02f42de85b30e5a009c37486e70e5e16ac2d0835705be14cc0c0c42703012a065b2868917c529ae398872f18061a245ba4a679afa12d467749578e62255a4adcd9111ce444205ec0bd004e329c00485b30e5a1ba43738361069e08d439885a106ba0d5c15182df0a6a10cc52780ab16ce256c57090df1b31293e5338d2a92db1cc4397872d12d927566d084b319fd26ce3d7838a92af2a443da8bb6867b1cbc021833d12ae172c5e548cf8e621cbc54e48438b92172c581433b965e29642e68b008303133c3524027804e00246534027804e02f60038ca6804f0cec1ab834f05c20d8411a8d65004e16dc6ac87310e5e168454480bd15fa2be457b85c90c4e293c5788181087502f62d987310e5a242c05e86cf16622cac3138637162e357425bc3d90c3902f62d987310e5e1cb42d58043166a18dc2e380bd1ab9009e19d802706ae0d3c1708361046a35941ae82a31512358c2d585a10e321e9c25b88ce817b29ac58340279aca009c2df8141121e424c01385bf1aca243c0a085c113660d5c1a782e5067616844f2843b13aa210c54081ab017a1c646b149d58b8a16cc398872f0e5a16ac6c4871900862e8c31b85c715263612421c9e5102a17142d987310e5a16ac2d385a110861c643148b9f0d9a2e5c29d90fb07b211445c3861d078a36b41b386f313a9210e2e285b30e5e16ac0218ba30c6e171c5c485b1078a210c871888d1b5a1fc43458382953b2c8c52b85c916412a4e5c48a6b94d61872540c731015618a45a9402793660d841a782350b8a0d5c17287310e5e0d740a08a8915f22bdc2e485c7149e2bb401381e494d70ff41e249e5902a1cc45c78629172126ce1ab834f05ca16ac2d089b30b7617042df8da91a22369c6c0871905ae135467c84b9172926ce1ab834f05ca1cc43978361046a27942db85bd1b5234440d38d391b020b5c0f88a6b15fa2bdc3d6828d0c4e223435287f1136527961b0834f046a0d5c172833b028235944f28a81151308a46954a818b661cc43968afd15f62bdc3668af507b2187457785fb1ab9279654089e50e3220545c84a818e622bc453fcafd0c4e2bda423c8470b6129be14b8cee94c31cc43978a6116fa2d642e48b5a94d736a468882d72109299e6b1829719d52986398872f14ca299c2e38a60943f439c0cf433b867635424adc5ab0b420d741a784d5103b0aa43d3433b8b420cec2db85bf0b7a10cc40e8a1f12b529163968b19162e1b3c366911092b70d841a785bf046a16842de84330b6e256c6ac8a231453107c6a64a1f8b6e16fc2de881d0e621cbc0d3818112b6205450f8629150e2fa42e68bac93ff2a1c54485c714e5255e397833d154120761b0834f046a1cc43968cc31972327c6578229083e2c6458b8b130d9e18dc4ab8cbc86770cec2e0881d1ac616ac2d084d51aca1c646a68ceb083e27fa3d3c72f0f4d288e398872f162a2c4c2e38afe943f1cbc19e8bee901b2f943148be086770cec39785ab0b420d841ae834f046a359440685b9086613541548a1f1ac61e9e3d38a230d121a1c5724a238e5e1e9c055868b164d287e2d085ab09aa27940888229102a1c6467389ff89722f92406cd65101a35646b18361069e08d4397871900862cd42e4818114bd27ce403863310bf223442f480d9aca16cc398872d034e279432688150e32010c31b85b12356212430e883107d220341e949e5845234fa2c8d10903410cee2d987310e5e1cb42d58361069e330c19d8cc104721c6402189e50452205464f8bef0b76170465c85910c6e171c33a8cbd1766473430e49e5808616cc398872f0e5a2cd458c841f195e16e465c85910c6e172465e8a5f2362187a4ebc5c7152527566d78da1017635d24e9c84b0b61272e42185b0936712a41c5496d982e2a742e68bc492b716ac39e49578b661cc4396861d0c3e0fa40f99144921f19346b1490d89623552485c6db0daa055247ec3e9219123ee20f8d8491c7205488f86cf17cd233e0aa8b2d0daa2bf244cc62711c601644ff48959552189c553488398ee080469d487f83d21b3c58b486d845a07b2434c22d03e120762d085c10865206e1d2836e902b18b4315804290071cc45158a290c5227e23ffc5b1212e0e1a3fccaff176618a45d647e593ee23ba3edc16f016a0aec07547d98e56092c2e5863c8f7f096404b47bd8c620f4c3dcd0b510c91e9e57390c1164503d601180f48f17098404c47818aae16ba339c6730abe1c4a3bec72d059a19bc361414582ee05123bbc2ff0dfd1dbe2db8ccc8ed31674209476789e2160c2d747658b36275c0ad474782ae144c5ee878a8e8b186c1be474389c2035c073474184d23c7a39fc49108d114462cd851101cd1ade27a80f282ab1adc0aa872d0b560d841a780010012001c1e38bcd046a2cdc3fc8111074e311a37cd107033d1ade396836306ba05542d5800101ea25bc00386b70d6616841a782a1170633ac06c8c0d09aa16dc86b46b78e5a1cbc60e80430b561adc37c86b702aa1cb41b185ab06c20d74000800718b60f2c0f280f5179a2a8c00b896e8e7b00041e546f98b8e17245e68aa3004e0f2a35bc00902a91ace398872f0b721ac61db85e68bbb085420886248b2332fc65c86ab1981))))) (q (q (q (ReplayFast.packedGroup 6 0x1cbc36346c58e5e1b12361c72f0d85059e0ba81668e2b1cb438a47138e5a1c4a388c72d0e211c3e396870e8f1705ec3c54b43861e45aa3d2c8850f491f861a2859b22e21f8259fc1fd0f191f5e1a282d90f921f5a59cc0a51e912cb63eb834496570d143f187e0964f02440274b23837a067a430c861208a194481748618c9e1934818423d8b62421c4304237846e0d2c11e49bf87da0dba0e8c735004e1cc439785e903a226fa590c0ab102a1e9a588c387160742543c74afd87da35a257ccd99096236323c6c78d0305210642085b095cf35540528cea94eb1ce41eb850315ce11aa055c0ab0e5e29d257bc72f00862fbc2e38bb295eb330425c8c9895e3275c20f8cb295cf12a484c4a81a15a0f5a53fc5ab0b42133a530c6511aa9111e3f7888b088d296e8f2838693ff478c1b7495b8e5a1ba2471c0430e621cb45c786cf17d5224648588e290971c64021481d804e435a406c72d14b51fc61d287eb88de0dc23ccc14700c91d7e3ea875e8ebb44ec0d0468590621d72268c8310fd60dca0d7c4b90715009e1b0835d035e009c2dc85c109a1060611689fe804f009c0d681ae804f060401380550b6616841b08357069e08cc34282e1087608b43cc89d70f42212a3ccc72d15e22c6458b86cf1ac902ae3978399217e02aa1ccc6870d262da20d7c1af0b8216840138055087616ec2d9872d0fe2203437486e707320b5428189d70f3208b44ad480d835e1fc41b0834f004e015411c85c10b4210ec2df85bb101a0cec5408da71b521c6458c480d845a009a1b1c8150f3106be013805506c20d741a78233035e1a141b185b90b7a203440e4685830216cc8d34363804e08b42d0805508760d841a78233030216cc396835d06ae0b8444887a113ae2c6458b8af106c61b3c2db8db505461a12448c357069e0b84013822d0b42015421d8361046605044488af086c70d8c69c49ff9b3229146da4891804e212e42584291b15212e1ab834f05ca212c16b84291a19212e1168361069e0154119873114fd06be1b0834f004e015411981af045a2bda0d7c18106c20d3c0138055046616cc2d081af087608b44258aee835f17141b0834f004e0154119822d035d200e31b8d848fe317042dd85ab15351e6639889ff0f3217342e48bac8f331cc43978be90b962eba1b1c02713ae06042d991a70e5e170c6c08da91b221b341eb8807111a1fc43cc838b21c212a414686a4835f1684013805508760d8c8c981af06762a046888a61100506be2d0802700aa10ec1b19193035e224457789f91a2229860a48cf891230d8c013805523261cc421488991a1a33bc0a48a0090fb06fc0cf484b93ae1e8629883e68d0b2b843978b190d122c521ccc1810b661cb429786e68727218c43e438f90c622420c0c02700aa16cc3968361069e06042e085bd04760e4c254822d071e06dc1cc87a71a7e36840ce87a10f321f54446884b0f5a446416a86e914c236d21ccc1810b7a17041ae834f05510e3e01381810b8208b402a834f06c208ec2de85b90b660e3c3428da715de10946cc83e707322b9a342c1810b7217042de802700aa0d3c1b0823b072608b41c78685140f1cbc69c8d3f15de2bd45034ae7804e06042e0822d00aa0d3c1b0823b0b7a16e457386851b4e2bde1cb833a95df1cc43978a53162a17245894685871e009c0c085c1045a0e4c2548055069e0d8411d872f0f4e0a3487087a10faa212c5778af5166a1a142d84af58e621cbc3438627165d2bbe3978b190d0e2c52573c72f1a7234fc6a08719140f010c59a85c914bd0e3e01381810b8208b41c984a900aa0d3c1b0823b0b7a16e42d9872d082e0e3c19d8d391b4e1e9c14681a10f421e643ea888d10ce1eb431991190e320b5450347b580862fbc2e48a8c872706042e083610b720d742688392873314d486d43938732009c02a81810b820d3c1b0823b0b721ed41c98815067635623dac399004e01540c085c1069e0d8411d8731102a2b9a1ccc1810b820d842dc835d0732134600281e48733009c02a81810b820d3c1b0823b0b7a16ac2d0839909a202f21ccc02700aa17041a78361047616f42dc835d071e0e643da881d9a72369c117881c830306042df890d06c206041a7802700aa08e42d585a10b7e133421d80bd15de06ac40a84290f4e3622577c5a1004e01540c0843b0b5616fc2668361069e08e405e85bb15021ed454dc00307952a062148d8094eb2a045f24181830229d219dc72f067527fe398872f13fd29d60138055069e0d8411d85a106ba0a8c2d584cd14ea210c11787a71ac529d602a834f06c208ec2d0843b0b5613346a684290179296e29a86e6908729d469f433b8676210c52d85c714a129de54d85c714ed2bb6398872d162617f458b4ae79642189c5934a759a6212c469b47b58e5e1ed453a4ae5871629be84a87ac93af10942148d7a92af29bc69847b58e5e255c3da89d694eb255c5dc85c914e92b7e0c3878d8b6246e43c6480d8b7a0d3c1ae82a30b720e4c527880c95b7293c0554ad98e621cb40218c110d9e2e5a56bc38b0c622b1e54e87f2908b192437985b10dc2223c4224aa98e621fe2550c9d50fe52a7643d88609533222c3c68182952742043f34a89a3760dca533c7310e5e2ef460785cd1531298632885b083031cbc2d585a103010cee398872f067506260de818893ab) (ReplayFast.packedGroup 6 0x11a423383770a4a322a686c50308d1122624484689a1710844914d098e6e1e42155c46908ce13c428c42a785560d24153492392460e1a680c5b119cf1e546734cff88d20ddc67ec50307d20f52332c6f10cc933ee84785b110121e54679c3d519db140c6734ceb89520e22673c46919cb11b41b94ce3891a0dea66fc3bb0a3211ac23484c5091216ba3a3c56f0e8d3376299846899a312341be4cc9891e329e2338469097e146264cc09d1cfd32467aa809d1e2d31be2548c6e991b0b443614c8b89e2135228cc5190a4a16ba63fc3b706f131ce243846898e312342334c6f8a0611aa22bd08f0b6220243ca845698db024c0254b7d826a226408c80c501960b6c16e817516f9316e0528f36971f16c421089b287d7107c4a841ff87d607fc5c785b10f5e30747e341ff801607fa62bc2a50369108e3d7838887d707fc0fe85b1216a423c426909103da30540f78223045a08ac89884231082433c4e590950016060c0c382b505da0fac0038c1d1897029474843eb87d60fc425884ab096a33b43f04c2b8c6e1742613c0a51ebd304616a889890f304640bb813b0b5d165e36185ee895f1a143d9429587860dea148c0a51ec109ae0538f9283ff09ac2578c2718561b241148c11014e272c2d8908f10f242d4848884d07aa0f4c0f681f10a0607dc10081ff05aa165c39586270d320a5414882d90f922cb40508d0118e622646644c11896a30442d8426b984e1b242578c2b07da09ac1f684b51e95311e1cf836a985707f461b8c279f7e12bc0fe85b1211e42d4848884d03da30541f68fe08f9b0dbc01f86678eae1fb2257c6c9185630ec25786670f9a08a44e585b1210242d41e9841f17ff30347a647cd86ce09aa333c4af171d142e31b85b1211e42d4848884d07aa07c4301850305aa142a31cc73b03d918be15f87e0895f12bc11483670d92272c2d8908f10f242d4848884d03e20b5413583d307aa109428185970c4e1a6414b8c128b2f180c285c6f10dd509ae114908f212207b40ff81f703e216c440c80a7108220fc4e5885f21020fc42ff86010c62309c31783d10e4a118405090e503420b6415786890fa21f343e4881f22aa2cb413585970cce11fa257c6c9096a12a411489cb0b62423c840885f216a42440f681f103ee07fc25785b9076e0e7460984170a1512be25784ab188e1cac31b86390bfe34845ff83d4988f18bc34981a0987707f461bd08f212243a261ac1bb030530ae6158fbe986319fc60e4c2b83fa30ac4e59095186230747f14c31896212d47aa4c2b80120294614ce8b0a0f08b484444238a0e108c1eb4c2784561c7c3174c23873e0e0a60ec41f0715306620f8382982b0f4c3158606982700247444bff8a0a2ffc0d04c11a16a3d2c1f6845b07a9303e1138c0d852e0682603c0a51ea1142e2d890b507ae142c6034c0ba10607b2603c9cb0b62441484090b500ca06841eb8323052e141c601c2d902ae1e243e84bff852a0a443f04bf98cfe0e225fbc46d06f92fb61f6895097cf46ec4df4be38bd6179c1688be189e61b0a5eed0ef03d92f6e85483d297b30e7c236837a97a7423c113909103d92f360dd90e488af0dcc22b83d49797089c0f64bbd87560e225dbc1f3176e06dc0c74bb787d217fc1bc839f0ba12ed635586689767108485783d297470b6c5d14baf84ea45225d1c2dd06c92e8628080c8973b09e40c9440988120df25cac07f007d2e460fe8b88971f12c425a8f4c971b02847884b898382060a5c3c24300e52e06877818296fb0b2c1b24b7b87da2de685c83d296eb1fa4426860896d31aac4e588790d2d2d9e0528f3896cb0c0c10d463b8c7607dc3034b5b907622aa5acc20107e61822535c421071242b41e9492387a6228e1cf83e906f1226609a811c912f0fcc1e9488d814a3d62445c4210715221609a80ca90f723ac41b4877893e0df23a3c16d0e8d21d60b7916890df18b444c427182de09c2431c2c322dd1a7e2a6869e90b3248c8c0483d82de44da418c02722011f6e27387da81eb0b3c07a482d94d6010a3a1c1710e851dde393877686831cac1a047e38e5e457a35ac7290d691abe39486ae826305bc098412f82de04ba096c16f025904ce0b781328e431c94390408f82e6023a045c173011518f6395863c81d705c407540e782e2039a074c17101d11bf639386fc8e031c9c38046fb8e4e1bea37fc7270dfd1f4e3f187d28eff1f8c3bf4801907a20b23eac83d10011e2641e87888eaf1f543ab474f8faa1d3a3aac8310ea91d36418874c902721bc4094825910a20923fec8850ff91f1644287c49057225c4154811912e20423e5c8970f9520a64518828909f218c43b484d90f621623a9c87b0ea52126446884e8e9722343a5483f911621d241cc88b109916c642485b08b3720fc2cd48379072166a41ac8370b3520ce41a859a8fbf20cc2cd43458fbe0d123eec7dd06892d4e38c863282af05b40ab415982da0562046c1730119056e0b6815a901b17d440647d988961f62339c72d0ce51efe0bd87be8d6f05e435b454182e615025a8c72b23c12d3e27b9188969b0b248ce4b498592454a5a3c815223d026e0bd809a812b05ec04a409982f6026204bc17b012d050e0bb814282d305d40b4416582ea0592321c7310c85190639886408c7f1cc431f40f782f203da079c17901e51c5e39687168d8f)) (q (ReplayFast.packedGroup 6 0x9c2f485e70b560f1c0ed85dc815708ac3978731004e07a42f481b70bce0e7c86085a108661cb405580bd03b600041e1833f04520674286879f0f2e35a46578d1b0f2a433c4eb837116be434c5228b17162a19746d8433f83d21cc4013872f0bce17a405580bd0b4243042198001045634c420f8c9f045a060652290d31a8102f6398872d0b560d841ae83c703ba102c1088624815708ac3978731004e07a42f485a1218210cc39681d1081618742f88007015632bc6c589d7045a2912055c5a10866009c39785ab083e06a435184d5017a02ac0c08af484574304115822d045232cc0038d34845743040f4822b067e07cc6bd872f0e62009c2f3839f0a1a34d40038af1070e29bc0f6450d8e5e1cc401385e906c20d740ca883103ba0004578433fa18207a41158d1f0e5e1cc401385e90bce1684219872d0b56189412381fb1912102c5e842478e622ab2115cd7b0e5e1cc401385e9036e179c1cf872d0b561cd40ed8d35078e08a40ce879f0f361ebc84883890952088c31283750a1a119c57c422383e607b20f4c0270b6a43042d0843306ae0d3c2f882470c26088c56981e905c22792111d0c1044617c46cd8d910b4210cc398872d04562aa45118b2f0b8e010c86b8b30845743042d08433044608ac64482470c2628d46c887310b560d8c1e58003031e34d468f822903f62252123d0c1048e088c2f88d9b045636446bd85a10866009c398872f0e5a16ac31281f306f20e7c1e5833f000634d41148aef03da2cbc3d6909521020e240d084a90d161a846cc433f86ae0d84398872d0c4a08540db915b03960cfc69a8d9507f308a432490e48457430412382231af636442d084330b56102c1bc83cb000232cc578822d15ed088e86085a1086616ac4358aa90796088c212841f218d088e0138ccd11c608a42d090c108662d1c2d5886b15520f2c123872f0446000c0d38d4121f61ed2111c22d044608ac2d090c108662d1c00783670bf200b401790e321f6010c4818763089e00cc205808d04621d842a7881107f11d8e39787230b4e0d5c0218bef120625840b9844f011a0afc27687630ad202241a280eb05fe02a40a289c491c71684860843310d62aa44718af7946a2bba471c5a1218210cc57b486ba1821684219839f11c6107c4358a2315ef29148698da890d72bdc0d3822d10d52bde2d090c108662d1c471841f073e0eac57b90db21da43ee36586cd217943b663490e3845a330e0008cc2a1b7009c66648e3873e16848608433004e360486d8a2315ee18a46668357069e362c17088e2a1b71cc43968815165e171c0218b3121a6362c86bc6cb0d9e424a869c7310e5a17c430e861f07d207cc87181ec965f2054398872f165e189c59a42478b42430421985ab078a2aa412390d19b2235ec1d28d6a848f1cc439690d707d2434420f90d3048e36a42f8861ca1a716ac1e285a1218210cc55486f51446000486d50d18b560f142d090c108662aa437a8d8121a2434c51150d78b560f142d090c108662aa437a872d21ae43642f8800121b6438c0f882d50dd1438e39687b3216a0f5428186e6a1b716ac1e285a1218210cc55485a7045a434465483a5197143666c58d77074a36a286bc5ab078a1684860843315521bd412390d1148a434e21290c6a1a316ac1e285a1218210cc55486f5045a431e0008cae848f16ac1e285a1218210cc554841f048e2912862c6d10dae05525afc72f0e5a2d7a2eec7310e5a169c1b083570bb92ab65698895912a2ab2569c8150e622b443148ad2a18717cc20283e2848f1bd40018246a18317cc01385b486c70d8c19d4aa98e622aa440a8b010c4e2c1a3c6c1fb0f1942fe605819c93ff0e944ff50b9a3c60e1a4ffc9ff070d42be2f983e2a15b155429e50a9861e086a852c02f059e03da84cc4f709de0e7284bc3b506f54236426908e995710941168f4a995332a465585aea1130e7c2f54f4ba11e42444048a9d1e9536d61148db4a10f12c41c55085883e0f4a199c333054933e667c8cf706c93fce0538ec29f8716648bf4f53953a20248488425045a3d2e64581ec9e2f089c6da4ecf8bca19ea757c46d08cd3aae23684649d1314cc2354e8381463d4a679c3ed19e539fe184824f06c936d684789cb212242046d7c1ed03e6428c0c74dab877207926d2c4fb01e5368612d86409b3f09940c84d7da11e16c440487af1a151e761c9879c9aeb3af41d38dc29a6f0eb42e84d2fa256144a67fc42107a530462818c10999312c41c44c9984e60642648c1d904eb09d40c84c13900a429c84d4bff81423c52155c201007d07fe15581ff211e16c44e5909110122a743d790811f96348c64c81ed191610946098eaf000e2ffa609cc91181a304a64cc229045a324475780071f85324600580091d5518e631c880e99170f4c2ff863097ff2ffc7e14c2983da305639d8866855707fc34081fd211e16c48488809109a1ebc0f68229045a30541f483ed19fe30a469182ab000e3b3c6458e91013a123c74142ab9fe634c469782ab091e3242614c00b00123ad464f8c9d1852332464c4cff9a6e33fc0038ed71a7b349474a4cff99fe34de00580091d75349620f81ae9a47107c1eb850308d612a460e4cff9fee107c0d78f5685570aac67f4d218dde1b9c18387169a33149426a4d13861a1c5a688c2c70d85343668683d69917) (q (ReplayFast.packedGroup 6 0xcf46a882fd03ee15146c344278c6e107c5d643a99aa20bf419e81f70b8a02ac39885ab0b4e103c1e285c909520ea46b983ed0c6e2e921d4c5a70156103c2d585c5078a009c39783a9084e18ec32386a1161918ee396908f10d6424428181ef05aa242c3758b4a8b9307dc17e85a70156103c2d585c5078a0cf46a886ad07520fb46a244278e621cb431d43a981561cc4397872d06c20d5c5d28ba9174e0ea432f85c91596109c59e46ad8b5617141e287310e5e361c6b983ed174a2e9c53585c9197e0664538433d867a0bf231dc5ff0c022f121d4c7310e5a2e942fe8ba8867b07dc6a8833d0e5e1cb433a85c50e621cb42d585a1086618dc5148beb175a18041e28375179d0cf619e81f70b4210cc2e285ab211e42440f6822106c60f2c554433d8e5e35440fb85c5004e16ac19e83c5079618dc021836303da1eb4424885f0b9e45f434190df07521a821b1c0030002143219ec63b004e1cbc0fb872d0cee0cf41b18d890d42354431b80ab0e62169c1d4840f1ad20fb45d2463b83ee35442a2c7310b4218dc20f84331759109e5778a70875302ec53f436381561cc4397872d0b56169c2d086810d1a1a0c5dc8bc3179213342fd80bb081e2e9a19ec0ab06c20d5c19e8aef159907de1b18361069e07dc2d08433138a109a17ec0ab1ab907de17e81f70b8e1734013872f06ba0d3c86a85c50e620d741a782a3149e221c53242fd801607de2e280270e5e16ac2d082fd0d4207dc267881d01760ca600186f483ef0bf4013872f0d4216ac2d084cf0e5e009c17e86a103ee140c47e83a9065211a21d4c2fd004e1cbc35084a90b8e36546c383ab083e318456b833f80020cfa194c3290b4207dc21985c7073e15146bd8cef0c761ab41d4837915f91ab6398872d07a220545eb86550a1518ee05585a7081e123c04e8cd48a8b16840fb84330b9a171c3988361069e0eac2a28c53000232cc11c8af10c0708b4589454581561cc4396836106ae151430183d117d62a1c32f8601168a2bbc56846038e62107c5e7454587d2107c1d4c7310e5a2fac32a895086530bf42e28af7073e009c3978d9b21b2362c1d58c6906f20fa435084a914b10bf66a6832907520e942e380430d061a1c35685a103ee13a41cf85c50b56169c4e588410b62425442b90b505fa151444583790dea00046544545873e0de486842fd808615b4055872307d242146c98c250c0618ec303871f0a8a0bf43f043298b4210cc2e3804303ee15b42748af70e621cb43918c2d1b32362486f83a921fa2fac1f485450f7a20ec19488ab0e4107de2e3804303ee1a0c1b1896d1b3236241d58c6521fa0fa486f87bd045a00046604a599766330a4b6c0270e5e1a8435183630b8e0e7c2e2896d103a000c0d486f514ce118c1bd496d804e1cbc3508a7f06c70e7c1b185a1001210e21b1c5c5110e468c1b148fd895202ac6c98d8507562be462f83e91766000465e41f7815607dc6c985cd0b8e1714055873111fa221c00491a3197a08b452c48fd8156361447e8af883ef171c02184e9073e1714398872d0e4616ac2d385a106c20d741ab834f15a625b442085b110ae42d4301860507d211141bc8b3503ee080456d83ed07e232041eb85770b361e8c44386f51ad2003c881808f19520244484488786c20d744434adb8b8a0e7c1f48ae695a70e7c2e28ad307d218041bc8b5f15b621ae4e985b10e7642d443581ec96bf43442d883ed216a41ec6b44b4b9b360fb46bb4ad3a1922b4a443c005110d2b4e2e3839f0156169c5af840f06f62b4c23680270e5e194c355865f1b321a842548b4b1b1a43ac2304b4b8e620d741ab8463091e0a145a54b5f873e1714573c37915cd2cd661083ed18492cbe0ab810f0b352be61cf80ab074a0de46b84af78d9202ac013917295eb20fc4204aef8316085a573d0d115b735ac1d6800518a52b4e6ca80bb093e36340508cd6955b06f40ce4a4584d2061251ac1fb2341215688588549447001c11c46398c720f4a055c0ab06c20d3c4e2c5950471256e3968b8517821b3c5df480d86ae0d3c4ad880d05bd1a56355869491c7052403248958f5e0e1a448c22f03391d86325846f08c102ae055876090d720541eb4811970207ba3dac59910651a2e8dd8370815702ac3454763a1421eca055c68106ba0d3c15280ab0d021c640058ada8ec3009c2da85f11ac91a2e6b180ab0b1a2b9a213cb2f0e621cbc213465d8c4e2cc22eec6b30e5e2cd4021836106ba17242e38a5f1b562c1a2a7c3d90a6d0cfe1168cbe845736a438c8da683d3002c0ee40bd939621242e940ab83d21cc4013872f0bce0e7c86085a108661cb41b08357045602ac05e8735042a189412383e9067e107c0c0433f9a3607ec6434181a21e0f4a05ec1e90e62009c39785e7218202ac05e83c3045617a40db839f0b4210cc2a7833f030208a4398872d18ee30fc1c387ef0fe61d24848880900320f4c1eb83e90072140c30e81ef0be222446a04181867e07a439880270e5e179c1cf85e9036e08ac05590c1017a0f0c2a785a1086620c40c0433f83d21cc4013872f0bce0e7c2f481b7045602ac86080bd0786153c2d0843321b60cfa2a7c7310e5a205420f8d31189e321c0ce879f0f361d3485a9091003207b40f881f30072187c1ea85f1121646a2286c22d0452327a19fc111148a362a05ec72f0e62) (ReplayFast.packedGroup 6 0x5546b280bb1216009c398872f0e5a0d5c1a786a305c22bec5cf81a30c6e17a46ac415582aa288c51441559aca055438c858d0c6e08ac39a868303d5066e6b281550176242c398872d06ae0d3c31482e1173d05065a3865c8177359405d86f302aa1c641ab834f05c2009c39788450282358c35086a30952074431b86290c4e356439880270e5e179c1cf85e9036e35941ab828d09521634055872d06c2274c2d8910b0f5e066c1c18d2b1a9a1cd40d1838d042e21fc12341d19aca1634088802715b214c42d885b51aaa20641ee876108c22fdc6a240bb9aca009c39780bb0d42358c013872f0d4204441b0835d069e07dc38c804302aa08c42fe81d1054608d459083db0b69074608880ab004e0d841ab85b507ba2b54194821681771cbc39681d11ac219d42368d65099e16ac2d08d631a8a07dc05d84cd1ab1133e6b2858d004e1cc439785b10f2a358c0fb87191ab21ab462385e6899b1acc26641d19ac21cbc01386a3069e0d74150872f0e5a19d41ab834f05c2359400581d083d7422c0f543298e6a35620e8c5ab0b42133c05d846303a20f14194895a8b1b359405580270e5e1cb41ab834f218a192448786a11aba29846b0858d103a02ec33a81d108c60b846ac863715b117261ff87b68b4f15ec19591908a1b1b9408b433f867e272a285c98101aa246a1cac97701ae24521c8c9bd144203f45c543638a66046219dc97113e204144f5428b97aa1dea118c6ad046107de31b884a83d306fc0ce41a785ae07c20d2c9df150a01644694199a1024382088c1a5022200242868111000a468c0d2819903e635441b0835d03da1ecc3ca81a703d234e40f28395067612a41c88a59140d07a60558d3b004e1cc439785e70d660e7c4df8d2c834f06640f981ed0f5a42040888005234606941b085ab06ba069c0f28d59072a0cec25483cd033a068452c85dd037e1a4c63241a7833207cc0f687ad2102009c398872f214617a2088c1a506c20d3c11a81a5033207cc1b18d5103ee0a2c01387310e5e1cb42d0843303d2069c08885e7073e08a41c387f3212220240f783d705aa140c48586eb1a8107a6398872d03d22c5a1b1c1f71aa2009c398872f11ce17a40db841f1a62044485f428b8156368c6c288fb015634ec8d5883083d318e42fd8b12834b0d5c1b080ab0332085c0f98d510b56002c00180070e6a07dc6c083cb1972368c21081a5044218e41f483ed06f235ba0d2c1f71b02354465c84210156368c2d583cb0b4210d4554850b06f21bd20ccc0ab0b4217240cc81e9001607dc21a828b031e1cd40d28cb91b46275c1b1428b83d2002c0fb81990b92009c398872f0b56168414585e9035206942d386a309a9169e2d084350e5e1a94590868283d306642e4836106ba0d3c11981e90952169c52c82a90d0614343d346838156200a2d3c1e9095206641b0834f0466172405585a706ba063c341800514b202640f282a90d66103c027850d0f4e299a341c18f03d206641b0834f0466172405585a106ba07dc21a850d0ea207943418d85195e275c576468383d212a4013872f0d42066428681e909521a0c4218af110611d46254836106ba0d5c1a781db14b233e46c084b91b4d07a641681990b92009c398872f03d207dc5358751051507a61b0834f046600140f48a6b0a1a0e5619d8395119d20b60cc8361069e08cc2e48d510156009c398872f0b4e0d740c7882d000a02640f285e70d660e54207804f138a220c1148b08905b063c0cc8361069e08cc6a880ab03ee20b40ed8cb91b4636040d38aab176520b60cc800c8d0702ac01385b508d646942fb41998b92009c398872f0b5616840038009000207dc535818f036e066448685e7073e1a0c40e84d48d0702ac397872d06ba0d3c52c82a914e220b44ab8389149e1ebc69d85fd0b6205543418c0892af0d741a78a59055220b4055872d1b0a255c2fe8b7694e334fc6c48a4f949e1be2535c0270e621cbc1b0835d051607742f44a67815636b41008c92921b00242548a59121a00042d58731004e1cbc0c781990bce0f1c05d819306ba0d5c233848f050917261b0834f0b92001c11a85c900121684219824694cb19342d84a59804e1cbc3504a298e621cb40218b310d9a2ca24e8cb9b01fa274250ac50f05ae44424e2c36106ba0d5c1a789c507e632041f689c5815635c41f78c8e92db07f41f688d48b9316841b0834f0872172247ec3ef12a1221e8b6883490d72d4c326823c902b04d402841e986c20d7400281e8851702ac1458da2900736b40fe8d268e470e943ff465d82aa1cc4396865d162d1c7e42686068d5b010c2fd81548cbf439c8704447888e0e2a32ac53107c918ee0a481f1095e0192301c6cd1429172611c82468a8b0ffc1f1450b86c20d3c11c85a108720d8c1f483a9845a18e21b1c22d15d90cfe4248c2a867b10840c042fd87d206020fbc5a108660cf41d48d5105fa07dc2e287310b560d8c1e5837907d2109c05587310e5e1cb44018bc517860cfc5d6436381561cc41b0834f06c6200c0008caf0472109430143638e621cbc3968637083e2fa45f58655211e2a741b1917c867f1bcc32a88150a1646a219ecd5105fa0cf42e285ab1b0e15141e585c90c6e107c19f87bc8b9317142d585450796354419e8d8705fa1cc439685a1086618dc20f8beb0c020d8c614917c8a8b)))) (q (q (ReplayFast.packedGroup 6 0x5d40bb811b1a090ea6246846885f70354568407382ea05dc08d80731a09087e35c85e6838b1ae42f441518a1243220a5c425075104a615f84ed232d049609286d50d9e28fa092c603142102ae054812e80e702ac0868072815701cc0ba81770156040c4bc40ab821201ce5dc835f038a05e45dc895300e62e6427682bf043e05dc4d7817b11da05d4508816b06aa0d7c126844f17b602ac17b82fb024a04a459d8ac90ee600445778a6c815702ac227824d0fc20d14093812b0ad210742a0814901cd02ae1268151029e052c1a28569083a28ea039c21f177205e44a98177135e05ec4768175142202ac2d6835b02d60d542d4877d00e60aec15b8a6d16762eb45cb8069089e15ec2fe87170d8617ec4e88681170a154c27585a68bfb05e44a98177135e05d4508816b0ca619c43378b9313a21534273890a843f2ee41af872b038b19045cb407397722f6c3be8bcf02f2254c0bb89af02f623b40ba8a11015616b41ad816b06aa16a41af834522fe01cc2b4841d177e16643d28b8517ae29b400887db17262f4438b86c713a217142ef85530eee07145cb817d089e17f40478ac90066087a5ebcbb917b61df45e7817b11da02ac5d68bd7089e2e5a5edc175142205dc19580688efb05dc5dc89af02ea28441aa85a905ee0bfc59d877d13a12f5e0bc895302ee26bc0bd88ed02ea28442d6816b068a45fc20e8599177e2e142fd8bd11726153427380b50fc2052c0734bbf883a15a42758bbe97a3194c33689d10aa61bf25e7c17b11da09241268a6d175a2e5a5e4c5ad02ea0aec15b89e1140a19c42fd4bc18b5a0d6c0ba88ad113e1c8434086c30ca619b45e04bc382ea05dc18f80688efb19bc38b471d82ea05dc07e806902f6233422782f10b5a05ac3be8d11125628f437586531b661bf444e871d10752f0637e8a3c977f004c22680eb0246023a5dcc10102ea05dc4c1c107130528ee2a0812301cd273e4e780fd147524ae07e8553147924760ba817702f224ac07e891c910f1ca415f84ed110e1ad25d6c35f1753178432240ab82ea05dc055806894272f543ee40ab8b520d5436487150d9a02ac0ba8a1102ee03ec4d746cd82ea05dc36d86cf028102ae0ba81770d9a02ac5094ba783f6060a5d2c3a517f12e8e16580bf09f603da2adc22d0c61050e2ad8142973f16140b24b9b89ba15c42cd4b8b809215925c0c2590135126627d84a08927124c24c822a96fb0ff41f24781884a08bc3c04b5f8be21bba5a5c5f10e061bb25a3c8490f1d2d16247837c967b11b40654b358a6211aa594c3ff07c11b962fa8d2086cb0d9423586e508d12c86240837a962716bc2bf83e4961b423c54e917c961716e41db85ea961307342f54afd8b52103c57dc17b02ee01322cac17b02ea0d7c1a6859500f52be63d78af7873e0e1a578d0f903052bb60dd88d495cf1ae433b4adb8de6192456cd08d0c112b4e85b83d495a304bc0ab847b0ee92b362bd832b02b12b2e17f86fc955716b42d185bf0b821352554c6b90bd92a1e18d8344816f429c8678371016e061253fc17b02f206dc0088031185d29c61d683a51899285e1d686ab06e2285c2e94a6b8422064a10ecd33052e33c210cc21906a608723e6c3ef0f99299e160819089af10a486e44d389ae167c2694a6187fe0de252cc20f041207da527c207041a07da514c3ed0f7919ce1868672944717cc2da4a178f2a214a503c7030dd127c62dd85ea93d71d1433c49e58b7e16d24ebc57f087527162028211009d25de4bb8ec4937f158c38a495b92b626f62128429201d26c62ac871492ef18dc763495b9d7e107c7604957839a0b340c8425384a601c404b491b89fa13e41bd491586fa0f941bc84f70afe155411542478afa091a487c6370c0d24361f7836e92171ed437e48fb87de2f6c1b945658aca0512473c56102890b260c982c9031d234e0eb8190919f0eb41b7488380fe006243fd013074e401243cc18f10970c240c84845839a063a421c6a30d4e13cc36348318e9e1fb2416c3a706dd0396072801a903b14bc235424789e2091a406c42507ad200e1fd83b504551f8e19a858502d11e9e212878187ae1d640324767866205a23a8c257060607da39ac47906e11cc60e685bb0bd91cbe250912109451cb617081168deb16cc321861e8dcb13bc359c58304551ab629783e48d070fb41e9465d89e61b122fdc2d10fc50ab618c82ad22fd17762a98599226a1bfc16b81308b5f0ff485745ab8622186c38a45a18a020b4c07b458d8a0203ca28cc5190b6a175c32145198c1e1902267c5010d8d1336297846887b7102c1bc43658aae1574234436180a2013412c8098827f169409f835d89160d5e06580c505964502013c0271cfd0d3e0138cde8653009c5be42e9804e21e2173c027194d0a260138518850f009c5d14247804e1e0211ec0270ecd08c60138a168457009c2d741f7804e0d920f5c2e7068e0ba2088c28906a20a1a013c111004e17d440641d18d2618ca0d1c6e70dd214d416f419b94de0e1a0aac3e9082e0f8a0a0c9d1147902ae07f89b0804f02ac0138d5c817708f431940439a12061a013c0270b6a359405d890b0b1a04441ab834f02821b3402182310bfa0f6c17089e503d505066b280bb121616340888361069e066c0aa823502820f6c58581f303d505560cd8d650176242c2818361069e) (ReplayFast.packedGroup 6 0x3e7a418c27f19824482072c3ad037e0cec41880e4998306440f981b7217d32fe1148dae997b1ae43504cb98a1e0f52659c4030456147c1f04caf9d9a19247644c87990e3db2654c5630829329e33e8675193f0b3432e451d8bea1472649c5f50b69323e796864d1e55322681786472059321e3268f6e99033b2c3268ecc98ef3fc43268fee98d33e7c633c64d1f41319613486cc98c7193c8124c6186020a1262fc2971e55314e8938606989f07f40f64c1398261a0a626c1fd18692d1e5a38c2a90431dfc4104c4b8a6a180a61fc227155930be21290bc985b14d41f24c298ca2406a595c71f06e51ef621287bc81230244026451d965614a428e822a90e706f4114887296570f9c59583e4858f0b1c3634a8188422a044454c258c6e05aa610c59f02d1307e0528f7698131ebc5cb4be9840207ba5d3c1bd174d2bc60de887395e22ab23d4cbe91081070e0e187a910e5206e1fa881a97f344f41c34bef88da2e6a5f4d0a71035180623c82690c92180231dc429045a18ea5f3c53507cd2f261d38bc893471bc44d14bdb890611925ebc6a90ba52f463259034979f192c7944bc9a17220b25e1c3a51bf92f067e681bf1f7d2efe0de8a44922b070448a4bb9874e0e1a5dac3ad038223525d6c6511d992e963258fd0973f192c7644735874e1cd238fc71f0fd12e6e1d38a5a82d718c40b58aac973312cc1c545ff874a433c85388390306206c2ff85d0972f12cc1c44b9389de128a5c5c3e915111036206822a970b15fc8564b7d837a06ec6e54b3b826a0312568cad105052cae216840296430c2410b4b13859613d48a04aef82ee05ec0254a2f874a28ba56fc469140611aa568c35306160c24502c0990095280e27784a68dc31bcc37049a3830e1824426879092eb103c1b04953865a07da085c3a7071103fe07f810b12ea0414502410b8216254a07fc9a3167603fc5014acb874e2f9a564c3ed07d51ace35983e694db16742cf84a694cf3a8420f8e9e947f05e40bb80c2944f289c7644a3d88ce11ac2aa84a694773a3451cc0a31d3928de109820b03ed28be1d38dca944f09a47404a2184522ab250dc2d720fd28461d3837093fb27f43ee8e94941b312c76b49fd814a3b0a4f0c6a90cd127462aa855d07c9260e4c183e4939f0e941c449cd8a6622624d7c3a723cd26960528e9a932315f426a45dd8a5e17744c1c36507cd25e627c84669257029474c491d8992119a48ac1850cc2174a335c46d08ce12a45d24601908e274c544884f21ee19ac300818692170e0485e48f589662e92466c3ed1511227e0538ea2913b0e9434548879d820fb4763487b814e3a723eec0a51d19100e201822a8eef14ec034476d909a1fa2317c1710c5d049627381248a331cac43d40cd82e60332094c1710251095612a85188b4f05b42d3471d82e2221a37fc43f17350ab617682ac8d9f24541f146cd8c8e2ed2138c2ff04e10b0e1618a668d5b0ff4589407389da01ca10fc5b7043d07162db81c48cdf154c56546178be62df20f1c49f06f507860f1835903c117f61df8b208bf70b1407945dd8bea1ab22d5c20103d903d60bc80f48b1b154c3bb458b866a2e7a187c30f1715133e27e85fa88ff0b4c267442b85a6163220ec5630b550e4627f90a486770eb41b842b7885208bc2c8423389720e220b5ca9d0f3505061278232825708440c741279db2107c76e4103832e03a414d87c30ed501ce15f86b480d317f4034810d00d217f40818072824b02d4075847f22ce1db2039c5fd00d205d40bb810912f101a60bb8069135e17f40ba898280d317f44d2812500e62f0c034407382f605d42fe89a501fa233403981770e561c9c4c88a3d0c2a185c5108053006e307a092c17b02ea17f44d280fd119a09344c8807302ee091419d860f048227f436785b480d305d42fe89a501fa0bc448e816b02ee0d542d481250b16163c27384ed09d628bc4858a1b179201a45958bc10d921b343368712824b05d42fe89a501fa247403985f902ee049415882bf056e28344858a0500d2049c0a0892b0dd61b343bb889d112622840958573146e1a7447a871d132104ae0bd81750bfa269407e88cd02d620ec227872113221a0447a412780e60d542d4866f16be1c4a092c17b02ea17f44d280fd119a0bc448e80730bf216b40b5817722fe0d1420e8bbf14361774092812b0fc224ac2a881270a9a0e440758a2f0c2a003c1ba8991079a1714066412b8bfa269407e8175143601540ba85fd134a03f42d181770856289c21d838d146e15cc034412582d62694178917f0bba2cac44f87dd17aa05ec0ba85fd01fa233403985f902ee04ac0458589006a00dc19d83910c36050409286fe8bbb05ec0ba85fd134a03f446682f100e617e40bb8449089e0e444c886150c32050419d80350bb904ae3ee87e117aa04ac04547018aa61c024d2c5fd02ea03ec50840cd849a113c066487b889e21ec5a8499182ea05dc4e680fd147123d60ba81770bfa01a42d6835b0d8a24740bd81790bc2177c0188991134a004400b88f4932305d40bb899101fa27824d2cc670e32318a485c5fd12162e620a0c5fd02ea05dc0a0495381fa2692485c17502ee273a476c841107e19aa3d2c1fb15bd1df6264846a8ee73054319471786be0d3411c46cf86be0d3432185bb046918be276862e8c0717cc20283e48bfb)) (q (ReplayFast.packedGroup 6 0x29ec4688a510e56093415f855305fe113c193862f019a15bc2bc8a7707b229ca0d1c1490b520d9c208835506be086c309861b0c3207740d68215096e062c51f85a906ce10442cb8355069a068c29d45978b5a16a41b38716896f16b41ad85b50b7216dc1e38596835b0d7c1aa8215043606b425b818b0b6a176c33b44b7869a05d40bb8355032209fc3f28355069a12dc3748be705bd06b61af8355042a086c1b385ad02ea05dc2d4834d035a064413f865d09461a6c297836312f11a6e0ba817706aa0d343f2465d84fe0d6c1aa88dd0a7616d441584670d36197246ec355069a068a29dc5ad0b4605d40bb83550b520d341708d1b022e14ea0d6c35b06be07940d685b483bb16a41b3814908220d541af821b07d2077400086130b4600144fb843b0f42325a3f2c2e1022e325a38bc4a7193611a21b5cce9014634120eec35f06aa08540ee827f147d07760ee817b02ee05e451f80c5169211b4623803083bb000c0f980011a521fa48488bcb194505261b381f307d216b40bd8177069a05e40ee821115fa237438b8977000205043f28c590a5e052451f80c5000a236c5a4846d006216d41cf83c50b6e0dac3f48795212216c40f68c77045e328a0a4c36715fa14c42978001069a0d541728c5d06b605d41aa835f069a32546658ce1198a331c11382d7029227d23f2c36719b232d43f28cd913ee32d6034817502ee0d541a68cf492ef07740ba817706aa0d3462c8977196a01a466c8cf586c60b7a66cc0690b5a168c0ba8355069a347265ac21106ce2bf464dc531192f333c62ec09f1a0925de1f481dd04220d9c57e88dd0e2e05dc0bc80c505d211b41ec85b50b2a07cc00685b91ab60dcc59587e9212207b4116897698b30d9c555c9f70fcb16b40bb85a902f228fc062827f09411c5e0038717001607741b3821115fa23743f249f793ee333a538ca7118b20e9c6bf49f793ee028467a49f7814a027466c48dd8b5a168c0ba8355069a0f742fa90a28fcb07741088dad06ce16b400183c70b4610ec2da85bb1556237465b8c591afe10a41d387e491bb0d9c2d683c714e218dc3fc8b010c5a2f1a463c9f70fca237402e88c68fcb05ec0ba87e49557168c21d83670b5a0f1c65d8c5d1b060e9c21487f883bb2aac1f4835506be085c202861903b92aae1b381f307d216a41e7840f0c26326c00583cf0b4616d42198595155642b465a80a50296325a856c46b2153119c28190a588da42aa65ac14b19690ba62d685a302ea0d541a6806905d20b7a851c0691a3b0ba41724c9b8b520d9c1e78411081e08441f483cf0b4605ec0ba835f069a08d464d807b001210ca64dc1f3193634748514c9b8296326a851c14b18663274850c22917bb2f7461a4d1d83e600140008aed95da052c6564aed8296327446ac229083e18e20eec1f30b4605d41a6817903ba33c40018005000234cc6bc8141196210d411384291282033c4fc41dd9a3a077400588d492f30b7c03448d598a20d9c2d683c71af20e9c46a81b7038227c46c741dd98a234741ad835f03ba34cc576839f075a0e9c6c789791af1423624a849b045541fe1688f7784ae079248dc91b0d893b5e1d291e69d6f0fbc85549798b7217aa3a8c1910ea2064a32ec6c50cba25e2751c4290c653a8638889b109121c5274dceb9083e3ada74ac18b0cf9247e277855f045520ae33a828487a30f442a188331056145240fc38107611f2644987c905b11f0619682a88cc318b448f41d383a6063a2a4c257215109be1858144833f06f41d289ff070e296c3f787f7212a15248678839221606142e9819f05ea0acc2728661016209bc3e0881f08fa11644e549538582254a73fc2290339314e62981ec9bfb1d343ca801b06e2038c6d9c46d019136c62dc85b49b5f06ec88b4d9393a2364a6d6c6191b411bd62da85bb0de92d4e42f8b528f9f23ac3e74dab882e16ba6d4c7c7115902de3a481bb016e006a6c4cd8908cd369e33e867509fa0b343624da3809a01ac1b04d9b8c4218746ccc3111b2b157c38949838b66260a6c9c4ef0d6536462aa84ef0afa08aa6c4cd8906f52e865d0867a9b1b0fbc1ea4d8b85c20cc408c4d8986fa091c2344d878b0e10ea6c2c229221a274a6c0c27f032135ee09a8a049aef16dc67741258a9a049228cc1730a31033639580cc8b4f1c942d345dd8bea177234ac6470d2909c639382708d5b17cc3564d73a28203226b8c2d5023d35be09a81169ad70b2c1414d6980ca140c16a8147023d359629a88989ac717c48e54d618b3e14e26aec30305bd356613280e3019135562dd8c929a4f076c0c846318c62349a6a8c70322c12b1e8be8ac7070d349e84a9081070e349c0ce4c2d8bea30b25f3c5f517cd1a5e34b839f1a9b1aa42f64d458322064c0e48a4e9a8317cc1b64d3f8d7219d269dc5f30c8134e60ed812a896f348438184b69a6b08448904d319a6217c42f990269a6340fc2fa90209a5b097404c4d118be63442695ca1b1c31349e0db90888c6318d43184d218e061b9a68fc7030cf9346e1f28069080208aa688c42d0456100428f83e49a130fbc0fd8ad297af09945eb867a99f306dc095477787d21882171c34d0b520d541718776934709944d14cef8d72087c66fc5ed04be190266bc9cb2102335a302c8570c09335e1148c0c99ab17d41f34cc38d7219ea660ce9d181e) (q (ReplayFast.packedGroup 6 0x384243fc87f12f70eac1d68ffe846b0d641a4823492f33d547ad84b11ead18e60fe863892ef00d41bd497188160df24accb8d1f9509b6136812e92a73c941349034927b07ec7334933980e3f9a48fd00707de408248bc56b087a0f4246fc8df00de01c44f348df93de01b455348dd84862a1a46bc24d011923461a983590509232616580f0918f123c37048c58afe155445bc481045522ce08c830505c121be70a82691ba120ae2338b8508d5200e24686e08fcb44240ce4035806a42323a8c035123d1cb601a8d928d6700d435946e1806a3622368c03513051b3e01a8d908bbb00d44a945ad806a1d422d4c0351a89103601a840c8a7700d4688451d806a32ca285c0350a39124e01a85dc880700d420143e7806a28da1b5c03509250d9601a8a4e86b700d452c4247806a091a1aac03506c90d3e01a8802869b00d43674027806a009a19fc035069d0b9e01a82e6851300d41444287806a0a1a11ec035047908c601a8230845700d411541f7806a07da193c035029236441f342e587fa0df20d8c25b0c8506060238b8082f7063c0c8837906f618642f585ef0b6e13e433882cd0d8505e6104825f031d05de2f889e4829316e48944035829214ec01a8327199d05d62648e888283142c4d540cf8cfe2e62034c3fd0be6187201dc6490dc100e685a9084806b00d419f836a806b05dc2d480350822350c0bd8141009500d66a18069006a0b940348035185a06c201ac03502f605dc0c0805318f500d66748181007200ec067803480770fbc6a7403980720d3201ac17702f2245c0bd8179127a00d4459403982f605d40bb803912f600d4464403982f605d40bb803b007222e21a6c17b02ea05dc4f68971006e23120d6d0f11795052604e8ce880d30d541a682e11a8606b41b580690a0605dc0bc833f0292353c63d80c507de42920d6cd43035a357c1aa85ad06b616a414284a7199e11e4396836b067e05246a783ef18f506b60d68ce902ee05e404e8ccf09220312365c6d10d962b541ee8ace8ec71ecc42d81ef0c121b4c2d8433f82ea05dc19f81188e5b05dc0bc8b41137602cc4ac469d8a620462309c793186906c60d88d048b4708bc435459583760612286ca5d151601744f144b783fa2b6221ac07f03f6235a219c50d2231109e0fd8c3486bf07ec021433f8a6214d40d6414982f605dc577814900990b961aa834d0a5e01a417282de864f05dc0bc848f01890ba61fe837885c706fc19f42a98a06046210ec3b706f506b60d6817502ee0d541a6872c835b168c17141818fca087430985bf064e000c0bd817706aa0d7c1a68763047206040e6865d05520ba4666821b0c8201342f48b090d3a2d3c233418186be0d342d187e508661d8c11c821d000607cc2d683cb030206b42ca837907d2052c62884351af106062d68327043a000c3f283cb0b4610cc3b1817b02ee32c46198cb7195a109c25b83ab0422060447789b5006e31aa213c35f0c8616b41e585a3086632c46198cb7197632b41d584268fcb002c10e4763800e087238bc71716ae035c504471781b2035450c4613843a001c309469b845a21aa2cac59514e2359a309c21d00160d341af8239069a0d6c1528327043a000c32e8d490c26328a21ac4351b1d19760e685bb0369184e6218d57086b16b42d1837f075610d41e581ac8b2b29c46b683ab1891143684190e085530aa4172850c843b0c9c32e82110b460874219859506be0d3411a81f30c262bb41af834d046a05ec0bb84b70d3632746358229133200dc46f469b86be0d3411a817b02ee05e411681ed1332250446f87ad006e42548408c75190a067457b8a7e8c27168c219817502f2184a32ec5a3043a10cc2ca835f069a08d40f9817b02ea05dc1aa8179043601341f48aed0c2735e46998cb1085208bc4a089f9019e33c2154c5a306aa16a41a682a88b2f0b54569453b9aa60294674450d8b460d542d4834d05c214dc034421d843a002465142e582ea05dc1aa834d06c61cb2154c2e50a7a01a210ec5a3043a16f41ad83550b520d3415082a905c21a9c03484c90a6d0aa610e85bd06b60d3415082a909920ba62da85a302ea05dc1aa85a906be17c410d82e90a1a14e2154c5bd0d4d08761af821d0c8636842dc860f0b6908761a685a3045a015421c835f046a0d6c0ba8179055208744a089f915c20354674421d86b60d34154817b02ea10944378d97043a2baa25bc41f084a32b21ecc76303d90e6e1138af0864f0c9c1af835515f60852193c14106be0d5410a82170816350a0eec429071506c60538d528347005c45b414183ba0d7c1aa81490436184c0d18141000e002c1938a7106ce16b41e685b5000e06c40d68ca2864f168c21d4141834605242d4836708220d541af821b0c2607740ba8177069a050419383d900d2046416f4327864e0e6c67b80a51b3a028c3d08d0e873706fc69443279872029462a80a30f4230f20d6c17b02ea231a0a0c35506be052410d821506b6068c0ee85a906ce1044309861b0c3206b42d686c70bf20c9c0a08aaa864f0d6c1af81e506ce16b41e6834d001229c411a832682830d541af814904360d6c0d181dd03ca16a41b384110c26186c30c81ad0b5a1b1c1e685f9069a05041938a7107361e8462183ad19ee028c687439b87b20e6c235432782f605d40bb817914f224cc4ee898914fa) (ReplayFast.packedGroup 6 0x144c28a8453079e461455c41339562265c11583910ace1dd4450847b105203c407f89e9063a01640ab8ab7047a15fc55d8ac5157a1b6c39084b50a2503fe2b385810b0e2af456283b1156d03c63ba882908f622843bf8ab1132e0e442b3816f01fe2aec02989e90b02161c55e8ac5156e1c9418f86db0e42110c28984ab0b3502161868311005623640168313132e0c1c55882eb06a60d1c2cf84d909fa13c427f84df15822aec49d82bf01e20154042833901d600cc01b8771156a2f5446b8abf0c2a19141df841481e3021c097877901121d0c0b489e8810f03e40784085861a0c4427f893b09fa2b0415f872909e22aec189899709be13642cf816f060e2ac41758353068e01540998085010e08940b2c165025d08963bc8225226a02241a288330e860c6c2b8807993d22a9403c8ab6826713fc49d80111492137c099877b17aa150455f81678bc6190a015c31306220c344cb816f060e2ac41758353068e00ac49d81670b3e136427e84f109be2b0455d8729057e0ae4007809b013200cc0998779044a1dfc044874313d201b40378aa5156e0c6c46e8571068a2afc2cd823f087a292455a85e30c2a191215cc2bf0572059607c80fd02ca27a21c8c0fd020a27a42c08abc82cf0d4c0b3809b05f7000404b4167804200b41158567061a0c44015893b0626265c1838ab106a20bac1a983470132001c033800900a20a844f48b4f155e03f418e80b305f503fe2b38ab10b0a15f44f480ff00a70c740ac402b86a200ac8a1402d86260c441868997060e2ac41a882eb06a616942b187090abe156455a8abd020a059c3bc877b01122f54029802d0056032c07b402d932e2ae449d802d00a2026a016c00f005a1f6c5244053932e2ad41c88ab1157a014c46c803708920ecc0638e430db62b121d9d143001e00bc047824914910e4605480b301ee0e44007802b1492236401b84490492023a0b3c131025e00dc05480b311b200ac07b40b9857a0c441868029156e0c1c558831d0626265c07e816f05d61e0c3c49135115604c4097816707662acc26f822b0ac6157c55a8ab9006e02e446c44df89ee13fc05943b3857a0c441868313132e043c394816f06a613a42cd84450896054c55a42bd86220c340148ab7060e2ac418e8313132e03f41a9853f0b1e15342a38ab9157a15fc367822b157613ec27b893b1566035c15f81570f0a022453b800f00262364035809881572ac407e872902de0bac55c84e51066166c89a810f025e02a404080b280530c44183830d15620c74189899701fa1ca40b782eb06a600a455d80ab057a1dd489a847b1052056402a805911b2026400783b31572139434f8833127610fc0158ab287670c44183830d15620c4c4cb80fd0d9e2af456283b18db6109428a40ab861a0c440148abb0626265c2a680ab09de2ae215ec30d062200a455d830715620c4c4cb80fd06a20bac09780a9057a1adc05942bd861a0c440148abb0e520d443678abd158a0af427686b712750af61888307061a2ac436d8313132e03f40b78353122e2ad4129c62702a72afc096c6150c8100a61888307061a2ac418e8313132e03f4394816f06a20bac1a984df00521e0c23d810f226a04b409886ff0fbe00cc5598443088210f446c8abf156a026c12986150ac6054a096c35305d60d4418683110626265c1838ab101fa0c740148785104a137c2a68ab9015613ec27b893b1566035c1c08863097502ae188830d0626265c2a38abd0a7e02ac115402989be1ca40b7815902ae015402c80d711b224ec04b8099005200cc007802b14922acc2e6843f07020ec43fd83b3226a20dc096854d0152369455c40ab86220c342be8abb158a137c3438311060e0c345588313132e03f4394816f05d60d4c3138abf0c82190c30a85c5156a154421e87df10661c7423d9135127602ac04041678ace15fc2c18ac5157a2aec36d86870e4103ce33686c281e303f408289e9157a16040b340b985d61e0c89a81310066043c23d8311061a02e423680b301520d441a980f101e5094e2b186150c8a0a5420a40f18a0213fc27a809b15822acc55d80290e52292437f82bd156e2cb4129823f15490206558831d01fa0d44175835302ae056402a80f301e210ac35b84d909fe2b0455d8ab301c22abc04088d90052025c5248033057a1734098877922da1ad4431c687158902063948ab1063a03f40b682eb00ae11345528833226a04c404087e1057a218c524493f888a20cc89a8131006600dc04b88d8816702cc49d80b5157102ce05c80b3127d277e02b824101191d962bc876485a70b4c280914093b700948a149358aba08aa425c25b0c32086c425821892631a4c39049219242276c49a80e11261276e06a80d714c524864ef892101b2276a53dc72b170d235e22788d694f329e47ee82011ca929e60fe81fb1ce129de06b80e8899f19f42674a71898e11aa52ec22d1d752966180832f03ed0546328815090a3194428490bc8c0f18dc6158607109a2142528cb130189293e0c2837104ca36ca51fc5af0c2e08c41744a378b662f8a50cc20116b21b5636a81ee941307045a38b9093f3107c114911093ef193c33f8cc893df302c0d049ed852e385a4f3cbc1037607047f449dd9ba2028470749bb9c120e9470549b5837a38041d28e02935737e45e18df6930721fc7048e0b074a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b1a009c30d06220c4c4cb8353002614fc2a685510a8e2ae455a8abd158a00a456084f9045615fc1298ab680530c44183830d158a0c4c4cb80130a8e2af42a68ab90d9e154455a85930b1214fc1758353068e0af44f48581045613dc27d893b02a62acc55d868715620c7c2e38129049a090c46c8aa500da08e2009c311061a2b14188830d005a2afc0158029156600dc115801309f22b042e38052802700ac01b822b09b201bc188830d00522acc0168abf089602e41898997060e2ac4175834700e22b042e380130e0e01cc2b98abb09ea02cc063871b1e6901ce2fc816f06a60d1c41d80ab0a3221c446c83410c4e2a9446f823880e313640b784f30a022aec05985730b361dfc0b2406f86220c340148ab3005a2afc225802b01720c4c4cb816f060e2ac41a882eb06a60d1c2e2806f0bf21c341158ac509b201cc27c807080e72ac418f85c515662afc2258ac10bce16dc2dd82a3155e1a2415986b5019a22248b688d9107629ec2bb857b154a237c11d407189b205bc2798501157602cc2b9883b0b3621d428c88710efe00cc46c8341025e025c31380fd11bd01be188830d00522acc0168abf089600ac05c8313132e05bc1838ab105d60d1c0378ac1158a00dc11584d909e6140427c8abb016615cc2cd877f025e189c31480fd00f2021a01bc0b906220c340148ab30626265c1838ab105d60d4c2b1855f0ab22ad455c8abd09c600da037c5c506220c34562801386220c340148ab309d200ac05c8313132e0c1c55882eb06a6004c11585630ab22ad401b8abc80270c44186805315720c1c558831f00522acc274802d157e112c05c8313132e05bc1758353068e16940378abb09ea24ec05980810aee15ec55b89e900262abc344812900e60934121888111b22a9489a8071010e04ba040c2bf02de20d431788750112093401980eb11b2003c04d406f8ae61a1c41d88ab11121c8435786c90ca61c3a029c311061a00a4559802d157e112c015855f0ea208ac55d84fb0ae61a1c38e893a805b0c441868ac506220c341a9802d025a2ad2016c02b010208ac0168311061a020c560802915660c4c4cb82eb07d2014c2bd85770ae627a455b8abb0ea213d455c893b0166031c1b48013155e1a241bb8f2e80271f8c2c5806f01f22364009869e80a7014c188830d0056020c560808104560d4c32086430bf217141888307061a2ac436c86c90626265c0b780b900522acc2748445106e204c41a87fd06a60bac01b83e90e321c74042893b157613ec55c8369075e242c1fb405386260c44186899702de00ac05c80291566020c56084e9088a1f7c45083e9010208ac1838ab1063e0d4c3908687157619043a884f50e0e2ae405980c706ee0da47984037888a05bc08286db122e15b449f8ab70b3601543bf810f00a604c44f4803700de2362040c3530e1a1902016c02d0b6e0d4c040408586220c340148ab3156a11140158313132e1d4427a8ab906ee24ec05980c706d21c7438d8f3081070d4c32183530baa02062da860b0c8100b61a9864280570c44186802915660c4c4cb830715620bac1a9802b156a0204042802c8103167c2ce8311061a0d4427184e909ba13ac55c8ac1157624ec33680f30d8e131c8a087b7094100b622283910ace05bc49f859b00aa043c02989e90b02161c55e8ac5156e1b6c1e8402b861a0c441838ab10626265c1c8856700522acc0b782eb06a600ac46c802d13d20c7404088ad010602e42cd844b02a502e61868311010b1c9456240838b3e159c1888307061a2ac41a884e309d2137455c8ac1157603cc2be8681157a2b1436d872081030bac1a9877f021e04c4029803300aa025a016c39102de020a015c30d06220c1c5588313132e0e440148ab302de0d44175844d005600b449d84eb010227a4041c5810b0e161455e8ac5156e2aec36d8725063e0ae437f40818ace0c740408059156e160c5628abb0e4a035c597408182b21e1c23d8bd50fbe0d0c046402d85d60c4c188830d132e0c1c558839100522acc016812f01520d44015844d0ace05bc1a9808513d20204041878701722f5456088d7011a2afc124861517522922042c59f0ace16042c285fb157a2b1455d8aaf0db61c9418f84dd16b624c2041c44d0ace05bc02c8081156e11ec2c18ac515761c9426e87de805b113455889970722159c0b787750efe03c441480ff13d2016455b8583158a2aec39284dd0b3500ae2cf800f0026450449d402986260c441868997060e2ac41a882eb005a00ac46c808504560e44099812f026202a40198037156a00a400780f701660dd4536870b082900a61868311158a0bac1868311060e2ac4189899702de00b401588d9010a08ac1c88133026200dc55a80830ace1c940ab85810afe091c4f48ab715762b3401484430f0e11ec56087df17aa136c27088d7157224ec55f866d0bbe11fa0abc2eb061a0c441838ab10626265c0b7802d00562364042822b072204cc0978131006e2ad404180330ace2af436d81570a26145411283cf15761da48c285850e161c1c55c811b08e63ef20abc311061a0d4c41787a311ae054a041c0330456159c041815713d216042c28abd158a2aec18f86db044a20bc15cc7d305b1055e1158567063a016455b823d0afe2aec5628abd0e4a1b6c112882f1052200408787df1156055c2568720844b) (ReplayFast.packedGroup 6 0x162062c21503be102c49083c500621c5c1928017136a18ea02bcd1f0e0619d416685f10dd2296405c830903ee0cc416e8b430b1e140c21e83e9018a01ec16a81f30502015c5698e848f6b100411585290b1d048e05c834b0e0619d435d85f10c3a1ff4203822b0dd2163c2968d5c80b30e543da82bb0249015e03d812302820e543da8057016a20a402c412380f603643e5882d14ce3a6c0918e3913f238da3e5c7cb12ba45dc49247cb8f9602d45ef4057872a1ed405a897d117e015c4cc405992e6016445e482d872a02d43da4829872a1ed402e805b016a22e231dce211bda18ec6e547fd8e0617c43fe86e89027136c30547fd8172082c38185f10c3a163c3fe852108212006296822a8df7152c37d460b8e4e152c30547fd81721fee1a58d5c8fc7169420847df859a10f42c786a70d8a16946b047db8aae1042140c30904220a02305c8330b321bea26ec17309ba182a073c4db01cd065e2ab8d20810b0abc0cb80848a730a1c37441158be21c0c374858f0aae160408a85388fa7155c2be822a878b13f41e247b58bba1ed45128057161d1ed602c805b13f5177647f85dd11c10e5642c88b5115e017445841419d263a2c4fc8e9081b305041ca80e101b2244216fc9c313b218b44cf40b98be216d42f887030dd21c0c33a85f10c3e17546a88d1f060202e428086430b1e0d2c2ab822b0a5a0b7a05cc0b90e0619d42f8861f0baa1ed41a586428f6b347c180858f0f6a0b7a3e5c0b501ad02e668f87030cea0c0416682810e0619d42f8861f0172063a3dac1130189110e2a584428f4710a434d47a18b7a13241ce45778aee149c115478787860a5469381db017e00c23c1ca5108cd1dfe1fe8c8305d11dee1fe86ad0ed11de6216822b09f20da23bac869045a2d4c3d64771908218dc8914769806a0df23b3c22d09591d260f98cda8e871cec436472d8256007c4e2471d813e3ce238dc27f01951c3e44b83f300fe201486682aa8e1b13e4015470b844e427c5e547098a562ca2380c1db078605ea37fc13500951be629883e1085a11a4235825309de158411545419cfe420c87442f58b720edc2f384f904390a4e25c8297056d0a3e27e83c681c71d2486790a70036038c5274019837e0eac2598b970df21fbc149828f0e92433c41c8019171206142e882450a820bd4509434f885a00d44bb834f06f91b363818d510362187235bc7030c3d1ad636b86328d5f1b6c319469f9cc61a1e0528e468cdb3904333c09f1ca11916720809d1c8d18be116886d182a45f230ad0cd214e01041b981211679178e77f85e31e0518460e089528a9f167c2d2854e8c17113441940d781ae036450545fb9352271c34989c88bc712c478045e181463e62192c32513560eb41d38fda864b37dc7ec81bf1f810c8652683250642297a0d1c5e1034623c22f0c015002225522efcddb014a38122eec62d120910d611484348b9b3c8c794846f1e39039e05a80e68b9739d40fe8e568b8f158c308871486570cac390459b8dc619d22c9c5f507bd04a6094880686eb29841ba90f48b1f17c469044158a4616743d083e10be610522c5c6ad06d5162613f91211b0241fc33d457f826a030a2bdc3f504062dd41b9457986b22f842d98a3704be17b22bbc46b08d215ce262856d890e08aa2b2c64715ea1b322afc34906a20b822a8c36d0b6a16f41e5453f8b6210a44d94519852e287a28ac41f2161144e1d3838507ae12a42818eab06e1144629880cc89e716143b344f18cce0dca276c52714e113ae0e68d8089d319242d844e58afa14f226fc3ed02950cb61968335022d0cde52c8337022d13662df81c9053a06d2256c429158d12ae0ea818e88ff0a941a3828488a702940508ef88897029c04f80a31e01112679e809d1e1511164f9880c85db132451e42ad85da0ab43e582d885630dec20840e78562036407344438dfa2eac23e443d8602177221cc57f04550fde27e86c287a30edc2dc84c9073a0874462846a876716dc65e43758bea0dac1ba852907c90ec620587b6875f191c2d8439187ea0804304438d88420e1a1b4c46908ce145c260822a868b14c41ff83fb091e120411583050687161459a4305823e04641828564833721b4214819a86830fd441640bd8c8e1aac05e433983f607b2189c42507de0f4a188c2cf03c90c1e1d5815685d70fbc15fc41f13fd0af61d58b1117110ae60fb8279026e451a159c3f515110a8e297912e853747040c2425382321d9c08e4247826a22640048767023108ee11d85b08487108453a423b8f5e1e54112c38909523abc1b841c386a60d64141416787da1ea20b2c3ed0679056620f83ed13fd055e20f87fe82ab2f9c616841707d227fa0a9c3e9185904ce3d78795070e05541b74131845a424a078c74b212a0eac0788386825b11b44f04129a12a3072087caf50cd10416247891c81ff123c66e40fd87d2205207bc49119b903ce27a80c481e3016c00c40eb826a368a066c46b0e5a11a2063c3f315b502e612f85e10c8502ce010809881570abc0cb829a813711344ef409782e2153405a8510810f13c41c683ca810b1f6400a85cb0385020e191857902b502068c5824f068e08e203cc57f087101ce278822a80e319447d0406f8c963852036c49108cd014e17f8700806f05bc2a987b50b1900b612f816680570efc1bd40298cda)) (q (ReplayFast.packedGroup 6 0xcc1f3820b062e025c029803700b1025e1388727012d005e05c87030be218742c78085002234fc06286750d8208ac29480d50ace347c166805d004e020c02d87270b6a16ec04485d91b6202d402b83e903e617e432986c901ae078c208803307ce09c418b801701b2025e2fd86fb0a96016444d8599012e23ac3ec84dd118503667118e0711aa38aa00bc65304e201ec16980d903463a3402c8037072a005c04b40d781721c0c2f8861d0b1e004406286750d8208ac2948d1f059a16d42ec828106f61f6a06ac5810b1d020e12c8181008e0bea02dcd1f0e0619d416680b9004e17c40088d3f0b6a16ec04485d90c3a1b04062805d016a015c2fc805b17622dac58b890101062faa02dc0110e0619d42f885b50bb2187436080c500ba02d402b85c501aa2f144848c0517f62cc4271843f002a092402d881f0aea023206ac7030be219d400885b50bb2187436080c500ba02d402b85c50bf2035431588e481ab092c06a88710faa11043158b1d164a2c1426d8015103d0356220863c816b17c4055c5db0b69017621c858e80af1c0c33a80110d8234fc2f880571b6226442c7405780221c0c33a85f100ae17642da4057816a0044055805d0b1e1c0c2f8861d1a7e031468f8675059a27c404486c1017217e432986c90456159c29686e91686009c1908057082200cc14080a901aa2a1452b862b1521035606a8271132a1a4c4c340d595461a4c534405d8e06347c2f88675059a004469f89f10112187405c829503c606042d0892100b903162f8819681571c0c2f8861d08ce0452044c7c10dd1017605a80110bd616e44f887031a7e17c430e80b90cea347c16685f90d921ba42c782d50a06155c0428467004e017403d814080bb015402e8088804f0cbc013405d834a194c1ca850d0156138405481e300ba09c40198410816b004438186750d8217c43da861c81570e540d284e10bc6017405a822f14a902267458979034901764c58989117626344c789930ae210fc0b9860a8023347c3818675059a02e42f8861d00221b143748da701121fec02e4097934e1a4c4dc405d9a3e1c0c33a82cd017217c430e8011193e1b142d2859f0b1e369c044805d061208541bd827f0fc62074045c08b0146025a04dce35000e396a04bc4531f2d022e2258f3a8113163c38185f10dd2347c05c8675059a14d4143837b04161f8a042c11316850176202918c80231c0c2f8861d0cea1aec2c785570456347c3818675059a02e42f889e50c3a1aec3da812316aa0c240fb86e905ba2d0c2c7855708720cc452c843d062e1a042fc86530d92159c2be801100ae014c042803700ba10ac169827f001e0854023802501121c844548bd511d6022c50e87d91481022e0708ae916ba026c474408997060384523405d89b60b7c0b7854d0112022c5238b371836017439584410ec9022e3928721114e22ac4128789107612ec20d844102b62902044cb6b17e22c5c3908da9015500de26d86fb1126228423d87c310461c84044803702da03840ad860b097602ac20d8b18806f1c9c4c28a43006e28aa044c72716da26b401b8b7e810b0c24329842b05a602a413f82150066011c0128059120e2c945dd8c0516ee020e126808480b31bec138889b138226744608981136e2f5402e823f089a022a029c309059a07dc18b8653010601645168bf517e62dbc4e3816d0e4e014c12582af05fe3f0a041c083055e022439089c9163e30045fe82ff01561f140b78a7a8113229445385990f8a02ac4cd858d1639020e5b98ae30c5a2d8a02cc309059a07dc18b8653085602a413f82150066011c02c89a904e22dc202cc0e1055e232c4bf8a331462093441e405780b2015c39088a5115616643c486fb152a29a44f1850d151603840414057952e2a8c5468a9f132a136c3938037888200da008cd1f0e0619d405c8309059a17c430e86bb0f6a048c0fb858f0dd20b742be856713ca2d545a1855708720cc452c843d062e1a042fc86530d92015c008805901121c8454b893915462a3454f84e102e20352044c8a5114e166404486fb152a0b7c49b80e714d101665478a550c5a2a0a008c6810d9201640b88097001e005c0088551030223cc47788f911ee077c2ee40978576025c06280e90ed622843908a0f02062802062c4e109ce28b204bc2bb012e031419588a7011203a427084e717bd031615d8be516322db42708102812f0aec062809700ba056c3c280890f8a03a405584e109ce2dba04bc9a1166e2c7c599872709ce110404b40c5865618b4453808901d213842738b1a80b301644898661123101660928059128618b44b2405982de153402c80d7018a136c4b4862d128904964b089410c52257a06bc44112d618b44a340c58c16169c4b74059864a24a202bcd1f0e0619d405c8309059a17c430e86bb0f6a048c0fb858f0a4a1ba416e857d0fbe16f42b38a591686155c21c8331087a27942fc86530d9203640b780570302011c007915b082224841b38059018a049406b8325925e24b449281df8882204a092c967128a18ac4ae40d781c2136c4a4894f129a0356220860a818b252c4b180e1124d016615d812501ae28b406a8b6e80af02e468f83090e0619d416681f70be21ba416e8b43066210f406c858f0aae10e452c82d50ca601ec02b8395018a3a54095892108220dec1b383cb001e) (q (ReplayFast.packedGroup 6 0x40c7ca8f91199a229c2378f9c914f193c42090a721363e6a22acf9f02063e5422a8f90914b335c7a14455999a3e6c22a889b8c8e3e7222ac8410b62429c85a8cf31f2d040e3648f950ca6333444d88a51a2a345c7c38f8d1f523ee40fe810307da30dc87484552249229632781ff1f35226e7ca8005113522860dd8a1e91373e446668f9b1f123df47cb8de7037639fc449d10b0855222613f9121093e27aa440cc090b611a2e4e988410d1643dc41c846d17ae0612017c27f03c600bc1ca487586a2451a0e7c5bf0b6a231c0e681cf032221e440182848e6b46ec39a421580060734401821490e3132426284bf091a19cc115486386762a4c0f448598cae174a41ec27311a520ee1d684ca906f307420f8aa0906b08bc256482589522092419c3a502c920be1cf822d0b3120b62128bec8bcf0fb42f34829878208aa412c46d1dad208e2548c709043316c7c1481f813a3c12409c41f04521dd23fecf05013a3cda3fdcca907c9004e00989be88c7118c5c94127824e10a421290548fbf108488840738afa01ca3edc0a11e551f6620f88fc8faf22cc08f47d586960d4c17047cb86020b823e2d02b0f8702947b447c198be3bf23dfcf9f01463db23dec1fd12791ed67ca879d81463d8a3c4cf970f0b029479d4783813e3cb23bfcfa10ef3028c7b7477587561fd40f4476ba07e0b5c7cd42c78d420b1c3534765989e43bc5c846238be6188a3aece051c5a06f46fd436986d2148c23446998be6366a2bbc5310d320f822b9c51718e50e76243824904560f7c2354033890e15cc019857710560e721dac481076a0dda362c6c508ce1cc423547418aba22da392c67b0e4a19d2265c63709951cc624082488e5718dc11483c4861b107438a830d03251ca677786f31dd51c9e7c982d720351c9618687148e43234438fc30904351c5e24684648e2316f43bc86a08e1b1c3431e46fb83260b2463046f984b617ba368c4ef0ad91b1626284bf0c7615cc1be46bf8d7e39dc0fd8fde8d7f08040fe8e588d67095c5b2423d847a298234cc42f0df119de39f85590ce919ce653855907511026204822a8cc30d2411c4409890e10222c5c1fd0e15132e0f488550b15031626580c48c7b16e41db80e88c770fec115453b880217cc29d83e2880317cc20087d30d6518be38c900c8c5316e466643df8afa160c1ef4625873e0f6a30fc821025d18761f481508c231234008460b88f223b22fdc46d0dc104a609490848857203c21545e7899242a43be45e38b6217762148894863b089c4f790e108661d74177879f063a42d41eb856f1805176e29886d087730ee40f145d9814a3d1a2eac0a31ec916661fa85988ba31c7c1b742498a4609222d4d00d05ae3e422d3c297181a1e7434c45a18c2221ba2ccd1150b5516367b280a31f2d162e0df85d08aeb383c2b8c0a51bb9159e7a880a31f11154e25581f68aa3071c0e481f68a9f071c0e485a90a4b09ec0fb44a587fa1dfc30b837d2306162c252450d9986268c69f45058e561c9c3948c1689eb029472244e783fa2042270c839219e0eb40e08915142d137632689d289b706f426cc22721c9130e0d28b031779034e069801a8977030447344b59c8e028c72844af814a392223fc649108111ee0e084738452439214dc2970535113684d83ed16e9112e2148ae510d1111663883a9088312a42818a80887b14d408f4439874e1faa215c7ed19e5106e27a87d2808f011c3df42559dee4184210906c839f16cc0e786bf0bd2211426c82550e611046212822d22210f161008c52872b127c06443378e0e187a197c3e506571004115432593a213dc190c43104550c5e24184c108c90bee16b877485bf06fc73f42bb80261c4215ac4af00c50ac6325865120850ab60fe862e850310943174271845e2c32136d09110d1099e16a86ee849b2e8c464827322860dea06cc22d01b1092e3c180ca8493145c115423f845e1ef210ac6b90b6e0f1c2f641df891e0dea0d2c1c10309068e1a58336832f125c5d041738c8e2da205cc653017105c6160847e82df1094222416d92f626ea08ac1150325014e17f805282b716ec58441418a9e0502014c4f9005105062ab8438824b13dc49a41238d7219d41868cc2805b0f6c2058211025629ac016915d022b063c1be83790ce600b4312411383fa1e4c3d98183030e07bc0f682b5047e099c18d87d682070fb40fe90ab213614143f487ed2122213487b81ef03da18240c18187063608fc17986fd056a3f0a079c0a31ed103a666f85e681cf028c74640e189de03ca06cc2291d69035e0528a5c81ab373477883ad1da90316261822a817317342398479200502d680b87411f8d025e24b801081131c0c33b408583fa0fb446a4083837a016a02ec1bb00b707ec2a040599dbe3b541f78e3c80af0c6415640538cde154c136403792f200dc7fc84b31ff900de25a84b91fed00ce144846a804f17c4503401181720044381867504b617c42da85d50c85005e1d3819a80231c0c2f886e91a3e1c0c33a82cd0172005c05482810be2187400886c1018a16d42ec858f045614a415840178b1e005c38186750be200443608d3f1b62264200bc7030cea347c16680b90be2187400886c11a7e031402e80270106016c2da85bb0112176405a80570bf2194c364822b0ace03542c78529010a005c14a80310822) (ReplayFast.packedGroup 6 0x3e4a0b5cf9902d63e242e08f928b8f1a2c7d7416b88f621442d9822910e622ec2e381f308aa10940b586350d6e3e6a2e3c00f04520b7c431879708da433c00885c688f7136c454847b115922a626d88a890b3231c46186e11a1611b442c80011cfa319475248c3918e37bc6f88dcf04d217ec2b248bd918e3c3404e8f40913b0fcc1ea4865874a16c444e87af08da119c2548c1885130a242c7474d803621942db8f9f0b6e16e47c98f950fd61d3245cc41f1171219600d88650b6e3e7a0ffcc7103fe0ea244dcf9d0c223e6a432cf95003616e47c98865117902de1d38bb9016e1fba432c89b10ca230639f81ff00d922f67ca801b0b721d3c7c944499f46231c22446938452107c6c285b101761ebc3498c1c906f1a347cf47eb889a3e5a348c64f0fd51a3e348868f106d1d1e1f781fb11a90c8e1918746917323ec23688b8916f07ec61b4871874e0682038c0711f2d1d364e59095083e30740d784b11e7d034e3a687af075607040698bbc85fb127c0f1837d073e0bf200dc7851f2e21c400d48b5883e3d2a428c89b1f3d1fae2d887af0d1911363278f9e80371e147cb801b1f210f36324824280372144226801b1f2a0f347cc8677874a19ce20f81a08cd71fac7db45138cd622721e6c3cd1f25006e2268851003619cc7ce86b910ca124439f806d0cee131c29e401b80363e5445a851304863a72289c055083e21044e585b1214e115484a90b50a2511364288f910036113445a81771f323e547cd83ed13fe107c7ca48b580163e4a226cf7d1f2a33343648f9b089a341c68181131f39229663783d68d5f274c39d89cb10be08b44348c2f084a1aba3f5c5b10f5e3ec41d2889d071a11b43f5846709522ef242cc0011d4d06960e0879310a621640d248519f222144452801b1f3e3e547d08f9314ca1ebc0018007116a12e40858de6916b376474388a788422ee2452cf7d1f223e54666801b1f360fb40fe814b000e3a72428c00b00351ff620f88508e9f107c53a401b80363e221b5c48f116e44ba0d0c38714b61fcc23688091a19006e3c2801a80e70dac33a401b9f2e01cc0d0801b0e9e200c0d0459b862e1aec2cd42c788ce1204163474f8dc2121c24085ed8456131c16340738f0a01ca2e3cf9b189a379a2acc36d10ee127c09185c71a7d04b6328864b1f79040e20f80ce80e7068400d8f970e9e040c4638073114a19cc42090cf107e3c241348a45036e06ec6f383c3052a04b42f64073891a338c69f8c7108d2156403947eb9d5200046f9474f8ffa3e0a081cf95199a1d3c3f5810310e3231c432cf091057027479d41039f6a040c7d547eb800a0f446f58fb50ec306ec438474f999a3e0c7c283d104523e04286841f0f5a201c1e990e907d2322c1bc8af910c906863c281a0870314242d8879510321fac85e83810ec106860d08f908d073e74339c6491f4110fe23a8f928343006c21f81a11f2a3e4c36b8fa083433e5c264882b08ce1e84236839f06e21a9c3f3828d034119a626483b2879b1324233882b0f42426400283cc8bcf11641b8443f8f0a10fa2b5c64b1f3911360fe844c8a1b08a420f808488eb107c114819f15e110fe2868f9682270fb40898795216a426c1b7868307aa11d423b843f0ad634ba286cccd1efa14342f38f9a8c63107c5e445e79f2a3e441f681fd11aa3e4a286c01b0a1a3e442f38f948c3b07f4113861d189d14366668f9a889b0fb4286846d089a446c378826515cd18768778c3489bb0db4248873f0dc634fa081c229083e313c3d6808590be18c200dcf891f3e040c0428f7d003618744608f950bb213746f388b10cd118767ca85d908a6127c30e837c89bb18743db401b9efa040c042801b09ba19ca36acf991f3a2efc7844673916a229a334c8b5114113767cb8103010a3df4272801b8daa3e5c00d84dd0786379a26ecfa118ce211c42784dd21ee077c339829508da3e747848269148a19a40db8d4c8037003c0dd867303be123c1cf8fa109ba1d3c87b801b1ab206123fac74d00351b567cb848d052a379c63387728d633e4c20f87f51cfd19ce7d08de703763e7426e90f7148a3c22306c5b1216a1b541ea43b58b6a0edc30683b500660dda17acb0b0d620bd464644e5891a31c41d4867309c91ff646387fc82073e7c0818f7d117a230632788a6917f0f6c72848bd82063df445e889b114d22f60818f7d010a33347cd88031f6622ee0de887082073e7c0428f7d0f0a040c7cb4871845239fc8418c4e82073e5443881031136333424682951f3607f48508de6917311a445bc46703ff140c2548514820733340ff89cb212a3eb460e841f0452040c34980ba90e3231c66688710c8e0b9c24688a59e1e02747a2487183fe22923dcc87118e11b560fe86d515b11dce0dd8472810b02147cf46d78452107c36d86d70db21b7431987b907ad1b5e20f822913f207c436b87728db708a484990bd0db602ea459c2651bf9021604288b31f1122d6323864d1f7922ce4588c671b0922c614b8f3a915f0fbc67d48ad9d3e00046f4468d896230720d0d08120f9040e7d6841f1b0a08a40d085910f361a344ea4085820602147c448ab96ce3e2a042cf911f2a3df46668f93010a3e6a454c0091d39229e7cc85199e7606f428c44559d3a00046f341039f2a040c22a88a71f523eec237864b119a33347dc48a788aa)))) (q (q (ReplayFast.packedGroup 6 0x11b42c790170c8e197c61b847301761a240bf810e846317c41b680a10be236c411848cb8c6a156a118c2270a8a232c78f90930462140c16a88991cbd232e4ad8545217923268798c4e915b006431f801b115a14cc74484a91d821b2411388c9201e232c810868b0f5a42544de838a9197403c76085c50bf2256c18f838a919318a43be90211ec64094454c8a9181d22b600c88ab90b240723e7c227103e313c22e8ae4863f1fcc3ad9091153a10a4434886d0ab6018c319831f03f22d443e782d89153420c3454859814a3d8a41bc0a11e410f4e21283d2905b12a47578a108ec30e9c339463f8c7e039a3aed0ff17710bb685a880c85cf140c40640338b720edc1738481006501e6264877d05da119c03c90988e73191c80441d183a2201a31fc0190c7e1e72331c09f1e3d18fe212810c8a0b1fcc848886c89eb193c325904089c7192c80b410d844e04348828065020e0424888410d8f5a201c086911883a308bc21090952102217c44581d121c113462db8aa8895f30fc80f4447885208bc0424443844e1e7c3d988aa886b191c3b9410d821a0f5a217c28d21c110b63258e6886bf08bc5e64355832a06ec3ae43138b7a333217cc6471059098e39c8312846307ec5e9401989260062077c0a31e91016e1df8a608033016c00c8fca80b7016c00c80ef17ce30b429a835504c6400c30b83ff0d7e15040dd823084c714d45f38c2d06aa10bc80883e9082e2f24118c0011c1d03be249885900323e5a02dc49300b6216400c8ec301de08c461683ff200508c62fa82311f4903be11386c91f2e30b462583e9205607f462787b30f561e54867885706e60dbc0c386090162138c17c86630885016e00c805b185a14d45f38355082e3d942e38ec31cc6089c0779011115240bc25c82970b2103be002805d1c1d016e42c801900b63e5c74e8e510a5e07ec41b846a80b73a7472884490bea3e4c6d88f9880332ce400c84d1185a0ffc5f38417189617d402d80ef04c63d7c8038229184a22b4802836d2015098e61683e917ce105c5e480010ae103be61683ff07d22f9c20b8c4b032a03bc7af80d9200e2e645378c4e81df1f740528f6903fa2f4c22e8459088d01de80a87611c15016e00c84d117ce14d4148842d048e226a00ccb39032a016c02a843509a22f9c616853508620ff41fd82190c7612bc44d8035000200ac03b807500d6078431f811f04c60b5414380ef0192099413b8d13059a14141af8e6518f2391c00c8dba89c31d542d844af89a230b421a805b07fa002453c8c2d17ce10c431d8009113600d401584f4886b016c21a8be7185a14d420b84af0002138472e805d1c1113861f48bc91b760fa45e481fb186e1384037489b81421a1e0528efc895f10d402d8be7085e12bc02d843500022f9c21781fb2142382a27ac0a510e63dc221ac85909ea016c42c84351f2207ec2fa80011136379a21ac05b10b200247c9405b8d0e029402d8e8d08923d9c45481fb086a3db2454c5f506d910d6258882080b7016c0ca84d1185a0ff410c8291046e001404a80a51d1a391c21a8ddc80b713446138c2d07d217d414880a51d1a001402d44d190b21e1202dc22700b636ec0dd819d21ca1e7c22c84d080b711240fd805b186e06ec32788a91c2123162de8c9291870e9c09948bf8c9611ca193c327043922f63259008915b193c66b48ab955a313c81948a986da385a44dc3a7186a04cc3c9485989261faa138c42904e1214604f8e80907f028c7af4837895220862148ae521d1207e0fe8bd28ff7028c6ee47eb814e175236ac46d08d10c9e1a783268d17089c627466b837a162a252c77b094917ee11490928a8b193c80c43e5837a2cfa192c325046329841ff854504620f92192ca6121ea0c942a245c7a052398c2248ec28adb027c0518efc8ad712fc5ed44e18bea163c3fd86e687bf14bc235846909de17d41fe83df0ad9114e815861d1c1d11360518f60889307ec1cd443f883e42f200dc44908f6006c7cb843f0c9e170221fc4491f2a1d3423d844d1f2e138420f837f0ad63e6421f8f9105fa114a226c4490036171c345844c8b8f11ec00d8fab0b7a112423d87ea8b833e242df8f9e8a33127c00844499f2a16c43d784490a3211ec00d8f971f123e4c2df88368a33006c2e0847b11561126270844913a6442c51044e587de2a22270c82108f7006c27085bf1f1205ac2728683003613842de8f931f2a3df4224847508f5139600d84e10b7e3e2400d8f950892138427285bd1082433c21f8f91118e1d3440186d489cb13847ca801b0b7a11247c08f3710a23dfc463881e89c33e7c7ca801b0e9a05ac2248f7d0a32138444d8c69139642548478809108220fc7c884e50cd6216446385fb0b8d19ae1838f9289c3226c63484e08b8f3c2c7d782690ac9138642088650cd622a41d681c109c2171a454c6af115914660b58f9f18ce3e7c7be85190891214620f87228d63124400844498e9a3e620b5c74d00363e547be816b1152112435888510b7e3e22428c16b115222f423d8850917b16c485a87af108220fc1838f9108f62162358c37f037a3e4435888bb00b60e7c45f8f9a88f7200c7c844499f2a006c3a68f7d02d611247ca801b1efa1d340b588a908f6226e2e08f8888f71a2c23d88510ca63e4445d889a915322f47d3416b9f3219dc0b5868b8b7a) (ReplayFast.packedGroup 6 0x11d6212869a886b3d4404e8f148277167409d851b04a5044e1d28ac681c739fc42a8c2a81a709dc4ed40d181a210d423a80d30226164421a8029003218940718001013a3742312c0011c1111d6089862485a30274792411381a210d4089802900320b44000847501a7034c3cf8a2088eb11d470642d18b9a0b4480f46258b2210d40898019200a02740718f248b23044c2c890290032407406880290002204c707459787d2165a068c0290012189434984350052006480786570eba03447ff80e381fe1a42068c1bd075a25b407190150f2e21043588b23202e03443fa81a48ebb027478f46258b2218940144693822600a400490128d23028c00d468f813e3c7232bc0011c1518fe04f8f248b9b00047084591814a10d621a80290b22173400088131bb9179e3f385e7139517360898f668b2300647b144718002377a21ac59100510c7e0de878c838b36840e240b98b9a02e4238902c830b0a448084113803200a418f81851d1233742368657000203fc07b863f001212a407c84350d1e11443648e09188a310470a81131c2617c4251832306da27b221ac4510d923ffc70590171a8e352c08990150ede10d480c463f801212a4800863f1c19195e0c2831f0a6600a400c8691006600041d48019030a1a4c74484a90052195c3ae868f0dd91d766e8868f837608a420f87e48caf195c34746939e4238348118269045236ba348c029030a0c7c66e846d1d1212a400086910d261a2474484a919ba11b434989af0ddb02746ee46939e3a26bc6e8469180521a3c00486568d1f002478f4689813a3d7a32dcf1f0caf02747b0463f935e403a279c2671ec50c7e014831f00020064229800909e640748088e0f037608a420f847317ba0bf464481fd0b6e333481546399ade175603386fe89e70c7c22984f300520004004857103760a442ea80a5117e3daa2eac41f05f90c7e257831f005200642ea86251c1e4074168c1bb05a1189600490108bab15c40dd84f305a200a42e2c0a50b2300247b044f38032216226fc0a51bc112be6139002812304d404844a3883e08a42c8445b8a5a057c08c44539136110e791809d1ec90fc64e590bd212a116c1c543bd8aba128a1b1c8371eea027479941f183e61bfa0c2c1f10032006c0c282b7918e15b20f8c1f1003220fc00d41f1830a0adc00c801b03e2028c18f83238ce60e9c6ee431f800200a2173ce61146a408a085c7af0f2a20b408542d1883e1d7473f42b78052002415b4185830a00642ea801a856f0064226801a83e300643ce801a83a300046ea4185803203f6053801a810b0004706407796fa1e346db4057826a14cc744836309e62262010c3db08160084026402980ee00a402b8ec711763b1202bc0770052006431f801b00ae061407e839b0cd61ef481580850a663a2480a84c51ed2091c04e8f2681fb06f4113839b088619ac87281f30f7a42d4050845f1e4e03f41ea41858cd6408202bc0770052006431f801b203e0c7c8148cdd08da40cc113844311921e5484d9005091a123c4a9402980ee006431f801b00523b143ee8ec319ba11b47448533095206f4439822903ea015c2648ebf12b61f9202bc4a9194a32843648ecb0b1e3b2432381730aca015c2fd40bb910a15fc2058498805302ec03b80190c7e006c0e882b7037a17c40ca8237045e2ab457890e50f3e1e5c3cd81f3216a433c8488185077a07c416a83f10646196c522865705ce1bb401481750b8e2264791402992b610dc5298b0f162a0b4401443f1969633f46a843bd845e2ab43cd90910f2e433c0de90e50be211240f882d5004e0c8c3238a45205e39ac4e68f2a864740b429986ee856f40a41138e89095214cc212832302ea404c7b382b7183a036c89e4323a06e163c81a864719ae3d9a0e8c0bb063e06f411790e5155a07443cf431f80ee0a4e0528f66817701dc00c863f00363b0480f84af01761e7c224901d0f5e39842998e8909520a4c80789cf071218948004293898a3d8c1238267813a3c8205dd01f037a12bc3cf8797073611243ca90cf03e6398405081851e42099440a888507d2102c23683732001021621086c920563a2411384a911162a045d985910fe6150c3ad806501b60c8a03bc0bb115a006431f801b00ee0dfc4ad80851d8e08a40fe863917ba0fa41f68dc30f6e3af2042c5c50d9208bc04282670d1607f431c87ad13de0f641f89095220a222c03280df0645099e364902b1d1212a418f888a810b099c2db822f010a201c4e5845f1019099e3e78691207901de05d80771d7e3b1c11481fd189e1eac8678c35046300146e14077915a02ec00c863f003608bc118826700ee05d419f4077a02a256c31c807707d20fb43db8ffe84cf099c1498033067f0014229429385261a2c0fe87ab0e76433c61a80051c1e10ac704431d8b7217ac19f83bd1c1d0a4e815903d1ed2335c04e86471e4e03dc81d4267a02a40644548f6084631f0c345881f0f66074622f82ec821f07f426f40bb915a006431f801b017618a475f876f1d96043c76185331d1212a42c78c1d04623b22087c6911d9502ee2f880bb021e0db40e842318f5e0eba0e8c5f103a208c48178e890952099c2254231845e10843648293063a1a3c34941d18a0614cc40681d1205d043e3b780a50d223db205dc5f104621dbc6d8822f084a404480c853319ba)) (q (ReplayFast.packedGroup 6 0x141db88031dc637240ef8ee11d263a14134800b1d7206ec14d40e580660b4400581731dca00a40728ee30c9a3ac476e8eb9037a274c885909d1d250b4601486c500663f2401486c5067600a401980e507ee0b44068907120d21ee40de906f0c9213621fbc33b00663d8c0cc80d1204d0b4640182d0867700a436282f8863b191c81142f98066002c7f242e785ae21a2163c34302d108fe16b864d026108c61738f208053002c11f8029058e3b347568eb31d1a08c4765877d0a6228e2163c00b047e00a417c831d06763d7c1fb82c70c9a3db41da85310ef90b1e1638f3a87ef0eec324864d1eda13242338f6b092215b21ddd08f2122286a19dc1990676066405183b50a6215dc3be8005058e1f3c2b5846b080218721dacf9f0b7a13243be84670a2e1c4484c82488677402c051877d0a623e4218ecfe11ea2028c7c485310efa31dc16342f99fe240347b7822f01463e842bb83e90a621df48228c0d19ce1e7a163c5310aee0fa4680426387ee17a211fc0331f92002c014803320023f948138ec1045e08fc81281991ec508fe0198fe5204e1324233800508da38340dd886321ca407c3248669204500a6014852f0bea133411f881c8053002c0198fc900523f920b9ceb900523ac2082c25d140903962de84c918e20f4416340db89221622019c0331d1a00cc06d84c909ca039407b8795216a039c04e877d08ce3a7474080050a06149c23681051b860f5c75e833b082e0eec76240f78f3e1ecc65f40db89ca00cc06d82630c523b2c762829701ce027474e8e811d1203dc25481731d91098e06d84e50066039c04e8ecb1d3a3a0414b80ff01ee197c83e40db89ca065415380331d9a3b2c38c8297046e08a45754033885e098c27283b5006617c406d8f6c84c713941da803301ca098c30882f91ed6191c78b426389ca0ed401985f101ca0c747af82630d621c0c77e86cd0a661b9a131cf6b0c8e098c26c8cf91c8d0c7627283b500660be62f880db81b6140c2358469047f1b9c2628750806700cc7b68033047e231c348423f876a1394349903d20161efc02b822f085639ac39d85aa80670ed4272803310060be42288f691ebe1094117842b07da1d7c8858b79047e018c44886350c6e00540db831d1ecd0be61da84e50146027417c86b5106e224c66046b599ba03dc23686891152304a17cc0f301ee3c9a019c4e5076a0f3c35a82f900663da47b58f67084a1c3217cc6b505f11d760c88f7703250be67b58f6905f23d7a35ac4e5076a0f3c04e86b50066231c7938f291e4a22a4386c22f0c8e2c3235ac22f181a197e840910b1396191c81d842b2011168e827864920a50ed61da842f8b7a1324272877d0a0620344039081085e1a9a1dac3b50b4613922a4c16b01950ed627283b50efa140c06d43b581ca13941da809d045e15240ce90e1036e36043e04549884a1e7c3cd90b5153a203431985030e7e1a4c38c8590876b13943e788d282d706442a4819281cb139407280d11d5a139407280d102d63d241e78175076905ae27280e502d603447a4416b89ca039406883cf1fa60a5c32f80a310e6191c3ae816a88cb028c7be43b5814605aa176c6490ee5066614b819885a30bd41da84648333193432f40e589ca066417684c900da31c433482d11d1a3af47628e810992119c002846d01ca370a168c4c900da0b4443984c900da06f41178aad21ca442c35a859085a30b447b342ed85da3b2c7668ead09ca3a34118c64d04610bb60cc84e50b46234c212822f05da411435a875f22162332176c22f0c9a30342c8879f05da1cfa1afc20b01650666272800503323ab46e18caf0ee50666386800509ca06647a48f6f1ed63774324835e83331df428184e501b720343c0880701b606621ddc3bb0f411c36272870d0f9e139446a8ecb1d5a08c614b88a10461235627288d393a61d7c8858425045e233687080db00c91c3674685a39ede3db421285a288cb1c3423248bfa072192481a48679fa219247ea461d9fa6385c30e903c8d6b109440788670d6a2032140c1fd0501199623686648f4f08b43d3435d86ba3e3a45dcf8d01463d6a456c0a31ed503ce0798f9a9153109474048739e2202747a448559e4e02747b4483f8ada3c2241bcf5f01463e42415c0a31f3d204e7b5809d1e511a263448f1c8f0b402c326900c89cb002c3c284e51fde05d42b344e58f0a10d47a880a31f12337407b80ff00ae11b47f68fe11cb6191c27247858f0a13243be8503086a01b47598ff11fda192461747f5918e10d239cc73920151f964578e348f9f1f3c324864720891f3e820864d20851e7681f864920750bb628182ec8e3b1e7438e8efa8f3b02740518f068f2f09fc6488491032e35ca3c2ceb31fde11d47f846c38d8603a23aec0f71fa10ed62dc83b4873b12041ce41398b4a04e205cc36701710d560be8354842b002c10a459b87fa1a620d1c3490345158e241859a85eb16e417a430d8ac60c32197c5f3065d1b3604f882a8d6f029c3c244638aaa118a017c02f1b01188e1fe8622897717c435b430b861612ea068c17d01a118f62f886cc88cb16e417a863d0c820d6436143bb877611922b0ccb907d231fa1aec0a31eb904e609c835c88cb08ac28d84650ac2094a244c51b0911143e28790bc8d373a3404e8e808d273db4348c09d1e5516467b7809d1e59) (q (ReplayFast.packedGroup 6 0x2f9c08c858704a51ffe04e86890ec237423fcc3231ebd1f1e0ff809d0b223ca4324874e8f83192436747b983f607f472743e18a62122418b8a710642100c1f047a59cd6191c73447a190fe0e1a3ccce130ec2401a3c0d01b0c9a40623bec7cf0efa193470b876103fe402a3bec1ff1c321d8480645fda0323c7c72f86470d9d15ae1d38e890ad63372204c5fd0811077e0ef90248ef700a43bac05b1f8d1d7e8dd88ce827b1484143813c811309dc04441a58f5e06923acc0a51ee518260fe86088c4740bc2d887af1a4a3d922d7c41f112d14562d7845d88ba117c28a45a183f639ea272c52909c906c60c185a1030d01a631181b100d11c4620588768c5f18bc805470d83fa334a2ecc0a70bb11c2616b88108e0b057c29b46d185c20c0443a46cf84d21e9234bc4b90d2e08ca131c2630bd5118e23183b28d8b02947b746bda062192481646b5a052400c815881b1cc51ab61d58a08877f1af41df80e88d230e941d38e268c5b18b45808b070c4e1fe2316c2210ff218b43158bc68d030274791466986b6188232fcf13013a3d32112c3a5044908be247822f219518a629886028c3b1b84240861d08d6149c204461d898e1b42302c46f0565170e258853e8b5f107c1f8455b8b6e111a232c5a50b3e14da208c5af0d5a10ea039c6bb00e5053e072814e81df0e9c11d405b8822181407784bd00b63ab47e28f4910e6119474480570952394c1f78bb2882303bc2ad80ef097a016c7e280030b85042608481070821181607784bd00b600047e285c38ec237d22adcfd50dae3efa077cfc9097a156c07785311d5a10a4116846b0952112c1c582d50fe6047c3ad87988b070dcc219c38b07d210ca2adc0ef0002156a20ac53108d211ac27784d50b0610522adc4bd0a62156c6fa85a7874e15de23584690ad712a423691e68ab7016c7e24305985a14d41824549878e03a20a9c15306dd09b65fc87f3020e09b229dcbe7185a105c1f48bc88a3b0e9c2f144f58952308a251c6cf09aa161408c405b80b612f41b5887280b7016c7e44377a12220241e8429789720a5c25142498b763332117cb3b05962b42043c75b220a1fcc4038d0a80b7016c11782490006021a124c77b12b1021e1fe85af0c2e09243988377077e021c23344e586423352217c5fd049244ba117c05b1f9e21cc1178e5307fe298487a8877073e123c7e58ba511023d22117c201085e08bc5d288c71f9508be4e9873b10da08ba217c1e3073e066c117c0071d59028623f86f30c09016e7df805b01420ff4401887712b10286117805b045200647e780a110ee15640f188c707fe3f4c1cf8fcb1ca6332453785aa81433c4427284310141016e7df842f0ef608bc00c886700b63f3a217c22f0032219c788805b1f9e10bc272c09f1ef910be1fe85f31e221954050405b80323f5411489cb212a274c39d8a1b0b563df4729805b14c20e7c2f183871d5a105c217422f86fe0f3c11744318a620ea2217c51d08621c22050c0a1085d05d632684b902e90bee21482fa89b30ffc09a8360899310a42ad44c5882e2ca225fc3ab0bc512f659c8fca88af0924242836885c744648418890845f08bc7e4427187561ffa117cfbf003208bc7e38fcd1faa194411482711f8a23d47a4427180323f5432882710756132c3ba8dab1f9d09c66fa80011d5a28fc1388fce845f3f240778fbf1f96176c7e38fcd045e3ab429882e31f8a08a422b80011be9115e36a886285c7006400083a90c2e37d44338fcf07560b8a117cfcd045e3f141d288350b6a17cc7e74433882e0f821a2c53108d211ac2778487068a10aa217c09d1e9d08be7e68019045e3f3c1cec5f307fa0e741be422f845e10a431b827115ae208c43340ef81de3df21f1c5c30b690cae2f9832106560f8a215c32107c110060a3805e87ef18d484443d1901a10941168d6910d10f163ac8062876b0fbc22b433b87de0cd60fd814a85f309fc2a442d183f607ba14dc3d3216a03da14cc6370789069e11381a6847f13d464441eb845220ea014c009005106663269050827b04f408e41758e3208a42d34173840230da0b1cfed1cb63c5451a8fbe829f3a242998cdd0be2280c38286e681f30eb450440338c8e3852014c0f9006600a474e414d8c8e3b2207cc03301cd01e603c886b208e2c348254079a0922c348264033806605d40058237006601e4228837f01f207ac0b986810b7a13240b18f511ede08bc50d82d715e627d421987ad029e053484084bd1122209c15787c7053105ce03c817282eb00a479d417380663db411f8f6e806700cc01481730d02028c1da416382c60cd43534173805220ac03c802900160a9c11b80a31f423e2414b822f0e322baa014c033166a00cc2bb8531005212fc262853b0806094c234830b02d501e62498033806601e476040e58a66163a03cc0331ec600cc03c88c704cd01e603c80331ec501e6019817301ca0be42dc902701463e540cc9025099219a43be846700f2146c2938485045503960198f6300660394019902505f205cc3148033052e43843cd9091045e408404e85ab01463c8473080571f2905ce01982f902e64004812901f045e1324233846d000a218c70640e582ea03920efc64d204d05ce0198f6305f200a4019822f052e361418e883104cd03960518f94805300a436282d1005200cc75880e507a2) (ReplayFast.packedGroup 6 0x9c61bf83050cc216c42f184290b7e1ebc0b6856d1c21070603980f1007a06bc01e82b506fe0dd46aa8c2d10fe1e8415b83e90fde07044ff88391856401a0d7c37f06ea38347098d55055a3842067c07301e200f40d780cf082209c421d4457a0461924813443b885209b2208ce151c1a3864298864908ad033e06782fd85621af2067c2fd019e147480140cf88520bf42d880cf0f5e2ee47af42fd9c1e19842d941af835e124c706827d8ad640020d7c37f06ea06bc221826d0c96005481d426d8b62423c3d790911772218a0d7ce091c2a383c706846f0c962e2c6164073807a01cc0d781ff007a01cc21081af0c223d9417e86808363383c04ac45d07e101ce0d7880300e602542df8a231155025601e80f1035e01cc0d8837f04da21dc388809507fa398470689bd086e4094813807f0e32240a136c36306fe10420d8c37f0a3206c2039c1af007a09b41bf843b0b86078c2ac83cb0b4a167c0cb807304fa1c52330ce0f0ca238622e1c9dd1136110e00a902a8877218421d81e3073e178a21dc42910c216c43d78443210e1f6a182c8611c1e170c70b426d835e03c401e837f04da06c40f1839f06ea0e1c84a89cb060a35545f383cb0b3e10ea1bac41717ce26f2182cc63203909b636485bf13ca324c69880151c1906c61b18375060a2f9a0d7c26d118e00f413681af036219842c886490f8e3daa330c1af007a1d3c1364623813a3d9a310c5910c92204a0d8c1af04da03c401e8e8901fe12a431185f102ee09244458b8f17661fbc1f490cf036207cc0fd86210f4a1e2c02746239d1212a407f888b0fe63d4c42a44c39ea640ea101c6ed1ba106be078826d007a0dfc26181af0822408c813864906fe26f429f85b1045a1a1403280dd1ec506be078826d007a130c10184c304e210a40d74271802a1e720d7c4c304e20adc0d780151ed106be0d7836d0bee14c422bc45708d50ade00a9032835f16c43d7809d035e231c795420381e200f41bf8e151c1a3864463823d0822044443782191b76384c10182b68987124c74480ff204638342548f2104d2130c80f8249056b0054810426d856a09b433086bd1afa00f2136c03d056a09b40bb823f0c4609b40bb823f007a17f415a426d8cc2383c136902a8cc300f415a861188ba17f621083f0856b00f41bf82b5082222aa2e0c1fb1cc10ad615a803d0b820054815879d0a7e12cc7b445c19c2a383c32585b38a7e12cc6ee42b581e200f42d982b5002a40846aa9032856b0eac2e08be7185a105c1ff82b48b83408c80e864b0bc516ce70a8e0f1c1a192c4e9873b0c2221b2220c06d08821cfa091c6b90cea048c7504385874e1ebc3ca882d070915b635c838b09521a8212ec25d0dfd115e254853e885f17cc28842bb8a621b5450842b785761bcc56140f1807a06540788e9d1bce006c3c484931f4200543d18f9b0b82288a066c457019904261a0876d072103c607380f1007a1fac05182b71bba027c2148107095201b42338bef1e3903c607380f1007a04242d987ea864b10841d38b7a8547408c80e843920010426078803d0fd6027c08384a908ce11ac24785031e4204243d3426d802a00f2078c0e7007a1fac07887fb0546041c254881d064a17cc8a7822d08520dfc43f826d0f410c96803879d0a39041e116842908960e2c083913c854700f400a87fa81e300f43f582a301e228fc07942bd87fa2d1215ac7bd057903c605180f11ece10bc2b640f183822e443b280f10f1d00560fe886d03360ad43d5801515310a8e70a8611064a17f415190911c321924847461183fa28fc70945fd864a01141518e18856b10a411682b510d916ce05187f91ec50cee324877e864b027c6e8422f88522ee205ac5b3064900f605a803d1f8d02d601484bd007b000c00580b50cc2224c01e833b201e3afc80d89bd045a28547c98135045e3ffc2fe83e906c10cee0018f6101463e4c198c1350a62047408c80fb86621b4201ec00b1cbe07ec44986611d7e00f48078611067621d201ec00b1cbe07ec75f886d0f661d543d69105045a198401e807f00bf000c705403d807a017c090814701f61a747c948938016196a440cb3b1ad6221243ac503225e3ffa330c00b0309184680789bd045a0f62069c49f03c622140698b3a8bfb0f4c40290a719ca092a2a2c491049508be09a8803045d113624690f4868704641a18252847b14c459a8c73047a2ca21d4cd7b0503085c590887484a30d640e1914683cf00142b8410f8d8a40c205ac0b5104e3f1a05ac00b1d7e02d47ff81e704a2403c124810f20290946148888083cf002c75f80b5050226f421b822d0006404c70583c902da07045398aff04a219840f3428180161514440426b889a3e4a05ac00b1d7e09ac14080b50492405205ad00f03fa0a4480888c7137a08b41ec88c90a060ea405a42819aaa09ae00590130a8a404413590150c22405c4638177016a17f480c856508162fda135c00b04d6403c80982811d7d1516005829084d7002c75f8545202a0f7c1fe9011185a09aa2a2c5451103124c80846638cc63e4a2a2c1fd0bea27942a2850690d70014707483b87ea20ea433c0a51ed5218e80381fd10d920ee1168298906f221427d857e90570ff461643059b0e0c12413c0290979208e01489fc9037407c81090011c1a18dc0e08d368b1b1adc2c648118a6a))))) (q (q (q (ReplayFast.packedGroup 6 0x215c154834f20c641dc83a905b05763ba21a7c81f0e521822154c7b707d20aa460f82558b6242d4319825512a10aa64208857103e18241548ee10de63b92154c5b1216a18cc864870d1822170a0f0c07720c63ba46be905a8307052460f812d8b6242d44e9873b04e204d409682d503de07cc40a86ff07d2019c15483d4829307f44e9873b03de0b54138812d913235bc8c1870480ef210486781fd103e30d41148dc7116a3722039c183001201cc211812d02920ee403b86bf06aa1c2c761407780ee06543308459175a279c2c5414985fa108c0398183069e04b61ff88770012001426c812d06aa052483b83f920e904b609681e10c0904b6053812c83c3207c43d4183800a01cc211849b03c2112c35f83552056060c3c98791216a4244426901d1cc6286444e41e1893601cc21181e1069e1166328903e869f00141a741e1893608640ca8073000a078421181fd069e0bf4330849f13ce1164525449b80e6108c24d902b03fa00141aa844b0a2a034c384801a8a2b001400481488937108c28a80d3093619442ec449b800a2104867849b0af11456039842305fa145400485608af31dac2fd4561a066136c49545159082433c002849b83fa207c61a80091b850d3e004807780ee0d3c5be878d1c790d3e5e984db0b4101de42090cf03fa207c61a807682930d542c58b3f1dd6192477740c58c96194483c4073876e078c039834f064e03140a482f50af234ea039c3b703c600140048423093601cc28a86b7205514563a6800503fa1adc22580450f661eac85a90cf0ac230d4712449b843a126c2098c7e8a130b9428485f307fa0ba41be86990bae16d2284c2e505fa0614081901d070b03dc20f87af216a248a081c859020603dc85a83848207040c7b744cf9e2e3b0225ccf171d7d0e16284907a85cb127c89081e31b0221dc13f8889083a133a12bc3850ed1043e087825707fa21dc1724257832a002428a82fd0bcd043e0878195000a095c00482fd0972141678b8ec2897302940cecf171d19043e1db821d021e12e40bd81b703aa00d463f83e900120674188cec3053640720cecc7f07d208740ec8311044e14140ce827901821e7c3cd81f7216a4244053911905aa18cc7ca8161022d18ce28483d4897312e42fb836c87770eec7cb461193963c5c8408dc305be3b12302c0a71f35179e78b8ec68bcb286c7c945e3832a145417e8db48b97064c0c8816b0d66047228ac02f0a2a095a2e1c0a71d5116e60c882cf0afd0c4600487dc84af44846c0839504ae0c422d9c3fb06f20df424d882887f70fec2cdc82912ed15b60b591468a3b1edc66d80470f0d145624f81e31b0221dc13f85e5061a19e2062c21d09360d3c0624505832606440f981b70e1512e60ec85b9076e08740f184950d8512ce3258604827b0d4409e43bf8b6e0efa225c02920610c7618e90248887016c32f439584fe0e520ecc1d9193110ee0038014886308043b143818ca20e02211c77b097910462ce89748753109436d435f87b6102c09a804d06be2052039c13504a201cc1d440c5818a0522203c40709360df21e2c3c507ad0f362d5912707210b9617283fd0b3631fc321806906a636521c2c3fb005700d4015822a86ef29c41294375a216089219dc3af09720eac21143058c8e090a15dc6491af90ad63d78d3c85470294747427d8b0205a2138c0a70e9906861d281a0844b1fb43fb8224828b1084387403d868e051200ac03d00b6000c00a426d90a23a72117c63f1f31070625984b11ef106be3478f90829b053476541a59cd2192473640ff8d060cec45640f18d9a20fa067c4870a5e1b92059ca27030d02560fd85ca80e7102c1ed8711026a0944059804c802b02541e7803d002a370c1bf895b00e6033c4388ebc819f03c40398095002a00f406781ff195e1d3a067c0ff0d35025600a8ec101e200f400a8dc300e614c404a8d751d7a0aec3f3909519d611aa04ac4930862231c11e8ec9195e3a043678e3480e727f400ac03d012a108400a807301e2033c0d78871084206940e0900d079a40220d2c37f01ca0924804874f200a21fc0d287a0835f00f40788073002a025406781af08422ee43f981b18eb60dda0d7c421035d033e1bf8e090a2a383c3398ddd02da1ffc70888c1049238541e68e18812b03c404a801500e600f41bf80cf03620e9c21789bd045e296c3f987af08da2a7466e90270b62119c254822d08961b6431941b1885e40020a9c4b91ebd033e078842f1c19025600a807301e200f42ba84af074e025406781530b7e288c15b851c82a7218428e4095812a0bf428e40cf86fe00441ba846d14b502561d3837f06ea2ee43f790a702a60a8a00ac03d01e201cc0678095002a1e640d883250383230434441b19c1220cc1f68ac91c222ecc2548e8907661df200ac095036200543cc41b19c12385470983ed15922ecc32484a91d12386204ac4210362070404a902a8383108419281af812a400a067c073007a03c41bf80cf038206bc136827104fa40044de81df074e0e1452d885308da048c40d427d8a6211ac25481dd0fde1fcc85390910576218a138c43b04db38347098531085211ac25481fd0a0a0e2a0d7c1af092609f20e0c0cf00e600f40e0827104da0ab421482b4856f40743289026856b0e9c5dc90950bce110a156d00d0ca2400a136c42904da) (ReplayFast.packedGroup 6 0x37c1d280f7083e225207ec0131b6a0bd4087823f01fa03dc20f87ad0f5e43a45dc81f319b601ba18fc42d1cc50c46114883080730fbc01c80f685eb22f480142ed8e9e400216fc4910e350aee66e88251d110ac62e68ec485530fbc6768d8c84af03dc3d790b51a4502ae248873f2242360413f8e950cf61b8c055424d83ee0a1c096c15d1add040e1b2818e818b430c4eb86028027231c00980d1084604b40628013032a040c11f821d04ae2314002831301be043c03782df0f360934138c009018d09362618f530499095e062812d00260654081821d047e0db42fa8c7f00120fa4063829b021d08762719010825b04b4009818381a2108a0bdc0d11f8d04b6096827100120872096c01302f617d40ca832704ae16740c1812c84e303140c2417b82f60314004818482f705ec138821d800a18420bdc01304e2065408181d9043a31fc1db83e905520c4c0bd82f5006a07546d6819304f203040fb88ab0622029c158852d02c20462158c29b1d390aa61388c7f07d2133c18880a50f8632ac7464271818a12e20f0c495212d031600980d100b6004c0f08195020608fc1148385021e17d4252834d018a0db41fd80df00de0eac2658255a0760936325902a83c3004c0688db500b5062616e828706b612aa0c1c59f09c9055e39d910b197d01464b8840b042229ac060805082a304d422d8001029300d4041410fa046192c80e41038206043a096c51d0019043e24f802f0b1102d605a8c928207127c0f18d8104fe3b3a06fcbd12051031e5cf8ec280df01bc70740c58b3a14a43724095832a0032048c35b0aa5020e59d824d110901ce80d8649202d004e46380130bf2101c03982e5021e1424138808300e6004c2fc810f030a0b9417e8102810701cc00985f9021e061417282fd0a1240a47b285050b62274c3d7910b0002383c5de80df10f901ce03984a5002501ce211801300e6020c06380910e2204b40049031018a0ada048c0c705fa05241ed840b073e05441dd809101290546225906702ae417a063c0c70b8d052617e812d9cc60c7c81440c78e220bf476184db2051020e03980830012031a07ec5b70a19031e80e9031018b1b5c80840958ee6383a041c0730846020c80e8095018a0ea476140c5916e39e2041c0730846004c1d8871106be05243a68229203a107c50a903080e7108c0098073018e04b406286511cda020c81c40c5818a03f400487fd052104b61ed8971092a062207ece6d063e40e2063c0730846004c06388770e220fa407e8bad0ca2409c19a8e6c81fb07840a840c780e6108c00982fd04aa0d7c07e40c5a03e0c7c73040738026108c03980c5012a060c2e28072818b02541d880c5014a1dcc6f040c5812a04b2039c4230026025403980c50306031a062c005018909c61fe837d0d3201a432183530e2509564e9910b1442078445b8e3a82a3095418f8e3902a238fa12acedd02a23bd20f0c4db17a602940fd8e4c8313002439e4183814a060c3db83e9211e202445b90851c95060e3b988b71b7a1ff46e0414987b60edc82f905d05da387a063c8b71ce639bc1d48e36818b31fc1f4884113a6433c88580c502a202946f084271c95031606288b71b8103160dd8e7e80e70d7c13840138bc601cc009807788b240aa009c423002601cc4e9910b144240ca039c01300e6108c0fe8077018e060c17e902903c6031443b40c7884601cc009807703fa062417e865103c621dc81c80c5873e0fa40de860680ef07f403b8355167e0bf481481e310ee0e7c1f4860680ef031461486510cc21ab481c40138292004c2e480c7012a108c815800100ed0526063809508461f0c3b98e2e818f0254211884110ae05241e187b703c60fa40638189903e02940008e8c829307f404a89d321ee30d40628e0e812b0bf42ac886080ef029474c87b917a5004e211807300ee004c3e28095205206f42c581488307207c0a4c0011d8502560a481e310ee0e7c1f4809518520adc19e80011759025643b83e903c60e7c24f81fd108212dc86788390de202540de81890ba60994354867882930bf41f28095903e0004762401380ee01cc21180950292127c0f18877079613f481581fd0cea19ec132801282930bf40a490731c5e416c183906282930bf41aa8b3e812b01dc0398095093e078c1e585a509fa1c9204ac07700e6108c17e80c50eb2025481040c59082433c0fe8c350ae1025606280a51bc60c1c7bd407780ee0254815407780ee0f0c0f182fd0f6e0fa4211884110ae0254063c001069d025603b8001084601dc1e181e305fa01cc154809480ef108c03980770ab2078c1cf887707d20524815842300e601dc2ac81e3073e21dc1f480c7029221840c182ba829321844e9873b1082433c0fe8c35029238cc3068e248293218442090cf03fa30d470589f71c2d031e43080c7202a40ac4e5909504aa332483540c790c2210486781fd103e30d46e1407780e6108c17e807705621afc42090cf186a031c717407780ee0bf40a481832055052617e8841219e07f40a48c351c1d01de17e81e100ee405460f85b1216a272c84a8d0b125502563db83e91876274c12a873b1dbe02545e540c79b7e38c471980c71c490ac615880c5057702946f18841219e1ee461a42b1856207f44e990f7186a137c4e9873b014a379430683f31b710aa63db83e91082)) (q (ReplayFast.packedGroup 6 0x3d674e822f1f3620ec728403d800214c407a8489007a0dda186c09f18d1075e0eb8cd1091a033c188830d0a4619d438b84c7123507160e2818e83ab32441b2810303260754292427588421fdc40788a51115075e0eb827486231d041c2415790d6404205ac0011d0101ce01c845304ae00e40398f2902ae274c24986491e5901ce12b849304ae01cc04f85f31b6a14443414073816a00e403983111e3e00a4225800907850c4601c825706223cb42498320862300e4794864906220c863438f22862300e478b8e811e3a03bc0008dd080e702d401c807306223c7a039c03904ae01cc067845280e702d401c8f2904ae3cb427487af066a01cc190433580723ca479686491e2e3a0400081f086430ffc530834d073e0f74262838685330c8487a40b58072114c12b8493005202d414c9015202e406c37986490c16099419a81908533095c14c80b506ce00e41d58f17013e03bc1dd84550a62000409dc13b15bd0eee70a8e191c2611cc23c81b71b3e0f921d5c3670072027c341853105be11ac23483a714060d54000813a853300e422981f1016a095c6da849300721f3c0d2879d075608a41fa8299117d02d6055825700720eec03980b5139642047af847319ae41f40db900b013e0a340c888791f220a142ed82cd0d4502d6249814280e7095c01480b521ea29841cf83211b6a01cc65785dd01ed0c86240857306421cc459443bb80721a241dd825784ae0fea027d08f1012272c882842119fe018c1f4807d009d112e5e78f2284af095c055442d9d7a16a41714257807200a412b865a884f386436b8e0a8817027c34143fb807213ca1fcc0390d250fde36b8e6c80d71cb403589c502560024696411587fa01a41be8d9902290f761ee918306f2461c1be410984020d0408487e90da61cda1f9d1830a6d0f6e32983da87cb192437988ec87c712a40ee43df85ae192466943db8c8e168a1c4c5f707c5049e1c4838b024e0e945de8dc5084a386a1e2c1f706ca074a1e1cf171d010f066a081be8757336c69381bf0e410e161be837b078218ea14ac70103b6336c69383c3052a1c8438f86710df106fe0ed81c519b5038e0df83ab01c5033e40180ce83e30ec40f840cf87be033c26641f1878a07c401c83850d120eee01c8453077603c4137c5730a62172c390826f0df604721c2c1f1077a00e42798039070a196a1ecc09f1f210f161e2880301550f160f883bd80721a221ddc5f307fa0d321dcc0390cb50ede73686511cc50ec601480aa86a71f8c1de41f183e200e432d83118052114a0f8c1f1015600e4188835306ea15ac33643759cda1b5c7304353874e390416f866686230e9c0558039062215dc28190bb09e50c461d380390aee14c407842df8a6215da163cdd1013e379a0f8c0390405065e78b826c815700e42294057a3760d0201cc0570622032400980390156050e8068649201102ae00980390156000478b8ebc81b739b471a81a71ca100e605583110052015c01c800101b6097c0a18db5195e115c039816b844e10840b5810d0d0505ae14d8503078a0f6403e81f08287015c18880ab0072036c00080290286406c1ba901682870c4401c80ab00ae097c0b580db000236d43418caf044e10a407b868511c60ec47b74039807200040554039862200e40a1805701fe00e478b8a3a80730c440148057058e032403982c7015600040cb805706a600e40d242c781560c44000819701920d4c2d88795216a3c5c1548e34832f0c442178057062202ac00080f506960d1c009821b032614c4014841508d203041bb40f58a620b1c3eb40db84be09fc39f80db14d626c2064c49104fe36040cb80f50191036e248827f0cf902ae00981950622036c055900900ae0b7c80640ab832a0c4406d802900ae02ac80b901b05bf19246da40ab832a0c4406d8057015636d422b876106a902ae0ca831101b6015c055825f02d603fc16f43b18c923daa16fc9d30e7603bc70c8a1b1bcd05ae298829a81570c440ca80db00ae36d43e781a5045205ac0558d410f3905ae10083f50f9e08a42a080ab0b32314c0db85b707ed036e3cb80da8287448439f82df02d6083c0a143a9995e03ba055c8bf01560d521bacebf0c923c5a1aace150c9238621a9c05708ae133a0b5c27f02d60b7a188c0571b6a0c4417e434fa0863b240d38f9c867b0fbc3998d8c866b06dc239429b826a362c44c425f84f208340c941e990ce40b207ec3f50e5502ae1ba81e8806700cc70b405781fa124c0ca8db501fa02ac014801305363ffc80b900f0c8e406419a8e5f04be000402b895b1d7e04347c9425f8052065470580f70f2a42d467990150be20844095836d05920794809825f0eee233a19ac0f7064f1e5485a82a8853706546da80fd01560a6c12b831c8537004c07e81951b6a02ac14d8257066a408c1938e60866b08a407e825700520cd4706800100ae256c7608f9501ee1a144718f62866b03f412b856b0f690c9e11482570d92055c3f68225203e0db469883f5079a19641b9429b84ae4002055c4911b0209fc055858900460322138c157044903f618880fd0bea36d4009823f05ea09c41b680df074a04cc07b4271847e231410e406b818a430c03589c481fb0c4407e8db5002608fc10e82f50626043c07b90b504e20a6c40683ed08be40aa07ec3111b6a004c17a80fd021e) (q (ReplayFast.packedGroup 6 0x3ca202ec2fd05be00041d38354809f02d406887cf007e00640d281fb00ba013c6578449179606b445f87ab04ca16dc30a83f514461e72027c0d10002013c1aa405d816a0344042805d0d0502163c18649013e3ca202ec0b501a206940fd82fd007e006401c85310a2211a42f9846d0f3a08642c883f50d9615ea027c0d100ba069201fc019016a03440b585b11082433c027803f010a409c0888ec1000203647064111a11e42440d3807d1f2902160278019016a05ac01f8841219e16c406880d9010a04440ba8001032e17f40868f96832f3fcc22a417581a2210486785b101b2044403e80011d863b341c08ec88223383c70c83811c29021605a80d10072044423d810d0109044600c80b5009e05ac01f80d100fa021604286d71d99021600c80b5009e05ac42090cf0b6203640688001084d00fe42090cf007e39840fd8bd3186a0214760403f815203440cb803f07ed013e00c80b502d600e40ca8111009e3c84811873504d23834000895b086e08dc1148adc809f114c00c816b016a05d40cc869b044e2f4c0f9804e8333006400080ef016a034421341759082433c1188175032f272c840908f212216c485a86850f5e089c5e9842122060e3467f911921c2224419c81f903ea01942a1856f07460e8418c82af18fa31e43f041759082433c2d8875502ea02b401f417581a20fda0b5c019016a034422b8175032e0d5407f80d105fa1f3c3a381a5026a00041bb8caf0a06149c113816b0fbe0d1c16a81691add065e068876105f90436210810c82eb02d40688620827704d4000854480fb04d484790910b621a141138bd3223207cc16a804b1ade01f420040fd8a6204ea06cc1bb074e22cc2ca403f9082433c84790910b6242d43aa81fb0f1a23f41f7803f008236341688c35030e06e420c808d0202151c17b828b025d02b60fd83ef008202b40c340b58072016a00cc039032a006421180fd1d7a3ffc06c80b502ea401c0cb84af02ea401c0688bd3212607ec2d486291cb9065e2f980390846034415687851a82144480281bd085905d6068881f0b161a2c3c281bd0f5a156c80240b581fa00e421180d1016903f607e80130cb503f601c81970032108c07e8175103e28fc0098854832f00e4211817501fa004c068819710060d8c21086d707e240c20cbc01902ea03f401c842302fe089c0098195022208dc21b895b15b905fe1138bd302fe439207ec175002603f4229839d0072108c40180d10f3a1f3c345866b0f5a156c45f40fd8026065c22940f781fa03da0cbc175002600640cb82270072108c06881950222115c21086d7046e10dc796904304d22b720cbc44509e505d600c807380261a6a00cc01900e612ba07ec45d056d03de36b903080e7004c229401980e600644018fff00723f14068900d201605d47af40ab8656145c197401980e600e400c900b0e723f144e9910b0c4a06ec84e8f5e803301cc055800101ea0a640098039003203da07ac0390ee902ae000807301ea03443e78773015503de3e7820303761e3432240f58072004c43940e98b460f6c0cc40ab802602ac6f284710dae3782055c09d1bae074414b8dd280e702ac03980e9007200647e286890e7e01b400085230a2e14c42608e090b520cac0dd84e7200d02ae000807301d200e400c80ab02861dcc70440e9868a004c0784073807201cc0688fc501bb034401c8013088501ce03980b5a0023ffc36b900c8157016c7eb4073900601cc009861d01e101ce00080390026110c32288b700ba0d5201cc3b1007100f60358001089a03a40ea40398156095c24980f5007200f480c901b1d7e193478b403d807a0fe466b819c807b08a4640842901ee1ebc34281dd00ca03746434039815603f41b38073007a02d412b803901e201ac00081d50bb614c40cb84690326120c3388548832f1224298815d023211a41878483085503d60398257007a01ac05a81d501fa0d9c0df80ab01d30db42fa86b90b6e0d1c07483c70b4a1c5407a40e3861a323a05ac0e3000a02ac01c81971e4a065c0718257007a01cc226806b00723c9c78f8f1d074a20d405a41978c4600e4229819700e6095c01e844d077a027c1dc8257007a01ac1d282df1d3a20d47cd41978002038e1d88039032e3c940cb8257007a01ac01c8f271e3e038c6e84197876200e4229825700e600f4226819704ae00f4035809d1ed237740f58f66832f095c01e806b200e38247ff80e3200900f61d88039032e3c7c229803900e600f40f882570be6075c795822f0a5e163a117c5111e123cb417d80b483af00e4039825710063c746a082711e49065e01e8073032e095c2c7852f0155065e01c845304ae08bc1b381f103ae105401c809f000231a40cb422f8072114c0eb825700e6200c20a83d883af02ac12b803d0be6144407e8d410072198c138822e81fb00e422980730072200c344403d876200e422981d7007200f41b380fd04ae105441f40fd83ae01cc0f881bf01f90a567938e411e3e3c941fa83a50c6e174207ec03d00723c9c72080fd1e49075e0f88039007a095c0398f1d052a075c229403d876200f20b9ce170c9a386207ac6bb090619d201ec03908a6095c249803d00e6095c0f883c101ea105404f8f9b1ca231a40b940f580720a540f8403d84ae124c12b807303e2075c1de8039013e000407a803d0829) (ReplayFast.packedGroup 6 0x167428f825280e701cc05880291d7e370c75e8acb01b303346574073947601cc06d80d90d35036e1e785f90d362d1409c841280e700540398eb281b3123c04140cd81921a6a062c5311006231c30b823d04dd02de12f829a816300a475f84931d821d3c24980b100523b0405b895b10e2000c6e140b7816e05340ff8ebc816f02c40bb84930006370c05b8ebd118e1a6a05bcec1110e18c205ac63704020fd459540b19d6602b601c8182815702947fb40a981663972042c0291fcd01f6383820f04f204dc18a407785960b3c0c84071975e153c081406d8aa20d6c5ce405d81463d5202acbaf06b6063c0c9827b0aa1013e06880b4807f3c6404e8f56804b15945ec80bc8047124426e81228033008c01f89d321ee009400c804f014a079c2ca817f1d19013e0048018807f0094328802301a21b12012c023004a0064014837f0ee6055a012c02301a2006401488610b7a00247618025203a288c19f4025803200a401180091d86089c068903106fe055c0dd82e30db21b740b740238072209c00cc02300320a42011c019202200fc07a80d12036008c4e990f70e76009472f85e50a62180c80a881f03fa3afc61a8656807f0064807801901ea034401185b113a61a1485a873b007e3afc88c83d10e4d00fe00c80f500461dcc32b402581ea22dc011c019004a008c0688c292021009600c80f501a2406c32690190c92405c00c8f610cb6028c036873f1f261304263851b0455008e01c8fc68033006405a80d10046009401f817508a6013c0528e8d00fa1ada027d08f212240c476181a700fa3e5a01fc841219e16c4000845301b215d2012c019016a008c012803f009e015406680f080ab16c43d7853108d211ac23684a908662a22027d08f2122034407f88b701b500fe0128019016a008c8479091007e034402a80ef009e01740008d2b08a901761f080011bba335c70b404f803202d40118084804b006405a802301a20094027805d0486409c08884f280bb1d3c760404f809e2f4c12185c0809f1f947604025803202d401180d101de00042138e0c8047006405a80d1009e008c012807101fa01740fe80c500ed01760688bcb0736017204ac293205101c6068807101a2218404a81f303fa01dc86184051a82105c40a8b27033e3c9405b8660812b03440544025816a034401180f7056d008e027803f016a034400c80ab0046009404a802501e212441b4409598d2028c643402581a214c40b5842f08d215dc235846d073e0e941d384a9004a02543458854812b1eb43d990950f2a160a012c42f190235dc1584023815600fc01c802308f6028c01280e708823d8a012c09f04da04347904023809e00fc05a80d1004607cc056806d0e7e04d440a80e10fa5008e055804f012a00fc00c80b501621244036873f026a221459d857d01c20994011802509aa06b40c384d121ee089476240b181a202b62c886d709e5025604a80ab809e00fc00c80b5015a03440848001021601b439f857d0efe19343df84c1015603cc0fe81010161042e06882c70376040473f90b303fa1e7c3b585f3118504261f08531000215dc1d38172815b0344056806d0e7e04ec2be8001027e14f2056c0d10002164405686d704cd02b61918f62809f02d4068804f076e07ec05680fd08922f2c02ec7ad00ba156c43040fd975a3b0a038c7eb00e102b606883b703f602a6114800117ba1982027c019016a00fc02780a900da1cfc298852301fa12d40fd873f0a6201b42548109014602b2084c1fb10423a7207ec0d1000212d40fd80fd0202386207ec1fb0002193407e8f9f1c2e011408587b281fb130405880ab021203ca056c8211d1902a605680b501a23cb43268f2b003200fc05481fb009e20fc217853105be3c9c234839f07ea0a54236821f0c6a2caa058cddd0146379a056c0b5003200fc02786cd06ce12242988415062e29c411540a99c820344736864d1cd6013c333842f0bb60b7c1cf83a519de3992027c653015a013c054806d0e7e12a42818197016207ec07e88211d81065e056804f0e7e140c0548653016207ec07e80011c1a0406085861281fb07ec22890bb067a342475b83a30a9a0bc408080b98c3e11f2027c04f015902c60688374815b034415b8747076d017681486512071013e02780d11e421b5c796404f8c8a013c3c98795216a02741548f62809f07ec0688ba7030e099402783ef015a02c4278404f83be407c1d98ae71986131c3a8403f803202d4068803f009e16c442090cf01fa017406c80b9019a27f403e858c819b272c840908f212203440b58a3b103e4464870877f01e60b5c45885f3019a3e7a0b5c1350a620d0a05cc0011bba02940518e0f0662379a02ec0b50032013c01f80b900ba07f407e80c510a902e62d8879502d602e4508800113b905ae07e80d102d603bc00082c682d714c400080ef0c06386470a8dd10c02384a07ec0fd02d603fc0bac69f03f62f4c4fe416ba11e4244068834f01b607ec5e98ecd07be3a7207fc5db116e272c71a84db088e399207ec841219e16c43ca8085000202cc0fd8c350ae902ce7348e63087236ea042c00101de22dc6dd405d9082433c5e980b2809f00fc00c80b501a21f3c17e804f010a017407f8531026a0dda02ec0d100ba03fa042c0d105fa0d9c042816b01fa102a0b5c0d100ba102a042cf2d0c92)))) (q (q (ReplayFast.packedGroup 6 0x7c13281f300860142018c001026a00c4092806680770344028403182be08ac01d8031001a10ec000801f169a0c241328135008e0f9c04b82cd1102125427b804b00cf019c026405181f6003425e404b800200240f983e90c3217bc00680fb0306087406f82f500de2ed402d4047801a04d40ba8b2101a604ea01dc15f01f6003400f8309000204d414d853700ce01d402690c3083a100c0ba84971676140433a401f8002003409a88850afe20dc00f849d228e0b4c1ac8351042e02241708d6f02d6057c195401f8002003407d813502ea084c00f81250175007e4428135009a007c01a806708b60b846b7401f826a013444280fb106e12842aa80670231003609a800d003e04640ae817f003e226409a800d0232057400086d105b6054407d881518da448409281f704e6055a00fc01f001a000401c80fb026a140c01d859f0a5a16046b782d5008e205489083e9000e3f947f680db00a206641ea4047807616046b782d50a5a140c0068001007204d40f98211041a0b841a48007228e09fc7f681ef032e1ec201dc00d000204d401d85a50aaa0d5a01dc047102a003401d8093003e03ec29b822b106e09cc143812d06c9011e006803b0126007c00080fb0aae060429b825f0592093201dc01f001a000409a804b009a08442ab8149081d007e01d852b003e00ee0068135023202dc018c07517cd007e006800700d600e407d81350a0614d428f822b106e09fc17e8fed003e00c4026401f801a001c01c883704fe3fb429a80fb05fa140c0358141003e00c60338d6f05aa423c447803a803f04d4025800d04e60d940ae81a300f5003607d813500ee020c00f804b009a0844106829b0aae103c006852b11b6100c0ab80ed031600c459d400d826a007c026807700960844041820d0536011c07d814107d2081c0f9800d02de0d24196914704fe062c0d181b50cba19042df82fd0b621ebc847884d21220f24436862d00d2243c06a4047826a007c041804b041a03ec0f98039001605bc1a4914704fe02aa00fc08300ee03ec09a80c3008e448405b855702ae09e4082801f000a035a082c0c3010602dc2ab804700ee03ec232840f0e5e04ac59d811d1a59036e092872f06ad007e06180472242020c03b80fb026a036c13c801f0006035e0b7834b0131007e0618047003e0032061c1390132020c40a81f3007203ec09a800311b602ae17e85071d65020e09a808301560132041c135010616742ab825281070fa40828207010604d446d803900063acc7a8800500ee03ec0ab8273050e22646b78d650a06051c7f283d5100e03fc88280d700c902ae08282070106000c088813511b600e47598f51000a01dc07d8047003a30b459d80c31fca05cc25084f9050e038444c85030d4a00dc54080aa820b020c37f801f803e063a041c077026a020c09b85a506c2094c29a840f042204ac08286fe826f020c03b80fb026a0d5c1298555094209fc6c0857f059e451a041c07701f604d42ce859f0a5a04642c3835717ce128469a841080ef097c04181370292167c296889905ba01dc2bf827306ca07dc12e8102826f097c41e83c505ba2264290852d0b35020e12f829b0106136429585b28107097c14d805101f604d409b846507e60b842be8349065a020c00280030a3a236c36386a50711020e041825f01f604dc170834b1af607cc16a849f05fa334a0ccc80b032f0e3c01dcfeb00763fc20c1c9d321ee061c25e41738b3a1554129416b81f622646b785550e0904962d2855d06ad00c60238125006103ee09a8173092614c40b588990232000407d417f86ca09cc2dc417584a20a020b9c173090a122c01481350456149c53884a308d505ce4428b3b059604d40b98815029a046420d846682e705cc09a824a82e7337444283090536149c28181f3167604d40018001003a03b4026840d02de0d2c10b80391fca01341f48eb307aa1d0c407416f85c204020abc885093215fa0a6c1350dfe04740338a0522820d2c610413f81fe254209dc40f027304d40268259102904de09a88991ade160429b81298b4a15542ab8b3b009a00741ab411d803a1bfa08bc881026a22141a383010201044609a832d05420b14160857e821b460c400407780ee4502083c107085212a47578b9a8217000475941098a221c72080c11d04fa045a061c273018503fe21484251fe900fe5ff803e81fb27f407e8ec9019a005207ec00313fa03dc07e8a3f1d820dac34d40fd9b8603dc4fe8ebd0162194c1d440f790463afa079c1610235039e0e485f10aa20d6c19b408b90f20b0c0fb406da2960d6c036818e80d33b647698e971de628bc1194055941a05dc02a8ec3134a01a4258864f108e272c42091e7102e425485383a708c21a341b9838b0a060fa420b859300063722034c46d08de039a02ac08b1da23bb412480551d92191c77386ab108e213c0798edb07fa01a4332837c81e73b2415a83ae80ab00542f880550e060d2c2c7914f00d21bd4281863d004e03cc76d408b81162692079c1f30b2d022e12482a3002a03cc7648055004e146416e808a81e712c432780f701e60e7c1748c311d8103de25880f7073e0ba41bc8edd07d204a207bc0f71dba20ac44f40f78c9e12c433f8c1881e70ebc355884713961ebc1c9884907061a5431385ce81cf004476440db826a22142bf84fb0942) (q (ReplayFast.packedGroup 6 0x92030c5bb039a01560ad828f0bd1014621d85f10e0608245d78538809b0fbc8de404b800e064411c83490509011e0e6865d02e2064201fc5bf053e210a015c005029d009e0088d5122420d4a012c6430975003666e8e8909de14cc002800d042229ac2c782c911a2129c09e8284800b009c002801301a200944ac4027800a10ec0128fe7000a10ec6034025800a10ec01488c701ba10d2002c025000a33742408533118e200c01485f104921b9c37786fb0c362a6c1bc4025800a002646380390869001601c882b004a3f9401f85191fda00ac0048027000a011c0268307009501363258fe6809700e42ef4027880e166a002c025007200147f140098a5a00fc004883d0096074c013404b8a5a0824013c28716bd0026296859f000a00ac01f801d004a20ac1e5837906f60fa4004815f08b6047c18582d505ba064c2d681f3170200e47f2823500f6105c8a24009800a009401c803f0a323fb44158fe51d663f8c7f3864b0bf900160128039007e146400e882b1fca001418980091cb6009c0a38eb3047e37fc03f908f0eb610940304027809600fc01c80251056146418980091fca17c401382db009a07dc0bc866907d23acc11f908f10120f4a026c039004a00fc0048eb3003a14641898e5b047e001416481f3009a0de41f48dff09c22e52026c3971999009e01c8025007e00247598519062608fc002802b1fda00740268c99059206dc01385f106f2186c374404d807e0784086811b009600e401280091d661464189823f000a00ac7f6801d0eba0d6c185818f06f606dc013c39f004e37fa025c03f080e0784115810d000a00ac00e802506920d2c16e80f30eba0794375830b0e8a063a015c03f03b2062403e8091080e00ac0b0852d023d00fe0128039007d011e4468ffa804f009c441874b1395009e73580bd1cc900960bb85f12396011c16e8027047e001c02a8025211e202440685030ddd00960038ccd02ee17c48a7804705ba009c11f83491236472c4158055086e274c39d89cb10be21b411681f30326063c13281b70356009429f8ea30852012c1cc9064804b416482b802520a9012e0e0853e808f01b4229403b92ae17a201bc8c70052196c01c80370fea001c0588087083e231c116827501e2019439d8533028e35c44344037918e033c279403593ca1f3a018c09f1f11008621d8f14803f00647f1401d803e1bfc010801d006215fc028811d1ade1f5404c80350692012a01ac031003e15fc08e813500a200843688d6e80630074010801f102a1bfc01a8557045616046b7855f0f960d2c018811d00960262018c02101f6007c00e8815006a1f4c2ab822b026a16046b787cb065a00342af830105062cec33886a510c214ac28183e908764324021401d8042007c40a80fb0b4a167c41b803508ca0ffc018801d1ade00ec59d8497006e05a201dc01d1ade007c0238836803b00c4010801f106e1bfc006855f06021f2c141834b092e35ec00e8b3a8063008400f8837006a003401886391676157c1808497050500d6010889906020a6a018c501106e02fc07d800d003e1694010881508ca101431c83010e4a2202010c00d01f610ec00f88150042155c296822b026a14d401a840f012e00c407083e9022200ec23684f90eea03447f086a5047e2a2201dc00d003e205401085570a5a08ac29a8035081e025c01d883711020c0431c403580760084296801f001a00d431c80d305b6220201dc0210a5a003401d803501a6045a01dc01f102a0fa4006843b004214d40568fe50a060f5440290a70aae14b4115840f012e045c23683731fc100c600f88150042155c296822b106e14d437f800d0012001404c878b038612ec0184021803e205437f800d026a046402880210012001412380990f1604942cf81c30976142c018c0d3081d008609a811900a2226416d801f00760084018804d01f6003421d8eb3003e20541ff805107d200d424f85850506044416686a5047e04fc7f24051803e205437f88850afe20dc2ae811d0456057c04c8359228100c609a8119003e0084018804d9676011e165814c8063226416e82db026a046400f88150dfe00342ae803103ee0a0c1308497097608ac207858717cd00c600f88150aba03ec13b8c210941008609a81190baa007e00f83470042226416e829a804300840f980fb0a0600c42c0852d1ade0b5402383e915a60adc6694047803e00c42c08d6f05aa167c0068135069203ec02680470afe012c00e8360809700048a0404783e609940f787ab23a612f2021c0191fc900c609a81290042003400f83470696085c01882dd0be235bc0ae835f140e00de1a48347001a03ec14181568043003400f83470696085c1a481350c061014861851f0a560134075801d04562cec2bf849722a1007e09a801f02020c0c170881100420fa400f800d087604d4080830305c202b475982d503e63f9401b835f01a605d400280ff228900de09a801f01f6003421d81f302020b5418182e1015a00841f48fe515a6140c129859f0b3a103c105858f09420ca2010c01f01f6003421d813502020c0c17080ad1d66044421181f3009a04e41b08c2d042e07dc002801d1fca008459d857f08da05cc13282cd04ee12842cf80e104a6140c3528187047e00dc3c990b510320f5c23084211fed00c607d85370535007e0188d6f05aa) (ReplayFast.packedGroup 6 0x166057854d0171011e1fa8795086100d610083f500620dcc3f487950ea6424442680410b562fa41c8831b08620bfc3e4866e806700347f54031806600c43bc4033814622e42498f628063003416b80a31ed200ac5f487b30f2a0d040018ddc805b16ec0e6914f108a183c131400d8062007c21d80310052017c00380fd006200a401a800d2036011c80785f3006200a401a800d0f0200cc80d802d1ffe003c023900f0caa0fa43af901300c22112023c475203100d600680290062406c05b900f006a001c35780fc806b00c4014800d2036192404f9016806700c4014826a806300c4019802901ea00d40168fe1001a3fc44e980110e761d3c0234031806600a407a80351f7e00b47f0800d1fe219247f680c9006237fc02c8069083e22e472d8d3903423fa202cc5f3021100c60168033005203d401a8fe1001a3efc7f886491fda032478a87611fca17cc2888030809b229c02c8e10806b000c21d800d006a01341aa80c90405013600680351c32423c0268e0d083e143c6f38007036203f2026c00d006a386405b8e170f46017201ac04d074e08ec026843b001a1d8401a80c900e900d601a85f308ad01d600684f3016e288c2ed80e2809b0134016843b001a050c2d8884713a61ebc1c9873b00ea02fc1468097016e0bb204bc5bb0876073480586971ebd01d6016800d0286401403a802d016e000c80083071c1101d60169005001a050c42383932012402c31781530d290136019805b005a0116064868880670064016817d08763f8401989d30e7600347f88011008a011e7f2842f1f120b9c085404582fa10ec0088243021500ce019817d0876003463b80251a8201d47f24033805a05f421d8fe1001a3fa41d2803318ee011c72d80450f661e5419383711fca11b41b4404583f600340168fe11fe20b4402286dd1f1242ec2178fe4808f05f421d80991f12007421a4033805a05f421d8fe90a263f82016c02d00321fd2016c02d02fa10ea016c0330876011c01686e1090e120440185bf039e17b2023c003006500b60268047006610ec0168803039a16ec422865d032208240258273012d011e019843b005a200c1618333009a07342dd8845008e025e131884b1689017600380fc809b200c0068033009a10ec08a801b0f9e001c6be80fc809b00cc014804d201e0af432d404d900600a480b800d20361924357800701ed00ce3fa802901e9003600688c7000a03c200dc02900f900360068003003600e40028566801b124c00640119bfe03bc00f400d812e004400685f1003600a402e914f009a00cc18e80ef1c19013680c9013202e01340b68cf9017900ce3b0803310ca384204bc00d0be2006c4f2849300bb00e47f28dff0ec2007a006c005001a1ac40d7400d80ba17c4006914f02ee00a47af900920163ffc802833b1c110176001800d801a006e21d800500ba025c0688e830035025e02e843b005203d47e0405d8846034421d80d3103a3f940678005003600447f6802900ba034400288bb0c8e0c1404b40d38876034425480d301ab124c7f240d381a210ec002801b019e00447f680d3005201745c78097812e3aca069c6471175004600884830511033e00280cf0037124c00d40cf8ede034421d80290146124c7f28f550cee3d62012c019004a3fc2030cdad00c1030e12f914b0aa2040a043c1cd0b7600a403d80870ce21b042348d1908cd013e027818f032221e438f918b0696315a05fc65d108a088411140bb9006073c03d8844816f16fc51140ad9fca124c7f840598e461ea40b3842101fa0162055cfe31bfe0c947f540a9839a085409184f709a1027e064865a803f00a400f4099814600aa04bc0ef014600046ed409388c6048a048c0230cb502260148ebe810f36842f44085898e1a9a041ce1d1b92389c7148e1b0d2212b203ecf631c1a407c81290230676403a03dc03b039a16ec6d082628077368401d40779cb600740104075918210d201dc1c90b7600ea01fc349007d01ae28c82e480d300e47f240678032058a028cf5d06ba027400e8f1a809f0d641a8821b059100ae00c8f50804f3d940148f60804b19247f6400d80723f82002c0250be2453c0138c070056009c01280050be2013c249836d01ca09240068fe51fde3fb47f08e5b0c8e22ba027c027009e3f9a025c8790095013e12480248057009421d802b004e00142f88fe71fc2124c1b680e5029e3f947f78fed01f6191c3ec8e5a8057009c0428fe2804f034401c80250be2016c6d88fc6804b009c0148025015a24ca013c025000a009c00c8fe31fc20aec7f44027804a009c7f1803902f5009e0278025000a3f9c7f08fe9004e3f941758e5b003a2ffa013c00502aa3f82012c02517ce10ec0058067004e452c00382871b0e10f2013c0250926114a012c0050876009401580e500a2009a015cd63000605dc015823f000e19fc034402b82ee10ec033802a80d305dc21d802500d6001409384a91d1208fc42090a7047e01a40f4406b800a0132015c02b1d1101a605480691082429c4e5909500d640141da901e80d70dfc0b687f11992402a034d003203a40a41f787a8809b404c80b8e5f20323ffc807816d0c8e0132015c5f109a614cc015914b050e1bba033c20900cb071c0c74025803a08440958a6b108a0b240e38025050a0d1c32180e6804b04ac0e38211108a))) (q (ReplayFast.packedGroup 6 0x16c00a85b719260024058801b017e1eb484a83e30d4d006e00f805b0032003c00680291fca08b413a87f50e763f840f687490155005600c800f003e00540018ff10036016c0ed8cdb03e6000475987a3033610a44368fef073e1eb42db85eb10be232a00dc01f001e006400a80031fe200347f581fd00023acc3d1886d1fde424484784350046009200ac01f001e0064006801b002a17dc0108fe51fd60db43fa8c7715963f82010d14f001d006e00c8009001e00346ff843b0cba211400380811bba028c101801d1bcd005600a801f01de005400c801b10063f84022843a80370064007801b1fc210ec84788452122001c0f9886d1d79006e007800d003602ec21d401b8ae6006400f800d1fd63fc47f686f3108e21041c790cf00363fbc38c87a30dbe3acc16b8299008e231c13780668037003c004800d00410056004800f001a005400d81430f9e15cc010c5b7010a0efc115401b8032003c00688031fc21e14054843a802b007c1b383a70aee005400c800f001a3fc463b86491fda008c0494015803e003c21d8845000e07cc0cd80d88013006400d801f0012016c00a8fe110063fb40198e5b006a02b43e088c7004100d600f80150066396c00d8fe1100600240068feb0b5e201446390cf00cd00ce00d8015001e3f8420482a709da231c078402b800237fa00dc01f003200540068feb006a002401580a3008e027403b400980720054007801f001a00a47f5801b03b637fc01980091fc200d407783a70ec2396c2bb8fe5092614c40288f890c92041c7f6803d1d6500ce00a82a680370054007800d00360714153401b802a06441608879050a007c01c800d1fd6231c7f080351cb600742b34015801e003421d81cd0036005414e829f039e040c019801f000606540068007013602c475e8ec7195e015c6e14033803e10ec007800d108a07cc0cd839f1b42056a00dc43b001e00348a7801b042a158c054401b801e10ec00d8845001e10ec0e6800d00760a940c8834b0e3d006e401800f0876003401480710696190400d403183e62112013c803003e1eb439d909504ea0e1c80083a71c19007e0188027003e003c006802908760734422800703e6064404380890f02141a013c01f001e00340148451004e00cc21d81cd0cba2114003824f0102012c051801d1f2500ce014800d012100c6007801f005200c414e829f00663ffc0068029202a10ec0e681031cbe2114045800704b60224417815a8067073c21d4031803e003c00680151006007c007800d087600a400d8da11089006e0e680030b76015200ac43b039a16ec03d8065031a0b043208262801f00340078029202a003c00f8029001e00548098637100600a480b843b006e406c324847f0de6028441c8bb70ee10056007800d0052006c01890151ffe404c0198fc7002a03e432b40338052003480a8637000e022411680330926403c4ad8a288067001c04480292036196c00e80c90e4e405c32481308063003c0068029202a3ffc72f901304020fd405a890f08da216c42e8469064e1cec8078be9092614c4393401b803e003e018801b008600cc00d80b10062003c006802900b1006e0188033001e006c463805c803700c40198015001e003400d85bf00ba16d402985f680bb00340148ebd00b3401c8028767000605b200dc03100660054007800d0036200c3c280590199006e019800f00ba006c3e7841f0b6210fc1f587af0a060fa423584f506f1017600680e91d7a0166116842900f1006e0188033002a000c00d8053818a03c2021c037087500ce00380318032003c008c7f51fc1003e008800f1ece0274792801d0bc100460188e65001f003c01880110032396a008c00f074a00cc0188767000e38d2007c043001e00cc02c805300b2124c00c8eb30002004463b83e10acd014e21d80070199010e029804302b200ca029c00f0876001c06683a50ece00ca007c033001e014c01c8fed000e3b2402cc42900bd014e02d843b00b23fb2007c033001e016c0ac843b00b2014c7f2405981a206f42ff80251081003e0198059074a0174007806102ca01ca030c03300b20e9403084930a261d9c6574061806600a44ad8ec100bf08b4089405d80660564019805d00b20d9c00680290006017c6e4822d0105017e24983550a25017602c8039074a3acc0b2806900a7124c029805080b3001c01c8159015a014e324851280670034819803100a600cc1d2817d001a001c763819b045a135c21487f30e461d6c8488a9d00c621a42648ea3048a0bbc22786d9040a40fc3dd84930ad24084438808e806700e40194053801a10ec029403180b200d4018800d20663e6c02e85310006169c709405d86ce247c15f902080b300d4006805380323faa01ac201006a0fd40188adb00b2014c1b98b2b0fd21d4c848884d055601042d58be90722090422782ff06360b643e8856910da02343158bc880a708041fa865908ee11e41e6839110b621743aa873b00822fa4178805280b308041fa803515b600c44e98cd305662b643ab873b08ee11e437b80410b56014e097831b22f1011e00c8f88806b0fd40188201006a011c020875510b60e442a587b30b562fa418d82f308621f2437e4047806a0fd40188451008e0e4442d885d0f2a1cec1b78be907460bc402c4047808e02bc029404785fe0fd4023836f0746) (q (ReplayFast.packedGroup 5 0x10ec0be80050846001c01c800317fe0002003c0070003000401c80031fcd001e00680038056000c21d8877093e448413f800f0092032a001c001087600ac0058003000e006c0098009047e00442df80230042007c01880268013000400e80170876002c003801b002600244e980a50e7602fc25f9028803b000400b843b0016001c00d801300123d947b5864b13a61cec05f84bf1ecd005e0018ddd0002000c0528e0e80230004063823f05fa16fc0bb80168013001c0058003002610ec00485bb108a07cc008801b0a0e009c010401b800227f2004c00113fa0004004829f00220a742df80130876114c2c6806d00460ae42b681c7031e07cc00b908f19a61d4c16a8101024203041be83e900821a7a00bc00100de008400b8145063d00260048011803600aa004c001002608fc0048d7d08a6163403e801d147e06a40d980108047030c21d402180020bf4649810e803710ec2758024800b00bc2118033000a00aa00bc00104a900160018001002e01b48a5801b000a00840e68d8105fa00b414f908b017d008600080170036007400380fd000a00841db82fd10c2025433091210b7e288c03f83ad03e61f3415b4021802e006c00e800701fa00846c0827f036e16c401489cb212a16c40058013130601346fe8e0c8043005c42090a70b62006c00e80290016008401140298be6002c00989830265007e000803f047d005e00b801f0052360413f8baf039615b2010c0010026260c48680b2802f005c0058012802f000400b827f175e2d842b6801d0b19005e00380170042210485380010b1a007435a40218002031c010800300020bf40378325021e14ec2c64021800240aa00bc001000607344228d810016001c0f98013004201bc00b80c6804300040058013000600d47b2800101460084707902b003a015c7314035839a36040538021003a00a6052802880670004257402f884600bc2118039180d00be00080391fcd00ae00084528053391c7b484b31ed5009e0a588a3033500961ca81e3005e13fc1e54023800222aa010c0010f11007e00e801b8002163200acc0700023f9a009c00103090046027843a801f127c03582f8801b004c60340099d923a346e18ecb06763b12000c019002a00240be843b01aa002400c801f001a05f421d8feb03fa003c7598001003e0064004817d0876107c6ff88710021003e3a1827480130054004800f003e0034014805b0042008c058801b0006355442280bf12b6009c03d401b802a008c05884930035008e00f80150032003424980228043003c00f8015003200342db8c930042008e0038feb1fca1fd47f083ed0c6200aa010c00f003e) (ReplayFast.packedGroup 0 0x19002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37659 : (runProg 6 (evenMask 217) (s37659,get4 s37659 0) p37659).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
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
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h9 h21 h25 h50 h51 h55 h66 h67 h75 h85 h89 h104 h114 h119 h121 h127
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have good : Claims4 f s37659 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3658,(R (R Z7689 u25 25) u89 89),(R u67 (R u65 Z115 65) 67)⟩,⟨(R u21 Z1105 21),(R Z5234 u127 127),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1958,(R Z5852 u127 127),Z1958,Z1958⟩,⟨Z2754,Z6808,Z2754,Z2754⟩⟩,⟨⟨Z356,Z3859,Z356,Z356⟩,⟨(R Z1354 u89 89),(R Z5389 u127 127),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2164,Z6062,Z2164,Z2164⟩,⟨Z2999,(R (R Z7042 u25 25) u89 89),Z2999,Z2999⟩⟩,⟨⟨(R u9 Z624 9),Z4881,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1546 96),Z5547,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2287 112),Z6293,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3184,(R Z7181 u75 75),Z3184,Z3184⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5067,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1770,(R Z5706 u127 127),Z1770,Z1770⟩,⟨(R u112 Z2431 112),Z6580,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3460,Z7402,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3715,(R (R Z7707 u25 25) u89 89),(R u67 Z174 67)⟩,⟨Z1148,Z5280,Z1148,Z1148⟩,⟨Z1990,Z5914,Z1990,Z1990⟩,⟨(R Z2783 u114 114),Z6850,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z3880,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R (R Z1407 u75 75) u89 89),(R Z5416 u127 127),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2183,(R (R Z6125 u25 25) u89 89),Z2183,Z2183⟩,⟨(R (R Z3046 u121 121) u127 127),Z7074,(R (R Z3046 u121 121) u127 127),(R (R Z3046 u121 121) u127 127)⟩⟩,⟨⟨Z671,Z4921,Z671,Z671⟩,⟨(R u32 Z1577 32),Z5573,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2331,Z6377,Z2331,Z2331⟩,⟨Z3234,(R (R Z7240 u25 25) u89 89),Z3234,Z3234⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z5114 u127 127),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1819,(R Z5749 u127 127),Z1819,Z1819⟩,⟨(R u112 Z2475 112),Z6648,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3506,(R (R Z7443 u25 25) u89 89),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3765,(R (R Z7730 u25 25) u89 89),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1209 32),Z5308,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2038 48),(R (R Z5985 u25 25) u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2890 u104 104) u119 119),(R (R Z6906 u25 25) u89 89),(R (R Z2890 u104 104) u119 119),(R (R Z2890 u104 104) u119 119)⟩⟩,⟨⟨Z504,Z4762,Z504,Z504⟩,⟨(R u96 Z1440 96),Z5440,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2218,Z6164,Z2218,Z2218⟩,⟨Z3092,(R (R Z7120 u25 25) u89 89),Z3092,Z3092⟩⟩,⟨⟨Z720,Z4971,Z720,Z720⟩,⟨(R u32 Z1639 32),Z5618,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2349 48),Z6448,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3335,(R Z7301 u75 75),Z3335,Z3335⟩⟩,⟨⟨Z1005,Z5166,Z1005,Z1005⟩,⟨Z1859,(R Z5782 u127 127),Z1859,Z1859⟩,⟨(R u113 Z2617 113),Z6730,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3569,Z7491,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3821,Z7790,(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1247 96),Z5353,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2104 u33 33),Z6020,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2962,(R (R Z6984 u25 25) u89 89),Z2962,Z2962⟩⟩,⟨⟨Z531,Z4819,Z531,Z531⟩,⟨(R (R Z1514 u85 85) u89 89),Z5524,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2249 48),Z6230,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3130 u53 53),Z7149,(R Z3130 u53 53),(R Z3130 u53 53)⟩⟩,⟨⟨Z766,(R Z5035 u127 127),Z766,Z766⟩,⟨(R u96 Z1656 96),(R Z5679 u127 127),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2387 112),(R (R Z6524 u25 25) u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3393,(R (R (R Z7344 u25 25) u75 75) u89 89),Z3393,Z3393⟩⟩,⟨⟨Z1038,Z5203,Z1038,Z1038⟩,⟨(R (R Z1919 u69 69) u97 97),Z5824,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2672,(R Z6771 u75 75),Z2672,Z2672⟩,⟨Z3619,(R (R Z7578 u25 25) u89 89),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3665,(R (R Z7694 u25 25) u89 89),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1134,Z5248,Z1134,Z1134⟩,⟨Z1968,Z5860,Z1968,Z1968⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z6829 u25 25) u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z374,Z3863,Z374,Z374⟩,⟨(R Z1358 u89 89),Z5394,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2168,Z6072,Z2168,Z2168⟩,⟨Z3006,(R Z7054 u75 75),Z3006,Z3006⟩⟩,⟨⟨(R u9 Z631 9),Z4899,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1556 96),Z5553,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2312,(R (R Z6308 u25 25) u89 89),Z2312,Z2312⟩,⟨Z3194,(R (R Z7191 u25 25) u89 89),Z3194,Z3194⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z5078,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z5716 u127 127),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2456 48),Z6596,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3465,(R (R Z7412 u25 25) u89 89),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z184,Z3733,(R (R Z7712 u25 25) u89 89),Z184⟩,⟨(R u55 (R u21 Z1161 21) 55),Z5288,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R u55 Z1996 55),Z5934,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u55 Z2796 55),Z6858,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨Z459,Z3884,Z459,Z459⟩,⟨(R Z1411 u75 75),Z5427,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2189,Z6130,Z2189,Z2189⟩,⟨Z3052,Z7081,Z3052,Z3052⟩⟩,⟨⟨Z679,Z4931,Z679,Z679⟩,⟨(R u32 Z1581 32),Z5577,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2335,(R (R Z6406 u25 25) u89 89),Z2335,Z2335⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7245 u25 25) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u67 Z970 67),Z5131,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨Z1824,Z5759,Z1824,Z1824⟩,⟨(R u112 Z2480 112),Z6672,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3515,Z7451,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z293,Z3773,Z7758,Z293⟩,⟨(R u32 Z1218 32),Z5314,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2045 48),Z5990,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u49 Z2898 49),(R Z6923 u75 75),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4775,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1450 96),Z5459,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2229,Z6177,Z2229,Z2229⟩,⟨Z3105,(R (R Z7125 u25 25) u89 89),Z3105,Z3105⟩⟩,⟨⟨Z735,Z4994,Z735,Z735⟩,⟨(R u96 Z1644 96),(R Z5642 u127 127),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2359 48),(R (R Z6498 u25 25) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3351,(R (R (R Z7309 u25 25) u75 75) u89 89),Z3351,Z3351⟩⟩,⟨⟨Z1017,(R Z5177 u127 127),Z1017,Z1017⟩,⟨(R Z1867 u104 104),Z5786,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2646,Z6740,Z2646,Z2646⟩,⟨Z3589,(R (R Z7514 u25 25) u89 89),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u67 Z332 67),Z3827,Z7806,(R u67 Z332 67)⟩,⟨Z1327,Z5361,Z1327,Z1327⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z6028,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R Z2970 u50 50),(R (R Z6989 u25 25) u89 89),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z590,Z4847,Z590,Z590⟩,⟨(R (R Z1518 u85 85) u89 89),Z5530,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2259 48),(R (R (R Z6250 u25 25) u75 75) u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3153 u121 121) u127 127),Z7153,(R (R Z3153 u121 121) u127 127),(R (R Z3153 u121 121) u127 127)⟩⟩,⟨⟨(R Z775 u75 75),(R Z5046 u127 127),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1723,Z5684,Z1723,Z1723⟩,⟨(R u48 Z2402 48),Z6536,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3399,(R (R (R Z7348 u25 25) u75 75) u89 89),Z3399,Z3399⟩⟩,⟨⟨(R u21 Z1044 21),Z5209,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1924,Z5832,Z1924,Z1924⟩,⟨(R Z2676 u114 114),Z6784,(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨Z3635,(R (R Z7582 u25 25) u89 89),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3672,(R (R Z7698 u25 25) u89 89),Z158⟩,⟨Z1140,Z5263,Z1140,Z1140⟩,⟨(R Z1972 u104 104),Z5864,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2768,(R (R Z6833 u25 25) u89 89),Z2768,Z2768⟩⟩,⟨⟨Z380,Z3870,Z380,Z380⟩,⟨Z1369,Z5404,Z1369,Z1369⟩,⟨Z2172,Z6092,Z2172,Z2172⟩,⟨Z3015,(R Z7059 u75 75),Z3015,Z3015⟩⟩,⟨⟨Z648,Z4904,Z648,Z648⟩,⟨(R u96 Z1560 96),Z5560,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2317,Z6328,Z2317,Z2317⟩,⟨Z3206,(R (R Z7204 u25 25) u89 89),Z3206,Z3206⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5083,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u67 Z1798 67),(R Z5731 u127 127),(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u48 Z2462 48),Z6608,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3491,(R (R Z7434 u25 25) u89 89),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3756,(R (R Z7717 u25 25) u89 89),(R Z193 u66 66)⟩,⟨(R u55 Z1168 55),Z5294,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨Z2018,Z5956,Z2018,Z2018⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),Z6866,(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩⟩,⟨⟨(R u9 Z469 9),Z4737,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u32 Z1419 32),Z5432,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2203,Z6138,Z2203,Z2203⟩,⟨Z3074,Z7087,Z3074,Z3074⟩⟩,⟨⟨Z695,Z4940,Z695,Z695⟩,⟨(R u96 Z1601 96),Z5582,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2339,Z6416,Z2339,Z2339⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7256,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u67 Z981 67),Z5146,(R u67 Z981 67),(R u67 Z981 67)⟩,⟨Z1843,Z5766,Z1843,Z1843⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z6708,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,⟨Z3522,Z7460,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3795,Z7767,(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1232 96),Z5330,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2083,Z5998,Z2083,Z2083⟩,⟨(R u49 Z2910 49),(R (R Z6935 u25 25) u89 89),(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨(R u9 Z515 9),Z4789,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R u96 Z1457 96),Z5484,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2238 u75 75),(R (R Z6192 u25 25) u89 89),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3111,Z7130,Z3111,Z3111⟩⟩,⟨⟨Z740,(R Z5001 u127 127),Z740,Z740⟩,⟨(R u96 Z1648 96),(R Z5651 u127 127),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2363 48),(R (R Z6504 u25 25) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3372,(R (R (R Z7321 u25 25) u75 75) u89 89),Z3372,Z3372⟩⟩,⟨⟨Z1025,Z5185,Z1025,Z1025⟩,⟨Z1873,(R Z5795 u127 127),Z1873,Z1873⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6753 u25 25) u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3595,(R (R Z7519 u25 25) u89 89),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z336,Z3831,Z7817,Z336⟩,⟨Z1333,Z5373,Z1333,Z1333⟩,⟨Z2145,(R Z6040 u75 75),Z2145,Z2145⟩,⟨Z2988,Z7004,Z2988,Z2988⟩⟩,⟨⟨(R Z612 u75 75),Z4861,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u32 Z1522 32),Z5534,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2273 112),(R Z6262 u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3158,Z7158,Z3158,Z3158⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5058,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5691,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2406 48),Z6552,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3436,(R Z7364 u75 75),Z3436,Z3436⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5217,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1932,(R Z5837 u127 127),Z1932,Z1932⟩,⟨(R u113 Z2712 113),Z6791,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3644,(R (R Z7587 u25 25) u89 89),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3704,(R (R Z7703 u25 25) u89 89),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1144 u85 85),Z5271,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1978,(R Z5870 u127 127),Z1978,Z1978⟩,⟨Z2776,(R (R Z6838 u25 25) u89 89),Z2776,Z2776⟩⟩,⟨⟨(R Z404 u104 104),Z3876,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R Z1383 u25 25),Z5408,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2179,(R Z6108 u75 75),Z2179,Z2179⟩,⟨(R Z3025 u51 51),(R Z7063 u75 75),(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4913,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1573 32),(R Z5565 u127 127),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2327,Z6348,Z2327,Z2327⟩,⟨(R u55 Z3222 55),Z7220,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5107,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1808,Z5744,Z1808,Z1808⟩,⟨(R u48 Z2469 48),Z6624,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3500,(R (R Z7438 u25 25) u89 89),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z263,Z3761,(R (R Z7722 u25 25) u89 89),Z263⟩,⟨(R (R Z1198 u85 85) u119 119),Z5303,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R (R Z2027 u104 104) u119 119),(R Z5966 u75 75),(R (R Z2027 u104 104) u119 119),(R (R Z2027 u104 104) u119 119)⟩,⟨(R u55 Z2843 55),Z6893,(R u55 Z2843 55),(R u55 Z2843 55)⟩⟩,⟨⟨Z478,Z4751,Z478,Z478⟩,⟨(R u32 Z1426 32),Z5436,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2209,Z6148,Z2209,Z2209⟩,⟨Z3080,Z7099,Z3080,Z3080⟩⟩,⟨⟨Z704,(R Z4951 u127 127),Z704,Z704⟩,⟨(R u32 Z1629 32),(R Z5597 u127 127),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2343,Z6428,Z2343,Z2343⟩,⟨Z3326,(R Z7294 u75 75),Z3326,Z3326⟩⟩,⟨⟨Z990,(R Z5156 u127 127),Z990,Z990⟩,⟨Z1848,Z5776,Z1848,Z1848⟩,⟨(R u113 Z2604 113),(R Z6715 u75 75),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3531,Z7481,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z309,Z3813,Z7774,Z309⟩,⟨(R u96 Z1241 96),Z5336,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u9 Z2093 9),Z6006,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z2952,Z6952,Z2952,Z2952⟩⟩,⟨⟨Z522,Z4800,Z522,Z522⟩,⟨(R Z1489 u25 25),(R Z5507 u127 127),(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2242,Z6206,Z2242,Z2242⟩,⟨Z3118,Z7139,Z3118,Z3118⟩⟩,⟨⟨Z748,Z5022,Z748,Z748⟩,⟨(R u96 Z1652 96),Z5668,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2377 112),(R (R Z6512 u25 25) u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3384,(R Z7326 u75 75),Z3384,Z3384⟩⟩,⟨⟨Z1030,(R Z5192 u127 127),Z1030,Z1030⟩,⟨Z1899,(R Z5813 u127 127),Z1899,Z1899⟩,⟨Z2662,(R Z6764 u75 75),Z2662,Z2662⟩,⟨Z3615,Z7525,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z346,Z3852,Z7847,Z346⟩,⟨Z1350,Z5378,Z1350,Z1350⟩,⟨Z2156,(R (R Z6057 u25 25) u89 89),Z2156,Z2156⟩,⟨(R Z2995 u121 121),Z7021,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z618,Z4866,Z618,Z618⟩,⟨(R u32 Z1532 32),Z5539,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2280 112),(R Z6272 u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3177,(R Z7173 u75 75),Z3177,Z3177⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5062,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z5697 u127 127),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2410 48),Z6570,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3454,(R Z7375 u75 75),Z3454,Z3454⟩⟩,⟨⟨(R u21 Z1100 21),Z5227,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1950,(R Z5846 u127 127),Z1950,Z1950⟩,⟨Z2734,Z6797,Z2734,Z2734⟩,⟨Z3652,Z7603,Z3652,Z3652⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3660,(R (R Z7690 u25 25) u89 89),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1114,Z5236,Z1114,Z1114⟩,⟨Z1959,Z5857,Z1959,Z1959⟩,⟨(R (R Z2755 u50 50) u53 53),Z6809,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z357,Z3860,Z357,Z357⟩,⟨(R Z1355 u89 89),Z5390,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2165,Z6064,Z2165,Z2165⟩,⟨Z3000,Z7044,Z3000,Z3000⟩⟩,⟨⟨(R u9 Z625 9),(R Z4882 u127 127),(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1547 96),Z5548,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2295,(R (R Z6305 u25 25) u89 89),Z2295,Z2295⟩,⟨Z3189,(R Z7186 u75 75),Z3189,Z3189⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5068,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z5707 u127 127),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2432 112),Z6582,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3462,Z7404,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3716,(R (R Z7709 u25 25) u89 89),(R u67 Z175 67)⟩,⟨(R u55 (R u21 Z1152 21) 55),(R Z5284 u127 127),(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R u55 Z1991 55),Z5918,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨(R Z2785 u114 114),Z6854,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z3881,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R Z1408 u89 89),(R Z5417 u127 127),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2184,(R (R Z6126 u25 25) u89 89),Z2184,Z2184⟩,⟨(R (R Z3047 u121 121) u127 127),Z7076,(R (R Z3047 u121 121) u127 127),(R (R Z3047 u121 121) u127 127)⟩⟩,⟨⟨Z676,Z4923,Z676,Z676⟩,⟨(R u32 Z1578 32),Z5574,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2332,Z6380,Z2332,Z2332⟩,⟨Z3264,(R (R Z7241 u25 25) u89 89),Z3264,Z3264⟩⟩,⟨⟨Z967,Z5116,Z967,Z967⟩,⟨Z1820,(R Z5751 u127 127),Z1820,Z1820⟩,⟨(R u112 Z2476 112),Z6656,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3509,Z7444,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z287,Z3767,(R (R Z7731 u25 25) u89 89),Z287⟩,⟨(R u32 Z1210 32),(R Z5309 u127 127),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2039 48),(R (R Z5986 u25 25) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2891 u104 104) u119 119),Z6916,(R (R Z2891 u104 104) u119 119),(R (R Z2891 u104 104) u119 119)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4764,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1444 96),Z5441,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2223,Z6168,Z2223,Z2223⟩,⟨Z3101,(R (R Z7121 u25 25) u89 89),Z3101,Z3101⟩⟩,⟨⟨Z721,Z4972,Z721,Z721⟩,⟨(R u32 Z1640 32),(R Z5624 u127 127),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2350 48),(R (R Z6494 u25 25) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3337,(R Z7302 u75 75),Z3337,Z3337⟩⟩,⟨⟨Z1014,Z5170,Z1014,Z1014⟩,⟨Z1860,Z5783,Z1860,Z1860⟩,⟨(R Z2626 u119 119),(R (R Z6737 u25 25) u89 89),(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3572,Z7492,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3823,Z7798,(R (R Z323 u3 3) u5 5)⟩,⟨Z1250,Z5357,Z1250,Z1250⟩,⟨Z2110,Z6022,Z2110,Z2110⟩,⟨Z2965,(R (R Z6985 u25 25) u89 89),Z2965,Z2965⟩⟩,⟨⟨Z565,Z4822,Z565,Z565⟩,⟨(R Z1515 u89 89),Z5525,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2253 48),(R Z6236 u75 75),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3139,Z7150,Z3139,Z3139⟩⟩,⟨⟨(R Z771 u75 75),Z5036,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1657 96),Z5680,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2388 112),(R (R Z6528 u25 25) u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3394,(R (R (R Z7345 u25 25) u75 75) u89 89),Z3394,Z3394⟩⟩,⟨⟨Z1039,Z5206,Z1039,Z1039⟩,⟨(R (R Z1920 u69 69) u97 97),Z5825,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2673,(R Z6774 u75 75),Z2673,Z2673⟩,⟨Z3620,(R (R Z7579 u25 25) u89 89),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3666,(R (R Z7695 u25 25) u89 89),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1137,Z5251,Z1137,Z1137⟩,⟨Z1969,(R Z5861 u127 127),Z1969,Z1969⟩,⟨Z2762,(R (R Z6830 u25 25) u89 89),Z2762,Z2762⟩⟩,⟨⟨Z377,Z3866,Z377,Z377⟩,⟨Z1359,Z5395,Z1359,Z1359⟩,⟨Z2169,Z6076,Z2169,Z2169⟩,⟨Z3009,(R Z7055 u75 75),Z3009,Z3009⟩⟩,⟨⟨Z634,(R Z4900 u127 127),Z634,Z634⟩,⟨(R u96 Z1557 96),Z5557,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2313,Z6312,Z2313,Z2313⟩,⟨Z3202,Z7193,Z3202,Z3202⟩⟩,⟨⟨Z920,Z5080,Z920,Z920⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5720,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2457 48),Z6600,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3467,Z7416,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z185,Z3735,(R (R Z7713 u25 25) u89 89),Z185⟩,⟨(R u55 (R u21 Z1163 21) 55),(R Z5291 u127 127),(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨(R u55 Z1997 55),Z5942,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R u55 Z2797 55),Z6861,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨(R u9 Z460 9),Z3885,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R (R Z1412 u75 75) u89 89),Z5429,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2192,Z6132,Z2192,Z2192⟩,⟨Z3054,Z7082,Z3054,Z3054⟩⟩,⟨⟨Z680,Z4932,Z680,Z680⟩,⟨(R u32 Z1582 32),Z5579,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2336,(R (R Z6408 u25 25) u89 89),Z2336,Z2336⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7246 u25 25) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z971,Z5132,Z971,Z971⟩,⟨Z1828,(R Z5760 u127 127),Z1828,Z1828⟩,⟨(R u112 Z2482 112),Z6680,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3517,Z7454,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3774,Z7761,(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1219 32),Z5320,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2047 48),Z5992,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u49 Z2901 49),(R Z6924 u75 75),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4777,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1451 96),Z5464,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2232,Z6182,Z2232,Z2232⟩,⟨Z3106,(R (R Z7126 u25 25) u89 89),Z3106,Z3106⟩⟩,⟨⟨Z737,Z4995,Z737,Z737⟩,⟨(R u96 Z1645 96),Z5643,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2360 48),(R (R Z6499 u25 25) u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3352,(R Z7310 u75 75),Z3352,Z3352⟩⟩,⟨⟨Z1018,(R Z5182 u127 127),Z1018,Z1018⟩,⟨(R Z1869 u104 104),(R Z5787 u127 127),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2647,Z6742,Z2647,Z2647⟩,⟨Z3591,(R (R Z7515 u25 25) u89 89),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u67 Z333 67),Z3828,Z7810,(R u67 Z333 67)⟩,⟨(R Z1328 u25 25),(R Z5362 u127 127),(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z6030,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R Z2971 u50 50),(R (R Z6990 u25 25) u89 89),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z591,(R Z4848 u127 127),Z591,Z591⟩,⟨Z1519,(R Z5531 u127 127),Z1519,Z1519⟩,⟨(R u48 Z2260 48),(R (R (R Z6252 u25 25) u75 75) u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R Z3154 u121 121) u127 127),Z7155,(R (R Z3154 u121 121) u127 127),(R (R Z3154 u121 121) u127 127)⟩⟩,⟨⟨Z777,(R Z5053 u127 127),Z777,Z777⟩,⟨(R (R Z1733 u33 33) u50 50),Z5685,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2403 48),Z6540,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3432,(R (R (R Z7350 u25 25) u75 75) u89 89),Z3432,Z3432⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5211,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1927,Z5833,Z1927,Z1927⟩,⟨(R Z2677 u114 114),Z6786,(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨Z3639,(R (R Z7583 u25 25) u89 89),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3675,(R (R Z7699 u25 25) u89 89),Z159⟩,⟨Z1141,Z5266,Z1141,Z1141⟩,⟨(R Z1974 u104 104),(R Z5865 u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2770,(R (R Z6834 u25 25) u89 89),Z2770,Z2770⟩⟩,⟨⟨Z382,Z3873,Z382,Z382⟩,⟨Z1377,Z5405,Z1377,Z1377⟩,⟨Z2176,Z6096,Z2176,Z2176⟩,⟨Z3018,(R Z7060 u75 75),Z3018,Z3018⟩⟩,⟨⟨Z654,Z4907,Z654,Z654⟩,⟨(R u96 Z1561 96),Z5562,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2318,Z6340,Z2318,Z2318⟩,⟨Z3207,Z7206,Z3207,Z3207⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5086,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1799,Z5733,Z1799,Z1799⟩,⟨(R u48 Z2463 48),Z6612,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3495,(R (R Z7435 u25 25) u89 89),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z247,Z3758,(R (R Z7718 u25 25) u89 89),Z247⟩,⟨(R Z1195 u85 85),Z5296,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2024 u104 104) u119 119),Z5958,(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),Z6868,(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩⟩,⟨⟨Z471,Z4742,Z471,Z471⟩,⟨(R u32 Z1420 32),Z5433,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2204,Z6140,Z2204,Z2204⟩,⟨Z3075,(R (R Z7096 u25 25) u89 89),Z3075,Z3075⟩⟩,⟨⟨Z697,Z4942,Z697,Z697⟩,⟨(R u96 Z1603 96),(R Z5583 u127 127),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2340,Z6418,Z2340,Z2340⟩,⟨Z3318,Z7265,Z3318,Z3318⟩⟩,⟨⟨(R u67 Z982 67),(R Z5147 u127 127),(R u67 Z982 67),(R u67 Z982 67)⟩,⟨Z1844,(R Z5767 u127 127),Z1844,Z1844⟩,⟨(R u113 Z2511 113),Z6710,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3524,Z7468,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3799,Z7768,(R Z299 u66 66)⟩,⟨(R u96 Z1235 96),Z5332,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2084,Z6000,Z2084,Z2084⟩,⟨Z2946,(R (R Z6948 u25 25) u89 89),Z2946,Z2946⟩⟩,⟨⟨(R u9 Z516 9),Z4793,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R u96 Z1458 96),(R Z5487 u127 127),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2239 u75 75),Z6196,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3112,Z7131,Z3112,Z3112⟩⟩,⟨⟨Z741,Z5007,Z741,Z741⟩,⟨(R u96 Z1649 96),Z5659,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2364 48),(R (R Z6506 u25 25) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3375,(R Z7322 u75 75),Z3375,Z3375⟩⟩,⟨⟨Z1027,(R Z5186 u127 127),Z1027,Z1027⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z5801 u127 127),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6755,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3596,(R (R Z7520 u25 25) u89 89),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u67 Z343 67),Z3832,Z7818,(R u67 Z343 67)⟩,⟨Z1347,Z5374,Z1347,Z1347⟩,⟨Z2146,Z6045,Z2146,Z2146⟩,⟨Z2991,Z7008,Z2991,Z2991⟩⟩,⟨⟨(R Z614 u75 75),Z4862,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u32 Z1523 32),Z5536,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2274 112),(R Z6264 u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3163,Z7161,Z3163,Z3163⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5059,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z5692 u127 127),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2407 48),Z6560,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3437,(R Z7365 u75 75),Z3437,Z3437⟩⟩,⟨⟨Z1095,(R Z5221 u127 127),Z1095,Z1095⟩,⟨Z1934,Z5839,Z1934,Z1934⟩,⟨(R u113 Z2713 113),Z6792,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3645,Z7588,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3708,(R (R Z7704 u25 25) u89 89),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1145 u85 85),Z5272,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1984,(R Z5871 u127 127),Z1984,Z1984⟩,⟨Z2780,Z6840,Z2780,Z2780⟩⟩,⟨⟨(R Z405 u104 104),Z3877,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1385,Z5409,Z1385,Z1385⟩,⟨Z2180,Z6114,Z2180,Z2180⟩,⟨Z3033,(R Z7066 u75 75),Z3033,Z3033⟩⟩,⟨⟨(R Z667 u73 73),Z4915,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1574 32),Z5566,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2328,Z6368,Z2328,Z2328⟩,⟨(R u55 Z3225 55),Z7226,(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5108,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u67 Z1809 67),Z5745,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u48 Z2471 48),Z6628,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3501,(R (R Z7439 u25 25) u89 89),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z267,Z3762,(R (R Z7724 u25 25) u89 89),Z267⟩,⟨(R Z1199 u119 119),Z5304,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R Z2028 u104 104) u119 119),(R Z5968 u75 75),(R (R Z2028 u104 104) u119 119),(R (R Z2028 u104 104) u119 119)⟩,⟨Z2853,Z6895,Z2853,Z2853⟩⟩,⟨⟨Z497,Z4752,Z497,Z497⟩,⟨(R u32 Z1430 32),Z5437,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2214,Z6150,Z2214,Z2214⟩,⟨Z3081,Z7100,Z3081,Z3081⟩⟩,⟨⟨Z706,Z4953,Z706,Z706⟩,⟨(R u32 Z1633 32),Z5603,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2344,Z6432,Z2344,Z2344⟩,⟨Z3328,(R (R (R Z7296 u25 25) u75 75) u89 89),Z3328,Z3328⟩⟩,⟨⟨Z992,Z5158,Z992,Z992⟩,⟨Z1852,Z5777,Z1852,Z1852⟩,⟨(R u113 Z2605 113),(R (R Z6720 u25 25) u89 89),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3533,Z7486,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z310,Z3816,Z7777,Z310⟩,⟨(R u96 Z1242 96),Z5337,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u9 Z2096 9),Z6008,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z2956,(R (R Z6960 u25 25) u89 89),Z2956,Z2956⟩⟩,⟨⟨(R u9 Z524 9),(R Z4812 u127 127),(R u9 Z524 9),(R u9 Z524 9)⟩,⟨Z1502,(R Z5508 u127 127),Z1502,Z1502⟩,⟨(R u48 Z2243 48),Z6212,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3121,Z7145,Z3121,Z3121⟩⟩,⟨⟨Z749,(R Z5028 u127 127),Z749,Z749⟩,⟨(R u96 Z1653 96),Z5669,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2378 112),(R (R Z6514 u25 25) u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3385,(R Z7330 u75 75),Z3385,Z3385⟩⟩,⟨⟨Z1031,Z5196,Z1031,Z1031⟩,⟨Z1900,(R Z5815 u127 127),Z1900,Z1900⟩,⟨Z2663,(R Z6766 u75 75),Z2663,Z2663⟩,⟨Z3616,Z7533,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z3854,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1351,Z5379,Z1351,Z1351⟩,⟨Z2158,(R (R Z6058 u25 25) u89 89),Z2158,Z2158⟩,⟨(R (R Z2996 u114 114) u121 121),Z7022,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R u9 Z619 9),(R Z4867 u127 127),(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1533 32),Z5540,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2281 112),(R Z6276 u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3179,(R Z7175 u75 75),Z3179,Z3179⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5064,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R Z5701 u127 127),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2411 48),Z6572,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3455,(R Z7383 u75 75),Z3455,Z3455⟩⟩,⟨⟨(R u21 Z1101 21),Z5228,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1955,Z5848,Z1955,Z1955⟩,⟨Z2748,Z6799,Z2748,Z2748⟩,⟨Z3653,Z7612,Z3653,Z3653⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3661,(R (R Z7691 u25 25) u89 89),(R u67 (R u65 Z118 65) 67)⟩,⟨Z1121,Z5242,Z1121,Z1121⟩,⟨Z1960,Z5858,Z1960,Z1960⟩,⟨(R (R Z2756 u50 50) u53 53),Z6811,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z365,Z3861,Z365,Z365⟩,⟨(R Z1356 u89 89),Z5391,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2166,Z6066,Z2166,Z2166⟩,⟨Z3002,Z7045,Z3002,Z3002⟩⟩,⟨⟨Z628,(R Z4888 u127 127),Z628,Z628⟩,⟨(R u96 Z1548 96),Z5549,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2300,(R (R Z6306 u25 25) u89 89),Z2300,Z2300⟩,⟨Z3192,Z7188,Z3192,Z3192⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z5072 u127 127),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5712,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2434 112),Z6584,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3463,Z7406,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3719,(R (R Z7710 u25 25) u89 89),(R u67 Z176 67)⟩,⟨(R u55 Z1155 55),Z5285,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u55 Z1993 55),Z5922,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R Z2786 u114 114),Z6856,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z3882,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5418,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2185,(R (R Z6127 u25 25) u89 89),Z2185,Z2185⟩,⟨(R (R Z3048 u121 121) u127 127),Z7079,(R (R Z3048 u121 121) u127 127),(R (R Z3048 u121 121) u127 127)⟩⟩,⟨⟨Z677,Z4929,Z677,Z677⟩,⟨(R u32 Z1579 32),Z5575,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2333,Z6392,Z2333,Z2333⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7242 u25 25) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u67 Z968 67),Z5122,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1821,Z5757,Z1821,Z1821⟩,⟨(R u112 Z2477 112),Z6664,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3510,Z7446,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z288,Z3769,(R (R Z7732 u25 25) u89 89),Z288⟩,⟨(R u32 Z1215 32),(R Z5311 u127 127),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2041 48),(R (R Z5987 u25 25) u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2892 u104 104),(R Z6917 u75 75),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4769,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1445 96),(R Z5442 u127 127),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2226,(R Z6170 u75 75),Z2226,Z2226⟩,⟨Z3103,(R (R Z7122 u25 25) u89 89),Z3103,Z3103⟩⟩,⟨⟨Z723,Z4973,Z723,Z723⟩,⟨(R u32 Z1642 32),Z5628,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2351 48),(R (R Z6496 u25 25) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3339,(R Z7304 u75 75),Z3339,Z3339⟩⟩,⟨⟨Z1015,(R Z5171 u127 127),Z1015,Z1015⟩,⟨(R Z1865 u104 104),Z5784,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2628,Z6738,Z2628,Z2628⟩,⟨Z3575,(R (R Z7512 u25 25) u89 89),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3824,Z7801,(R (R Z326 u3 3) u5 5)⟩,⟨Z1307,Z5359,Z1307,Z1307⟩,⟨(R (R Z2130 u97 97) u121 121),Z6024,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R Z2967 u50 50),(R (R Z6986 u25 25) u89 89),(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z567,Z4824,Z567,Z567⟩,⟨(R Z1516 u85 85),Z5526,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2254 48),(R Z6240 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3151,Z7151,Z3151,Z3151⟩⟩,⟨⟨(R Z773 u75 75),(R Z5041 u127 127),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1658 96),Z5681,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2389 112),(R (R Z6532 u25 25) u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3395,(R (R (R Z7346 u25 25) u75 75) u89 89),Z3395,Z3395⟩⟩,⟨⟨Z1040,(R Z5207 u127 127),Z1040,Z1040⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z5827 u127 127),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2674,(R Z6778 u75 75),Z2674,Z2674⟩,⟨Z3632,(R (R Z7580 u25 25) u89 89),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u75 75),Z3668,(R (R Z7696 u25 25) u89 89),(R (R u67 Z139 67) u75 75)⟩,⟨Z1138,Z5253,Z1138,Z1138⟩,⟨Z1970,(R Z5862 u127 127),Z1970,Z1970⟩,⟨Z2763,(R (R Z6831 u25 25) u89 89),Z2763,Z2763⟩⟩,⟨⟨Z378,Z3868,Z378,Z378⟩,⟨Z1360,(R Z5396 u127 127),Z1360,Z1360⟩,⟨Z2170,Z6080,Z2170,Z2170⟩,⟨Z3011,(R (R (R Z7057 u25 25) u75 75) u89 89),Z3011,Z3011⟩⟩,⟨⟨(R u9 Z637 9),(R Z4902 u127 127),(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1558 96),(R Z5558 u127 127),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2314,Z6316,Z2314,Z2314⟩,⟨Z3204,Z7196,Z3204,Z3204⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5081,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1796,(R Z5724 u127 127),Z1796,Z1796⟩,⟨(R u48 Z2458 48),Z6604,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3488,Z7421,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z186,Z3739,(R (R Z7715 u25 25) u89 89),Z186⟩,⟨(R u55 (R u21 Z1164 21) 55),Z5292,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨Z2014,Z5946,Z2014,Z2014⟩,⟨(R u55 Z2807 55),Z6863,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨(R u9 Z465 9),Z3886,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u32 Z1414 32),(R Z5430 u127 127),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2199,Z6134,Z2199,Z2199⟩,⟨Z3061,(R (R Z7084 u25 25) u89 89),Z3061,Z3061⟩⟩,⟨⟨Z692,Z4933,Z692,Z692⟩,⟨(R u96 Z1599 96),(R Z5580 u127 127),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2337,Z6412,Z2337,Z2337⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7247 u25 25) u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u67 Z972 67),(R Z5137 u127 127),(R u67 Z972 67),(R u67 Z972 67)⟩,⟨Z1834,Z5764,Z1834,Z1834⟩,⟨(R u112 Z2483 112),Z6684,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3519,Z7456,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3793,Z7762,(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1221 32),Z5328,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2048 48),Z5994,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u49 Z2904 49),(R Z6926 u75 75),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R Z511 u66 66),Z4779,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1452 96),(R Z5472 u127 127),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2236,Z6184,Z2236,Z2236⟩,⟨Z3108,(R (R Z7127 u25 25) u89 89),Z3108,Z3108⟩⟩,⟨⟨Z738,Z4998,Z738,Z738⟩,⟨(R u96 Z1646 96),(R Z5646 u127 127),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2361 48),(R (R Z6500 u25 25) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3357,(R Z7311 u75 75),Z3357,Z3357⟩⟩,⟨⟨Z1019,Z5183,Z1019,Z1019⟩,⟨(R Z1870 u104 104),(R Z5788 u127 127),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2648,Z6743,Z2648,Z2648⟩,⟨Z3593,(R (R Z7516 u25 25) u89 89),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z334,Z3829,Z7811,Z334⟩,⟨(R Z1329 u25 25),Z5368,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2136,Z6032,Z2136,Z2136⟩,⟨Z2984,(R (R Z6991 u25 25) u89 89),Z2984,Z2984⟩⟩,⟨⟨Z606,Z4854,Z606,Z606⟩,⟨(R u32 Z1520 32),Z5532,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2261 48),(R Z6257 u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3156 u121 121),Z7156,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5055 u127 127),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z5686 u127 127),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2404 48),Z6546,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3433,(R (R (R Z7351 u25 25) u75 75) u89 89),Z3433,Z3433⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5213,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1930,(R Z5834 u127 127),Z1930,Z1930⟩,⟨(R Z2678 u114 114),Z6787,(R Z2678 u114 114),(R Z2678 u114 114)⟩,⟨Z3641,(R (R Z7585 u25 25) u89 89),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3677,(R (R Z7700 u25 25) u89 89),Z160⟩,⟨(R Z1142 u85 85),(R Z5267 u127 127),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z1976 u104 104),(R Z5867 u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2774,(R (R Z6836 u25 25) u89 89),Z2774,Z2774⟩⟩,⟨⟨(R Z401 u104 104),Z3874,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1378,Z5406,Z1378,Z1378⟩,⟨Z2177,Z6102,Z2177,Z2177⟩,⟨(R Z3020 u51 51),(R Z7061 u75 75),(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨Z660,Z4909,Z660,Z660⟩,⟨Z1570,Z5563,Z1570,Z1570⟩,⟨Z2319,Z6341,Z2319,Z2319⟩,⟨Z3208,(R (R Z7216 u25 25) u89 89),Z3208,Z3208⟩⟩,⟨⟨Z936,(R Z5087 u127 127),Z936,Z936⟩,⟨(R u67 Z1800 67),(R Z5742 u127 127),(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u48 Z2465 48),Z6620,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3496,(R (R Z7436 u25 25) u89 89),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z261,Z3759,(R (R Z7720 u25 25) u89 89),Z261⟩,⟨(R (R Z1196 u85 85) u119 119),(R Z5297 u127 127),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R Z2025 u104 104),Z5960,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2840,(R (R Z6890 u25 25) u89 89),Z2840,Z2840⟩⟩,⟨⟨Z472,Z4743,Z472,Z472⟩,⟨(R u32 Z1424 32),Z5434,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2205,Z6142,Z2205,Z2205⟩,⟨Z3077,Z7097,Z3077,Z3077⟩⟩,⟨⟨Z702,Z4946,Z702,Z702⟩,⟨(R u96 Z1604 96),(R Z5585 u127 127),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2341,Z6420,Z2341,Z2341⟩,⟨Z3320,Z7282,Z3320,Z3320⟩⟩,⟨⟨(R Z984 u81 81),Z5149,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1846,(R Z5773 u127 127),Z1846,Z1846⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),Z6712,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121)⟩,⟨Z3525,Z7469,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z300,Z3800,Z7770,Z300⟩,⟨(R u96 Z1236 96),Z5333,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2089,Z6002,Z2089,Z2089⟩,⟨Z2947,Z6950,Z2947,Z2947⟩⟩,⟨⟨Z518,(R Z4798 u127 127),Z518,Z518⟩,⟨Z1466,(R Z5502 u127 127),Z1466,Z1466⟩,⟨(R Z2240 u75 75),Z6200,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3115,Z7132,Z3115,Z3115⟩⟩,⟨⟨Z743,Z5014,Z743,Z743⟩,⟨(R u96 Z1650 96),(R Z5662 u127 127),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2375 112),(R (R Z6508 u25 25) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3378,(R Z7323 u75 75),Z3378,Z3378⟩⟩,⟨⟨Z1028,(R Z5189 u127 127),Z1028,Z1028⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z5810 u127 127),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2659,Z6756,Z2659,Z2659⟩,⟨Z3613,(R (R Z7521 u25 25) u89 89),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u67 Z344 67),Z3842,Z7824,(R u67 Z344 67)⟩,⟨Z1348,Z5376,Z1348,Z1348⟩,⟨Z2150,Z6050,Z2150,Z2150⟩,⟨(R (R Z2993 u114 114) u121 121),Z7011,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨(R Z616 u75 75),Z4863,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1530 32),Z5537,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2275 112),(R Z6266 u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3165,Z7162,Z3165,Z3165⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5060,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1749,Z5694,Z1749,Z1749⟩,⟨(R u48 Z2408 48),Z6564,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3451,(R Z7370 u75 75),Z3451,Z3451⟩⟩,⟨⟨(R u21 Z1096 21),Z5224,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1943,Z5841,Z1943,Z1943⟩,⟨(R u113 Z2724 113),(R (R Z6795 u25 25) u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3649,Z7597,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z3710,(R (R Z7705 u25 25) u89 89),(R u67 Z172 67)⟩,⟨(R Z1146 u85 85),Z5275,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1988,(R Z5872 u127 127),Z1988,Z1988⟩,⟨(R Z2781 u114 114),Z6848,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z3878,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨Z1395,Z5413,Z1395,Z1395⟩,⟨Z2181,Z6118,Z2181,Z2181⟩,⟨Z3035,(R (R Z7071 u25 25) u89 89),Z3035,Z3035⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4916,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1575 32),Z5570,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2329,Z6370,Z2329,Z2329⟩,⟨(R u55 Z3228 55),(R (R Z7238 u25 25) u89 89),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5109,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1812 u97 97),(R Z5746 u127 127),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2472 112),Z6630,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3503,(R (R Z7441 u25 25) u89 89),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3763,(R (R Z7725 u25 25) u89 89),(R (R Z268 u2 2) u5 5)⟩,⟨(R (R Z1200 u85 85) u119 119),Z5305,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u48 Z2032 48),Z5970,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2866,Z6896,Z2866,Z2866⟩⟩,⟨⟨Z498,Z4754,Z498,Z498⟩,⟨(R u32 Z1431 32),Z5438,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2215,Z6152,Z2215,Z2215⟩,⟨Z3086,(R (R Z7118 u25 25) u89 89),Z3086,Z3086⟩⟩,⟨⟨Z707,Z4957,Z707,Z707⟩,⟨(R u32 Z1634 32),Z5608,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2345,Z6440,Z2345,Z2345⟩,⟨Z3331,(R Z7298 u75 75),Z3331,Z3331⟩⟩,⟨⟨Z993,Z5160,Z993,Z993⟩,⟨Z1854,Z5779,Z1854,Z1854⟩,⟨(R u113 Z2615 113),Z6723,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3564,Z7487,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z320,Z3817,Z7779,Z320⟩,⟨(R u96 Z1244 96),Z5338,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u9 Z2099 9),Z6010,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z2958,(R (R Z6982 u25 25) u89 89),Z2958,Z2958⟩⟩,⟨⟨(R u9 Z525 9),Z4816,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨Z1508,Z5513,Z1508,Z1508⟩,⟨(R u48 Z2247 48),Z6216,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3124,Z7146,Z3124,Z3124⟩⟩,⟨⟨Z764,Z5030,Z764,Z764⟩,⟨(R u96 Z1654 96),Z5670,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2385 112),(R (R Z6516 u25 25) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3388,(R Z7331 u75 75),Z3388,Z3388⟩⟩,⟨⟨Z1036,Z5198,Z1036,Z1036⟩,⟨Z1905,(R Z5816 u127 127),Z1905,Z1905⟩,⟨Z2664,(R (R (R Z6768 u25 25) u75 75) u89 89),Z2664,Z2664⟩,⟨Z3617,Z7534,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z353,Z3855,Z353,Z353⟩,⟨Z1352,Z5380,Z1352,Z1352⟩,⟨Z2159,(R (R Z6059 u25 25) u89 89),Z2159,Z2159⟩,⟨(R (R Z2997 u114 114) u121 121),Z7038,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z621,(R Z4875 u127 127),Z621,Z621⟩,⟨(R u32 Z1534 32),(R Z5541 u127 127),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2285 112),(R Z6284 u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3181,(R (R (R Z7177 u25 25) u75 75) u89 89),Z3181,Z3181⟩⟩,⟨⟨Z883,Z5065,Z883,Z883⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5702,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2428 112),Z6576,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3456,(R (R Z7400 u25 25) u89 89),Z3456,Z3456⟩⟩,⟨⟨(R u21 Z1102 21),Z5230,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1956,(R Z5849 u127 127),Z1956,Z1956⟩,⟨Z2749,Z6800,Z2749,Z2749⟩,⟨Z3654,Z7616,Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3663,(R (R Z7692 u25 25) u89 89),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1133,(R Z5246 u127 127),Z1133,Z1133⟩,⟨Z1967,(R Z5859 u127 127),Z1967,Z1967⟩,⟨(R (R Z2757 u50 50) u53 53),Z6816,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z366,Z3862,Z366,Z366⟩,⟨(R Z1357 u89 89),Z5393,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2167,Z6068,Z2167,Z2167⟩,⟨Z3005,(R Z7053 u75 75),Z3005,Z3005⟩⟩,⟨⟨(R u9 Z630 9),Z4892,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1549 96),(R Z5550 u127 127),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2306,(R (R Z6307 u25 25) u89 89),Z2306,Z2306⟩,⟨Z3193,Z7189,Z3193,Z3193⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5076,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5713,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2436 112),Z6592,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3464,Z7409,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3724,(R (R Z7711 u25 25) u89 89),(R u67 Z177 67)⟩,⟨(R u21 Z1160 21),Z5287,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u55 Z1994 55),Z5930,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R u55 Z2795 55),Z6857,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z3883,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R (R Z1410 u75 75) u89 89),Z5423,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2188,(R (R Z6128 u25 25) u89 89),Z2188,Z2188⟩,⟨(R (R Z3051 u121 121) u127 127),Z7080,(R (R Z3051 u121 121) u127 127),(R (R Z3051 u121 121) u127 127)⟩⟩,⟨⟨Z678,Z4930,Z678,Z678⟩,⟨(R u32 Z1580 32),(R Z5576 u127 127),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2334,Z6396,Z2334,Z2334⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7243 u25 25) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z969,Z5128,Z969,Z969⟩,⟨Z1822,Z5758,Z1822,Z1822⟩,⟨(R u112 Z2479 112),Z6668,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3512,Z7447,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z289,Z3771,Z7757,Z289⟩,⟨(R u32 Z1216 32),(R Z5312 u127 127),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2044 48),(R (R Z5988 u25 25) u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u49 Z2895 49),(R (R (R Z6921 u25 25) u75 75) u89 89),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z508 u73 73),Z4774,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1446 96),(R Z5453 u127 127),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2227,Z6174,Z2227,Z2227⟩,⟨Z3104,(R (R Z7123 u25 25) u89 89),Z3104,Z3104⟩⟩,⟨⟨Z724,Z4975,Z724,Z724⟩,⟨(R u96 Z1643 96),(R Z5631 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2352 48),(R (R Z6497 u25 25) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3341,(R Z7306 u75 75),Z3341,Z3341⟩⟩,⟨⟨Z1016,Z5172,Z1016,Z1016⟩,⟨(R Z1866 u104 104),(R Z5785 u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2645,Z6739,Z2645,Z2645⟩,⟨Z3579,(R (R Z7513 u25 25) u89 89),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u67 Z331 67),Z3825,Z7802,(R u67 Z331 67)⟩,⟨Z1325,Z5360,Z1325,Z1325⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6026,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R Z2968 u50 50),(R (R Z6987 u25 25) u89 89),(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z588,(R Z4837 u127 127),Z588,Z588⟩,⟨(R (R Z1517 u85 85) u89 89),Z5529,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2255 48),(R Z6244 u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3152 u121 121) u127 127),Z7152,(R (R Z3152 u121 121) u127 127),(R (R Z3152 u121 121) u127 127)⟩⟩,⟨⟨Z774,Z5043,Z774,Z774⟩,⟨Z1712,Z5683,Z1712,Z1712⟩,⟨Z2401,Z6534,Z2401,Z2401⟩,⟨Z3397,(R (R (R Z7347 u25 25) u75 75) u89 89),Z3397,Z3397⟩⟩,⟨⟨Z1041,Z5208,Z1041,Z1041⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z5831 u127 127),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R Z2675 u114 114),(R (R Z6782 u25 25) u89 89),(R Z2675 u114 114),(R Z2675 u114 114)⟩,⟨Z3633,(R (R Z7581 u25 25) u89 89),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3670,(R (R Z7697 u25 25) u89 89),Z141⟩,⟨Z1139,(R Z5257 u127 127),Z1139,Z1139⟩,⟨(R Z1971 u104 104),Z5863,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2764,(R (R Z6832 u25 25) u89 89),Z2764,Z2764⟩⟩,⟨⟨Z379,Z3869,Z379,Z379⟩,⟨Z1368,(R Z5402 u127 127),Z1368,Z1368⟩,⟨Z2171,Z6084,Z2171,Z2171⟩,⟨Z3012,(R Z7058 u75 75),Z3012,Z3012⟩⟩,⟨⟨Z647,(R Z4903 u127 127),Z647,Z647⟩,⟨(R u96 Z1559 96),Z5559,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2315,Z6326,Z2315,Z2315⟩,⟨Z3205,Z7199,Z3205,Z3205⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5082,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1797,Z5728,Z1797,Z1797⟩,⟨(R u48 Z2461 48),Z6606,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3489,Z7422,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z187,Z3741,(R (R Z7716 u25 25) u89 89),Z187⟩,⟨(R u55 Z1167 55),Z5293,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2016,Z5954,Z2016,Z2016⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),Z6864,(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩⟩,⟨⟨(R u9 Z466 9),Z4734,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u32 Z1418 32),Z5431,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2201,Z6136,Z2201,Z2201⟩,⟨Z3073,Z7086,Z3073,Z3073⟩⟩,⟨⟨Z694,Z4935,Z694,Z694⟩,⟨(R u96 Z1600 96),Z5581,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2338,Z6414,Z2338,Z2338⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7255,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u67 Z979 67),Z5143,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨Z1839,Z5765,Z1839,Z1839⟩,⟨(R u112 (R Z2487 u104 104) 112),Z6704,(R u112 (R Z2487 u104 104) 112),(R u112 (R Z2487 u104 104) 112)⟩,⟨Z3521,Z7458,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3794,Z7766,(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1229 96),Z5329,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2050 48),Z5996,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u49 Z2907 49),(R Z6927 u75 75),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u9 Z513 9),(R Z4783 u127 127),(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u96 Z1456 96),(R Z5480 u127 127),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2237 u75 75),(R (R Z6190 u25 25) u89 89),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3109,Z7128,Z3109,Z3109⟩⟩,⟨⟨Z739,Z5000,Z739,Z739⟩,⟨(R u96 Z1647 96),(R Z5649 u127 127),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2362 48),(R (R Z6502 u25 25) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3359,(R Z7313 u75 75),Z3359,Z3359⟩⟩,⟨⟨Z1024,Z5184,Z1024,Z1024⟩,⟨Z1871,Z5792,Z1871,Z1871⟩,⟨(R (R Z2649 u50 50) u51 51),Z6749,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3594,(R (R Z7517 u25 25) u89 89),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z335,Z3830,Z7815,Z335⟩,⟨(R Z1330 u25 25),(R Z5372 u127 127),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2144,Z6036,Z2144,Z2144⟩,⟨Z2985,Z7001,Z2985,Z2985⟩⟩,⟨⟨Z607,Z4860,Z607,Z607⟩,⟨(R u32 Z1521 32),Z5533,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2269 112),(R Z6260 u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3157 u121 121) u127 127),Z7157,(R (R Z3157 u121 121) u127 127),(R (R Z3157 u121 121) u127 127)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z5056 u127 127),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5687,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2405 48),Z6548,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3434,(R (R (R Z7352 u25 25) u75 75) u89 89),Z3434,Z3434⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5214,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1931,(R Z5836 u127 127),Z1931,Z1931⟩,⟨(R Z2680 u114 114),Z6790,(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3642,(R (R Z7586 u25 25) u89 89),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3703,(R (R Z7702 u25 25) u89 89),Z161⟩,⟨(R Z1143 u85 85),Z5269,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1977,Z5869,Z1977,Z1977⟩,⟨Z2775,(R (R Z6837 u25 25) u89 89),Z2775,Z2775⟩⟩,⟨⟨(R Z403 u104 104),Z3875,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1380,(R Z5407 u127 127),Z1380,Z1380⟩,⟨Z2178,(R Z6106 u75 75),Z2178,Z2178⟩,⟨(R Z3023 u51 51),(R Z7062 u75 75),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4912,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1572,Z5564,Z1572,Z1572⟩,⟨Z2326,Z6343,Z2326,Z2326⟩,⟨Z3210,Z7218,Z3210,Z3210⟩⟩,⟨⟨Z941,Z5089,Z941,Z941⟩,⟨(R u67 Z1801 67),Z5743,(R u67 Z1801 67),(R u67 Z1801 67)⟩,⟨(R u48 Z2467 48),Z6622,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3498,(R (R Z7437 u25 25) u89 89),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z262,Z3760,(R (R Z7721 u25 25) u89 89),Z262⟩,⟨(R (R Z1197 u85 85) u119 119),Z5298,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R (R Z2026 u104 104) u119 119),Z5964,(R (R Z2026 u104 104) u119 119),(R (R Z2026 u104 104) u119 119)⟩,⟨(R u55 Z2841 55),Z6892,(R u55 Z2841 55),(R u55 Z2841 55)⟩⟩,⟨⟨Z475,Z4744,Z475,Z475⟩,⟨(R u32 Z1425 32),Z5435,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2208,Z6146,Z2208,Z2208⟩,⟨Z3078,Z7098,Z3078,Z3078⟩⟩,⟨⟨Z703,Z4950,Z703,Z703⟩,⟨(R u96 Z1606 96),(R Z5586 u127 127),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2342,Z6424,Z2342,Z2342⟩,⟨Z3322,(R Z7293 u75 75),Z3322,Z3322⟩⟩,⟨⟨Z989,Z5151,Z989,Z989⟩,⟨Z1847,Z5775,Z1847,Z1847⟩,⟨(R u113 Z2603 113),Z6713,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3528,Z7478,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z308,Z3810,Z7773,Z308⟩,⟨(R u96 Z1238 96),Z5334,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u9 Z2090 9),Z6004,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z2950,Z6951,Z2950,Z2950⟩⟩,⟨⟨Z519,Z4799,Z519,Z519⟩,⟨(R u21 Z1486 21),(R Z5505 u127 127),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R Z2241 u75 75),Z6204,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3117,Z7138,Z3117,Z3117⟩⟩,⟨⟨Z747,(R Z5020 u127 127),Z747,Z747⟩,⟨(R u96 Z1651 96),Z5666,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2376 112),(R (R Z6510 u25 25) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3380,(R Z7325 u75 75),Z3380,Z3380⟩⟩,⟨⟨Z1029,(R Z5191 u127 127),Z1029,Z1029⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5812,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2660,Z6762,Z2660,Z2660⟩,⟨Z3614,Z7522,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u67 Z345 67),Z3847,Z7826,(R u67 Z345 67)⟩,⟨Z1349,Z5377,Z1349,Z1349⟩,⟨Z2153,Z6052,Z2153,Z2153⟩,⟨(R (R Z2994 u114 114) u121 121),Z7017,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z617,Z4864,Z617,Z617⟩,⟨(R u32 Z1531 32),Z5538,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2279 112),(R Z6270 u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3176,Z7166,Z3176,Z3176⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5061,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1759 u97 97) u114 114),Z5696,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2409 48),Z6568,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3452,(R Z7372 u75 75),Z3452,Z3452⟩⟩,⟨⟨(R u21 Z1099 21),Z5225,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1945,(R Z5842 u127 127),Z1945,Z1945⟩,⟨(R (R Z2731 u85 85) u119 119),Z6796,(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,⟨Z3651,Z7598,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z3713,(R (R Z7706 u25 25) u89 89),(R u67 Z173 67)⟩,⟨Z1147,(R Z5276 u127 127),Z1147,Z1147⟩,⟨(R u55 Z1989 55),Z5879,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R Z2782 u114 114),Z6849,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z3879,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1404,(R Z5414 u127 127),Z1404,Z1404⟩,⟨Z2182,Z6120,Z2182,Z2182⟩,⟨Z3045,Z7073,Z3045,Z3045⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z4920 u127 127),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1576 32),(R Z5571 u127 127),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2330,Z6372,Z2330,Z2330⟩,⟨(R u55 Z3229 55),(R (R Z7239 u25 25) u89 89),(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5113,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1818,Z5748,Z1818,Z1818⟩,⟨(R u112 Z2473 112),Z6644,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3505,(R (R Z7442 u25 25) u89 89),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3764,(R (R Z7726 u25 25) u89 89),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1206 32),(R Z5306 u127 127),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2035 48),Z5980,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2887 u104 104) u119 119),Z6900,(R (R Z2887 u104 104) u119 119),(R (R Z2887 u104 104) u119 119)⟩⟩,⟨⟨Z501,Z4760,Z501,Z501⟩,⟨(R u32 Z1432 32),Z5439,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2217,Z6160,Z2217,Z2217⟩,⟨Z3087,(R (R Z7119 u25 25) u89 89),Z3087,Z3087⟩⟩,⟨⟨Z715,Z4959,Z715,Z715⟩,⟨(R u32 Z1636 32),(R Z5616 u127 127),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2348,Z6444,Z2348,Z2348⟩,⟨Z3333,(R Z7300 u75 75),Z3333,Z3333⟩⟩,⟨⟨Z999,(R Z5164 u127 127),Z999,Z999⟩,⟨Z1858,Z5781,Z1858,Z1858⟩,⟨(R u113 Z2616 113),Z6724,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3566,(R (R Z7490 u25 25) u89 89),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3820,Z7781,(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1245 96),(R Z5339 u127 127),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u9 Z2102 9),Z6012,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z2959,(R (R Z6983 u25 25) u89 89),Z2959,Z2959⟩⟩,⟨⟨(R u9 Z528 9),Z4818,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z5520 u127 127),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2248 48),Z6224,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3127 u53 53),Z7147,(R Z3127 u53 53),(R Z3127 u53 53)⟩⟩,⟨⟨Z765,Z5032,Z765,Z765⟩,⟨(R u96 Z1655 96),(R Z5671 u127 127),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2386 112),(R (R Z6522 u25 25) u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3390,(R (R (R Z7343 u25 25) u75 75) u89 89),Z3390,Z3390⟩⟩,⟨⟨Z1037,Z5202,Z1037,Z1037⟩,⟨(R Z1918 u97 97),Z5817,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2671,(R Z6770 u75 75),Z2671,Z2671⟩,⟨Z3618,Z7547,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z354,Z3858,Z354,Z354⟩,⟨Z1353,(R Z5381 u127 127),Z1353,Z1353⟩,⟨Z2162,(R (R Z6060 u25 25) u89 89),Z2162,Z2162⟩,⟨(R Z2998 u114 114),Z7040,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z622,Z4876,Z622,Z622⟩,⟨(R u32 Z1535 32),Z5543,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2286 112),(R Z6288 u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3182,(R Z7179 u75 75),Z3182,Z3182⟩⟩,⟨⟨Z894,Z5066,Z894,Z894⟩,⟨Z1765,(R Z5704 u127 127),Z1765,Z1765⟩,⟨(R u112 Z2429 112),Z6578,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3458,Z7401,Z3458,Z3458⟩⟩,⟨⟨(R u21 Z1104 21),Z5231,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1957,(R Z5851 u127 127),Z1957,Z1957⟩,⟨Z2750,(R (R Z6807 u25 25) u89 89),Z2750,Z2750⟩,⟨Z3656,(R (R Z7688 u25 25) u89 89),Z3656,Z3656⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37659 ok37659)
