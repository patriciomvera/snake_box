import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s38734 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3391829) (lf 1107994367903711252) (lf 2113540)) (node (lf 100617059360903) (lf 9371864802941729341456) (lf 100617059360903) (lf 100617059360903)) (node (lf 1646791) (lf 8043618184630142189620) (lf 1646791) (lf 1646791)) (node (lf 892965) (lf 7748272096877392019464) (lf 892965) (lf 892965))) (node (node (lf 112710479093899) (lf 900809545336029200) (lf 135247849947158) (lf 112710479093899)) (node (lf 3288719405) (lf 9297942723055982067736) (lf 3288719405) (lf 3288719405)) (node (lf 5436465225) (lf 1157516372826439688) (lf 5436465225) (lf 5436465225)) (node (lf 1135043461982617780) (lf 891787501197901832) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 10182836931263069331460) (lf 837764099630121004) (lf 7453376408669798318116) (lf 10182836931263069331460)) (node (lf 1515577) (lf 9371657643955939688476) (lf 1515577) (lf 1515577)) (node (lf 122609976631495) (lf 10805411860) (lf 122609976631495) (lf 122609976631495)) (node (lf 2105593) (lf 7453376395475658784780) (lf 2105593) (lf 2105593))) (node (node (lf 990879889489084556) (lf 963886879429279828) (lf 135248118464562) (lf 990879889489084556)) (node (lf 4228309023) (lf 8043618172535514284062) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 90170759004196) (lf 6241820701) (lf 6241820701)) (node (lf 3309861) (lf 891790798793261070) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355786375) (lf 3539297) (lf 738675003700232214) (lf 13355786375)) (node (lf 92919941079177) (lf 9371648634557661675544) (lf 92919941079177) (lf 92919941079177)) (node (lf 181425459003467) (lf 8043681238323460374586) (lf 181425459003467) (lf 181425459003467)) (node (lf 62129722466349) (lf 738665108095549448) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1216014783430656015) (lf 954852741401444376) (lf 7453232287984164061210) (lf 1216014783430656015)) (node (lf 11879653521) (lf 7896026202248525037592) (lf 11879653521) (lf 11879653521)) (node (lf 16174948553) (lf 88520081457164) (lf 16174948553) (lf 16174948553)) (node (lf 1144050111280234678) (lf 639588121087950860) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 48929945346057) (lf 981880387217866798) (lf 1107975676206350372) (lf 48929945346057)) (node (lf 12416622745) (lf 7379535384781250838556) (lf 12416622745) (lf 12416622745)) (node (lf 5973385241) (lf 141300532297750) (lf 5973385241) (lf 5973385241)) (node (lf 3514795) (lf 945833992576466958) (lf 3514795) (lf 3514795))) (node (node (lf 86441664369572614550765582) (lf 5756068777307456864272) (lf 1098989367538319434) (lf 86441664369572614550765582)) (node (lf 516157) (lf 9298239963929923944478) (lf 516157) (lf 516157)) (node (lf 6376087631) (lf 115459526115378) (lf 6376087631) (lf 6376087631)) (node (lf 3391789) (lf 1107963581846962190) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9740061028098951421956) (lf 3424633) (lf 1098968476816801814) (lf 9740061028098951421956)) (node (lf 19998916654) (lf 9371657641756916432920) (lf 19998916654) (lf 19998916654)) (node (lf 14027432139) (lf 9372081006510169096264) (lf 14027432139) (lf 14027432139)) (node (lf 139654084772014) (lf 693629116653715464) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 7600842271574581174410) (lf 963859940924637212) (lf 9002902905366661087258) (lf 7600842271574581174410)) (node (lf 93089501971846011145191444) (lf 8855337958876459368472) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1089990970819895442) (lf 141296773791758) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 69827243499579) (lf 891789696731103244) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1270046982769180699) (lf 837769597188259894) (lf 7748542329347709157414) (lf 1270046982769180699)) (node (lf 12752224443) (lf 8855419025868775440412) (lf 12752224443) (lf 12752224443)) (node (lf 67626206978131) (lf 747686059164614682) (lf 67626206978131) (lf 67626206978131)) (node (lf 3522833) (lf 6125012664882062114830) (lf 3522833) (lf 3522833))) (node (node (lf 1319065) (lf 7895909104260166680592) (lf 1319065) (lf 1319065)) (node (lf 1515681) (lf 9297942734051098345516) (lf 1515681) (lf 1515681)) (node (lf 17114587343) (lf 108862456676422) (lf 17114587343) (lf 17114587343)) (node (lf 3375425) (lf 84669643309076) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9597722763) (lf 3506557) (lf 135247849472022) (lf 9597722763)) (node (lf 846773498580074636) (lf 6420241640352802766872) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448519) (lf 9372081016405773746266) (lf 14027448519) (lf 14027448519)) (node (lf 8389599349) (lf 7748380183268449107976) (lf 8389599349) (lf 8389599349))) (node (node (lf 114908697059469) (lf 810740302842593320) (lf 1107970178916728858) (lf 114908697059469)) (node (lf 34638307680295) (lf 9372026936926361485336) (lf 34638307680295) (lf 34638307680295)) (node (lf 48934106587207) (lf 141297579147284) (lf 48934106587207) (lf 48934106587207)) (node (lf 2089087) (lf 9002749775282748817420) (lf 2089087) (lf 2089087))) (node (node (lf 6862900449933387776138) (lf 981886984287633466) (lf 1107994367903711282) (lf 6862900449933387776138)) (node (lf 12685107381) (lf 6862972508620426952734) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066907) (lf 84671053381658) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195163) (lf 747675606824828942) (lf 3195163) (lf 3195163))) (node (node (lf 99517413531813) (lf 7600833256674315042832) (lf 99517413531813) (lf 99517413531813)) (node (lf 179226167279687) (lf 9150548925446248644652) (lf 179226167279687) (lf 179226167279687)) (node (lf 1826977) (lf 135250735743094) (lf 1826977) (lf 1826977)) (node (lf 3195211) (lf 945847186716147732) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 1098989367538040852) (lf 1204363)) (node (lf 819750800901554310) (lf 6198808653873847435288) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14564270279) (lf 9372080995515052818484) (lf 14564270279) (lf 14564270279)) (node (lf 16174882985) (lf 74768267247624) (lf 16174882985) (lf 16174882985))) (node (node (lf 112711552868493) (lf 981874338628845584) (lf 135248118464534) (lf 112711552868493)) (node (lf 3288702993) (lf 7379508360984463310872) (lf 3288702993) (lf 3288702993)) (node (lf 7583965261) (lf 909815644542287880) (lf 7583965261) (lf 7583965261)) (node (lf 66528440148023) (lf 945830695786921992) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 30238650343447) (lf 954857689941966892) (lf 9076689887159191650340) (lf 30238650343447)) (node (lf 8120639543) (lf 6862963500321660567580) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061571270) (lf 135250735710228) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3219847) (lf 9076689873965052117004) (lf 3219847) (lf 3219847))) (node (node (lf 1302559) (lf 981902377450422358) (lf 9076707920249398837318) (lf 1302559)) (node (lf 8523341855) (lf 9371783745845017919518) (lf 8523341855) (lf 8523341855)) (node (lf 14832853205) (lf 891803996489564198) (lf 14832853205) (lf 14832853205)) (node (lf 3309863) (lf 7748542316153569624078) (lf 3309863) (lf 3309863)))) (node (node (node (lf 891803995215036551) (lf 3285391) (lf 909811792090447894) (lf 891803995215036551)) (node (lf 11342766217) (lf 6641539518842936737816) (lf 11342766217) (lf 11342766217)) (node (lf 129207314784459) (lf 8043708259921224646714) (lf 129207314784459) (lf 129207314784459)) (node (lf 68726792233005) (lf 909801896485765128) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 96217938927759) (lf 1116982327987077144) (lf 9076545766473557393434) (lf 96217938927759)) (node (lf 1378133375436881971) (lf 9371765728147973521432) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 50033618231379) (lf 1157515273583230988) (lf 50033618231379) (lf 50033618231379)) (node (lf 13872528070710125068344) (lf 747674506507747340) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 84628054252200188107210760) (lf 819754099167117364) (lf 1107975676474867748) (lf 84628054252200188107210760)) (node (lf 16711622809) (lf 7896044218846057807900) (lf 16711622809) (lf 16711622809)) (node (lf 14564384981) (lf 141301337702422) (lf 14564384981) (lf 14564384981)) (node (lf 3211529) (lf 78073513017358) (lf 3211529) (lf 3211529))) (node (node (lf 855771900802187406) (lf 7600743184681767469072) (lf 1107996567195795530) (lf 855771900802187406)) (node (lf 466993) (lf 7379508369780556333096) (lf 466993) (lf 466993)) (node (lf 8523604055) (lf 8187691041) (lf 8523604055) (lf 8523604055)) (node (lf 3522863) (lf 111055640641556) (lf 3522863) (lf 3522863)))) (node (node (node (lf 92918464454791) (lf 3539321) (lf 891803990382395414) (lf 92918464454791)) (node (lf 3020201997) (lf 6715371531134182948888) (lf 3020201997) (lf 3020201997)) (node (lf 121509793849485) (lf 9372081008709192351820) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974385) (lf 6125057697579801018376) (lf 1974385) (lf 1974385))) (node (node (lf 9346855575561) (lf 756694358199435294) (lf 909811794372542490) (lf 9346855575561)) (node (lf 134702859460773) (lf 7600977376260437671960) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327135158293) (lf 693632416597884942) (lf 64327135158293) (lf 64327135158293)) (node (lf 2072701) (lf 1107962482066112524) (lf 2072701) (lf 2072701))) (node (node (lf 87421711769739) (lf 954863187500105782) (lf 9076743931454231822374) (lf 87421711769739)) (node (lf 12752216218) (lf 9372026939125384740892) (lf 12752216218) (lf 12752216218)) (node (lf 67626341195859) (lf 891801247240732698) (lf 67626341195859) (lf 67626341195859)) (node (lf 3162391) (lf 7748326143371455447054) (lf 3162391) (lf 3162391))) (node (node (lf 1351717) (lf 6346391609265000529936) (lf 1351717) (lf 1351717)) (node (lf 2105505) (lf 9371765739143089799212) (lf 2105505) (lf 2105505)) (node (lf 778333) (lf 1157560357721391178) (lf 778333) (lf 778333)) (node (lf 3506497) (lf 747687700647411732) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13624270987) (lf 3441023) (lf 1098987168514752534) (lf 13624270987)) (node (lf 4228243495) (lf 7895981166252251250712) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 88520082333708) (lf 13893198023) (lf 13893198023)) (node (lf 8389566549) (lf 747672313121783816) (lf 8389566549) (lf 8389566549))) (node (node (lf 7674638256168252850312) (lf 918826693899681832) (lf 7748380198661611896868) (lf 7674638256168252850312)) (node (lf 34638307581975) (lf 6346391615862070296604) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426781003847) (lf 91270269943828) (lf 65426781003847) (lf 65426781003847)) (node (lf 14093889002893308837950) (lf 7305658327697637818380) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 8043618171440365453450) (lf 1144016570873266234) (lf 1098989367538040882) (lf 8043618171440365453450)) (node (lf 12685058221) (lf 6715425577628246376478) (lf 12685058221) (lf 12685058221)) (node (lf 8191345281055680184474) (lf 891802896977936420) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3375389) (lf 747675610717143054) (lf 3375389) (lf 3375389))) (node (node (lf 98967322140834) (lf 9297933711458680799248) (lf 98967322140834) (lf 98967322140834)) (node (lf 118210990497927) (lf 9372026947921477763116) (lf 118210990497927) (lf 118210990497927)) (node (lf 1810593) (lf 6124949611188743929864) (lf 1810593) (lf 1810593)) (node (lf 3342667) (lf 91267652698132) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 872488965) (lf 3539291) (lf 1098993765584617492) (lf 872488965)) (node (lf 22542605918217) (lf 6715317487938654404632) (lf 22542605918217) (lf 22542605918217)) (node (lf 1777865) (lf 9371864823832450269238) (lf 1777865) (lf 1777865)) (node (lf 16107765928) (lf 74770146295816) (lf 16107765928) (lf 16107765928))) (node (node (lf 918828891648401546) (lf 756694357796782104) (lf 7453223280784909303834) (lf 918828891648401546)) (node (lf 7583703057) (lf 8043591147639215128600) (lf 7583703057) (lf 7583703057)) (node (lf 7583965201) (lf 141296371859464) (lf 7583965201) (lf 7583965201)) (node (lf 140204444672183) (lf 1107960283043561480) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1252030385236410391) (lf 1135001675037114412) (lf 9002920925262728740900) (lf 1252030385236410391)) (node (lf 3825541145) (lf 9371720694350722990108) (lf 3825541145) (lf 3825541145)) (node (lf 1108007568621101254) (lf 90162369667094) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3285391) (lf 9076743917160580661260) (lf 3285391) (lf 3285391))) (node (node (lf 34636696870927) (lf 1144031964036055126) (lf 945864781586907206) (lf 34636696870927)) (node (lf 17114325179) (lf 8043708244528061857822) (lf 17114325179) (lf 17114325179)) (node (lf 14832804045) (lf 1157540564095877158) (lf 14832804045) (lf 14832804045)) (node (lf 3506473) (lf 909805198242299918) (lf 3506473) (lf 3506473)))) (node (node (node (lf 40133315338245) (lf 3457393) (lf 1107970178647539734) (lf 40133315338245)) (node (lf 11342749833) (lf 7526983234382605828120) (lf 11342749833) (lf 11342749833)) (node (lf 1053955576194228362) (lf 9371909862027747311674) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 17114734799) (lf 1107960283042856968) (lf 17114734799) (lf 17114734799))) (node (node (lf 113811198697611) (lf 756694358065217564) (lf 945840589646479386) (lf 113811198697611)) (node (lf 1482805) (lf 8043618169236979400728) (lf 1482805) (lf 1482805)) (node (lf 185823505596499) (lf 909815644810723340) (lf 185823505596499) (lf 185823505596499)) (node (lf 16712130745) (lf 945832893064839180) (lf 16712130745) (lf 16712130745))) (node (node (lf 118759605141657) (lf 927840490224205876) (lf 91266713272358) (lf 118759605141657)) (node (lf 4228341787) (lf 9297996768450533867548) (lf 4228341787) (lf 4228341787)) (node (lf 14564368585) (lf 141303619682326) (lf 14564368585) (lf 14564368585)) (node (lf 3211535) (lf 78068681195534) (lf 3211535) (lf 3211535))) (node (node (lf 999903581619609742) (lf 6198808649475800924176) (lf 135248118464620) (lf 999903581619609742)) (node (lf 1564849) (lf 7822320299542938452008) (lf 1564849) (lf 1564849)) (node (lf 8523603999) (lf 945864784204152902) (lf 8523603999) (lf 8523603999)) (node (lf 3277107) (lf 135247849242644) (lf 3277107) (lf 3277107)))) (node (node (node (lf 110511187435657) (lf 3277179) (lf 1098969576328445974) (lf 110511187435657)) (node (lf 90673421238059478307602444) (lf 7600815246673852039192) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1695823) (lf 9372081013107238862932) (lf 1695823) (lf 1695823)) (node (lf 13577380161132188794928) (lf 7748371176069194350600) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 44531361882121) (lf 819744752982736926) (lf 945840591391571994) (lf 44531361882121)) (node (lf 134152768102564) (lf 8043708241229526974488) (lf 134152768102564) (lf 134152768102564)) (node (lf 134704738771155) (lf 945844441963970574) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727329366109) (lf 693631315676971020) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 120407060603027) (lf 1116992774085738550) (lf 91267653271590) (lf 120407060603027)) (node (lf 4094124061) (lf 6862945487022662680606) (lf 4094124061) (lf 4094124061)) (node (lf 67626072694811) (lf 945844442769276954) (lf 67626072694811) (lf 67626072694811)) (node (lf 3293463) (lf 738668407570071566) (lf 3293463) (lf 3293463))) (node (node (lf 29139809902597) (lf 8043492064049366286352) (lf 29139809902597) (lf 29139809902597)) (node (lf 14228750536) (lf 9371783753541599313964) (lf 14228750536) (lf 14228750536)) (node (lf 1056861) (lf 115459526443090) (lf 1056861) (lf 1056861)) (node (lf 3227975) (lf 945846087204503572) (lf 3227975) (lf 3227975)))) (node (node (node (lf 24740957921293) (lf 734170311808974864) (lf 111057922768918) (lf 24740957921293)) (node (lf 97318524477583) (lf 6862972505321892069400) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893197967) (lf 725156514947497992) (lf 13893197967) (lf 13893197967)) (node (lf 139104933028053) (lf 74774038855688) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 29139004497941) (lf 981877088682983464) (lf 747687706284572708) (lf 29139004497941)) (node (lf 135802102669479) (lf 7379409283991684235292) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232641372183) (lf 17247387668) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153061708849987774) (lf 747674512145039372) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 33537050976269) (lf 1135017068199903304) (lf 1098993765584617522) (lf 33537050976269)) (node (lf 16980091053) (lf 6863008537417445982238) (lf 16980091053) (lf 16980091053)) (node (lf 999919527894007962) (lf 1157540563961659428) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3490077) (lf 891790796242960398) (lf 3490077) (lf 3490077))) (node (node (lf 1324087980348211239) (lf 9371765723749927010320) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 117661167575174) (lf 9371783754641110941742) (lf 117661167575174) (lf 117661167575174)) (node (lf 2105553) (lf 630578722809937928) (lf 2105553) (lf 2105553)) (node (lf 3359055) (lf 7248166932) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 2483134469) (lf 3440993) (lf 8188166164) (lf 2483134469)) (node (lf 10920724719606218145800) (lf 7600761203478323494936) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14564270217) (lf 9371909859828724056118) (lf 14564270217) (lf 14564270217)) (node (lf 8389533805) (lf 1098953083653881864) (lf 8389533805) (lf 8389533805))) (node (node (lf 25840603766799) (lf 819744752580083736) (lf 9076536759274302636058) (lf 25840603766799)) (node (lf 16174686383) (lf 7379517368183718068248) (lf 16174686383) (lf 16174686383)) (node (lf 14027448465) (lf 725157614727577612) (lf 14027448465) (lf 14027448465)) (node (lf 1144050661371822294) (lf 1107960283312078856) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1253401) (lf 837765199141748782) (lf 9002956954059747770404) (lf 1253401)) (node (lf 12416639145) (lf 8043564128240474112028) (lf 12416639145) (lf 12416639145)) (node (lf 5973401673) (lf 141298384551958) (lf 5973401673) (lf 5973401673)) (node (lf 3350935) (lf 747675606019375118) (lf 3350935) (lf 3350935))) (node (node (lf 52228882882575) (lf 1144046257687216240) (lf 1107994368172539974) (lf 52228882882575)) (node (lf 12819226783) (lf 8855419026968287068190) (lf 12819226783) (lf 12819226783)) (node (lf 14832738461) (lf 91270270631974) (lf 14832738461) (lf 14832738461)) (node (lf 3244331) (lf 945833995261329422) (lf 3244331) (lf 3244331)))) (node (node (node (lf 22541666230281) (lf 3211639) (lf 891802890870751254) (lf 22541666230281)) (node (lf 3959808045) (lf 8043492068447412797464) (lf 3959808045) (lf 3959808045)) (node (lf 51132458688525) (lf 9371927876426256826426) (lf 51132458688525) (lf 51132458688525)) (node (lf 17114685615) (lf 693629112761401352) (lf 17114685615) (lf 17114685615))) (node (node (lf 113811198828687) (lf 819744752848519196) (lf 84670583029786) (lf 113811198828687)) (node (lf 29140480991253) (lf 7600959361861928157208) (lf 29140480991253) (lf 29140480991253)) (node (lf 133604958691475) (lf 1098966829160628236) (lf 133604958691475) (lf 133604958691475)) (node (lf 9445854497302812229816) (lf 76974001389580) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 32437673631771) (lf 1080962877555081268) (lf 7748524314949199642662) (lf 32437673631771)) (node (lf 67623924949019) (lf 9371864809538799108124) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564270233) (lf 10805526550) (lf 14564270233) (lf 14564270233)) (node (lf 3408145) (lf 1098956382188781582) (lf 3408145) (lf 3408145))) (node (node (lf 270361) (lf 6715317483540607893520) (lf 270361) (lf 270361)) (node (lf 1548465) (lf 9372026945722454507560) (lf 1548465) (lf 1548465)) (node (lf 14967070879) (lf 1098987171535028294) (lf 14967070879) (lf 14967070879)) (node (lf 3424565) (lf 84665750994964) (lf 3424565) (lf 3424565)))) (node (node (node (lf 900803498022609030) (lf 3391869) (lf 111055640870934) (lf 900803498022609030)) (node (lf 103365905588388) (lf 8855193843688383250456) (lf 103365905588388) (lf 103365905588388)) (node (lf 12322848423588720623630) (lf 9372026971011221946454) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 16443662547) (lf 738665113867026440) (lf 16443662547) (lf 16443662547))) (node (node (lf 82209907429036952849072140) (lf 963859941058854942) (lf 1107970178648211482) (lf 82209907429036952849072140)) (node (lf 31339772796967) (lf 7896161310237346398232) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443449557) (lf 10804707348) (lf 16443449557) (lf 16443449557)) (node (lf 114852675792886373586534460) (lf 7305649320498383061004) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 120407194820755) (lf 918836589504331834) (lf 909835981346619442) (lf 120407194820755)) (node (lf 8389107765) (lf 7527046288075924013086) (lf 8389107765) (lf 8389107765)) (node (lf 121510733439179) (lf 1098966830100152346) (lf 121510733439179) (lf 121510733439179)) (node (lf 3424537) (lf 738668411462385678) (lf 3424537) (lf 3424537))) (node (node (lf 3557138469) (lf 6420241635954756255760) (lf 3557138469) (lf 3557138469)) (node (lf 1630279) (lf 8855364991469339918380) (lf 1630279) (lf 1630279)) (node (lf 1827037) (lf 10805526636) (lf 1827037) (lf 1827037)) (node (lf 3424585) (lf 90168141053972) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9887797121270329483268) (lf 783715955024183312) (lf 115455969345558) (lf 9887797121270329483268)) (node (lf 11745419407) (lf 7822203197156533583896) (lf 11745419407) (lf 11745419407)) (node (lf 14966972559) (lf 88519813005320) (lf 14966972559) (lf 14966972559)) (node (lf 1135043461982863572) (lf 7453376393276635529224) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 46732801155093) (lf 1144006675268616232) (lf 90167201644580) (lf 46732801155093)) (node (lf 135252682408119) (lf 8043492070646436053020) (lf 135252682408119) (lf 135252682408119)) (node (lf 103367511432038939215052822) (lf 141300532297748) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1056889) (lf 76973062111244) (lf 1056889) (lf 1056889))) (node (node (lf 85837127663781805736280076) (lf 963883580894396494) (lf 135247849947186) (lf 85837127663781805736280076)) (node (lf 4228341807) (lf 7527109338470707314718) (lf 4228341807) (lf 4228341807)) (node (lf 8389369947) (lf 1107975676205760545) (lf 8389369947) (lf 8389369947)) (node (lf 3473695) (lf 1098956382189010958) (lf 3473695) (lf 3473695))) (node (node (lf 161631833538599) (lf 9371783738148436525072) (lf 161631833538599) (lf 161631833538599)) (node (lf 48933166964745) (lf 9372026949020989390894) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925283) (lf 6051171642093026263048) (lf 1925283) (lf 1925283)) (node (lf 3227987) (lf 909835981346619412) (lf 3227987) (lf 3227987)))))) (node (node (node (node (node (lf 1138823) (lf 3424597) (lf 108859839004692) (lf 1138823)) (node (lf 819750800968704162) (lf 9372026932528314974224) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 13490512009) (lf 9371864822732938641460) (lf 13490512009) (lf 13490512009)) (node (lf 958501) (lf 639585921125171208) (lf 958501) (lf 958501))) (node (node (lf 112711552835723) (lf 927831143100301328) (lf 8188166166) (lf 112711552835723)) (node (lf 3288719377) (lf 9371729699350954491928) (lf 3288719377) (lf 3288719377)) (node (lf 7583965263) (lf 141296371384328) (lf 7583965263) (lf 7583965263)) (node (lf 2023543) (lf 7748542312855034740744) (lf 2023543) (lf 2023543))) (node (node (lf 10182981046451145187332) (lf 900814494413422636) (lf 7748524313849688014884) (lf 10182981046451145187332)) (node (lf 3825655861) (lf 6862945485923151052828) (lf 3825655861) (lf 3825655861)) (node (lf 135804653068499) (lf 17247862804) (lf 135804653068499) (lf 135804653068499)) (node (lf 2105585) (lf 7748524300655548481548) (lf 2105585) (lf 2105585))) (node (node (lf 990895282853224602) (lf 981901277938794580) (lf 7748542346939895201862) (lf 990895282853224602)) (node (lf 8523341879) (lf 8855274911780210950174) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 90168611520548) (lf 8389369933) (lf 8389369933)) (node (lf 3211559) (lf 9002902898769591320590) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208351879) (lf 3178861) (lf 747682203089190934) (lf 11208351879)) (node (lf 11342766245) (lf 6198817661073102192664) (lf 11342766245) (lf 11342766245)) (node (lf 181425459019851) (lf 8855355991966666555450) (lf 181425459019851) (lf 181425459019851)) (node (lf 8389501005) (lf 747672307484508168) (lf 8389501005) (lf 8389501005))) (node (node (lf 1216014783430770703) (lf 963859940656201752) (lf 7748380193164053757978) (lf 1216014783430770703)) (node (lf 16174686377) (lf 8043600154838469885976) (lf 16174686377) (lf 16174686377)) (node (lf 14027399313) (lf 725164211797442572) (lf 14027399313) (lf 14027399313)) (node (lf 2039929) (lf 76967290503180) (lf 2039929) (lf 2039929))) (node (node (lf 31337759285257) (lf 1116988376039227438) (lf 90168141643812) (lf 31337759285257)) (node (lf 16711622837) (lf 7527109337371195686940) (lf 16711622837) (lf 16711622837)) (node (lf 8120901705) (lf 111061479538710) (lf 8120901705) (lf 8120901705)) (node (lf 3547567) (lf 78072573493262) (lf 3547567) (lf 3547567))) (node (node (lf 105014032031887) (lf 6346364587667236257808) (lf 1107996566927278154) (lf 105014032031887)) (node (lf 516153) (lf 9372026940224896368670) (lf 516153) (lf 516153)) (node (lf 8523604059) (lf 17247862834) (lf 8523604059) (lf 8523604059)) (node (lf 3440941) (lf 90162369576980) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9740205143287027277828) (lf 3449251) (lf 1107975676205760534) (lf 9740205143287027277828)) (node (lf 1417261) (lf 6346436649659320827928) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 9371927886321861476428) (lf 114912724082829) (lf 114912724082829)) (node (lf 131957100495022) (lf 9002704737087451774984) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 7600842271574581174406) (lf 981874339434151964) (lf 9076689881661633511450) (lf 7600842271574581174406)) (node (lf 93091568025198314593337380) (lf 9150485864056349065240) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1089990970954113170) (lf 88520215674894) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 1702429936701104186) (lf 909804095509020684) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 1270064576834273307) (lf 900819991971561526) (lf 909818391442309158) (lf 1270064576834273307)) (node (lf 104466222637210) (lf 9150566931048665137180) (lf 104466222637210) (lf 104466222637210)) (node (lf 67626206978123) (lf 88521021210650) (lf 67626206978123) (lf 67626206978123)) (node (lf 3178773) (lf 693632411296284686) (lf 3178773) (lf 3178773))) (node (node (lf 1319057) (lf 8043483056850111528976) (lf 1319057) (lf 1319057)) (node (lf 2105529) (lf 9371729710346070769708) (lf 2105529) (lf 2105529)) (node (lf 14966972575) (lf 141300532723782) (lf 14966972575) (lf 14966972575)) (node (lf 3408193) (lf 1098962979258581012) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10403029131) (lf 3539325) (lf 8187691030) (lf 10403029131)) (node (lf 1433647) (lf 7379472332187444281368) (lf 1433647) (lf 1433647)) (node (lf 114912858267791) (lf 9372063014101892137072) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727597867093) (lf 747672312182259720) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114908697059465) (lf 819747502097350696) (lf 747687701452734500) (lf 114908697059465)) (node (lf 30239992635415) (lf 9372062965723380514840) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106587159) (lf 90170758299668) (lf 48934106587159) (lf 48934106587159)) (node (lf 14093889002893577470014) (lf 9076536751577721241612) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 8043492070650799079562) (lf 1080966176089964602) (lf 108859839004722) (lf 8043492070650799079562)) (node (lf 12685107373) (lf 7379481342685233922078) (lf 12685107373) (lf 12685107373)) (node (lf 122610245001371) (lf 141297579933722) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244315) (lf 7305658328797149446158) (lf 3244315) (lf 3244315))) (node (node (lf 810742502202319010) (lf 7895981161854204739600) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 179226167328839) (lf 9298122878036193493036) (lf 179226167328839) (lf 179226167328839)) (node (lf 1810649) (lf 141303753949302) (lf 1810649) (lf 1810649)) (node (lf 3244363) (lf 91266713174036) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1335435) (lf 3539287) (lf 1107996566926999572) (lf 1335435)) (node (lf 1384489) (lf 6346382606463792283672) (lf 1384489) (lf 1384489)) (node (lf 13490512009) (lf 8043618185729653817398) (lf 13490512009) (lf 13490512009)) (node (lf 16711753897) (lf 693629111150739464) (lf 16711753897) (lf 16711753897))) (node (node (lf 112711552966797) (lf 1144003925214478352) (lf 6125057707475405668378) (lf 112711552966797)) (node (lf 7583703085) (lf 7527082313574408159256) (lf 7583703085) (lf 7583703085)) (node (lf 5436448785) (lf 945844441561317384) (lf 5436448785) (lf 5436448785)) (node (lf 69826975031351) (lf 9002956938666584981512) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 47830836387863) (lf 963864889196724268) (lf 891802894360690724) (lf 47830836387863)) (node (lf 3825639465) (lf 7527046286976412385308) (lf 3825639465) (lf 3825639465)) (node (lf 999917878962176198) (lf 141303753916436) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3227907) (lf 891789700221157388) (lf 3227907) (lf 3227907))) (node (node (lf 17044242358287) (lf 1080981569252753494) (lf 909835984567877702) (lf 17044242358287)) (node (lf 12819325111) (lf 8043681222930297585694) (lf 12819325111) (lf 12819325111)) (node (lf 14832853197) (lf 1157533967026012198) (lf 14832853197) (lf 14832853197)) (node (lf 3326247) (lf 909805197302775822) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122313) (lf 3375473) (lf 945840589646282774) (lf 1122313)) (node (lf 11879653541) (lf 6715326495137909162008) (lf 11879653541) (lf 11879653541)) (node (lf 129207314800843) (lf 8043735281518988918842) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788193594314162220) (lf 945830694041600008) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 113810124972175) (lf 1134996726496591896) (lf 747682208726433818) (lf 113810124972175)) (node (lf 168228903354419) (lf 7379535382582227583000) (lf 168228903354419) (lf 168228903354419)) (node (lf 1522266157846528083) (lf 1157516373094875148) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16712130805) (lf 76969169551372) (lf 16712130805) (lf 16712130805))) (node (node (lf 84628054252200188107194376) (lf 837768497676632116) (lf 891803990382493734) (lf 84628054252200188107194376)) (node (lf 1531963) (lf 8043618171436002656284) (lf 1531963) (lf 1531963)) (node (lf 14564384969) (lf 10805411862) (lf 14564384969) (lf 14564384969)) (node (lf 3293449) (lf 693632409685639182) (lf 3293449) (lf 3293449))) (node (node (lf 999887088878043278) (lf 7895891089861657165840) (lf 115456909082706) (lf 999887088878043278)) (node (lf 96718788214909369626001440) (lf 7379517376979811090472) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376054815) (lf 17247977522) (lf 6376054815) (lf 6376054815)) (node (lf 3162419) (lf 115454224023572) (lf 3162419) (lf 3162419)))) (node (node (node (lf 110510650499207) (lf 3187075) (lf 909818389160312854) (lf 110510650499207)) (node (lf 7315234853) (lf 6862945483724127797272) (lf 7315234853) (lf 7315234853)) (node (lf 14027432077) (lf 9372026966613175435342) (lf 14027432077) (lf 14027432077)) (node (lf 1657395039200706608) (lf 738665109035188232) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 26939175854089) (lf 774708756708950046) (lf 9002920919765170602010) (lf 26939175854089)) (node (lf 103366442524836) (lf 9371864807339775852568) (lf 103366442524836) (lf 103366442524836)) (node (lf 12544200349672429731860) (lf 1157515273717448718) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 68727732084845) (lf 76974001405964) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 102815008792731) (lf 963870386754863158) (lf 945847189400862758) (lf 102815008792731)) (node (lf 1548349) (lf 9372080982320913285148) (lf 1548349) (lf 1548349)) (node (lf 67626341195803) (lf 1157533966220705818) (lf 67626341195803) (lf 67626341195803)) (node (lf 3211543) (lf 9076491716680959082510) (lf 3211543) (lf 3211543))) (node (node (lf 29140078370853) (lf 6862900443329807499280) (lf 29140078370853) (lf 29140078370853)) (node (lf 9445588753034933305504) (lf 7527109346167288709164) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778329) (lf 141301337915474) (lf 778329) (lf 778329)) (node (lf 3522881) (lf 90163309215764) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13624369291) (lf 3473791) (lf 1107994367903711254) (lf 13624369291)) (node (lf 3154436111) (lf 8043555118842196099096) (lf 3154436111) (lf 3154436111)) (node (lf 113813078204559) (lf 88520216551438) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389566517) (lf 891787497708077064) (lf 8389566517) (lf 8389566517))) (node (node (lf 7674638256168252833928) (lf 927833893154439208) (lf 747687705345048612) (lf 7674638256168252833928)) (node (lf 65425170161687) (lf 6420178592157042720796) (lf 65425170161687) (lf 65425170161687)) (node (lf 47834326425623) (lf 141298384551956) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114783967) (lf 7748380185467472363532) (lf 17114783967) (lf 17114783967))) (node (node (lf 8043618172539877081226) (lf 963880282359513160) (lf 1107996566926999602) (lf 8043618172539877081226)) (node (lf 12685058205) (lf 6862999530218191224862) (lf 12685058205) (lf 12685058205)) (node (lf 999920078253867162) (lf 1157533966891794468) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3391773) (lf 9002758783581515202574) (lf 3391773) (lf 3391773))) (node (node (lf 98967590576290) (lf 9371720687753653223440) (lf 98967590576290) (lf 98967590576290)) (node (lf 118211393151111) (lf 9372080991117006307372) (lf 118211393151111) (lf 118211393151111)) (node (lf 1777873) (lf 630578717978099720) (lf 1777873) (lf 1777873)) (node (lf 3391821) (lf 108856349179924) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1409359877) (lf 3318163) (lf 1108000964973576212) (lf 1409359877)) (node (lf 26940786663433) (lf 6862891440528599253016) (lf 26940786663433) (lf 26940786663433)) (node (lf 14564270217) (lf 9371900852629469298742) (lf 14564270217) (lf 14564270217)) (node (lf 16644636840) (lf 891787497707831304) (lf 16644636840) (lf 16644636840))) (node (node (lf 918828892453707914) (lf 774708756306296856) (lf 7748371185964799000602) (lf 918828892453707914)) (node (lf 11879702701) (lf 9150395792063801491480) (lf 11879702701) (lf 11879702701)) (node (lf 14027448525) (lf 1157559253780561928) (lf 14027448525) (lf 14027448525)) (node (lf 136905775308983) (lf 74774978854920) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1252047977422454807) (lf 1144008874291871788) (lf 9076707901557701165092) (lf 1252047977422454807)) (node (lf 8120639529) (lf 6862972507520915324956) (lf 8120639529) (lf 8120639529)) (node (lf 1108007568553951430) (lf 90170758299670) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3293443) (lf 1098955282677858316) (lf 3293443) (lf 3293443))) (node (node (lf 52228882915343) (lf 1117012565295038554) (lf 1098987168515063878) (lf 52228882915343)) (node (lf 12819292335) (lf 9298086841542593069086) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 141298385125414) (lf 16980353237) (lf 16980353237)) (node (lf 3522857) (lf 945833994321805326) (lf 3522857) (lf 3522857)))) (node (node (node (lf 22541666164741) (lf 3482023) (lf 84670582833174) (lf 22541666164741)) (node (lf 11879653513) (lf 7600770210677578252312) (lf 11879653513) (lf 11879653513)) (node (lf 1053962173263995018) (lf 8855419042361449857082) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 17114734767) (lf 74774978150408) (lf 17114734767) (lf 17114734767))) (node (node (lf 96217938911367) (lf 774708756574732316) (lf 84669643505690) (lf 96217938911367)) (node (lf 33538661834789) (lf 9150422813661565763608) (lf 33538661834789) (lf 33538661834789)) (node (lf 120410953392339) (lf 945844441829752844) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712114393) (lf 76973061865484) (lf 16712114393) (lf 16712114393))) (node (node (lf 972878685320454280) (lf 954862087988478004) (lf 1098969576328544294) (lf 972878685320454280)) (node (lf 8254906427) (lf 9371783744745506291740) (lf 8254906427) (lf 8254906427)) (node (lf 16711885013) (lf 135250735710230) (lf 16711885013) (lf 16711885013)) (node (lf 3244303) (lf 891790796242731022) (lf 3244303) (lf 3244303))) (node (node (lf 1318945) (lf 6346382602065745772560) (lf 1108019656939978868) (lf 1318945)) (node (lf 1564833) (lf 7896107275837910876200) (lf 1564833) (lf 1564833)) (node (lf 14967070935) (lf 1157540566243360838) (lf 14967070935) (lf 14967070935)) (node (lf 3309875) (lf 8187461652) (lf 3309875) (lf 3309875)))) (node (node (node (lf 110512261177481) (lf 3309947) (lf 1107976775717404694) (lf 110512261177481)) (node (lf 97318390243469) (lf 7822176175558769311768) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523139655) (lf 9298140915524447191126) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974481) (lf 738665112927502344) (lf 1974481) (lf 1974481))) (node (node (lf 44533509398537) (lf 837759151492251678) (lf 9076743924857162055706) (lf 44533509398537)) (node (lf 134153036538020) (lf 9150512885654113337368) (lf 134153036538020) (lf 134153036538020)) (node (lf 14832804051) (lf 141296774512654) (lf 14832804051) (lf 14832804051)) (node (lf 68727329366077) (lf 693631316616495116) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 102814874558603) (lf 1135007172595253302) (lf 9076897053841562697766) (lf 102814874558603)) (node (lf 8389107771) (lf 7379454321087469649950) (lf 8389107771) (lf 8389107771)) (node (lf 67626072629275) (lf 1157540563290570778) (lf 67626072629275) (lf 67626072629275)) (node (lf 3326231) (lf 7305649321597894688782) (lf 3326231) (lf 3326231))) (node (node (lf 3557105701) (lf 9297870661063897497616) (lf 3557105701) (lf 3557105701)) (node (lf 1671368) (lf 7600977387255553949740) (lf 1671368) (lf 1671368)) (node (lf 761889) (lf 141301338030162) (lf 761889) (lf 761889)) (node (lf 3260743) (lf 90167201529876) (lf 3260743) (lf 3260743)))) (node (node (node (lf 42333143965709) (lf 734173610343907344) (lf 1098989367538040854) (lf 42333143965709)) (node (lf 11879702695) (lf 7379481339386699038744) (lf 11879702695) (lf 11879702695)) (node (lf 14966972615) (lf 1157502079175065608) (lf 14966972615) (lf 14966972615)) (node (lf 139104933028021) (lf 1098953083654127624) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 46731190542357) (lf 1080956280485314600) (lf 891802890870865956) (lf 46731190542357)) (node (lf 135802505322663) (lf 7526983236581629083676) (lf 135802505322663) (lf 135802505322663)) (node (lf 65427317907479) (lf 108856349040660) (lf 65427317907479) (lf 65427317907479)) (node (lf 2105473) (lf 891789696731332620) (lf 2105473) (lf 2105473))) (node (node (lf 85835946946058649289785356) (lf 1144024267454660680) (lf 1108000964973576242) (lf 85835946946058649289785356)) (node (lf 16980091037) (lf 8043600158137004769310) (lf 16980091037) (lf 16980091037)) (node (lf 1810525) (lf 141298250907684) (lf 1810525) (lf 1810525)) (node (lf 3359007) (lf 909805195020877838) (lf 3359007) (lf 3359007))) (node (node (lf 1324087980348211239) (lf 7527109330774125920272) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 117661570228358) (lf 9298077843139431333934) (lf 117661570228358) (lf 117661570228358)) (node (lf 1712289) (lf 639585915219591176) (lf 1712289) (lf 1712289)) (node (lf 3457359) (lf 134148203626516) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 2483200005) (lf 3473761) (lf 1108019656671526932) (lf 2483200005)) (node (lf 10920724719606218129416) (lf 7895909108658213191704) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1663051) (lf 9372026953419035902006) (lf 1663051) (lf 1663051)) (node (lf 7584194605) (lf 1107960283042840584) (lf 7584194605) (lf 7584194605))) (node (node (lf 43432789811215) (lf 837759151089598488) (lf 738675009471676442) (lf 43432789811215)) (node (lf 11879686313) (lf 7527091320773662916632) (lf 11879686313) (lf 11879686313)) (node (lf 14027432137) (lf 88520081440780) (lf 14027432137) (lf 14027432137)) (node (lf 1144050661371822262) (lf 6051171644292049518604) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 13745439023113) (lf 900815593925050414) (lf 9076743930354720194596) (lf 13745439023113)) (node (lf 12416639129) (lf 6863008536317934354460) (lf 12416639129) (lf 12416639129)) (node (lf 8120901719) (lf 10804936726) (lf 8120901719) (lf 8120901719)) (node (lf 3416479) (lf 78068681179150) (lf 3416479) (lf 3416479))) (node (node (lf 86441664234464075638292494) (lf 1135043456478969976) (lf 945866979670638666) (lf 86441664234464075638292494)) (node (lf 17114325167) (lf 9150566932148176764958) (lf 17114325167) (lf 17114325167)) (node (lf 16980353181) (lf 141298385240102) (lf 16980353181) (lf 16980353181)) (node (lf 3260715) (lf 1098956382189486094) (lf 3260715) (lf 3260715)))) (node (node (node (lf 40133852274697) (lf 3252619) (lf 909817289648668694) (lf 40133852274697)) (node (lf 163831125229612) (lf 8855148807692109463576) (lf 163831125229612) (lf 163831125229612)) (node (lf 59928551710733) (lf 9298239979323086733370) (lf 59928551710733) (lf 59928551710733)) (node (lf 15772278959) (lf 7305604282303086018568) (lf 15772278959) (lf 15772278959))) (node (node (lf 6420178585566483398790) (lf 837759151358033948) (lf 7453376403172240179226) (lf 6420178585566483398790)) (node (lf 64324987412517) (lf 7822320290746845429784) (lf 64324987412517) (lf 64324987412517)) (node (lf 1089990970954121427) (lf 1107974028415385612) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 69827377979483) (lf 738667307118805004) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 50029859676187) (lf 1116991674574110772) (lf 891803992932794406) (lf 50029859676187)) (node (lf 8254873627) (lf 8043708243428550230044) (lf 8254873627) (lf 8254873627)) (node (lf 16711884953) (lf 17247977494) (lf 16711884953) (lf 16711884953)) (node (lf 3440913) (lf 1107963581577740302) (lf 3440913) (lf 3440913))) (node (node (lf 270353) (lf 6862891436130552741904) (lf 270353) (lf 270353)) (node (lf 1548449) (lf 9372080988917983051816) (lf 1548449) (lf 1548449)) (node (lf 14967038159) (lf 1157559257941311558) (lf 14967038159) (lf 14967038159)) (node (lf 3522871) (lf 891797393312530452) (lf 3522871) (lf 3522871)))) (node (node (node (lf 900812294115631238) (lf 3416479) (lf 115454224252950) (lf 900812294115631238)) (node (lf 96768634421388) (lf 9150341748868272947224) (lf 96768634421388) (lf 96768634421388)) (node (lf 12322848423588720590862) (lf 9372081014206750490710) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16577880275) (lf 747672308289945608) (lf 16577880275) (lf 16577880275))) (node (node (lf 82209907429036952849072136) (lf 981874339568369694) (lf 84670583504922) (lf 82209907429036952849072136)) (node (lf 31339772796951) (lf 8043744270026546003992) (lf 31339772796951) (lf 31339772796951)) (node (lf 16443482325) (lf 17247158292) (lf 16443482325) (lf 16443482325)) (node (lf 140754468896988) (lf 7453223273088327909388) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 102815008776331) (lf 927843788759089210) (lf 945864778902454322) (lf 102815008776331)) (node (lf 4094009373) (lf 7600833264370896437278) (lf 4094009373) (lf 4094009373)) (node (lf 121510733439131) (lf 1107974029354909722) (lf 121510733439131) (lf 121510733439131)) (node (lf 3473689) (lf 9002749776382260445198) (lf 3473689) (lf 3473689))) (node (node (lf 3020201989) (lf 6715389541134645952528) (lf 3020201989) (lf 3020201989)) (node (lf 47834058006599) (lf 9298086849239174463532) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827033) (lf 17247977580) (lf 1827033) (lf 1827033)) (node (lf 3457353) (lf 91262820859924) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9887797121271134789636) (lf 810737552788455440) (lf 1108000964973576214) (lf 9887797121271134789636)) (node (lf 12819226767) (lf 7895990173451506008088) (lf 12819226767) (lf 12819226767)) (node (lf 8191291231262545068174) (lf 141296371138568) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135043461982863540) (lf 7748524298456525225992) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 46731190509573) (lf 783720904101576748) (lf 1098968476816916516) (lf 46731190509573)) (node (lf 135252279746726) (lf 8855148809891132719132) (lf 135252279746726) (lf 135252279746726)) (node (lf 119311441748167) (lf 111061479538708) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056881) (lf 1098955282677383180) (lf 1056881) (lf 1056881))) (node (node (lf 85837127663781805736230924) (lf 981897979403911246) (lf 8188166194) (lf 85837127663781805736230924)) (node (lf 4228341791) (lf 7600896314765679738910) (lf 4228341791) (lf 4228341791)) (node (lf 6241869853) (lf 1107975676944629796) (lf 6241869853) (lf 6241869853)) (node (lf 3490079) (lf 1107963581577969678) (lf 3490079) (lf 3490079))) (node (node (lf 100617059377319) (lf 7600977371862391160848) (lf 100617059377319) (lf 100617059377319)) (node (lf 1477229061658451976) (lf 7896026217641687826484) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 1990819) (lf 6124958618387998687240) (lf 1990819) (lf 1990819)) (node (lf 3277139) (lf 945864778902454292) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 1204359) (lf 3473749) (lf 945866977925742612) (lf 1204359)) (node (lf 783718705347707014) (lf 9372080975723843518480) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14027399367) (lf 9298122882434240004148) (lf 14027399367) (lf 14027399367)) (node (lf 16712081609) (lf 9002650693891923230728) (lf 16712081609) (lf 16712081609))) (node (node (lf 95118293082253) (lf 954852740864573456) (lf 1108019656671526934) (lf 95118293082253)) (node (lf 7583703087) (lf 6715425574329711493144) (lf 7583703087) (lf 7583703087)) (node (lf 5436465169) (lf 891801246032773128) (lf 5436465169) (lf 5436465169)) (node (lf 69827109511255) (lf 909801898767892488) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10182981059645284720644) (lf 918828892922937388) (lf 891802893421166628) (lf 10182981059645284720644)) (node (lf 3825655849) (lf 7379454319987958022172) (lf 3825655849) (lf 3825655849)) (node (lf 135804116164807) (lf 134151224066068) (lf 135804116164807) (lf 135804116164807)) (node (lf 3162371) (lf 891789699281633292) (lf 3162371) (lf 3162371))) (node (node (lf 8117414157133615939724) (lf 1117009266760155220) (lf 909835983628353606) (lf 8117414157133615939724)) (node (lf 4228243487) (lf 9150422816960100646942) (lf 4228243487) (lf 4228243487)) (node (lf 6241755165) (lf 141298251022372) (lf 6241755165) (lf 6241755165)) (node (lf 3227943) (lf 9076689875064563744782) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355835527) (lf 3309933) (lf 84665750994966) (lf 13355835527)) (node (lf 11879653543) (lf 6346391613663047041048) (lf 11879653543) (lf 11879653543)) (node (lf 120410416455883) (lf 9298077849736501100602) (lf 120410416455883) (lf 120410416455883)) (node (lf 8389500973) (lf 74770146312200) (lf 8389500973) (lf 8389500973))) (node (node (lf 96216999387271) (lf 981874339165716504) (lf 747682207786909722) (lf 96216999387271)) (node (lf 16174686353) (lf 9150404799263056248856) (lf 16174686353) (lf 16174686353)) (node (lf 16174948497) (lf 1157509776025010188) (lf 16174948497) (lf 16174948497)) (node (lf 113643749955258445950812216) (lf 693631310173995020) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 48929945329673) (lf 1135002774548742190) (lf 9076897052742051069988) (lf 48929945329673)) (node (lf 12416524441) (lf 7600896313666168111132) (lf 12416524441) (lf 12416524441)) (node (lf 5973286937) (lf 141300800765974) (lf 5973286937) (lf 5973286937)) (node (lf 3383707) (lf 1098956382188765198) (lf 3383707) (lf 3383707))) (node (node (lf 122606218076303) (lf 6862873421732043227152) (lf 111058862571594) (lf 122606218076303)) (node (lf 516145) (lf 9298275992726942973982) (lf 516145) (lf 516145)) (node (lf 6376087583) (lf 141303619682354) (lf 6376087583) (lf 6376087583)) (node (lf 3506477) (lf 91262015422484) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9740205152083120300036) (lf 3473785) (lf 90168141053974) (lf 9740205152083120300036)) (node (lf 3288703013) (lf 6420223625954293252120) (lf 3288703013) (lf 3288703013)) (node (lf 14832738507) (lf 9372026965513663807564) (lf 14832738507) (lf 14832738507)) (node (lf 139654084542638) (lf 9076491713382424199176) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 7600842271574514024582) (lf 1134996726765027356) (lf 891797396802551834) (lf 7600842271574514024582)) (node (lf 93091568025198314593222676) (lf 9298059816646293913624) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1744981) (lf 141296773808142) (lf 1744981) (lf 1744981)) (node (lf 1702428837122097210) (lf 76973061881868) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1270064576834289691) (lf 918834390481076278) (lf 909818392381833254) (lf 1270064576834289691)) (node (lf 104466222637210) (lf 9298140883638609985564) (lf 104466222637210) (lf 104466222637210)) (node (lf 51133398212635) (lf 84671052791834) (lf 51133398212635) (lf 51133398212635)) (node (lf 3277077) (lf 7305604285601620901902) (lf 3277077) (lf 3277077))) (node (node (lf 1351843) (lf 9150287701274697891856) (lf 1351843) (lf 1351843)) (node (lf 1450145) (lf 6862999537914772619308) (lf 1450145) (lf 1450145)) (node (lf 17114587295) (lf 1157540566511796298) (lf 17114587295) (lf 17114587295)) (node (lf 3440961) (lf 1107970178647539732) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13624254603) (lf 3359103) (lf 909835981346619414) (lf 13624254603)) (node (lf 3288719399) (lf 7527046284777389129752) (lf 3288719399) (lf 3288719399)) (node (lf 14027448463) (lf 9372081028500401651824) (lf 14027448463) (lf 14027448463)) (node (lf 68727597867061) (lf 9002758780282980319240) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7674566190327676371080) (lf 837761900606865448) (lf 7305658340891777351716) (lf 7674566190327676371080)) (node (lf 65424633258023) (lf 9372080980121890029592) (lf 65424633258023) (lf 65424633258023)) (node (lf 52232641470535) (lf 90168610816020) (lf 52232641470535) (lf 52232641470535)) (node (lf 115457138711704186634616894) (lf 738667312890281996) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8043618172539944263826) (lf 1116994973108994106) (lf 945866977925742642) (lf 8043618172539944263826)) (node (lf 12685107357) (lf 8043564129339985739806) (lf 12685107357) (lf 12685107357)) (node (lf 120410684874907) (lf 141298250432548) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277083) (lf 7453232281387094294542) (lf 3277083) (lf 3277083))) (node (node (lf 810742502202319010) (lf 8043555114444149587984) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 118211393167559) (lf 9371909854331165917228) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810641) (lf 630578716099051528) (lf 1810641) (lf 1810641)) (node (lf 3260747) (lf 1098969576328445972) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1335443) (lf 3359067) (lf 111058862293012) (lf 1335443)) (node (lf 26940786663461) (lf 6420169582758764707864) (lf 26940786663461) (lf 26940786663461)) (node (lf 1712329) (lf 9297996782744185028662) (lf 1712329) (lf 1712329)) (node (lf 16644964552) (lf 738665108095533064) (lf 16644964552) (lf 16644964552))) (node (node (lf 774704907479523466) (lf 734172511369134104) (lf 738675004639838234) (lf 774704907479523466)) (node (lf 3288670225) (lf 7600869289869380583448) (lf 3288670225) (lf 3288670225)) (node (lf 7583965257) (lf 1157540562082611208) (lf 7583965257) (lf 7583965257)) (node (lf 1684412239320891446) (lf 945830696726446088) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 47832447000599) (lf 981879287706239020) (lf 7748542328248197529636) (lf 47832447000599)) (node (lf 3825639449) (lf 7600833263271384809500) (lf 3825639449) (lf 3825639449)) (node (lf 1108007568621101266) (lf 10805526548) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3252619) (lf 909804097791148044) (lf 3252619) (lf 3252619))) (node (node (lf 34636696870935) (lf 1117010366271782998) (lf 945864780647383110) (lf 34636696870935)) (node (lf 12819325103) (lf 7600977379558972555294) (lf 12819325103) (lf 12819325103)) (node (lf 16980353243) (lf 1157536166049300518) (lf 16980353243) (lf 16980353243)) (node (lf 3424553) (lf 9002920913168100835342) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13745036271621) (lf 3408241) (lf 84669643309078) (lf 13745036271621)) (node (lf 101716168319113) (lf 6862900447727854010392) (lf 101716168319113) (lf 101716168319113)) (node (lf 120410416439435) (lf 8043744288718243676218) (lf 120410416439435) (lf 120410416439435)) (node (lf 17114734827) (lf 74774038626312) (lf 17114734827) (lf 17114734827))) (node (node (lf 113811198713999) (lf 1144003925751349272) (lf 891797393312727066) (lf 113811198713999)) (node (lf 168229171789875) (lf 7600896311467144855576) (lf 168229171789875) (lf 168229171789875)) (node (lf 185823237144659) (lf 88520081686540) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905775554777) (lf 891789696731086860) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 101165808427144) (lf 900818892459933748) (lf 909818389160411174) (lf 101165808427144)) (node (lf 4228341811) (lf 8855274910680699322396) (lf 4228341811) (lf 4228341811)) (node (lf 16711885015) (lf 17247862806) (lf 16711885015) (lf 16711885015)) (node (lf 3178765) (lf 738668406630432782) (lf 3178765) (lf 3178765))) (node (node (lf 999903581619609754) (lf 8043465042451602014224) (lf 1108000965242306642) (lf 999903581619609754)) (node (lf 1564861) (lf 9371765736944066543656) (lf 1564861) (lf 1564861)) (node (lf 8523604047) (lf 909835987185123398) (lf 8523604047) (lf 8523604047)) (node (lf 3195187) (lf 7247937556) (lf 3195187) (lf 3195187)))) (node (node (node (lf 110512261111943) (lf 3219847) (lf 945847186716147734) (lf 110512261111943)) (node (lf 7315234829) (lf 7379454317788934766616) (lf 7315234829) (lf 7315234829)) (node (lf 14832738445) (lf 9372081009808703979598) (lf 14832738445) (lf 14832738445)) (node (lf 13577380161132188794928) (lf 7305649318299359805448) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 44531361898505) (lf 783715955963707422) (lf 9076707896060143026202) (lf 44531361898505)) (node (lf 1098981675520925860) (lf 7822347312344609701912) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 12544308438262711230484) (lf 891801246435426318) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 68727732019261) (lf 6051225687487578062860) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 120407194837147) (lf 981884785264377910) (lf 1098969576329019430) (lf 120407194837147)) (node (lf 4094124085) (lf 6641584558137745408030) (lf 4094124085) (lf 4094124085)) (node (lf 67626072694859) (lf 909815645750247450) (lf 67626072694859) (lf 67626072694859)) (node (lf 3227927) (lf 693632416128122894) (lf 3227927) (lf 3227927))) (node (node (lf 24741763391493) (lf 7526983229984559317008) (lf 24741763391493) (lf 24741763391493)) (node (lf 14295867593) (lf 8043618180232095678508) (lf 14295867593) (lf 14295867593)) (node (lf 778321) (lf 1108000967859552338) (lf 778321) (lf 778321)) (node (lf 3547567) (lf 891802890870751252) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155085) (lf 3506559) (lf 108859839004694) (lf 1155085)) (node (lf 4228243471) (lf 6641611576436974796824) (lf 4228243471) (lf 4228243471)) (node (lf 14966972619) (lf 88521021857818) (lf 14966972619) (lf 14966972619)) (node (lf 68727329169461) (lf 909801896485994504) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161240211) (lf 954855490918711336) (lf 9002758795676143108132) (lf 14161240211)) (node (lf 65424633159703) (lf 6641539521041959993372) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003799) (lf 10804936724) (lf 65426781003799) (lf 65426781003799)) (node (lf 17114783935) (lf 747674511205515276) (lf 17114783935) (lf 17114783935))) (node (node (lf 1286173) (lf 981894680869027912) (lf 111058862293042) (lf 1286173)) (node (lf 16980091061) (lf 7896017198347805163550) (lf 16980091061) (lf 16980091061)) (node (lf 999920078253801626) (lf 1157536165915082788) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3440925) (lf 9076545759876487626766) (lf 3440925) (lf 3440925))) (node (node (lf 1368103) (lf 7527055287578597376016) (lf 1368103) (lf 1368103)) (node (lf 117661570236615) (lf 8043618181331607306286) (lf 117661570236615) (lf 117661570236615)) (node (lf 2105561) (lf 7305541231908302716936) (lf 2105561) (lf 2105561)) (node (lf 3457357) (lf 111055640870932) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 2483101701) (lf 3375457) (lf 115456908869652) (lf 2483101701)) (node (lf 31338833174537) (lf 7379400274593406222360) (lf 31338833174537) (lf 31338833174537)) (node (lf 1646729) (lf 8855401025763917086774) (lf 1646729) (lf 1646729)) (node (lf 136355549610152) (lf 945830694041583624) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 918828892453732493) (lf 783715955561054232) (lf 738675008532152346) (lf 918828892453732493)) (node (lf 11879702697) (lf 9297969744653746339864) (lf 11879702697) (lf 11879702697)) (node (lf 14027448521) (lf 1157560353292206088) (lf 14027448521) (lf 14027448521)) (node (lf 135805995245751) (lf 9076897037348888281096) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1252047979033067543) (lf 810743601377476654) (lf 909817292870205476) (lf 1252047979033067543)) (node (lf 8120639513) (lf 7527055294175667142684) (lf 8120639513) (lf 8120639513)) (node (lf 1777753) (lf 141298250317846) (lf 1777753) (lf 1777753)) (node (lf 3318163) (lf 76974002110476) (lf 3318163) (lf 3318163))) (node (node (lf 52231030431771) (lf 1135026963804553306) (lf 108859839316038) (lf 52231030431771)) (node (lf 12819292319) (lf 8043735266125826129950) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 1157559255793827878) (lf 14832803997) (lf 14832803997)) (node (lf 3162411) (lf 9002956941965119864846) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40133852209157) (lf 3506545) (lf 747687700647411734) (lf 40133852209157)) (node (lf 12416524425) (lf 7822131139562495524888) (lf 12416524425) (lf 12416524425)) (node (lf 1053962173398212746) (lf 9150566947541339553850) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16174932143) (lf 6051225685288554807304) (lf 16174932143) (lf 16174932143))) (node (node (lf 113810124955783) (lf 783715955829489692) (lf 1098962979258777626) (lf 113810124955783)) (node (lf 33538661834773) (lf 9297996766251510611992) (lf 33538661834773) (lf 33538661834773)) (node (lf 118211795902611) (lf 88520082161676) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712114361) (lf 1098955282677137420) (lf 16712114361) (lf 16712114361))) (node (node (lf 972878685320454280) (lf 963869287243235380) (lf 1107976775717503014) (lf 972878685320454280)) (node (lf 3959840795) (lf 8043681221830785957916) (lf 3959840795) (lf 3959840795)) (node (lf 14564368537) (lf 135248588226582) (lf 14564368537) (lf 14564368537)) (node (lf 3293455) (lf 909805195020648462) (lf 3293455) (lf 3293455))) (node (node (lf 270367) (lf 6420169578360718196752) (lf 270367) (lf 270367)) (node (lf 2105535) (lf 9150485872852442087464) (lf 2105535) (lf 2105535)) (node (lf 14967070927) (lf 108862456561734) (lf 14967070927) (lf 14967070927)) (node (lf 3326259) (lf 738675003700232212) (lf 3326259) (lf 3326259)))) (node (node (node (lf 110512261243017) (lf 3342715) (lf 91267652698134) (lf 110512261243017)) (node (lf 103915460010125) (lf 7895963151853741735960) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523139599) (lf 9371927891819419615318) (lf 44535523139599) (lf 44535523139599)) (node (lf 1974449) (lf 9002749773083725561864) (lf 1974449) (lf 1974449))) (node (node (lf 82208726765350394861289480) (lf 900809546275553310) (lf 945840592331096090) (lf 82208726765350394861289480)) (node (lf 1098981675520925860) (lf 9298086838244058185752) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134705007206611) (lf 88520216494094) (lf 134705007206611) (lf 134705007206611)) (node (lf 114852675792889672658288700) (lf 6125057699778824273932) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 120407060603019) (lf 1144014371850010678) (lf 1098969576731738150) (lf 120407060603019)) (node (lf 4094074925) (lf 8043537107742221467678) (lf 4094074925) (lf 4094074925)) (node (lf 104576584825608357357961242) (lf 88521021685786) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3375385) (lf 7453223274187839537166) (lf 3375385) (lf 3375385))) (node (node (lf 2751766533) (lf 7527028265980833103888) (lf 2751766533) (lf 2751766533)) (node (lf 1736904) (lf 8043699245025388494892) (lf 1736904) (lf 1736904)) (node (lf 1056857) (lf 141303619682412) (lf 1056857) (lf 1056857)) (node (lf 3293511) (lf 1098968476816801812) (lf 3293511) (lf 3293511)))) (node (node (node (lf 42334217707533) (lf 756694357259911184) (lf 1107996566926999574) (lf 42334217707533)) (node (lf 105015105872015) (lf 7527055291976643887128) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439662223) (lf 725157614459142152) (lf 122609439662223) (lf 122609439662223)) (node (lf 136905641074869) (lf 1107960283043086344) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 29138736029701) (lf 1116985077504344104) (lf 909817289648783396) (lf 29138736029701)) (node (lf 104465954168998) (lf 7600770212876601507868) (lf 104465954168998) (lf 104465954168998)) (node (lf 65426780905495) (lf 108862456250388) (lf 65426780905495) (lf 65426780905495)) (node (lf 1056895) (lf 909804095509250060) (lf 1056895) (lf 1056895))) (node (node (lf 85837127537679366701088780) (lf 1135019267223158860) (lf 115456908869682) (lf 85837127537679366701088780)) (node (lf 1564735) (lf 9297978755151535980574) (lf 1564735) (lf 1564735)) (node (lf 6241869909) (lf 1098968476816801825) (lf 6241869909) (lf 6241869909)) (node (lf 3408159) (lf 945833992576712718) (lf 3408159) (lf 3408159))) (node (node (lf 161631296618535) (lf 8043618164838932889616) (lf 161631296618535) (lf 161631296618535)) (node (lf 1646665) (lf 9371864819434403758126) (lf 1646665) (lf 1646665)) (node (lf 9445732885817342951584) (lf 639585915353808904) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3539279) (lf 135247849472020) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 9597689991) (lf 3490145) (lf 134148606820372) (lf 9597689991)) (node (lf 97318121824421) (lf 8043483061248158040088) (lf 97318121824421) (lf 97318121824421)) (node (lf 50033081294923) (lf 9372062982216054931510) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930637) (lf 74774978134024) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 43433863553039) (lf 900809545872900120) (lf 747682203894595610) (lf 43433863553039)) (node (lf 11879686289) (lf 7600878297068635340824) (lf 11879686289) (lf 11879686289)) (node (lf 16174948557) (lf 76974471151628) (lf 16174948557) (lf 16174948557)) (node (lf 1117028513516011702) (lf 6124958620587021942796) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 31337759301653) (lf 927837191689322542) (lf 945846089889234980) (lf 31337759301653)) (node (lf 16711622839) (lf 7896026204447548293148) (lf 16711622839) (lf 16711622839)) (node (lf 5973401625) (lf 17247387670) (lf 5973401625) (lf 5973401625)) (node (lf 3449251) (lf 891790796242714638) (lf 3449251) (lf 3449251))) (node (node (lf 86441664369572614550798358) (lf 1144050655733727352) (lf 9002956974950468698186) (lf 86441664369572614550798358)) (node (lf 17114325151) (lf 9298140884738121613342) (lf 17114325151) (lf 17114325151)) (node (lf 1826911) (lf 108862456250418) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 78073513738254) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40134926016521) (lf 3375481) (lf 945846087204503574) (lf 40134926016521)) (node (lf 19998818348) (lf 9150296712871999160344) (lf 19998818348) (lf 19998818348)) (node (lf 12249052440094493458444) (lf 9372026955618059157562) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 17114456239) (lf 7453178234893030866952) (lf 17114456239) (lf 17114456239))) (node (node (lf 7600770206283894702214) (lf 918823944650850332) (lf 7748524308352129875994) (lf 7600770206283894702214)) (node (lf 64324987412501) (lf 7896107267041817853976) (lf 64324987412501) (lf 64324987412501)) (node (lf 981902380739747986) (lf 141296640409612) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 69827377979451) (lf 747674506507763724) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 50031738724379) (lf 1135006073083625524) (lf 9076689888258703278118) (lf 50031738724379)) (node (lf 94905178124558541550665754) (lf 9298122869240100470812) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794139) (lf 738678859909857306) (lf 1794139) (lf 1794139)) (node (lf 3457297) (lf 78073513033742) (lf 3457297) (lf 3457297))) (node (node (lf 1319071) (lf 7526974222785304559632) (lf 1319071) (lf 1319071)) (node (lf 2105533) (lf 7527055302971760164908) (lf 2105533) (lf 2105533)) (node (lf 17114587351) (lf 1107994370789785670) (lf 17114587351) (lf 17114587351)) (node (lf 3359035) (lf 909811792090447892) (lf 3359035) (lf 3359035)))) (node (node (node (lf 900812294652502150) (lf 3441021) (lf 7248166934) (lf 900812294652502150)) (node (lf 103365905588364) (lf 9297915701458217795608) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027448523) (lf 9298239996915272777818) (lf 14027448523) (lf 14027448523)) (node (lf 135256306770130) (lf 7305658325498614562824) (lf 135256306770130) (lf 135256306770130))) (node (node (lf 82209907429036952849055752) (lf 774711505823563816) (lf 9076897047244492931098) (lf 82209907429036952849055752)) (node (lf 31339772698647) (lf 9150548914451132366872) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269854716114) (lf 88521021014036) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1153060609204125884) (lf 7748371178268217606156) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 120409073901723) (lf 954865386523361338) (lf 108858899480626) (lf 120409073901723)) (node (lf 8389107757) (lf 7895981169550786134046) (lf 8389107757) (lf 8389107757)) (node (lf 121510733373595) (lf 84670582890522) (lf 121510733373595) (lf 121510733373595)) (node (lf 3490073) (lf 9076536752677232869390) (lf 3490073) (lf 3490073))) (node (node (lf 3557072901) (lf 6862963493724590800912) (lf 3557072901) (lf 3557072901)) (node (lf 1468220762757857351) (lf 9371873825534146887724) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827025) (lf 134151224115316) (lf 1827025) (lf 1827025)) (node (lf 3490121) (lf 891803990382395412) (lf 3490121) (lf 3490121)))) (node (node (node (lf 95117487743115) (lf 819744752043212816) (lf 115456908869654) (lf 95117487743115)) (node (lf 855780697969049742) (lf 8043564126041450856472) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1712209) (lf 88519813021704) (lf 1712209) (lf 1712209)) (node (lf 1117027414004367540) (lf 891787500258377736) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 46732801187861) (lf 810742501865848876) (lf 1107975676205875236) (lf 46732801187861)) (node (lf 1107989974287311014) (lf 9150296715071022415900) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804250415315) (lf 141300800765972) (lf 135804250415315) (lf 135804250415315)) (node (lf 2105599) (lf 1107962482066341900) (lf 2105599) (lf 2105599))) (node (node (lf 103914386186381) (lf 1135020366734786638) (lf 1108019656671526962) (lf 103914386186381)) (node (lf 8523341883) (lf 7822257243650597011486) (lf 8523341883) (lf 8523341883)) (node (lf 6241820749) (lf 1157560355171254308) (lf 6241820749) (lf 6241820749)) (node (lf 3522847) (lf 78073513263118) (lf 3522847) (lf 3522847))) (node (node (lf 96218610196615) (lf 7896125277042280857616) (lf 96218610196615) (lf 96218610196615)) (node (lf 14027399367) (lf 9371765743541136310324) (lf 14027399367) (lf 14027399367)) (node (lf 16242262178) (lf 639585917232857096) (lf 16242262178) (lf 16242262178)) (node (lf 3293523) (lf 108858899480596) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 1335431) (lf 3359063) (lf 111057922768916) (lf 1335431)) (node (lf 819747502366670982) (lf 5829873772398985314328) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 114912455614601) (lf 9372026952319524274228) (lf 114912455614601) (lf 114912455614601)) (node (lf 16712081577) (lf 639585922064695304) (lf 16712081577) (lf 16712081577))) (node (node (lf 112710479126669) (lf 963859940119330832) (lf 134148606820374) (lf 112710479126669)) (node (lf 3288703017) (lf 6862999526919656341528) (lf 3288703017) (lf 3288703017)) (node (lf 5436448841) (lf 1157533965012746248) (lf 5436448841) (lf 5436448841)) (node (lf 69827109511223) (lf 9002920909869565952008) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10182981059645553156100) (lf 927836092177694764) (lf 9002902910864219226148) (lf 10182981059645553156100)) (node (lf 3825655833) (lf 8043537106642709839900) (lf 3825655833) (lf 3825655833)) (node (lf 135804653068487) (lf 141303619682324) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195139) (lf 9002902897670079692812) (lf 3195139) (lf 3195139))) (node (node (lf 990895282853224588) (lf 1135023665269669972) (lf 9002920943954426413126) (lf 990895282853224588)) (node (lf 8523341871) (lf 9297996769550045495326) (lf 8523341871) (lf 8523341871)) (node (lf 8389369885) (lf 141298384650278) (lf 8389369885) (lf 8389369885)) (node (lf 3260711) (lf 891790799732785166) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13356032135) (lf 3342701) (lf 891797393312530454) (lf 13356032135)) (node (lf 12416524455) (lf 6420178589958019465240) (lf 12416524455) (lf 12416524455)) (node (lf 129206509478091) (lf 9371864826031473524794) (lf 129206509478091) (lf 129206509478091)) (node (lf 7315497005) (lf 891787497707847688) (lf 7315497005) (lf 7315497005))) (node (node (lf 113809185431687) (lf 1080953530968047640) (lf 9002758790178584969242) (lf 113809185431687)) (node (lf 32439284441139) (lf 9297978751853001097240) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728595) (lf 738678858970333196) (lf 1728595) (lf 1728595)) (node (lf 13872528070710259286072) (lf 738667307118788620) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 84628054252200188107210772) (lf 1144009973803499566) (lf 1098968477220110372) (lf 84628054252200188107210772)) (node (lf 16711622825) (lf 7822257242551085383708) (lf 16711622825) (lf 16711622825)) (node (lf 8120901657) (lf 115459526115350) (lf 8120901657) (lf 8120901657)) (node (lf 3178761) (lf 1107963581577723918) (lf 3178761) (lf 3178761))) (node (node (lf 122608365592731) (lf 7526956208386795044880) (lf 9076897073632771997770) (lf 122608365592731)) (node (lf 499761) (lf 9372080983420424912926) (lf 499761) (lf 499761)) (node (lf 6376054863) (lf 141303753916466) (lf 6376054863) (lf 6376054863)) (node (lf 3457327) (lf 3355623444) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9740205152083657170948) (lf 3506553) (lf 91262820859926) (lf 9740205152083657170948)) (node (lf 4094009381) (lf 6641584554839210524696) (lf 4094009381) (lf 4094009381)) (node (lf 13758980237) (lf 9372062994310682837068) (lf 13758980237) (lf 13758980237)) (node (lf 139653681889454) (lf 693629117593239560) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 1187857) (lf 1144003926019784732) (lf 7748542322750639390746) (lf 1187857)) (node (lf 134702591025317) (lf 9371846792941266337816) (lf 134702591025317) (lf 134702591025317)) (node (lf 51132995624981) (lf 725164211931660302) (lf 51132995624981) (lf 51132995624981)) (node (lf 1702429936633724986) (lf 1098955282677153804) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 87421711769747) (lf 927841589735833654) (lf 945847188461338662) (lf 87421711769747)) (node (lf 12617998490) (lf 9371927859933582409756) (lf 12617998490) (lf 12617998490)) (node (lf 67626206978075) (lf 141297579343898) (lf 67626206978075) (lf 67626206978075)) (node (lf 3293461) (lf 7453178238191565750286) (lf 3293461) (lf 3293461))) (node (node (lf 1368227) (lf 9371648630159615164432) (lf 1368227) (lf 1368227)) (node (lf 2105521) (lf 7896026213243641315372) (lf 2105521) (lf 2105521)) (node (lf 9371950412022486253726) (lf 141300801044554) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3473729) (lf 84670582833172) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10403045515) (lf 3383707) (lf 108858899480598) (lf 10403045515)) (node (lf 3288719375) (lf 7600833261072361553944) (lf 3288719375) (lf 3288719375)) (node (lf 122609439695047) (lf 9372081032898448162936) (lf 122609439695047) (lf 122609439695047)) (node (lf 66528305913909) (lf 9076545756577952743432) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7674638256168252850316) (lf 900812295390167080) (lf 7453232293481722200100) (lf 7674638256168252850316)) (node (lf 65424633258007) (lf 6198817663272125448220) (lf 65424633258007) (lf 65424633258007)) (node (lf 52232641470487) (lf 141298250317844) (lf 52232641470487) (lf 52232641470487)) (node (lf 14093889002893577273406) (lf 747674507313201164) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 8043618172539944263818) (lf 1135009371618508858) (lf 111057922768946) (lf 8043618172539944263818)) (node (lf 16980091067) (lf 9297942726354516951070) (lf 16980091067) (lf 16980091067)) (node (lf 999920078253867210) (lf 891802890870751265) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293467) (lf 7748380186566983991310) (lf 3293467) (lf 3293467))) (node (node (lf 94569275629730) (lf 9150359758868735950864) (lf 94569275629730) (lf 94569275629730)) (node (lf 113812943986823) (lf 9298140892434703007788) (lf 113812943986823) (lf 113812943986823)) (node (lf 2105565) (lf 6051162634893771505672) (lf 2105565) (lf 2105565)) (node (lf 3293515) (lf 1107976775717404692) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 89070240874630) (lf 3391835) (lf 115455969345556) (lf 89070240874630)) (node (lf 31338833174565) (lf 6641530511643681980440) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027399305) (lf 9371783759039157452854) (lf 14027399305) (lf 14027399305)) (node (lf 16644964520) (lf 747672307484491784) (lf 16644964520) (lf 16644964520))) (node (node (lf 918820095555379338) (lf 734173610880778264) (lf 7305649328194964455450) (lf 918820095555379338)) (node (lf 7583703081) (lf 7896017195049270280216) (lf 7583703081) (lf 7583703081)) (node (lf 5436416017) (lf 88519813726216) (lf 5436416017) (lf 5436416017)) (node (lf 140204444672215) (lf 1098953083654602760) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 47832447049751) (lf 1080958479508570156) (lf 909817291930681380) (lf 47832447049751)) (node (lf 8120639541) (lf 8043555121041219354652) (lf 8120639541) (lf 8120639541)) (node (lf 1108004270019068102) (lf 88521021014038) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3260675) (lf 945832894810177548) (lf 3260675) (lf 3260675))) (node (node (lf 52228882915351) (lf 1135024764781297750) (lf 9076743949046417866822) (lf 52228882915351)) (node (lf 12819325087) (lf 9371864810638310735902) (lf 12819325087) (lf 12819325087)) (node (lf 14832853149) (lf 945847192018108454) (lf 14832853149) (lf 14832853149)) (node (lf 3457321) (lf 9076707889463073259534) (lf 3457321) (lf 3457321)))) (node (node (node (lf 22541129293829) (lf 3441009) (lf 1098962979258581014) (lf 22541129293829)) (node (lf 12416524453) (lf 7379409281792660979736) (lf 12416524453) (lf 12416524453)) (node (lf 981897982156300426) (lf 9298122885732774887482) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16175161519) (lf 1098953083653898248) (lf 16175161519) (lf 16175161519))) (node (node (lf 113810124955787) (lf 734173611149213724) (lf 909811792090644506) (lf 113810124955787)) (node (lf 168229171806259) (lf 7896044216647034552344) (lf 168229171806259) (lf 168229171806259)) (node (lf 185823505580115) (lf 891801246301208588) (lf 185823505580115) (lf 185823505580115)) (node (lf 16712130777) (lf 909804095509004300) (lf 16712130777) (lf 16712130777))) (node (node (lf 118757994471560) (lf 918833290969448500) (lf 945847186716246054) (lf 118757994471560)) (node (lf 67624193450035) (lf 9150422815860589019164) (lf 67624193450035) (lf 67624193450035)) (node (lf 14564384921) (lf 134151224066070) (lf 14564384921) (lf 14564384921)) (node (lf 3244301) (lf 747675606019391502) (lf 3244301) (lf 3244301))) (node (node (lf 8191210140627843104910) (lf 5829873768000938803216) (lf 134148606820460) (lf 8191210140627843104910)) (node (lf 1564857) (lf 8043618178033072422952) (lf 1564857) (lf 1564857)) (node (lf 6375989279) (lf 1157536168196784198) (lf 6375989279) (lf 6375989279)) (node (lf 3227955) (lf 134148203397140) (lf 3227955) (lf 3227955)))) (node (node (node (lf 92919001391241) (lf 3244411) (lf 91266713174038) (lf 92919001391241)) (node (lf 59926403915789) (lf 7527028270378879615000) (lf 59926403915789) (lf 59926403915789)) (node (lf 990906280989769868) (lf 9372026969911710318676) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1657395039200477232) (lf 7453223270889304653832) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 26939175837705) (lf 810737553727979550) (lf 909811795312066586) (lf 26939175837705)) (node (lf 134153036562613) (lf 7896134288639582126104) (lf 134153036562613) (lf 134153036562613)) (node (lf 14564368595) (lf 909815644944941070) (lf 14564368595) (lf 14564368595)) (node (lf 68727731888189) (lf 693631311784656908) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 102814874558611) (lf 1080963977066709046) (lf 1107976775717978150) (lf 102814874558611)) (node (lf 4094124077) (lf 6715371534432717832222) (lf 4094124077) (lf 4094124077)) (node (lf 50033349713947) (lf 1157536165243994138) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277079) (lf 6125057700878335901710) (lf 3277079) (lf 3277079))) (node (node (lf 3020234789) (lf 7600770206279531741200) (lf 3020234789) (lf 3020234789)) (node (lf 14228750536) (lf 9297996777246626889772) (lf 14228750536) (lf 14228750536)) (node (lf 761945) (lf 1157560358258262098) (lf 761945) (lf 761945)) (node (lf 3211591) (lf 909817289648668692) (lf 3211591) (lf 3211591)))) (node (node (node (lf 15944059559941) (lf 3539327) (lf 945866977925742614) (lf 15944059559941)) (node (lf 11142112670088899641358) (lf 6715398552731947221016) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 122609439694991) (lf 10805583994) (lf 122609439694991) (lf 122609439694991)) (node (lf 7852433461) (lf 945830694041829384) (lf 7852433461) (lf 7852433461))) (node (node (lf 14094123155) (lf 963862690173468712) (lf 9076545771971115532324) (lf 14094123155)) (node (lf 93696104730989123407855638) (lf 6862900449926877265948) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65427317907527) (lf 8657453076) (lf 65427317907527) (lf 65427317907527)) (node (lf 17114587327) (lf 9002758782482003574796) (lf 17114587327) (lf 17114587327))) (node (node (lf 15944730714125) (lf 1117002669690388552) (lf 115455969345586) (lf 15944730714125)) (node (lf 12684992669) (lf 8043591150937750011934) (lf 12684992669) (lf 12684992669)) (node (lf 990912328639266970) (lf 945846092506480676) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3473693) (lf 747675611656667150) (lf 3473693) (lf 3473693))) (node (node (lf 30239724216359) (lf 7527091316375616405520) (lf 30239724216359) (lf 30239724216359)) (node (lf 113263121064070) (lf 9297996778346138517550) (lf 113263121064070) (lf 113263121064070)) (node (lf 1777825) (lf 630578721870413832) (lf 1777825) (lf 1777825)) (node (lf 3490125) (lf 115454224252948) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1409392645) (lf 3408225) (lf 134148204101652) (lf 1409392645)) (node (lf 10920724719606218145828) (lf 7526974227183351070744) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14027399305) (lf 9298122883533751631926) (lf 14027399305) (lf 14027399305)) (node (lf 1925323) (lf 74774038609928) (lf 1925323) (lf 1925323))) (node (node (lf 1171471) (lf 810737553325326360) (lf 9002749782979330211866) (lf 1171471)) (node (lf 11879702673) (lf 6863008534118911098904) (lf 11879702673) (lf 11879702673)) (node (lf 16174948559) (lf 88519813840904) (lf 16174948559) (lf 16174948559)) (node (lf 140204310192311) (lf 1098953084057321480) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1252047979033116695) (lf 819750800632234030) (lf 945846088949710884) (lf 1252047979033116695)) (node (lf 12416639157) (lf 7600842270470639566876) (lf 12416639157) (lf 12416639157)) (node (lf 5973401685) (lf 91270269943830) (lf 5973401685) (lf 5973401685)) (node (lf 3326211) (lf 738668406630416398) (lf 3326211) (lf 3326211))) (node (node (lf 34636696838159) (lf 1144034163059310682) (lf 1098987168917782598) (lf 34636696838159)) (node (lf 17114325175) (lf 8043744273325080887326) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 1157560355305472038) (lf 16980353229) (lf 16980353229)) (node (lf 3195179) (lf 9076743918260092289038) (lf 3195179) (lf 3195179)))) (node (node (node (lf 40134925950981) (lf 3539313) (lf 90163309215766) (lf 40134925950981)) (node (lf 6789194545579406164104) (lf 7895918115857467949080) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1679437) (lf 9298140900131284402234) (lf 1679437) (lf 1679437)) (node (lf 17114685647) (lf 6125012661583527231496) (lf 17114685647) (lf 17114685647))) (node (node (lf 113811198697607) (lf 810737553593761820) (lf 1107970178647736346) (lf 113811198697607)) (node (lf 64325524299827) (lf 9371783742546483036184) (lf 64325524299827) (lf 64325524299827)) (node (lf 120410819158163) (lf 141296640294924) (lf 120410819158163) (lf 120410819158163)) (node (lf 16711884985) (lf 1107962482066096140) (lf 16711884985) (lf 16711884985))) (node (node (lf 1269787) (lf 981883685752750132) (lf 91267652796454) (lf 1269787)) (node (lf 8254873651) (lf 7600977378459460927516) (lf 8254873651) (lf 8254873651)) (node (lf 16711885001) (lf 141303753916438) (lf 16711885001) (lf 16711885001)) (node (lf 3375377) (lf 945833992576483342) (lf 3375377) (lf 3375377))) (node (node (lf 270365) (lf 6641530507245635469328) (lf 270365) (lf 270365)) (node (lf 1548473) (lf 9298059825442386935848) (lf 1548473) (lf 1548473)) (node (lf 17114587355) (lf 141300532609094) (lf 17114587355) (lf 17114587355)) (node (lf 3391797) (lf 747682203089190932) (lf 3391797) (lf 3391797)))) (node (node (node (lf 756688309946753158) (lf 3375485) (lf 108856349179926) (lf 756688309946753158)) (node (lf 846773498580074636) (lf 8043537104443686584344) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 43435743043599) (lf 9150666042126304673878) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577896691) (lf 9076536749378697986056) (lf 16577896691) (lf 16577896691))) (node (node (lf 82209907356971112272592904) (lf 927831144039825438) (lf 1098962979259252762) (lf 82209907356971112272592904)) (node (lf 1499191) (lf 9371873814539030609944) (lf 1499191) (lf 1499191)) (node (lf 16443416787) (lf 141296774627342) (lf 16443416787) (lf 16443416787)) (node (lf 114852675792889672121417788) (lf 738667308058443788) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 120409073885339) (lf 900822190994817082) (lf 1107976775986495526) (lf 120409073885339)) (node (lf 4094074909) (lf 6862963501421172195358) (lf 4094074909) (lf 4094074909)) (node (lf 104576584825608357357895706) (lf 141297579819034) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3408153) (lf 7748371179367729233934) (lf 3408153) (lf 3408153))) (node (node (lf 29140078338053) (lf 7895963147455695224848) (lf 29140078338053) (lf 29140078338053)) (node (lf 1736908) (lf 9371864818334892130348) (lf 1736908) (lf 1736908)) (node (lf 106390194915959185433296928) (lf 141303753916524) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3342663) (lf 1107975676205760532) (lf 3342663) (lf 3342663)))) (node (node (node (lf 42334217805837) (lf 774708755769425936) (lf 111058862293014) (lf 42334217805837)) (node (lf 12819226791) (lf 7600842268271616311320) (lf 12819226791) (lf 12819226791)) (node (lf 13893165199) (lf 1157503178686709768) (lf 13893165199) (lf 13893165199)) (node (lf 139104664330421) (lf 74774978379784) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 46730922074117) (lf 1134999476013858856) (lf 945846087204618276) (lf 46730922074117)) (node (lf 1107989974287311014) (lf 7895918118056491204636) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 103367511432038939215151126) (lf 108860308766740) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1056893) (lf 945832893065084940) (lf 1056893) (lf 1056893))) (node (node (lf 85837127663781805736280084) (lf 1144026466477916236) (lf 134148204101682) (lf 85837127663781805736280084)) (node (lf 4228341815) (lf 7379535385880762466334) (lf 4228341815) (lf 4228341815)) (node (lf 6241869901) (lf 1098968477689872420) (lf 6241869901) (lf 6241869901)) (node (lf 3440927) (lf 78072573739022) (lf 3440927) (lf 3440927))) (node (node (lf 161631833489447) (lf 9297996761853464100880) (lf 161631833489447) (lf 161631833489447)) (node (lf 44535120453641) (lf 9298239972726016966702) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990891) (lf 5682236760618164142088) (lf 1990891) (lf 1990891)) (node (lf 3195219) (lf 8187691028) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 11208302727) (lf 3514795) (lf 135248118464532) (lf 11208302727)) (node (lf 101716168335525) (lf 9297861658262689251352) (lf 101716168335525) (lf 101716168335525)) (node (lf 181424653697099) (lf 9372080996614564446262) (lf 181424653697099) (lf 181424653697099)) (node (lf 68727060930605) (lf 693629111150755848) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 43433863667727) (lf 927831143637172248) (lf 7305658335394219212826) (lf 43433863667727)) (node (lf 16174686381) (lf 7822239225953552613400) (lf 16174686381) (lf 16174686381)) (node (lf 14027432081) (lf 141296639574028) (lf 14027432081) (lf 14027432081)) (node (lf 1144050661371592886) (lf 639588120148426764) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 48929945346069) (lf 963865988708352046) (lf 1098968476817391652) (lf 48929945346069)) (node (lf 12416622761) (lf 9371765730346996776988) (lf 12416622761) (lf 12416622761)) (node (lf 8120901717) (lf 108862456250390) (lf 8120901717) (lf 8120901717)) (node (lf 3482023) (lf 909805195020632078) (lf 3482023) (lf 3482023))) (node (node (lf 86441664369572614550798350) (lf 1144052854756982908) (lf 9076743951245441122378) (lf 86441664369572614550798350)) (node (lf 9371806279240076607646) (lf 9371927861033094037534) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376087639) (lf 141300800766002) (lf 6376087639) (lf 6376087639)) (node (lf 3326251) (lf 9076897040647423164430) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40134926082057) (lf 3408249) (lf 90167201529878) (lf 40134926082057)) (node (lf 19998916652) (lf 9297870665461944008728) (lf 19998916652) (lf 19998916652)) (node (lf 12249124504285802504204) (lf 9372026963314640552008) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 139654084772046) (lf 7748326140072920563720) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 7600842263877932630150) (lf 954852741669879836) (lf 891797395863027738) (lf 7600842263877932630150)) (node (lf 64324987297813) (lf 8043681219631762702360) (lf 64324987297813) (lf 64324987297813)) (node (lf 1089988771796639890) (lf 88520215658510) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 68727731871803) (lf 76969169567756) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 50031738740763) (lf 1144013272338382900) (lf 891803993872318502) (lf 50031738740763)) (node (lf 104466222637210) (lf 9371909845535072895004) (lf 104466222637210) (lf 104466222637210)) (node (lf 51133398278219) (lf 1157515274522755098) (lf 51133398278219) (lf 51133398278219)) (node (lf 3490065) (lf 6051225688587089690638) (lf 3490065) (lf 3490065))) (node (node (lf 1319069) (lf 7600761199080276983824) (lf 1319069) (lf 1319069)) (node (lf 1515697) (lf 8855220876281263800364) (lf 1515697) (lf 1515697)) (node (lf 14967038111) (lf 1157560357452955718) (lf 14967038111) (lf 14967038111)) (node (lf 3350935) (lf 945840589646282772) (lf 3350935) (lf 3350935)))) (node (node (node (lf 900812294652559497) (lf 3473789) (lf 134148203626518) (lf 900812294652559497)) (node (lf 103365704188044) (lf 9371702677753190219800) (lf 103365704188044) (lf 103365704188044)) (node (lf 114912858300559) (lf 9372026973210245202010) (lf 114912858300559) (lf 114912858300559)) (node (lf 2007157) (lf 7453232278088559411208) (lf 2007157) (lf 2007157))) (node (node (lf 79724190736521) (lf 783718705078321192) (lf 1098962979661971482) (lf 79724190736521)) (node (lf 65424767508503) (lf 9371909843336049639448) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 84671052595220) (lf 1761367) (lf 1761367)) (node (lf 140754468700348) (lf 738667311950757900) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 120409073868939) (lf 963872585778118714) (lf 1098987168514752562) (lf 120409073868939)) (node (lf 8389107741) (lf 8043555122140730982430) (lf 8389107741) (lf 8389107741)) (node (lf 122610245066955) (lf 88521021800474) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522841) (lf 738668412401909774) (lf 3522841) (lf 3522841))) (node (node (lf 10773132750418941878276) (lf 7527046280379342618640) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 179225630408775) (lf 8855401020266358947884) (lf 179225630408775) (lf 179225630408775)) (node (lf 2105567) (lf 141303619731572) (lf 2105567) (lf 2105567)) (node (lf 3539273) (lf 909818389160312852) (lf 3539273) (lf 3539273)))) (node (node (node (lf 95118293049483) (lf 837759150552727568) (lf 134148204101654) (lf 95118293049483)) (node (lf 1450033) (lf 9150368770466037219352) (lf 1450033) (lf 1450033)) (node (lf 5436465229) (lf 725164211529007112) (lf 5436465229) (lf 5436465229)) (node (lf 1135041812513849524) (lf 9002902895471056437256) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 46732801122309) (lf 819749701120606252) (lf 90168141168676) (lf 46732801122309)) (node (lf 135252682399910) (lf 9297870667660967264284) (lf 135252682399910) (lf 135252682399910)) (node (lf 135804250415303) (lf 115459526115348) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105597) (lf 76974001635340) (lf 2105597) (lf 2105597))) (node (node (lf 121506572230797) (lf 1144027565989544014) (lf 134148606820402) (lf 121506572230797)) (node (lf 4228309039) (lf 7896044219945569435678) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 90168141053985) (lf 8389369941) (lf 8389369941)) (node (lf 3178789) (lf 7453376396575170412558) (lf 3178789) (lf 3178789))) (node (node (lf 100616656707719) (lf 9150503874056812068880) (lf 100616656707719) (lf 100616656707719)) (node (lf 14564270279) (lf 7896044232040197341236) (lf 14564270279) (lf 14564270279)) (node (lf 958573) (lf 7305550239107557474312) (lf 958573) (lf 958573)) (node (lf 3342675) (lf 1098987168514752532) (lf 3342675) (lf 3342675)))))))
set_option maxRecDepth 524288 in
private def p38734 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1edc42d87c289e71be426688010e36205c41f85d709e61a9216ec18b026e00b401780cb0376025c0098011002a2d3416e818b005a00bc0098011002a00ac941929b14461744958527d8ff21d8e41d87628ba300ac0169283031600c40088013019a00bc93e929b05ba032c93f83ad0ba20b2c06381bb03164a0c94d8a23145e05b40f08095144a0f341ad8a350b0205ec3b5871b105a0cec516839114821bd4304864f1475174600a8011002606ec065802d005e288c0188a2f076a0eb41ba8a2906ae182c51e830f24be17441628a3f0cbe199c36e859314694a4e1879254a4ff00ac0169283005e288c0b680c7012e004c00a92b324fe4ab41b09292a4ff288c0f0927ea56700b40188a2f005e288c0638013002a4acc95684011f9a4ad404a84471f9e154c22b833b0e214ad61b19292a55b338c67383cb05360a8c04a8a25147611347e986df25594ace44781eb04aa04dc1a29293867628b293ec2dd031604dc018802d005e025c0098011002a00ac93e92b3075e4a549498a231d4e087c75452b3a4fa0b740c5802d005e004c008801500564a0c94d8a2325633a9c957c2231d514ab630f8a3ea5573a9c00681eaa553182c51e52a783d63a9a952c29b06d20784951cca9194e0f2a94fc357253d4a866c08d8507954a5e0e092670bda0f2a3dcc17b058a1db442187b8a5270f04942c32525194a0e09b8097037a4a0c0d4527d831604dc016802f019606ec04b80130022005493e8b4d86020ebc1db9295067e4a241a88b4d14460c7c18c8a29253e28aa93ec2dd031600c4016802f012e004c00a802b24fa0ecc096928314464a1409b8fcb066a4a4c5165285826e4a4c516822325094a4e1d68346a50704dc949813d252d49f609b92952536288c93e927f1fb149f609b927d05364a0c12a83351f952d3e0f0836905992d361a8830106420c9418d8b4d169e4a7e1538377253b1744160529986d24a3e14d83caa4fb4a5493e8363251d49fe94d8137252a49fc94c9284a5370704096527fa52a071493f83bb025a28b41b081eaa533088c51152978766025c0d583990bb616e42e1926714fa02745685295837a06a2949c3b3012e06ac1c783990bb6170c9339291955a0274538527d867e49f40d4928f945a49a45bb528d96a64a2e29c812ea5132d441928a2ca50f115c1ef5285866a3f6a941c33519da33c41e552818ee20eac39087c8a4ff0cfc93e81a9025a28b293ec1bd038228b293dcce919d60f2a5dbca5d24d22eda93cd1330bfe44c25b1cb6324d2289a93bd1270bfe448a93ac4b1242b48543a552738eca49c6414879aa4df10dc210526d80263f3a935c5ff221d475620f91d5047d49a60e085390265499e0e081328e63028c20f8731109a1f82932c029001d498e90a8782a4c3484c3fc48539026214a90cc4eb24320f8292fc35f24a91ba641d873289cf1bd42d486e889c7139c27185d6a4bb0f7c3e787090fc2107a92dc50509851d3e176874ea4b31bd42d686e8a4af1bd437452558dee161c1d5817b0f86494e42d876aa4a31bec32783ab106220cc3e3524f8cb6130a388c1450eca1c443f28422a49b1fe4427c83b109d492e20083ec8e9f04443a787110f0e07da403c867100d1fc643387f09047212c4115247a3aa10828e5c065088e023a16ec2dd005e33be13591cb04790b76017802d031609ac92282e905ba0b8c06581bb002600441ad924702f61dac38d87c30756004c6775249a39648f2923c18b005a00bc135924505c6004c008824302da031c2bd858503ea1e0c38487610fc20514210833b1dfe02340328fec8ba31edc3dc871b0e3a1f0c3b683ab0ba205ea922c1f10222490e3c3924190521d3a91fc5df07920ed40ac81aca3e7196c8f95227a44e0f7a3eac8130fa948f61358240a477007405e5239802e4766903800123b21d8a91bc7d704821c6638c879ea46b1e74389c0010e2a1c4a919c42323aa0902918c7190f1548be3c583e3245b1c643eb522b909a1cc28f7d1ef03f147a617291e9242148a638187010c1a183c1fa820b07be07d4913c7d510261e22912c7090f9e46ea911c4c507ad46ee8dd83dea4431f3c38487e10845487e90b83e2a43b1c0c37e863ea4370f8c90cc4b1242f1f3c90ac84d0fed484e41d87e2a4230b94157520f88020fc2906c44707ad482e1e383bd00ca111c12c80928eff1dfc3ca520989d212c23a1c84b0e85481e0b78142a40b0b9427491f8a4070ab48fb84ae8ffb204c3fe5201884a0f5a8ffc8290ff547f6200860ca3f7082c0fb51f989620abc8fbc7fd10261eca8fac84d0f5947ce38086fd07860ed417a869aa3e307dc8f7c7830e121eb415751ed81f2341a8f2c2e323c947ae15491e983f246dc3d651e5a3ca0aa28f3c2ab23cb1eb4384878303ed478e1718d368eff212c3bf51e185760ab2396c84b0e59477e41487b0a3bb10848edc0010fc6476641d870aa3af012c07451d181be007403080be9b7717fc6dd4bf780c247425dfc7030dfe2fdc5df51d58f3a474e40987e6a3a3009400751cf884647361f191c10fc12fde38186ff0c4218a45fb4bbf978218745df51cb8f2e1c243c181f4a393018400e800ea38f018400751c58e020f1c8e1c3c30c1a183c20a8236a38321343e751bf90761e628dec24d08762f528ddc3f50c1946e63cb91b7909a1e0a8dac1c704f9) (ReplayFast.packedGroup 6 0x29fa97ec15b073a0e641ca838f099600c401680cb0376025c0098011002a4a4c97b85c325f94bde97b8ac6884f109c047530587fe11ea981c3e7001d4bf624a860908024be623d92ab8c2e190294fc40108f54a4e0dd92ad252249fc9418ab786064a7a0adc4cb037a00c4016802f019603340dd80c7012e004c008801500564a540d885d90bbe16e42df85c30b8a056c0a3814902962adc1b583cb2526293452f8a5714aa294437a82dd013a294c522829325ce061a949c36b07960dac11582caa51f0b8c7f34ab783762adc4488a4714be2944525800f0dea02741608a451492080417a4ab7956e06ec94792b725ea4bca947c1bb012e4a3c14a928325220b0495682f5038e07fc007528f879605f4549d2651d4d056e04b81bd036217142df85b90bbe17642ce84cb028200b401780cd0376004c008815b1526282452f8a5714aa1bd42bd82dd02ea294c3b4876b0e4a1c6c40688170bae138c28d855514b61b0435d8675149629741b086dc9527025c0de81b10b8a132c018802d15262ade37a8ab30c162b1a549cab7002a004400980cb005a0504265815b018e025c94a81bd0362177c94c8ae30b8a170c2df859d03122a4c16b81110e961c243d682b1002600441558eaa95274a640dd928f052a4ac493f8a0f255a0d6c0b987690e4a2194549528fa5320f2c1a580c715c6025c7538eab25fe49560dd92b124fe4ab40b9838305b64a0255bc011002600b401881410996056c55a80c7012e4a540de81b10bbe4a6457185c50b8616fc2dc859d031200bc0dd8ab705ae182c95b826303f649147544ae380c6023255bc60b157a285455f8ac715562a64345857b06fa1b040ba86e525861da255ac36106812a4e1c192b524ad283e530809d14cd056e04b81bd036217142df85b90b3a132c0a08031005a00bc06580cd0376004c008801525f22acc0ad8a471412296c52b8a5506ae4c0a0adc02d0996025c0de81b10b8a00540088013019a032c017803102824be455985bf0b72177c2ce92950376031c0ad92fd1526283a559c6f50df22b8a549c189005a004c00a82d705ea04443a587090f5a088c7e58fd914230cdc1574a0f95224a3c1a58a0f06e22a4c1608aa9154a2844553837d25252a4e5098ab3152e2adc55a830f07064952548c009011a4aaa507ca91141e2a3c54993038af605cc28d8760a6031c8c41052fd802a004400980c70996025c94a81bd0362177c0ad80cd019600bc016803102824be42e285c30b7217742ec8189037605a4005806300d64a9c7538c9d1d5e090c14d83cb06960dc42278a8b25fe49fc97e817305ae1dac088871b0e961f0c3848797047a08fc04e837915a60c3c1d552ff844609f297ec1bb255a4ac493f830305820e0c92a8ab495172a44546841d15154be604b81bd036217142df85b90bbe17642ce81bb25f2291c5048a5f14ae29541ab81730dea15ec3b4876b05ba1c9438d8a53101a205c27185550d821aec5258a5d06ce4bee33886dca5f3025c0de81b10b8a170c2ef92950376031c0ad860b256e2b1c97a92f78dea4bca97ac1fb05e94bce54c8a8905822aaa978c60b07a5056e0de815b25de0a6c1b183caa5df023495381c51d4d132e0de80970056132c1d781b10bb604ba8fad1f50e954bb635392eb8e3a2102942c1750ec3175c3b5885b102d132e0de812c85bb15d426541a9a50205ca0a0c031005a00bc06580cd0376025c0098015026e062c16e81a9075e0edc1e09295250a281c511831f06320c9c5148a2b147a1be416081410ec21c243a5811303064ba62b9858f0b2a28e451a84cb8b3e132a973c3cd01210b061bb82c0a58307f413e5285878200ac94242eb8df20b143db871b0f8620fc1d582eb0d4906a616e818b026e00b4015929b0352281c0df92c1075a060c972c59525c716641eb4427893611ec21392e18c12190296fc1bf0b32022c0c244cb8a2e12a42eb84cb25bb205c96dc85b10012076390881d0bad4b661c692d914591c462a98710a5b30dd41c9839b1456290496bc6f505814b5688484eb22354b060c5802d0056005400880cd019600bc09b82dd253606a450381bf14464b041b581830b2a16642cd92cd146228fc51292d386ba1e92968c5db08f54b3e1f380288f471bfc3808703147e28f451d857f06ba198c28f861f099a094440188430f454b3695292cb81160f5a960c02b002a004400981bb019a032c017802d006204dc0c582dd253606a45178a23111e281c51492c1259a0d2c1b78373144a28fc3d28a31079a28d433681eb25963f52966c1bf03060f2c2cc859b053628c451f8a2506b21e92965c60b0d011fbe28a852b0a6e14c451b8a3d146a0c3c333857f09e51e962c1862904a210fc3d2881f0fdd4b26181868b258f0eac92b92c58f824b0e4338864a583004c00a86f30dfa1bfc3808a41147e28f41ac8665061e0b143db871b0f860eac1be8383028204443b092bf909a1d2a95ec6f30dfa1bfc3808a41147e28f41c392bb86b20c3c95cc665169906a6015802d026e0b7494d8097037a06a40d58399075a17642e1818324fd4ade539809d15714ad6343868b15b94ace88e854f22291746932808107ad0b061a68303054e0eac2e882c0a5632a0c04e8ad6a55b29bc04e8a9ca4cb0714111840124c94a0e536809d151949fe506809d14312d3616283ab0ba3)) (q (ReplayFast.packedGroup 6 0x6ec009801504c608f43ce87150fce107c922c09b25b228a23a5c7c307551cc666e8fb519c21cc475244bd899605240a08031005a032c0dd80130022005492a8375075a0ed425e8a2f013229cc2e3c39b071a0e4c98992f6897b49541da83b3028200c406380970026004400a85c71f6a3a940f0808d012a019421b844d079a3ef43a5845125c2107c2da85bb0fc212f43848fbf0f9e49142008fbaa48b13ac1ee474b8282004c00885c7002a3ed4015925509960524018802d005e032c3a5826307263ee450782231f6d283e171924501362a723a5c1e119be0dd40dd927f141e4a441ad838b02e64c2c95645c7805649541d88a930282004c00a8fb503d6090c2e38141002600c43a58263047a1e5c38487cf080211441ef8fba8e9700ac04b80130282125400a8fb524ca004475280650e960524018879f250e176494f5287876a0ecc04b92e10b76182430582230c820bec545c5f70d311e7e2288013073e0cac200823f1f761e7c91683de8e9712542e0929e8b8f00ac0a08013002a3ed492a83b11526004475281eb012e171c1eb808324c9171e00a80110026032c01684cb24aa4a640a080c71d4a3ed401583b1152607ac1218cdf006214c41e6808f00ca3ef49418263071a0e4c11e87970f321e747dc87090e1a1c543a587cf0ff21f9c96285c707fa4a1c7dd45c78282004c66f83b5076600b406581bb002a17d42e384df0b66044c08a8a8b01360b0455645c7802605040a4802d0c16171c34f853d1f8a108c173809b14554b161c984c5002605040a4802d019606ec00a858909a62a2c7df92d9013612b495bc10f15394a0e1ba81bb24fe4a0c1ab81730ed61c6c3e183ab061e4c2294cc39b072e0e449495255899605240a08031005a032c0dd80970026004400a9255145e227450a8099032e066404d8a7315720a5494c82df14c6078469f92b685bf0a541ad81730ed21dac392871b10ca1f0c13e81fb0c7a2a6456386f524ae0b7c1d5529999ba3ed46708ea5079609540f55255899605240a08031005a031c04b8013002200540159255258a114466e8ce11d4a4a64046809500ca10dc2268fbd083e1f8c38687af25c217042dd92faa5fb09ac0fa52fb85623ee430582ab05ae0b9c34f8fc4a5c3125498285f494df28ac04c8a6ea58b495404b8cdd1f6a338494c92e1052a08747db826b25894b861e592ff06c24a46507929104724b165b1809b14ed4ade0f08d3d2531495666e8fb519c23a940e281eb05361cc612a83ca899700ac94d43d18ada12f219ec1e101190b6e104823682b702340f58ecc82930504018802d005e032c06681bb012e004c0088015037a132c0ad8301075e4a540d8859d0b7216fc2e185c505b6052c0a38149067a293452f8a5714aa292c37a837d0d820f4418e831714b6291c342834d0aab1b94271d2c507550f4652f86f514aa0b7452986c106fa292434582c10dca291c43283230e4a296c40a851b079a175c2bb8a4e867b0efc1d78097063e0c641938ab3067a46d4960800e867b06ec94192ad05824a4216dc097037a0ebc0d885c50b7e16e42ec859d07860edc0dd82db1412297c52b8a550dea15ec16e817514a61da43b587250e36203440b85d709c6146c2aa8a5b0d764bec52e42db812e06f41d781b10b8a170c180831f06320c9c55982db077e0ebc113827c85b706ec958927f25064ab41ab838324aa4a720adc4cb037a00c4016802f012e00ac0ad839507320b6c19e8a4d1122291404e8a510b8606ac0a381492606003c1018028867b0b6c0ad839d07320e541c783b507620dd426581bd006200b406580cd0376025c009801500562a4c19e85c30356051c0a4814d0e622b1c5558a9925ee2afc37a86c10b460f4495b85f50a2a4b84561868706121b9443287250f8220f41d586a5069e197c5a78a62a5c314cc2968abb05ba2af295bc5a30dea125c56086e71e232194392882b0c9d0f462ca859907a11cc624a930308f6185c970433d85b6056c1d681bd067a17640d381828ba3174484c433d805a132c0ad8399002a004c0dd80cb071e4a441ca92ad073a4ac437a82c1250600c495b802b07620b6c1da81bd0312031c04b80110356051c0a4814d067a14ac29b8531256a1a7c3a784371e22022c50783ff241a4004805823908ae1cc2788c5310a564a4477183ff03c212f47848a0f1e2213ac11c8a7a867b4ac49568a93018e025c305833d260e1ef424d86870e9d2a4e0e281c7046d1ef634f869b0cb6003c1f4850a8e9f3f5c75b81e101210cf62fa817f15250b6e0ad839d07320e541c783b506ea132c0de8141006200b401780cb0376004c008874f149a282452f8a4b1492291437a8351013a05cc52887690ed6170c24a87250e361ef43e183ab06120b6c52d833d0a6e1b0435e85f514ae163452e474f82b60e741ca838f076a0eb41ba84cb037a06240a08031005a032c0dd80970026004497e9313261a170c3a781aaa61b0e741cc8395071e0dd49865313942a2b1c5558a990dea0d440b987690ed61c9438d87bd0f860eac18482db15860cf436086bd157e2b14339858d0db94c461738aa08e9f1d3c167860b261f195c34d474f805a00bc063801300220b2c0f0822315c63aa43a78eb6a61b06ec95692b725624a4493f86f506a205cc985c76b0e361f0c1d583092613182c983cad3013a) (q (ReplayFast.packedGroup 6 0x4c008802b02ea28345118891141202640cb809b148a294450781a906ae291c18b8323149209f4087863d14aa081c29585bb07ca144400180050f79283e37c86fb14b6181452c4a0d87824a2a38ac3bf075e46d20bac15b077e0ebc1808149028200b406580970026004400a831f06320c9419381750e2a2834753821f04f92836063809715c60efc1db83af04fa087c12c4715837629bc38a809906fe281c514842714791c565138a0d14da29fc2e3c197084f0d5c37c81a885d3027404d8a2682eb0c9418c831f077e0ebc18081bb012e3ed410f8fb704fa09ac5378a0d14da0b8c17483572539056e0a48141006200b401780cd0376004c008802b02b605d45268b53160a499c0cc85150a6a14ec5d88bb50b021be4942417582b605240a0802d005e032c0dd80c7012e004c0088015005649a45118891141202640cb8199013629145288175084e327c7538c9b03d2079c65c836905260594265c38d0795109e00a8011002600ac9348a23141229440ba849500c6023c2e38a47084e0ecc1da838d0726059452485b50b16043c2fa852b14a9109e57183690526018c0478715084e059426581608b8f28240098011002a171c1c6839314962adc52445c795c60a4c031808f14a21c540b281610b6a132e2c5842505bf03b42b34175912233747da8ce119be07a40f38cb905260da452b83cb0af60e6c1c6839302ea297c5258a490ed21b04087872514aa219429585bb07ca144434186e482cf0a4c12e415b82920504018802d019606ec06380970026004400a84cb02b6059c5178a150132065c0cc809b14e62ae46738c9f193a326c16f83ad0b8d0b7e14a82df141e0f2c531836304fa07ec9794ce7802600545718ce724923a92673ca150026004400a879f248a4bd45448aab156e2a62507c2df254a298a19ec38d2581059e0ad84cb029200b4063809700260044015833d02ce0ec41d983b5152649245078cb902ca0e346738003000a058a507c33d018e056c0b392490996004c00880151d4e00ac0168031029215741c98263005e283c755527f8f9e0f82924c3ad15c6078416552018b6a17d20b3c02b005a00c40a484cb02ce1574131833d002a004400980c702b61e7c5718ea7005e3aac97a8a0f941e4aba8f2c53109b915762ae8a768f3f0a6c3cf4167867a0ac40ad8149005e031c04b8013002200540b383c5078e0a6c5718ea7043a32e47548165065647947554d0584d649220b3c79f15c6327c64d83cb06c232e40b2c1670012059265cc49524fd1e7e0f083690f3d32d62d985f4952332d42ff8cb894330a545499265001e07f411b44278bbe17841e5433d82b6132c0a4802d019606ec04b80130022005419e8009084e2a441d983b5071a0e4c0b392830136286424a85b519fa0f5c92a928699fb16d41da83b325252a4621380150022004c06384cb02b60cf4548829b0012052401680cb0376025c97a8cfd193e326c1e5836302ce4a0c92a809b143212549004cfd805a032c0dd80c7012e004c0088015011e126c92281672506026c67e8a189a0334042ff8d04943328645468aad156e2a72941ca07145628b455b8a28a48b0a6c009801506c64bfc3cf4427805600540088013018e132c0ad833d152200340048005029200c401680970aba29dc24a924507660ed42138ce7250548062da9200884f025c063814902b6132c19e8009005600540088013152200b4018855d14ee49141da83b3011e109c0b385b52527162c948c42525c1109e063833d0012023c04b814902b6132c01580150022004c548802d0062157453b924504860cac1c5839114de111c0478437252210042135291802616ec305869f23aa402c1738feca48b125414d80130022491464f8c9b07960d8c941c16724ff16d492a9201a4024b82922c4950536023c38a816719fb16d4212929e8e2b10dc121801306560d8c8ea87150796111c67e4715888e33ea2aec09d01362d8a19ec4cb02b605240a0802d019606ec0098011002a00ac19e83b115261574131838d02ca058429e806300d64a9c7578243047a1e7438a87e7248a108a2aec3b115260ed41d980970aba000c031806b193a4a0c673927f02c9339e1c58eab14de0b8c1048ea88abb0ec454983b50766025c0b181610722339c24a93030b6a11ec2ae9201a4024a1e29885f499cf4a0c37a92b0867b132c0ad8149005a032c0dd80c7012e004c008801500560cf413182951526339c031806b193e32749538c9b04fa3abc12183cb03f60d8c11e81650f3a14f438a87e70846026c5158a2d058228a2673c29502c24bbc1b192650f3d0cf604b833d0016018c0358c9f254e326c14d83cb06c60594673927f8b6a4b8492ac5890b160f5a673cea72526088c17a433d818e0584977836305360cf43cfcce719c60f2a398c49b260616d425ec42508f50cf604b926482b7132c0a48141006200b406581bb018e004c0088015097a00243cf8a2f013229cc19e8295001a00240ad87311d4b0e6c1c6839325ed1e7e25e80090282031c0098011002a1e7c19ecfb5067a3a9253bca33013229da3cfd255076a0ecc25e800d0012132c0a48141006200b401780cb018e025c0098011002a056c1218fb51d4a337c0478437088e11347de927f25061144970841f0b821f843cf82230e120b5c7db878304d607c293fc02d0196) (ReplayFast.packedGroup 6 0x55400787bd87d607f401447a38bc60dac3cfc1bf030517463818ac10dfe2b141da879f14c6187c68145c786d60a540df83cb07360e341c98ac715562a640878abd0b76171c56186870f462aec28f8ab7157e174426547a3837e16542fa874f89260f4a2e3c5c707a9174624983d68b8f0dac33a82ce8abb0a540df8a891d4a15741e586f30dfe1c0456292bb158515761b28373158a1bdc21392f2860700ac00a801100260334065802d006205240ad812d037e05040dd80c7012e0c0c1b585d1032e066404d85c70a2a176c2f185ed0a5614dc298855d052a289c1e5839b071a0e4c34f8a3b0f462a8456f8aaf256a2adc56d8a6d19fa1d3a3d1c39b07261a7c559836b021e28c45548aa514da33f4342874f8f7a05543a7455d813206ec04b855d112a29ec53f8a79021e1be453782dd14fa29b450a45c7813606640cb81bb018e1e8c14a8a930fde1bcc37f87010b8e29d431d8ad315aa2b3450cc51f143129d621387010dfa1a7c53a8aa115be4ad46854a758e021bf40878aa914ea2a9251dca9f021e2b622e3c3b5193e171c67047ef852a2a4c1b581bf07960e6c1c683930c162acc51d863b15ae2ab454e8ad30d0e0c243f78acd0a3e2adc568858f0b6617d424d8ac90afa29862eb92ed103128ee1b581bf052a0f2c1cd838d0726182c5598a27092a132c3f78a3115422b7456f8aaf15b22b6c28f92b5156d28c60878a9f05ba2a8a3d1c199013206ec06380970aba1ccc53d87ef14f2145c3d186f30dfe1c045408a7f1433198c2bf85d725ba13323d1c495099629f416e86f90c1629fa2e8c36b0376031c04b87a30ba2176c2f1852b0a6e14c451b8a3d146a1be416e8a3914da2a9c3dec1bf030a05d40328a188ba3109c515888f0ba228cc31d8a370c1628f434487bd145628dc51e86890df2125414a836b037e0f2c265839b14721a7c16e8a61146917462138a2b0ba21bcc37e87010e06290451e8a3b0b5a0e0c3438f1124ad17462138a2b052a0dac0df83cb06ea0e6c1c68a41145a16b42e8860b147a1a1c3f78a350a3e28c455b8a390b1e32d255bc6f50aea1b04538c5d714e21b922e8c36b037e0a541e5839b14821bd42138a2b146e1a2c305869f14c228d416e8a390b1e29b42e88aa782aa28622e8c36b037e17440c24a318b5a1bd424d8a310afa2a0e2eb925714e34b0c40a4a6186d606fc2ca8183030e018c1e6874e8f4706ec06380970aba1e8c2f6852b0a6e14c451b8a3d146a1be416e8a611471285650a8155085a05d2536c36b037e05440c14a61837e32e23d1c4950e6628dc3058a3d0df21fbc51a82dd1472132c1da87a3259a28923f7c36b037e16540c187ef030d2856981800f03fe00a23f7c0630596078497347bd8dfa1a7c68545c78f3e018c97344cb837e29b2181c02b002a004c06680cb005a00c40a4815b025a06ec04b85c7032e066404d87bd142a14542f6852b0a6e14c43f78a27084e0a540df8a6115422b7456c83030df2199c16082eb155e0d2c2654a61852a06fc0878aa5153e1be41878a610cce0b741e584f3154615f467e8a9a944f2b3c21392b6942b0a545498a27142a1254305863b084e06fc5388aa115ba1be41608aaf06ca0e341e586fd0d3e2b7c3438d0a94e3043c5528a6114e21bf4554869f14eb1a146854a71837e0f2c1cd838d15522a5c3428555154629b62c7920094c30c3c37c834b06e60eac55387c30cca1c6c3db82c4942b0a540df8427153a0c0c530860b15a61be41608aad06ca0f2c37f8a1515a929861cd838d15ae4b5c5564a27852a2a4c546863b0fdf2a3c0878427150918ee2dd83e50a16144432d863b0bf91ef604c81bf0376025c2ae8a6d0f7a14542ed85e30bda14ac29b853114f629fc53c86f9061e199c16e84f314fa15f49488a748f7b125404c8199032e06ec04b860b14fe1be4187873314f6043c53787ef0f7a1bfc5408a1586b24ae23dec1bf0f7a17d23f7c58f0b2a29f416e8a788f7b146c18786f90b6a170453e8a830d0a155453887bd053629841aa874d87564bb43e24555861e1be42aa4733892a16ec1f2856908f61bf438192aa8b8f00ac00a8013019a032c01680310292056c09681bb1452171c131829525b24bd451592a902b606fc0a4802d019606ec00980150df20c3c16087ef145a028c1b2873307961c3437f874d147e044c1ac86650a360baa3f7c30f0df206fc1608a2d06ca0f2c37e86ff148228fc1c1868706b21cc627192588b8f28a444781bf0376025c2ae8b630b8e14542f1852b0a6e14c43f78a37147a28d451f86f9061e199c16e837309e628e40c1857d02a205543988a308b8f28a495e8495037e15a451b8a150c1628f437c85c690cb21944338856942b15a451b8a291456182c51e86f90d120b0451692e9141b0d9424a81bf030617d40a781530b821a7c9328fd694134b7c51845c78b8e4ba42fa45c7861e1be42ce85b50b8228e45208685070e171c3de8a2d0aab0d3436085548f7b06fc1b2838b0795171e1c3830f0df20a6c5128355258d15a624a81bf0b764b942fa412d837e04b2213c39325e905d61e8856882b705240a08031005a00bc06581bb002600440ad830102ea171c5268b53160a0c8419481971752109c5da45c786020c7c1928327151228bc50a85c7158505d60ad83bf075e0c040a48141005a00bc06581bb012e)))) (q (q (ReplayFast.packedGroup 6 0x1c0c62285f107920f1c0f0823117ae03ac3408a008f7b1c0c38082230c1d1e4e38086fd188e1bfc624870307860ed415886650f7a375433d8da30cae183c6eb82230f26364a3dec6fd0dfe3124381861918891e4e17b82e505151e2e3b5885b0ead1d7e38f88308e670f0c1de865f05a91a060b682430c3e01c404a8cb68ca31aa42e3c3fb108a20cc3ed458383920b521d3c7230f250a2e38087030c1a1bf43818c1b0e66304424486ff183e18742c18701183a1bcc1e183bd0b8e01b421f87eb0fda1c6c38f882d10be19441d3828b051e1b645e48bad0cbe19945fe81e105a9171e37e873318221a0401585f107920f1c07585c713e11cce399875f1baa0f3437e87010dfe17b42ef86790cae19646eb8dcb080236dc28484e918311d7e37e8701183a1bfc60f8663079a304a399c6fd0e06306c37f8c1f0c3e2f24399868100561c0460e86f30bda179c1e483c3077a0f3460986630a3e15fc354883f0e3620042668135155203cc3de45c78dfa1c0c60d86ff183e187465b80730b8e2c7a340c733141a1a02399c6fd0e0230742f683c907860c54507878a8107020c00746818dfa1c0460e8c130a3e1bfc60f86630e06306c504861d1822187c5e486f3078e0ef435488410e3a1cec20a875f192627c4148868110961ccc130484b80da02244f881bb1095283e1898315175a01545544a0d8dfa1c0c60d86ff183e0f34608861d14131054648484b892203723fdc5531b891fbe14884910ca11f8e1ac86d88f7b2c7c04581868f4720fc3ccc85b10b11e2e09a8aa88ebf17c41e483c7011203aa3a6c7230ebd1cce0f0860e8e4f494c41f463b996e09246b945d18bda0f241e181308b8f179c1e483bd030d15a61de83b5068515563cc87e3047a18a4210451b866e47e2279c06702d5132e1a0816a885b12c41a5c0010ff620a4387433d8e061c0437e8a8b0c7d0c0e2ae8d5685d7212c39342e987ea0f4a16ec78b245a0f8216dc40107dd0b0617191ee83c703b40bac067001d056e2a684ae82ab36dc22b8cd282a71bf42e085f482932a4c16d41418536078411b412d8a361be4184837f0d121d32066d2eb0f89032e2ef86fd25f100c61da85df035d00be018802d005e032c06681bb012e004c00a802b0292056c0df812d06020f0c0a081551446293404c81970332026c5228a51141e054c529834b0a2a176c2f1852b0a6e295452d810f05ba292452b8317148e199c279857d2522293a0a9c49511220f0c0df85950a6217d426585c10b76295c52f8a55021e292418e831714b6291c3428555149610b40a7815282ab050418081bb012e0c7c18c832702aa1c540f181970332026c0ba8a9915722a24561810f0df22af497987bd029e054c55d851f0cce0bac1ac8ac50b360b020a9c5950581053e0a9814f001d0b061db879e82eb1c541938319063e0f0c180817505820c0c19e8a3b15422a3c56e851f0cce0bac1aa8a69077e0edc1d782e8867b14ac31d4303864e0c6418f83bf076e0ebc1808a8d153a2b4c566851f0cce0bac1aa82e914cd0b060df84df021e28ec54e8a85154a147c33384f30df215cc2be8a31153616d494841758e2a0c9c18c831f077e0edc2988303067a18ec5508a8f15ba1be41608175155d0cf638a832706320c7c1df83b7151a2a7456986f9058205d455643038a62165438a832706320c7c1e183bf076e06fc0878a9d150a2a9424a84cb0bea2a8c2e08aa90d0a15540ba8a9683c7025c1938319063e0efc1db83af060206ec5148a2b147a1be4160928903c628d428f866705d60d5451282e984fa087c965825683c7025c38a83bf076e05d62ca81bf0306054c0a7833d001d055618c8141012e0ba45378a7702aa02640878a7314f614ac399415582820ba453b831914de0c9c18f83c3076e0c040dd8a2f145228f437c82c12512055451a851f0cce0bac1aa8a2502ea14ac51b82dd09e628e42be8157141105d624a8569099628dc16e8a3882ab0ba453b8495063229bc19383c3037e025c2ca85310bea15a42e08a3714821a2c5064141837e0c9418d815502822eac0878bb30a5e04ba0aac325037e4a320a0c1bf251504b60ad8149028200c4016802f019603340dd80c7012e004c008801500560c0c0968a23149a02640cb81990136291452881e302aa1bcc37f8701176e296c0ba8a1914a505d63818a59079a293c30e8d0282ab0dac44881bf141e171c529834b0bb6178c2958a55021e0b745248a57072629b41e5829302ea0554007842d84024b3a0bac1bf02ea061421684250121171e1b58495037e165429885f50306061c2dd806314aa043c524839307960a4c97341e3948e078c37986ff0e022edc95d8a5a83c7291c52681bf141e078c529834b0a2a14ac29b8a5514b6043c1878667149213cc1c9857f14ba0dcc1e5827305e90d2e529849509960d2c52b82dd14a9078e526853103c50d2e24a81bf0b764b8c2fa41e3949a125444881bf0b2a17d42dd8a55021e29241c9834b07960a4c0f18595037e3ed41e681870abb018c048434b949a0d2c1b7837314862edc3d283cd149d0c0e0ad81bf029200c401680cb019a06ec04b8013002a00ac0968303145e227404c81970332026c5398ab9052a15741b585d10796171c1cd838d072614542f18ac715562a640878abd0a5214b455d8ac30d0e2adc55f8a6d0f46) (ReplayFast.packedGroup 6 0x1c243868d2d1a4a34ec3cb85550d7e0902052cd190dfa1c043818c630ba22b8418a852703721bfc63286f317f209a41328d2d1a761b2c3668a0c809b03341d540498dfa1c0c0268049014a029c322404b82120bd414540498e021c0c2f883c9078e03a402580490c290136381870110620b14026860c8f6f1c0c37e85f101961912162c2c50e3f1c0c380860c858b20c416286fd0e06280c3808c630ba22b8418a852703721bfc63286f30bce0f241e183bd0f6e025c0118a231896121452d8bf901662e8c2d7871f074a0a245f48141180e199407886a9169220f40c18725026e290238fc6fd0e021c0c63185d115c20c5429381b900da1bcc1e183b501b21cec38f871d0702210252dc6fd0e021c0c63185d115c20c5429381b900da1bcc1e183b50506036439d871f0e3a0dfc420c84105161a9c34182fc94471edc011809710621bf438185d115c2280c162870118c60c5429381b900da1bfc63286f3016a02dc5d18bf9070a0a0c38f80d901aa1734245811b04a206841e68773189e1c94331883d0d511c7e37e87010e06318c18a852703721bfc63286f307861cec39e871d0e3e21043e386a9075619941ae8c0702822fa23dbc6fd0e0617445708a0310620fa42f883c7076a1edc96080ca8f6f20c437e87030c8a1c861e383b525810fa600280030e061bf44cc87010bbe0f241da802503622e8c1f4860d18b24c0c0858c4b01363312162c6fd0e06280c00280030e02318c2e88ae1062a149c0dc89990de60b143db848b090a123c1288c4b187e4c0c5118bb9007204ac63d875d003e1c82511c7030dfa2664001800526061bfc632870118c6013452d83cd016e313c33186411446341a162c6fd0e021c0c63185d115c20c5429381b90de60a0c146828917f22ee45f481fd058a04ac63d875d00421c863908cdb108e297c34186a68f6f1bf43818a0300061c0463185d115c20c54293806d0dfe3194536803b187e0b145f48091011a1edc33183cd189d1ede1de85e70792060c37f86fd0e0631941ae870118c6174457083150a4e06e403686f30d5221045318cf10e3a2e8c3e2814b07560cb461e42c580560f0c1e386fd0e0600e45dc8a73046e07243808c63062a149c37f8c650de629bc0a08c070cca1edc1624a738e061bf42ef83c9076a008c0fe8cc103622fe404c8ba294df1bfc37e870318ca179c1e483c3077a0d7c1ac83531692301c61e81830282052c01181fd1746330404c8bf894db06e409580dd14cf1d64421873a94c706e442088470e3a1c8439d87c50eba03641d58197024d297e38186fd0bda177c1e183b50a220bf452ecc59021a0a2a1f5c55318bd0fa638186fd0be20f241e383eb00420fa462580e9187e280c01d809b18ed296e37e87030be20f1c1e480e91406177c242848b18960944223847a8f771c8c3dd4a59868a30f252bc65f0cca0b3c6034761836e04ec2d2876102f1295618a86a50256211c529c81f0eb9293e0348a4e94a31c0c37e82790c81293e011800e949b0d7c0bd47e38cca1f8a3c9cda51b2a0f0c1da87931a61292e306804d0c1d1e4e17a8792949328ec40a4a478eb2210c40c4a458e3e1cf2521c5ed0bbe0f241e183b524ce00740d84a418ee6067a51ec82b1477219c3b94839909a20e251ac7010dfe1bf432b86990d3619ec26f82d7056228c625691f7055528be38086fd0d3500c6031803094571e1c513d1df0555283e11881e88fb71c0c37f86fd0fb6283c6324a258a9a146a511c5f70cf107a60e281e89433142c34c4a158e021bfc37e8c670d12316a507c62117d51f6e38186fd0fb528266d391e31b2d25de38187010c291f6e30e862917d11f0e33291ec8f6f1aa43db885b107d094638186fd188a1bfc62486191b4609446b986fd0f86300c15c8d028f870f0c1de82ca8f7310541e947a18e061c04114860e8f270b8c14542c38dfa1c0c62286ff18920ef41e3825104c22f5c30f8d730786340c1618da28e731c8c3a042c385960ae4601425190620f4c3c9806d03921bf437f8c490e0631143dc802b00a628040dd82910922037439c871b0f420b0c60181e117ae187c1ae825085871bf43dc80551596014c5008701188e1bfc624866505851ee637e8701188e1bfc62483c3077a1ee432f8665059e300a3dcc79300da072438086fd188e1bfc62485f10bda0f241e383c30f862804074806112ee2ce4049858706be0784601830f0f7203c43ed47b9836e1ee24bbc3c90f261bf437f8c490e0631142f683c3010a2f5c30f8c91026a340c565811b1a591f0e3c985e707920ef406387c303c20254048806303051f0e37e85ed07920f0c60187db05871c0437e8c47061e1bfc62483590e06311414881bb03921bcc2f383c9077a149c3e180f11672060c504871b0f6e21641618977141b0eac3e2871d10821aa24bbc6fd0dfe31243798977171e052c0a68c2718860cbc2bc86d492ef1bf44bb83c3076a0dec1c28381184e2fd4145814f03fa0bd2504c7010dfa311c18786f313e320fc35447c38e021bf46238527061e1bfc62483590e063114248829103761e4c03681c90de6177c1e483b5058a1edc38d87390eae1f0c06c81270756025c0cb81b1171d212e2f883c9078e014c07547938dfa179c1e483bd10621e4c0c38b3890631c0c380860e8fb704d456547938dfa1e4c60186ff1892)) (q (ReplayFast.packedGroup 6 0x2b843808c630a4e0c54025448b9a9e10ec652428b836e0a2a1f5c0a50e061bf42f385df07920ed409b81ad174604ec2b68c5e851704ac3c58176814b02942aa87030dfa1c7462f856500d6012414587030dfa26642f685df07920f0c1da800f003a00840d8850b17463164085848a8517159438186fd133217b42ef83c907860ed491f813117462b84084810b0516316417c850b0d2a17f4201842907a502962aa87030dfa1c7462f806b009200c44cc85f107920f1c1e183bd076a03ac94b8a0315c20294002923f17460424085828b18b20be434a85fd085610a412e8c4b017a09443ed83e98136334a052c7030e02183438186fd014a313c3c187030dfa155409b83e90e02318c1e383b5077a0f0c024929715c20c54293871d18be159437f8c6506be161c0db86f3023605dc3b5871b107e1aa4353865f0d061972052c6fd0e021c0c63183c7076a0ef41e1929715c20c5429386ff18ca1bcc33180a507d50fa637e8703078e0ed41de83c300924a5c57085f1079200c40758a030aaa1c7462f856500d626642f685df001e0fa4285873318b2042c5d147838dfa1c0c2f883c7079200c40758a0318e601cc1e682c28e3b155403586fd0e0626642f685df07920ed438e85a10b4a167c6258ba318b206c405a846b0a1603b4007471d8dfe1bf43818c650e4a30f435f871c8e67177c1da83c903621c0c38086fd0bda290c012802315c2142c34c8a5e8e4b0ef41da83408e3b155409b841b0dfe1bf43818c6506be161c3808c630de60f0c1de8557101a1c9442b8a570da9155638186fd0bbe0f241da81ad1746155462f813b1ac61bfc37e870318ca0ef41da86bf14b1155637e87030bda0f241e1848b0aaa1bf438183b50bbe01241e481ad1746179c0858c590e3a313c259856a8e3b03cc67045558dfa1c0c1da85df079206b45d181390ad230f2245c13115c110f61af85870daa1e8c352414f90ba1c7440184cc8093053c01887030dfa0f1c1e183bd076a09845f48049087a092c951443d80921bf43818031077a0f1c0a78261049a2fa2024c6fd0e06053c024871b10b21bfc632835f0b0e1c0463186f30fc61b643998c06829f053c20a814f046225da0a7c7030dfa012438d83eb189e1dac245814f0dfa1c0c1e483c30bda04d457080f1180e17c41e3803101d6280c61f8977087a07840388be889171bf438185f1078e0f2401880eb14061bfc6328587036e293403982c3079a30fc37e87030be20f1c1e4803101d6280c2f683c3026a31ec01d8ae087d71bf438188010dfe31942c3870118c6198c28f84cd0e061bf42f683c9078603cc1f5443d8dfa1c0c2f883c7079200c40758a030bda0f0c639803b07d704d4570414f8dfa1c0c2f883c7079200c40758a0300921c6c3f5876b0dfe31941af8587036e179c2ef83cd04a201cc2458179087a04dc20d8cbd0ada0faa024c6ff0dfa1c0c632835f036e00c43808c630be20f241e38757107e012460385d115c2149c18a8129024e00ac07980eb189e280c01c803b177230fc0a781c903c22fa40388289079a094424587a4829f1bcc1e183bd05aa197c35440498eae1bf4381870118c601242e88ae080971bcc3544049861e06dc29380f1024d00c637f86fd0e0631943808c6300da174457081b90a4e0c540258c070aaa1e0c2aa86fd0e0600c45d180490ba22b840dc89990bce0f241de8183026e018c0a787c5001e30f442b815106f61c9462f87730b4a06723e2c6ff0dfa1c0c632870118c6012c603866506b201244cc86f300c6053c0078c3d02a2317c2bc86bf0da9155637f86fd0e0631943808c630096301c3328031174601242e88ae1062a149c03689990de60f0c1da810b0212316414582f90d061a54352883f0e361dac4188b490f8a018c00780ed0cf61552418c1b90b0e03c452647c58bce0f241de81828f1f20cc3c7404b80960f0c1de87bd05951f0e38086fd261d1d6638086ff09ae1c9e32c86788e13018c007414790861d62018c3c3076a00c417c80490dfa1c0c4cc85df07920ed40d891c70dfa1c0c1da85df079206b409b86830e02318c2e88ae1062a149c0dc806d0dfe3194379814701da2d242aa858706be197c0bc87270d4900c637e87030ba22b8438080310d36195c32d85558dfe1bf43818c650e02318c2f685e707860ef416784dd0e1100c6145803100921bf438189990aaa003a3c1cb490b0e03c4526878b024d1c363e283aa8aab1bf4380870318c617b42ef83c9076a15543448c590a1a03b40d640318792018401845558dfa1c0c2e88ae10bda177c2aa80ed1a6e143438645558bbe0f241da81ac828f179c1e483bd028e060a052c71b13e1012e02486fd0e061744570899907860ef4052804b0aaa003c3e182cf0e061c0437f86fd0bda177c1e183b50f060bd433c828b021a316425a8a2f0a191f0e38187010dfe1bf460387c30dfe1bf43818c650e02318c33287928f8719ec3c1c7030dfa17b42ef83c3076a195c32c82fd0a1a2972386c10d18b11c2662787c3180d155637f86fd0e0631942f385df077a0ed4030806300ca0d142b68cd7187a1afc62f404b814a1bf438185d115c2177c1e483c3076a025c0d8804b17450b162058058814b0294066c7030e0247f2052c0a504c6346469087030dfa1bfc63287010c1e48a4105845103ea18fc3c187850c2e) (q (ReplayFast.packedGroup 6 0x1afc03f4859995609346c946818d762f3a1f3c43b049a21021e4c41b0bce0ef41e4818507ce17c422787030dfe177c1da83450ada27c44e38977091627cc5918c230d023092245c41b0916154c42c49778e061bfc4bb49c793e217c420d85e7089e1bfc11c89ed17e61af44e349f18836179c2ef856d0dfe27c424588590aa621724f8c41b0bce177c2b685f1089e27ac4e349ed8836122c19d885893d72f2c3608bd4938f106c2f385df0ada17c42278cbd1ac6376c8de824d179604fc5ac497798662cac61b868113e9122e2458d5690bb2f3435e8be690b332f421d8dda9083491c11f483193da27ec04f89cc9007026c04e8b64900313140ad47eb836e03cc188812a8fc70a7407345098b7a14223efd1b904751f6e25282a501d11e4e1b986de897b124c25e47838936162c2fa464f8df6193a326c2850c9919de33b85930db91dce37f83230ce61ae20c3c1bf030d1d7614e825c8ba70d7c36b45c98ba6172408585c7033a1d0651d87548e4328ec42b471f8bb2177422747098a5616ec24a85f48d2b175c52481a08ca306dc1a8813d02ed171e28e810b024d12e615d82bf1fd50fa618a85270bae291c093413580ca10ba065c52f026101fe03f83c90be2179c1e383bd019601840338069030a04d407583e78be2179c1e383bd04ba113c0524135882a04ce22783d2819701fc3b986ff0dfa267c1e485ed07860ef4065800f003a008c0998ae5059e1e4c09a8c09057a347408d8c828627348408d8c8683070b740fb41358dfa1bfc1e483c300fe17b400e813315ca008c066870118ce177c1da82f5183e04d40868c5b0a1647cc28841358a4e0c540dc86f3024e347468c875d05ca207c42386a681970c4c3b986ff0dfa1c0463383c90bda0f0c1de871f1a0e105409a8ae50306314433380ca8627001437f86fd079217b42f383c3077a1c7c20a813515ca060c62880f3169619440c341838ee617b42f384dd097212d43c1869480ff033403f41518cb61e0a040c313043501fe3b986ff0dfa0f242f885ed0bce0f1c1e183bd07ce03a4502807f026a061c5728b4b010203c4065c2cf1811020664f8c7b0192330203fc6ff0dfa0f242ef83b500fe06c45d3407f8dfe1bf403f806d0be20f1c1e483e701d228143808c67006217b42ef83c3026a2b940408c41019600e45dd85c7198233e404c809b189a48a423d8ceb0f7a482a065c3e70dfa1bfc2f883c7079203a4502807f0bda00c43808c6700da0f0c09a8ae5010231043818c7b0b8e183a040c52709220a440dd803b01ba0fec3a087cd0fbd01fe06586ff0dfa267c0408151174e01fc00741518792177c1da81b081031bfc37e8709188217c41e383c907ce03a450287730dfe1bf41e485ed0bce177c1e183bd026a060c57280ed02a200ec26e850b18c2323462884a918b501fe37e86ff0be20f1c1e483e701d2281401885df00ca01fc040847b17d63124626862107d11c2606583e70bda17c432886fd0dfe0f1c1e480e9140a177c1e183b5026a31ec5728039177606c466d87b7174e042497a8c1e8ca31dcc37f86fd133e0f242f685e707860ef409a818315ca018c00780ed23ca0b3c62880f91811174607687088b8f1dcc37f86fd07860ef45a580f301e2314460483cd05aa078404a43e7882a1bf437f85d115ca310401587030e02185411883e70dfe1bf43808c67062a1dcc01886f307860ef416a8c090b8e19421f3c6fd0dfe174457285df076a0f240d88ba7188200ac1f38d148b8f1bfc37e85df076a0f240d88ba7057e0f9c66d448d9baa35cc15f8d0287cf1bfc37e870118ce148c018848d0de617b42ef83150216316c28886830b8e1a9a065c71f0e0617c439083e701961c0c38083c7076a1f16960860e8f47111c04847218dfe1bf462687c50f46281438183c90bda177c1e183b5026606c45728ba7013631dc01c86450e422eea3e2c03109061bf437f87a3140a0a440dd86f30792177c1da802b03622e9c04d864f01b61e9641a873f903e1cfa3d1c3c90be20f1c8eb478b8522124406c47738ee6105438f47738e3e100437f86fd07920f0c2f6813515ca1d643b947838e021bf434c47738bda177c28587010dfa1a5432b86988d2b1bfc37e83c3076a1a52328c48d0a46194234ac2f90d291cf611b860e8d2b1a5460f41738376026c2d780d90e6e1cf443388330ee61dbc0cf83a102e51df62c38a4d0e461b623b8c40307a51a5637f86fd142a1a5462d476b8cae28d426286788e67161c1af86d902ee1c8e430871d903e1dc238dc6570bf91a560868d3685870b0c5a38b33027e2c02161c2c3171204ec61c465d879a19e2128c25106760cd46d543eb8e461df2128cd63066e351a052c2510fb60292161c13d02722e7a145c33b047d029637e83c7077a32dc12e804b8096271c03b89ea809701cc03a8b10809310041ea40318e061bf42f383c9077a00c402481871691012601886fd0e0617c41e483c707860ef41da8049009603ac94b8a0315c20b0c128807318e6046c64f404b814a00c42f885e7051606dc37f86fd0e0631942c3835f07d6012c0bc8031078e0ef403b825d17d10b0e2f380a5006217c4227428b889e0b0a025c6ff0dfa1c0c632858706be00ac1f585d115c21c046318527062a0a2c025865f01e2301c2aac3c3077a0b3a025c76b0e3620fc37e87030ba2) (ReplayFast.packedGroup 6 0xf2a630cd531aa20f2a0f9cc61041607ca3c3c2e5055507ce0f987850f0e46fc8ef823d14aa0aaa632d2350479318e15e8aca98c307a40f382b104860aac3d8823c989f13d46274c5f8462105402e81e907aa316e1908c598a6a04c262bc2b103d12cce5f981e895af2ccc56b4c5589d20f82629c49707dd3146111820489c7138c3734c4f85da2b42626c4c5095d08be1178c4b858e07a23f1c49f0fc531262768c42988f1e743d98a7e971f2e3c3f44c4589ea2b42621c2e715a1310619a8aa4987f105460c4c3d84c6090261cd1df0e1d30c618e86b8985f11845b1486788ae219a613c23f18471ec41564c1f884210dc1eb42ff8976137c5e442fb85fe0ebc17d486790ce0f7a60ec3352421306e13181f89833135c1ea4c1589ae0122609c2e51c493046308860d18130c9c35c4c0788020f4a601c4d707ad2ff6113820497f3093476b4bf580261c3a5f9c2b105552fae2118be9a4c212ba5f3c3b1077e09cc11282f904052f5e2ff8f5a979f1c5c3ff84ad098a1c5c3eb8bc987c22eee1fa83d4977313145d64bb78bfe441a5dac22504092ece0b181bf02fe17d25d8c4c909591cd639a879c975b0d2c2564bab804e483a5d4c41507a92e8e009870a971f1c6411e4b6387fa0fba1e7c401079d2d4e00a8712969f0bb40fc4b4b8bfe4102545ca8b08412d263bd83aa968f11440c480c496730b9481b4b33886e2b52591c26b03f12c7e2ff90ec96230f541e985290b2217d2582c52d0d712c0630090e495cb12b4570c3f5098a0f5256fc53d08412b76135823c953b153c54e4adb8416079a56cc62708412b5e22b91cd083d2b561e983d707ea13141f08ad3a42e12b2568c11b00262b3608a92410e1d2b2e38987b305552b2638b87e9083d2b1e0098716958b082410281a315870c6417c4ac1858e087c0f44abf855603e4256483f907e1e6436a444d889a0f5a55ec0130e252aee16b8208957309e41024ab784c608f2559c54f10520cd43fc91f9237e0b5c120826304111cbe06480110e161cbc03c4aaf866a2aa253fc33514eb0ab411f8a558562090c0f54a4d86c60972524c81d10d9280e228841e90cf107c42dc3f5086e0f4a426ca030e0d03de07f80f7055647d408a48438806008402c483b8876107a419c54f066a108c15787b50fd120a62a784b090430e0c96441a9836e06a20b9c48502e510f637b843c87d306e41f4477d836e1df240fc6f914a91d862bd8760884f0c642134733836e1cca40dc1b724bd20668f98a7e902701ac53a47eb8a421faa326c6fb0c991f7652480308b8f06e42e345d38dee174a3e6c1b714991aa637c86a88d4f1be43534179836e05e20bbc1b702ed05ee0db817a8dcb1bd437246e78dea1b9a371c6f50dc503560dd80d481af06ec06b46a58df21a9206ec1bb01b903660dd80d88c971bec325412b837204aa093c1b9024d04a60dc81288dab1bdc36a46d98dee1b6236bc6f70dad1ea63e687a88f7f207c3ee477b903e1dea38bc7bf0e2d1ed63df87b48ea71efc3a9476790261d9a3a8c8130ea11d1e40987468e57204c39547f390661fca3f6c8330fd91e9e41987a69013210c40447d990861f62407c85b101d2036433880c8ecb20a43b2474590521d12397c83b0e5d1ca642687288baf20842eb48179036175a40ac8190bad1f2640b85d68f8f20542eb43ab8f920eaa382c7c70755000638280008e2f1c5c00047078e0e00020cdc1b5033506760da819c833f06d40cf40db8376036a0d0c1b5034112f62da84bc8cef1bfc33b47938dfe1e4a3f1c1c30fc5032e0e080ca8f1706ec3c546518af619423f7c6fb0fdd050618f8140955b0c7c5a740eb838603aa072c1c301c903a60e180e881cf070c0734181837e06020c2c1bf030906c60de81b0835b06f40d6412f838204ba098c1c1026108160e38204840f071c1034209838e0822101c1c704051ae638086b883cf07140f341e5838a07920f5c1c503d506ae0de81aa835f06f40d746f18dfa1bc236fc6ff0dbd1b7637f86dc8db71bfc36d47db83861f6a555c36f25bd1e36421878c95530abc3d8823e8f970eac2eb93010f951f063e083aa954f0eac3e687ca954b0abc12087b1a4e21ec2551c477004a0fca54fc06101be024254ec421095e2a6e21b92229533037c05e4a9781be02ea546c423151749842584a8989d2153490d48538cb217f2425d1c710951f9e36388530fcd1c3e3878000950347043d64a7f8e021bf42f685df07860ed417a850b0d3d29f66c985ff1b2929ee2a884ae94f30b5c26f89ec8e6b204c39a4a7789ea0f8a385c70b000129d62b2843490a320a44284a6f9b8629bc6f14a739b160bb46904a6f89d2374a3fdca6f0ff6354a537c5510a9a353a16fc5e70bbe0b7c2b64a638e061bfc0188c5d0d7a30ca52fd22703f1271e37f86fd138e25dc61886bb185d29762a68a5ba3b6108a52cc5530845271e37f86fd138e30b2523c1f914871c4c3c44a2f945e291c6df4a2f948628ba52bc249047d2926381870118ae1a1c60a4a479b6613b46904a4389d213d46944a41800209048df870a946b1144504c2630c8927ce4f98d1914120b9c6c34a2f9b9e13ac69b4a239a3213ac6c84a1589ea28361f187cf80021f3c42687069407213493f49f394120b941768d1c93e31af435d923293db48bc0fc49c798a61af462a49778d82))))) (q (q (q (ReplayFast.packedGroup 6 0xf22128c48d0e021c0c3078151078e0f0c1de83b504a205541188c811b3649ec00987130e161e746e74251878e0f0c1de83b50f7a09446ed8601254109462f885df00fe11ec528872505be17dc1de83c70f7a0964006848d014e1bfc37e84b503c609445e6868117a112d62f685df0a16286425a448d80fe186c2aa87a10f7a123225aca2f138d12362f885df08f62944053827904120b5c2fb800d08a2054438086fd07860ed417c86991432137c0f18759096a37541eb8437083e31743f2848d23be092c1578d648aab090c38187010c1a0fd4307820b02aa08c42aa461b8be2177c03f847b014e186c42c815500c21b3e0e2800e8c37071c3de91c70c750c0e1318b8e80ff1c0c380860f0c1a082c1fa807f02aa08c418182430aab07ac2aa8d8b0bda177c2858a230c350c0e03f87010e06183c1da83c3077a0f1c0aa823119020c0c11e879d0e26004c93d43038e061bf450441558e06471203fc7030e0218341fa860f0dfa1e843de8645243a098c13c81fb0bee1a6c2f883c701d20ef412c81c702a2055431d8c8300fe1b3c1258db719a6115c67891bd086e0c0a367c0a702a235ac3678a89237a35c42e88d3e82ab0ef41e3825902a2055438186ff0dfa2e3c5ec8bdd17b618746eb415582a21b3c30081548d9f35ac22b8cca8c9b18046b540b789ea0bb40c140a7819a029a059c2e30555029e32680b30d9e029c13180b7243a17dc121823d0f2e46dc1de83c704b21c0c38086ff0c1e082c0f0867b03ea29f2053c6cf077a0f1c05982590486054438187010dfe1bf437987b70c8219142fb80b5014e1f143e887dd0c1e078433d8dba8fbb1c0c38091ba8f8b0f1c1de80b304ba090c0a880050006179c8df9213047e28d420f832b0a7a10dc279879f011d1ede38186fd0e791bce38186fd1b6e1bcc39ec4510c891bce38187010c1a0fd41ef87d1237e484c6b98dda8d9f19341e383b504fa1eda326c3bd078e02cc3de82588167193401380b30e061c0430781fd0f6d193632687030e02292c367464d819a079c11880b3005115563ac8554816702cc38187010dfa17b42ef8023004a007436781e70416193430683f50c361444285865b0d360b5c5e0461b87860ed469282fd0de61f743e2873d0c36364a3e2c3c3076a349417e87dd0dfe36dc539861f182d1cf60c182ed0c3634b2379cc951b7e0f843eb8ac71a151b3e3818701078e0f0c39e464d804a008c26f8d25145e1d642aa81ea81670f0c1de86cf03ce07ac10587c50046009400e864d04c602dc059823d243a1e5c2fb91b713e2137c19e86f293e317b41e192670e021bf42ef89f10d3614445ae8be517c229a45e381090d0e34da4f8c2d703e22efa326c7c5003a00942f687030e021b3c0f3860d07ea0f0c9338023041607ac37e89f10c8219142fb80b5014e193434d869905ae137c5e0cbbf030634846438ad119f12efe1e383c3077a0ed468c8c8115a249ea326c5ed0bbe0f0c1de83b50a220bf432686f3945e1d64167464d8e061c0437f86fd0de62d744f18be517c62f845ef8a69178e06d41c485b109220a44293831524a2042432686cd1a7527c60a886fd17861bfc5e087030c8a11445c789f1177e376a3e2c0cd0f891b3e3818701078e0f0c3678023003a1cf2367c7030e021f14367860e8f8b1c0c38083c7076a1f143db415182a21ef46b686011b8d05460668d9f04c63634381870102a1367e6c687030e021bf40668daf0c1e183410583f50c8219142fb845107be1f5c91881f705ae1a6c6e482e51b3d349638086fd07860ed417a869e82a336bc307860d04160fd40fa87890faa0f8469284df09d613d46e281511b91475e61b81391689473619b8aa4a37b154c19d92329baf27c46ed4d7d804e081a367c3c7078600843674a198e021bf42f685df143101fe6eb824b1af900c6018861d00fd46d600f800e9e2301ac2b284328e6b1cd40514ea596fe2dc40868a2c9bab320c19d8d57049634fa612c065088e10c2310c6210c3e309268ec3f519e3115c92e4ca989be0f82641c3c707860ef41da8ddb04964a8262ec41f0fca477c1548cf11a3a2b44641463b8c76092c1268ca898771c0c37f83bd076a03b416f834318ba25dc61d4c3d8e061bf420f842108a225dc61e86449b9f484c6b9cd73146b1c0c37e823d146a108a6e5c22103cd36ce00892349b4f082c62b4b8f971e107a6d2c7030dfa0f1c1da827d08e218fa6cbc7030dfa11a431f4d9580420fc26c8d1d30841014e02980e89b0f1e643e44d7392ee08fa6b1cd9b1bc60b946d54d53884a159a21ec6bb08791b3e01382368c9b0a14326882b106a20dc9618aa7103a1b3c3734a8b8a9a2a2a6a8ca4303ed353e8e083de9a8f0044389486b8ebe21aa698c01f040934a619b8aa8875306ec40b8815148a051c06d83a9025534562c4856c9a0f01a40074d0386de097267ec52d0c1933ae013820899cf0e640d74ce180aa0c9493347cf8f9e0f7a66fc3f50c21336e18d82f699af031405e8cc5852e03aa660c6a30d192aee1318aba997b2a041554cb783d20da40b34cb583ce07a412182b1184d32ae19a91e8994b1e643a54bf385ae2fca64fc239055931de1268c76993b48d411f4c9384d647ba648c24d002e3192646c1c50bf931ee17382ae95b7090c56d4c77847e005c91a4c73835a0312633c3690526) (ReplayFast.packedGroup 6 0x193c61088350a4a2072382c0db148a1c125a4c109060e2d240d04569837a06fc36086bd0ad1358e0de81bf0d7612d625a8b869aaf3534651843b1aa9352e2238c2508662d7c1a483d29a7f163c37e4d3b864214d49334d378b7e06b2698c05d01d134b604585989a4b0a740754d2189b2136c1a34d1987e212541f947358e6a0902685c433092610d2083c70f0e8a477c083813d055933e62018d9499d317143784cd38b160f5424d8a34999717dc261442f888e10ba1ffc3ff07a932e626783d4992b185c21a4c87895e49343624c838b2632062cb83d698cf10043084c5d838606fc0474c3d8446081a61dc4ed23f1305e27484eb1a652fc627582e323f12fbe1fa820b0c252fae2ff8d2a97cb070c0de923a97c7070c0de802508d602f25f0ccd10aca331a5efc2b905592f76003865b0bf92f6e0a3870c97b30d7c36a4bd18d56184a5e3c7290e0d030e18f8317040d030606080030185102e2c7818684bf102c01083ee84b7096c1dc825e9787115c5064a67852212443274513862a149c0948a6701b5143e28985db0a1d2f0618a86a4977f17140d84bb3888e0f4a5c7c5310a520fc2129c25304aa0b4a33bc36d0ced2d7e034846b08612d761f9864d0c892ae60118ab896af185c2388430962313ac25640e5844629f43ed80e509461842567c22314fa079c3ed82530c222a3625180e894fb088400f8c5103d2372c539c20707260c5c0184a71873a17140d74a6f8b1a1b7a531c223064607a2528c537149714cc1ea4a37872e1bc251ac5b3068e14ac29483d4945f0f5c21983d30a6216d42c48495068d1f162d987c4944715345f54a199b0e1b522ccc599030d28262ca818693e707ac18f81e6845b08b40f449f1804e0fba4f5c02304f208224e3c1e706d207a24bbc22303cd217601383f290b31534258484b86d607aa023c11b008d20662a68a8c8ff716d42dd84c28fbb16dc37847d1845234c23e2c52b07851f0e1ca85bf03611ef62e185c50c8d1ede06380be8f47088c30947838386070400f87828f4333640b78d0e8f0b35040b78ce88f07088402b476b868205823acc1c3037a070456789ab013628da39ec5bf03551c9608b83e30e131d4c3eb47038b760d1a380c38f0b7205740d646ff85c6354237ec36f0f3d1bce31f80ad0c811a0629484b30a1919362de83970d2e1bc231dc3710dbd18be29d81308c4f18bc2fe462186da1b7a30dc4110c2517d61cd863e8be3162c2c884c08bdb024c047829d01d1177e11382f1040d00c60188c66879700c458843c780622eca1e1c0310f050ef60188708869300c465c4347806217d2169c03107950b4619b833b1f71029e1a383ad0691014e16983b705a100c605383bd078e00c41e185f70e061bf43208da50f7a096490e84710e02183430780530bda375431d806b0f45029e1e187030e0218341fa80310bee1bf43208da50f7a098c90e84511b2e08f43cb91c1014e0f7c6b540a78c02029c2ef85ed80620f0c2fb87030dfa19046d287bd0be20f0c2fb80311b2e19341e185f70e061bf43208263243a114438085ec8be30f0c2fb87030dfa19041318031243a11446cb87011b6e17b612092250f2d179e29e84510869177e19b8da28ad3475c5ce40538be20f1c02944b582762cc21e1c0310e061bf430b86410bfa071c6d2423b95b608ea1dacc39055d05565f78bf10d762fb2066c86b0c9d029e6ed8155019a370c6ed87030e020f1c1e183bd076a18341fa860125421d6425a8dd31b561e2405387d514de0f822aac4470f7112d638087030c1e082c3de8d9b03ee0b5c3e18d6286071144181448d849a08f2245c5b1071229c21e4c3890dcd0cf65fa924102210c4e57b810914350b7e5748b5f027a2d5a128c09b01322e3a0bac0df00b105562ff8dde82a305e43c58a450edd02c61318aa4815f0c5429386a70c9e1d7c4224031819a00c2053c7010dfe1daa052c84f0d8901fe42791bf047e18a43624031816202bc03f81510e061c042f385df0c1e1834052820b07ea15a42b680a704c600c4228815503ea1e243c287d523a646fc1f084df067a05d46f180b71a7505d60ba8d57030b0cec1204175847a189c61e41558dfe36dc6e18d4b0676154c61b824114c61e7430e8d908063029c131807f245236dc0188dc2814f1c0c37e873d0e061c0430683f5016202bc0528151014e00c46db81551aad029e03f87030e0218341fa860f041607b437e8dc30c8217dc1ef87d7246207dc16b869b13e500c60a880b1015e029438187010c1a0fd42f385df0ada00c43e885690dfe029c19d8553186e186453140a787be352a018c151016202bc0528569038a029c37f91bf2426107c21184370062122c3fd89770d76471c11f8621187505561ef8553244102c603f81ed0e061bf42f885df078e0ed423d827d0c8902be1e3807f03da1c0c38091c2814b071403f81ed014e1c0c38085ed0bbe0f0c1da860f0c1a08c410583f503c6499c28582f5103228bc4f98aa103060c4c67c407f80fe366c6ed87bd0c02361203fc251091a1c0c380860d0c1e17c42ef807f08f6029c1e383bd015e071c3de884b04b2471c0ba85f10bce113c0a886ff0bbe0ef41da83450ada061405289eb09162172057c2510e061c04306860f0be2177c03f847b014e05441e383bd02aa071442591c7001e097405780b100ce)) (q (ReplayFast.packedGroup 6 0x18cc3188bed18520a0c2d784850f95064e2d883c8831f20fc354412783820e8c558848b186a15a40df8b2b038627d40de8b8103660eec2f481270dbe475a093c2910a4e0c541af83e9032a064c0c783ab0e7e294c09343e986be161c24882910a4e0c543e585d70322063439c878b02de0fa2245c5690746070455881bf1656070c4fa81bd1702034c2f783c103660eec2f485d50a960c44183830d175e302c6008607155a30cc16184910b62172c36e86b90c16475c3418c210b0e149424545cb83822ac40df8b2b037a2e040d9865f0cea19cc61591d70b02148450c456981a631ba2a5c3a30c3217542a581c1156206fc59581c313ea06f45c080d303660eec2f483c507561d2c386873f14a6172c3cc878d1842173c5d780390fd630ac2b486dd23ae18142c385d3043630cc0e484910c3e03745e6806d04c1173e1d186190baa152c2e74619837a2e040df838907020b0c5568c0a8bab06fc1d18b2b037a2e041dd85e906ae0d7c6008b1923ad173e0e08ab1037e2cac0e189f503660eac2e5860b1841172e529873f0a4a28b22b4c65f0ce2475c2c386d48a97070c4fa828d05222ebc3038c328747034c0e181bd036606fc2b4854b02720d444e883a30b9617542e785210a3a14942938b95172e2e2c5cd86190cc20b0c36886e3154e0a341488b550c122e62371c1bd0622182c5aa46d18bde0f040de886f10c61b9434186b90cbe19c458346618bc20ecc34786f08c3306f40df837706fa2dcc55682c2874706f42a58139038627441a8856901a60f040d981bf07760e8c5aa8039051a0c4430c82c30cc22e6437d84910da20ddc5b98aad17361b8c53680dd01e21cec5b792eb0f1a1aa4040865f0b051b8e188828d007206f40df83bb078a01b4038816f05be04ac130875b03921e3c04046d186220a3401c83ab0da21cfc4054661838606f44e881b30c6218cc5c880c116ca1214401837918d61c1230cc5690622070c0de813913a20a3401c835103661bd41be86d1154e0eac0b7886f0e7e03742e686e6874706f42a58139038627442b480d3036606fc1dd85e90dc618641d18307062a0c345b98b9b16de181c5cc8491155a0b0c3b986830d262e5c2d486e510da20743308b198ce61b723b9c1bd0272070c4e883510bde1dcc6188661173a197c36a885f0ebe299a556c5e107661a4437846198a9604e40de80d3037e2ab41bc837d16ca0b0c3198b990d9a2e7430c8dd8955b152c09c86e3038606f44e880d3036606fc1dd85e9155a0a0c1488b651732182431a863317162e44161848f0b5a1b7c373866114912ab62a581390dc6070c0de89d106a215a40d9870d0756051c39f8a2d17162ab43058b9a960f1b545ce4aad8a9604e40de8569038627440d986e306a21c340a383ab0e7e28b45c5860917322a9c4318849077617a455686dd0cbe1aa2556c54b06a204e406981bd037e19845ce85d30daa199430f865f16de2ab416f4a2d8076123c4e1c12b101705bc06e46e3837a1bec37c8b990c0e2e6a368c039051a2f6c095454b837e152c5a286cd8bd20eec36f454b837a06fc57c837b0ad20d4c2a58b43062a149c0df81bd01a617841d98dd90d9a1bc416181bd037e2be42d886f70386270c0d986e316820a442488aa70f96212436886a88dc706f40df8af90b621bdc0e189c303661b9c434886d10de4bac55386a905061b4458c881d0c6a121459d46cd8dee06fc0e189c301a606f40d986830d4e20f442492c3154e0a0c1488b19168218cc37182c28a9715a406981bf0386270c0de8af90752325c01d8039166a182c58343a98752151e20a81c3038201621d4c01d19aa062c69c415580be00e464b40d7821234e2069c5e10766035c37881550d221a3c069833b037a17a41dd86df170230dc6168c0b021e34ac36586ab1a5d034e2f083b30de21a0c2f483bb0dbe06f40d981c10a8e15442a583a9108a12d437b80d3027628b47528b7f0a3a205440484f681a71bdc0de81c3036606fc57789bb16362ca408483070702147427b8d2b1016201c366874d0f821f1c0698128875306f40df8b8482ab035c2f483bb0dbe06f40df815507522e1609f813d0d7e2bfa1d4c5e107661bc434181c3037e29841d48a2d027626ec2488485165a18c459243a987522112597c1c3037a272c1488b8294c306f40df8b8502762cba25ac1bd037e12d2516c1c3037a272c2488485170618c45bd4845837a06fc0e08a13027628b21d4c54b0a8e06cc1d441278f1605bc09341558bc20ecc06b86f10d0617a41dd86df06760552330c1390b0e2e722b4c1bd037e070451c813914390ea637c83150a4e29820aac1c3037a06cc0df81c1170227d461b8b2b156230d437b8587062a149c3538845108e1d7c5338c330c6230a42d784851039035e2f483bb0dbe070c0de81b3037e070416186f50ad2358c5c089f5186e2cac55885b10b0e1984148828d050630cc5d781550c0e182431a8c35184230a4293803b091e026c40b83a9148a05bc06b4661837e2cac2f483bb0dbe30dc2c3835f037a2e042d8838903822ac40e189f50dea06cc6b28aa7109235ac6198661186a1814610848f0a4a1f2a330c5e907761b7c61b81c11562149c33086a89ad706cc55388370386299c4fa4d65837a2e042d881c11562070c4fa86f503660c4418a8baf186a181c61984910c16) (q (ReplayFast.packedGroup 6 0x1ee463f801307a610046a484c5010231b40d981c100da0344067825d175a2c2c5328bd51796167c27081710af6048c1bd87ca82ab07d46a041278d56183206ec6ab0c1d035e2ff8d5481a72b4c1f14081837a06fc0b2802d1abe355404086cb1ab217841d980d301ba2e044698b610d76035c5c440dd8bc206f41d986bf0d7a236c5b28b9f01af1bc431c871a81a706f40df8165005a357c6aa80810d9635642f081c30766035c35f86bd13a2236c5cf80cd0de2034c5c840d7837a06fc0b2802d1abe355404086cb1ab217840e183b31702272c46986bb019a2e245bd86f101a718dc38d4081837a06fc0b2802d1abe17a41dd86df01a602045ce8b870d820d445d380dd01ae0cbc6a140d7837a070c06b89d281bb07040de8a3f060e0c545ba8aad1749033613181c3037a114406640d3805a06f40df816503860eec2f486df1abe03740938b9d170e274c3608ba70c6618c406980cd16cd049e0de85e907761b7c01681bf02ca357c06e8d550bc20ecc3658d5902aa2e0446986bb024e2e220aac5e1037a0ecc35f86bd11b62e7c093c6f10c5a1c6a06ecb8317321afc5d040d3837a18c43668b92819b03040664081837e06f404086cd15fd033604e8cc6810306f40df8af915de059401686bf1abd00b60e181bd037e034c093802d027e04f44d7808115f60a4424880dd02aa0b0c1be80cc82ab03740df8127005a04fc0e181bd027a26bc0408afb09221bec0d983bb0bd205545338835103a15e436f8afe82ab06fc0de81c1140e14742938af70cc22bf206ec1bf024e00b409e813f037a17a406e8353069a2bfc3108aec81bb00b4093813f027a06f40df85a30586168457a863d15d60de40e08a070b3e2bdc3308afd062a070c4d7808115f6035e248829103664942040c127005a04f409f81bd037e02042d185a1058618c457a4081824e00b409f813d01ba035c0de81bf0d9a2bfc1a985790dee070c4d781c1140e034c0d9881d102a21843c887d90daa0204578803b07f5020632f81bd037e1b3457f81c3135e070450383c1077618143048afd15ce199401c828d0102160c57640dd837a07040df8a070a4a149c578860515f9035e01681bd024e04fc09e81bf0d9a2bfc1a986f7038626bc0e08a0701a606cc2e68485091e2bd457886310c6a18141618aeb15fa0df4141831509c500b609380d3038606f40d981bf077617a4422802d15de272c2b480d714c20c5406e85cd092212145c18b7b0c6218d436f82c316c212d41c3828306be138a06ec127108a035c5308527062a15a40de81bf005a2bbc2bd81c31396034c0d981550586168c40e85d710da1ce43a680dd0dce0e94516818f16ee00e43048b5082ab15a4093884501ae298429381bd037e00b4577857b036606342eb874d0e72207442383150386272c0aa8b7b032218cc3668b610d5212d4141809d0cc628b406c8b7d032a2dda0c8c1bd005a15a4093884501ae298429381bf15de15ec0d9818d103a20d45c18b2f0c9d063e3a687391385063601681bd024e16845bd81558c6203760168b2f037a2e0c093884501ae29842938315037e2bbc2bd81c31396034c3668a67096a20d4416835f0e7e1e640c785d30cbe198c332861d0c3e2df45b58b7903220b7a06bc569037a00b409381bf02aa037406b859f0b462dfc33082c281bb06f40168127108a14842928b7d16ee06543028b2f037a2e0c0aa81c31396182c5a8803901ba1cfc0c64195837a070c4e581bf15de01cc1e68b7882ab06f40e189cb0922123c5c1860516ed035e09381bd037e00b4577857b0386272c42281b3103a1f242eb88610f22494c96d87390e9a035c5c186070c0a2d445bb828d062228b206bc127037a06fc0168aef0af6070c4e5884501a60eec2f486490522035c32f86dd096a174c30e861f16f20b7c0aa8b7d03222dac1868a2d079a2dda0c8c1bd0386272c1e083bb032201b406e803905aa07845a8419187760f1413081e1079a18420aac1bd0386272c0df8aef07760f14079866d0f9a2dac0368261039207845a880390622086a06bc1bd037e2bbc1dd85e917b22e1c36e867116fa03cc266402d877617a436f81c3037e049c09d89bb02aa2cb42488291037a035c16186f5005a169442280d3036612d42bc8dd90322298418a85270f96207436988470d5106460e181bf13760ea464b803b00722c843058b02819b03343734155837a06fc06b82c30dea00b40e18127027626ec2d2884501a6070436686e7096a21a4436886f0af23764975819114c2181c3028155160506460e181bf137606cc18a85270d5220743698485154e2c9414186351625035e0e181bf024e04ec4dd80d3037a035c59686330c622c4c060809919a9035e0df812702762114069819114c22ab406b8b1a8323070c0df813b1376124414886fb0b4a21140d98527032206fc2bc86cd1661064640e818d906a193a016c1c3037e049c09d89bb108a034c0de83a5071206440c6838507020b0c5898b1b0c662ab45968a610922144c01c802d0e262c0c3c481fb03e23662093c1bd037e0e8c5c08127186606541c48385058618cc5f64195837e0e8c59581bd1702049c61986cd23ae0d7c2c381c11562122c61a8527062a15a40e189f501a606cc0ca82c30b621b9c436886f103a2a9c2428283185218d45f64195838627d40de8b810366) (ReplayFast.packedGroup 6 0x1d940a24aed872609f2575c105021a12b24e8c00513a12b9e8238ab91e612b4e22b8a5a959f115c8e74ac3a07a03b48104ab1886e2a7a556c263168d20a62758828951f092c3d8c33513a61ec48f04a87a21a03b48484a85866e090253ec0ed1fa129b6975818e94c3093411f4a538b8606b251fc2bf22ed28be405921716211eae3a187aa945b1c4c19a89f494530a841a74a1985723ad2509c4c91621281e0a287670f652816298853502e927e63d982ac8f1f0af43c7480f8012203c21a49f7862e0b2a4fac79d047d27a63ce8adc93cb037c02b49dd81be02324e9c335047d2746103820513970b5c05849c385c607da2f3c7d70ffe179a08cc119020926ee275851a90bb0af40824845800a002421281590179041e38b81070ffe12ba41fc52f025d209e06f8005104d17562a785d4904f05d41b8c37100b5200e4018056901f001400480df101e16e405e4825852e0b4a407c0050012203a411c26323a1208627583e2903f09e48e8481789d6487c588480f81be474405e880d873206b2405c4eb07c1200e94d81310a72016a3f5c5d90bc6142a3ecc5b51a291f3626f885c8f9710d421885b30b1615aa3e4c36904b11efe0df81c301191e568fb84ac8f270e6c34d4639888618e23c8c2091586081237ec6fd01211e3e19a82ac8e0710d468587028f17007c103477d8732191a3bacbfb16d2042c542477397fe2dac0858a868eb716e40d5474d8e9a2db40848a8e8eaf3cc419a8f2a8e9b043c0868a288e770a5c07447378e6e3c9415c8f788e7313f41a3458d8b1a1b6a39bc2bb057e3c6a399c54f066a480a390c54f08411c1690a81148dc708a402e46d38b12164421940b3857602ca368c06508ba110c21845e787c6179c25846cd8a9e4772354c2d70d411a0616b869c8c771abc34c463988920d1a317c56b005918ae3e284348c430a6413e461f89d62eb230cc4370865175e0b68243012517561a584ae8ba706e45a445cf8dea20822e6c38b05f10f1e03183c682e706ec0b945cb80ca352a072c0e503862b3a2cfca2f0861161e1af877c8b0706e440f430389260c0a2bdc6f70e65063e293818e8ae3161c5ec456f882232e22b4c527178110be032842e8aaf16cc340454b8b0e174a29fc3951a6d138e1b78d2c89c301a45f144b5873a33a2245c39d177d0fee3c18a7c87d30ca431743c987221f721d4c5970c750e8e29c8ce08743166c3c9437d80b20dc61928130869f1264073432f86e2164c36f4303892a0f4a16fc60304360fec3df879085ab0ec41df82f4858b15c42ec856e858713d41f042618a461a9a128c29304f90786142864e83370a541c981fb04f906561df83b90595063e18a86a682e70d3c1448aa6825704ac26692db0ead05c6274854f08590556172894082a30194219412189d22b52067c65b24b502062388c9480df070c0de800b000e02f2016c1bd037e05940e183bb0bd200b46aa806f0102092c0678d3c81030eec1e2808104b201bc01681bd037e05940e185e9019f1b7c6af8121019e054435f86bb13f105464fb86c11409033e090802d037a06fc0b28d5f0bd20eec36f806f1aaa17841d986f102a2070c32b80ce82a301bc01681bd037e05946aa81c302a2033e6ac86cb019e27da0a8c1c507820eec1e283b30bfa185c6a6854d18c2135c33c86610975048601681bd037e05946af806f038627d4067c3371a8503364068768810301bc01681bd037e05940e189dd13ca070c1dd85e90dbe357c35f89e880df00b40de81bf02ca02046aa81c3038201bc0668d4d0242000c0328069019e328c6638c7f049a026404d8059047a0fd416287971a9e3522090c4370c2e10ca067c06500d2328c0648cc6819b10dc0e181bf0836355c04a8243011e01841e98cc7013208f43cb879d2382474c0308cc70802219c6a4406f837a06fc0b2802d1aaa02040e1806f0486092c1268d3d194602340308065198e353404c809b03ce107c3f091b70446082c0aa406f805a06f40df8165010235540e185f30bd2033c0378d4d089e09440368cc700c2033463f801d17ca0c0c05d40cd84a2331c0e181bd024210843f087e9238246dc38c823d04c6033405d80250046343c6a48d4107be0f8c01e810f03ed04860a882510b4a17fc6ac81210c5615e40b8837b06a61afc0cf87210da905c61288cc7038606f40df81c123aa08fc22880cd0f2e1e7406091b704f235040fa8abd00720a340b98a128243169463683c1037e0eec1e283b30f16048439b857b0aea14fc51d8c61033e135c1bd8b2682a3209441391d30e32107c066823c824306cc0df81c109221e2c39b8a451476205c0cd819f02420e841bd8151142501be0df81c307760f1403791cb04b901be0de81bf02ca00b404081911946063c0b88b0900de32720c7c191194606fc587806f032a063c6324195837e2c3c0378cc7013231920c8c1c3037e472a0b8c0810b4a0dec20d81bd037e05940168d55194605c4663819f0eea1de44078a45031a063c11e879d0f2a208c31582910922351c06d418f838606f41318471018106362bc86bf0aad05c601681bd037e05946518d55019231fc3008d3d01a308c40f340cf837a06fc0b2802d03860f4c20083f51a92033c65191cb18ba35340308cf1198d033e01681bd037e05946aa85ff1ab20f5c66e83b307760f041e284d718c2)))) (q (q (ReplayFast.packedGroup 6 0x30e41564b31868606f40df83bb076636941a0806b02c10d0e2f08342962f004c00b8c7093b31a6c316860c8cc319846d34727802e1c5a330c1c50bd20eec6e386df0be6368c0e181bf1b322b8c22785fd00ce079c0f580030bc20f141d98da5068200b4111827d166211ec4ec83c1077612cc39386610c0e19124ecc3c107660bd4978869c936b070c0de8b171b9226d403b89c9013e27624dac1c3037a06fc4da809f135d37260de81bf00ea026c0398ae8962f27840398b1693c3070c0df89e100ee26fa598c3c10766141417a8b309b8f196c6d24dc580ce058a6e1c4eb09ea37326dfcc89023633ea6ddc027187936de11182029b5f10dc4204a0d821628326d5cadd164746e45914da79b321dac6d24b17837a06fc58b809915e9368e6cc83bb078a368c6d2c5e1077617a41d983410ace00b26d1c76b00c609723b5c1bd037e0eec1d980ed0ed5367e6998d1705ca346a6cdc1c3037e00240474d998bc217a42b68d94995b13ac2164ca3995a3284651833515dd365e118805e9a831c4c3ce8d971a820a2c6cc4d979b2e2b7466a4d97851627a45f04d95805a364e1dd83b3068136460e181bd004609e405d4d07803a341a065c325019536362c884dc8e131c241f04d8b80d203126c3c533097d36162978535097d35ce15080ea9ae30cec19b908c9adb14a42c983469ad7018c032856c9acb0ebc6b1c3ad0595357e1b686dc9aaf1a7437847278e4e0b3a432c32102611b562d486bd0dca219436a4b819aae42ec5c091829aaf355c8c885532179355e2a7854d2189116e1ed845a90d721ac3734d5580ca003a6a7c1c705e9353644d800e904b0e4c4124d4b853a095a6a1c1311a7314d41ea4d2d91aa003a68ac8d3001d31462528c509a07072c636436b86d60b2a674c29b1a05338627684ac99bb2c44570880a99a70dac0c34cc789aa30da611c3351846274a65cc3350f3a1ecc4e9877583b20ab23a6c74d0ee9325e206861098ff16242db834684e709cc112820298df3d247c485531f3131b6636909b212615348484c6da566154c2a8910c96bf2d7c8a590a30aa645025afcb5f0aa215348504b5f96be42aa381c6d30e0531ae2c584250ad9318693a811698bb143c286852b07dd314e2f1851094a702ec52980be86170d3418587c08f531ea44374c51854a039a61dc659000a2f8c25f4c378cb213020fec6ab0cae08040fe869b0c66037261ac2ab0f5a47041614c3387260a641694c31844607a2082c11b00260412614c65909ae12fa381c5290e0530862c485290b660d1a60ec67d17ff2ffc33c4be397c60f52600c60d05462a4a5ffc36d05952fee1ca82f697db029c1a0838f02c52fa61b082ca97cb19d43094be387ae1f142604bdb863e2f66191861297ab24b449883db12692f36127890297971014629860c978305842dc8168977f071c8da4baf866e391a5d3c6ff1b4e2c0a3a0c741033d174e1c085d28b9f16a42e74ba5838e1c6a023c013008d1b8e00f86e29743334c1eb45878dee161a585c02316152bde0128af683c3120c0f04175803a05d2368c6170da12d3606f801d00b5085610a82131699291e1358a46973f158c21a4b7b83d62dec0f342c184d60b025cec74502051e2e23483f2845308a43c5468189be1a025cdc5bb0d4118ae034846b004a18aa527c1c7149d0b1e1728b22845b0b1c1164b9988a2034a5b7c7d30fae477c91887870fbe48423cac4e90f2a12b43fb87ff236e1ed43ef87868d1b1a341fa86a30c251f7e15882a716dd1e562748795242108ee3ef82b1055a1eb43d791b7237e08ec0fa47df83d207ac10582430fbe07d25cbc5290d392e560f481eb043e094a13ac2f304ea08225c9c1b5037204425c8c6f50dee1b0a594c2e3165120a61a588289717185c38d4b898d921c3a5c3c6570d5619e2364d1df10a20ab436486c4970b0b9c61d4b838672481a5c0c55123151dfe3bf81de96ff14f49034b7d987230725bdc2b10416479a390c4370e412de618c82f696ef0cd45b34b7585ce13b45184b73a4fa481a5b7d1fb03d12d0e27684ad05c62d0a5b6c11b02292d0638987890f662d025b5c33716cd2c6619b8b1896d3062c0a247218a9e2fa43904b6785c60ed25b2c33707692d862a68337246513e640384f8960f0cdc583462f866e29021a1c3b30bd20eec1a1862e96bf153c8a247c9853a1f225aec0df1c61013602686a496ab0cec91e4b0985ce2c225a8c2e305ce452259dcb3b0e1d2d261258aae8c570fbc31583f2968b154419c8aef83162bbc3874b438fee1ffc8db87b5168307dc6d387869677490408b4b358b2a17b2598c6a10c6e0fca53fc70f0e2629fa597c34300592cae32b8b2a965b0fac4374b2b8d5619f2315c4e108d618ac5af4b2983ee369c1554b278d561a62592c26b23992c862a9842096332af43ce87b314e90cbe35581eb0cfa0cbc33d4b13938e0b3a587c337215529ce628822303d229cc0f340c3818600c253fd1df0f3a29fa585c47704f22d744f54b09a0620b8c85446c98d920ac433f4a4785c6291a424c2bd220d1eee3dd8848960f48d491e4b0385c62b2a57fc361059d2bf61768ff4860b0af41554173860a05ca57dc24b04792be61db813088eb11d4231834695ef141c23a83f2940f281c157437d86fa016a55bc243156d2bc6283847307e527a638989e895df) (q (ReplayFast.packedGroup 6 0x1bc0218c17038601ec0e08343108602541e38345079e046c06b43cf945e2b3403d43c7945e10b46d0434585ae01bc0218c170686138417e81c10386210c04a81bf239628bc03d842d05c632cc6c780c91afa082c1a2811b17790d16021806f182e035a1a1c04300de305c517842d1b610c4e3d98c7a818328bc2164095945e10b46454043945e070c0df80c1008636b438b87e9084210dc6d18095195e10ec6da404387760ecc6ea804319f6343465f8da30626326c1a1826319da28bc3174343945e476c6e943138bc217a41a240439b4607040e1884300de3694076807b0bc217a41898ccf1b7e0d0c0218cb1068b35ac3df40438382070c4218c8900f636fc51780c913561c1c28285570e522eec021434380de17bc2f081c3037a06fc2f981c1078e28744d68a6b00e232c2189c3bb0766375403d8a2f0e2e1fa46d18313023636946d18a2f03861c5c3f481bf0842108c21b8451012a0d0c0e181bf0382286c4d58a690eb201c464c43438a0a155c1e743138382070c42181bf084210dc04a8c710876323a060c06f1b4a03b403d81c3037a070403383130182210c0128dbf0f4202f2060c06f1bb20cac51780c11b590c4e0378067145e01ec1898d911b122b341718d9c86273694012920f00de019c0e181bd004a02f407689fd0a0a155c1f283d485fb28bc2168cd081af28bc2168cfe80df17841dd85e9076629940378a2f038606fc1dd83b32396035c6f08d5b19761c2c3b18d09068a00b419d8b7e81af035c54d81bf0386472c17e8caf145e01ec38587631b8217841d9806f0de20eec2f481c1138233d436f8db50c0235a450b8c850236288450f86bd0d76481a17ec07b01ae06fc0e191cb0bc228bc1dd85e9076613d442683f5068a00b429e856b18322a441a183c10bde01bc2f08a9b0a2217a41d983bb068a00b42b58c190d7214f4517807b037a06fc0e08d0d1bba05bc8ec860306262c743d887a305f90d0e2f483bb0dbe34042f083b300de1bc42f78a9b0a2228bc0df816f23b22cfc35e8b3c81af0d0c0378a9b1a923714517884d07ea306406b8d58965f13d45e44af388ae107a54dc3bb07662cbc2f085e90ada138457983b300de17841e286f108d2191c54d827c95e7185c2f085e90ad92a6e5d58557009122be1318a408f4311445178a5a8d9b1b3454d85d48f0b1d940a145478a9a1082037caf31b320d0c253865b0cc2185c2fe8bdd078a0ecc037827d0a8d01be238806e8a8f28bc1dd83b3067e00b41e082f5115e14f400581bf0386472c0de83c501761e842a381490f0a3502457c07b037a06fc0e088b9111a0424457478583861e140388875162f21f40f7887895e7071c1a1865b0bfa185c6cc4a658ada2cba517ca2f038606fc8e58da315c63662517ca2f14ca005c00c8ce294cb28bc653801b193528be50b8b1718f1285e0e181c1082a365a505c4c5145d19860e285fd0c2e19824e6c2bd0e99040608d8bf50e8a04024e4c9a7134201cc4d1c077134526860e181bf0382269c5058075134126be4d789c8934f06fc0e08a17038607045328071134d26be0e181bd037e26bc5798071139926be0e181bd037e01dc03a89ae96b315348ee4b578aa6477259bc55315dd2ba60348b568183070c0de871714821fa4131842308a203024e4c1c3037a06fc5ac8ae900e627224fdc1c3037e27ec5e98071166d2cc60df81c1141601cc5324ae59b62305c6a447b19b020cec69e47a1994632620c8c2490f61057e5a989f480f72fac697807b086e300c69383d7098a0eec1d9815f095e14f46ea415f80f610dc0af8d9b1942376c1a5415f82be348c03d8437038606fc6d18095194210ec695415f80f610dc5f58d2f18062cc41a1407b82be348c30b819119421e8403d824f1a5501ee5728d0f032232846ed80010e5a01ec0b78cd895cb2fac697815f1a4601ac60b8ae50e3600345984c1781da370a572cddf198606446508ddb02be348c0e181c11a4e1c5c3978c7d1086347c60b85e68f432fac6978d13038a1c6c3d0824312ee346c68b8d9f16f51e865f58d2f1a26071438d8d331bbe330c0c88ca11bb6070c0e08ea518fa210c68f871700021f5c3ff872d00f61e846938c1715ca31523d0cbeb1a5e0644650815f1a46196426b82ff0aca1e82752c1910e5e32826f1c2490479377e0af8d23032232846ed81c3037a1c4c3ce84710182098c6ef4ddb802e33620c8c15f0322348a0afc3bb0766375420d8d990bc206f40df85e90a7a159c21080ed0fd21c640af81611ad632843938cd882bf36646d1832b02be08fc0e181bf1bb602346504ddf891a34aa598c1bd037e01ac59881629bb709346954dc3837a06fc6e14dd9837a06fc03381609baf0af46d34dc38aca01ac0b14d6f857235ba60bcc171b86349a6e2cd0f09ea356a5e3c4eb0bcd2ef65e38040962b2f1c02242dd85ba07e2521ca4303e927f60de81bf1b89278e00c8249193927066a48cf502de32ba4dac9c113c601dc4fe4831838606f40df89b51062375c5de80711629375e04c809d1719374e29e8421084611444da4b23964648f2598c565166133561fa884c876b0cd41da476b80ce1daa5f0c2b915952e0e29e8be1193232fc5c18cd4995709ac6554c799ba631e26eac3410059374e0088c9a9b9f478461cc0151871373616b84df1461372629e842c9b4f) (ReplayFast.packedGroup 6 0x1c8e3d0858b104a1d6432f87b10b3615cc48888b3121a0d7c4218361120204f435f81790e4615c21b0c00d00160d82421c2b1001a002c421890106c30d845f64843921a22cc00681c700160714195813d0d7e05a485c90ab213600645819032906320c477f83351da520c619d83371d9d20962fd87b10e661d6433c832306d707141b547d99e2a0cdc77c4783838a1e0c84a47c9838a436c125909a8f8b259c4b2866312b91efe09e90df066e42d23d8c5970f431ccc1eb47838492092c768473580aa2a4a2cdc1c50eb21e0c2cb859b0e691e0e1b487330bf6071433c832305951dce0e2825a8ed700ac09447358e6a096a3acc1c500a51ce61a08d4c8e6b002c0e2808f0f92024a399c5e50bb2071417e80528e63180c7894195838a0652386c8c50c5222f2381cf0d1e1e3be439981788dd3071c7d78fe505c63fca06dc29101b51b8e1dc83bf059d1a5e32686468d2716d40cb46618b6a16242678345032e06643a7463982c60d941a0462f85c607e492181168be71eb43fb8abe8bdf483461284c5173117a62cd83730f3d17862f08e4b1caa0af470645e18bc239cc15f8e108bc30aec15c8e188b9710341e9459f8b760f4c24981be8aaf0b5c5084527897e1f6426144e18cb2135c016448787a611d622581be87cb4324300909087bb435419b90b0879f09ac39a43cb928e003a1e3c457103100b601684be878b0f5c1ea84371a3900b60168be2818700b406143c3805a20921e0c02d1ad90ef60168c32877700b438143b3805a30ea1d5c02d18fd0d6e0168c20869300b45ca4347805a29ca1a2c02d08e90d0e016863885fb00b469042d3805a172a129c02d04a50a2601687c484db00b45d040e5805a03920e1c02d14690706016859e806300b401841bf805a0f2a0dec02d078506ce01683bc833300b41a44153805a054a0cbc02d068d04ce01682d2823f00b432d84351a16130c236873881af00b408e82db2496000c06b411d87fa11041e940d7984210d2060cb4f24c612b2051c2290dc60c6c62c408180d2020204ac6f507061c3203dc0891a4901d603381a519ad01ce22b87ce80df45442ff91548097014c495402d80de06fc0e1802d2396018c6d1808c808710dc501402d80de00b403585e9008617cc227402d8bd2010c2f9844f079e01bc60b804b065600b429e807300ea0cdc6e8404b80de305c03d8a2f012a012c6c78b671b41012e02583ce812b0f3c0518d9300de305c51783cf0e161d8c04a8043038606f40df81c1005a058429e884500ea01cc5c18c8b01ae03244d240a38bc20f642f7806f182e142c03d83c1037a0eec1d981c10f060b2c6ca83410a7a1dcc03a80731ade33fa04ac3cf012a012c659409580de305c6588043086e28bc38b87e9068a108203ac07b09d60302039c07b1b4213ac1e3404382660f940218c9900e60d0c3dc8c7480e7333403d8cd109d6365429e82fc80870f940998043014601d46578c6900de28bc03d85e1038606f40df85f30382305c23d8cb11936115c04a87130e2e14f43ce87e902ca107c1958a41047e02644d489bf00e6047c1ad84870ec1028e1f28043195e31a4099806f026e28bc03d85e1038606f40d981bf0be607040cb8c171b4611ec6588c9b08ae2e345ad8095139e2bd4385828906b615dc3748179014628cc38e826d023a0eaa0cbc04300eb32cc1f28caf009701ec2758a2f1b923652021c3e5026601bc2f785e107760f140258c171b2a142c29e825d008501ce517807b02161c5c3eb83dc8087010c517807b135e155c04d8a0d00e9012e03d85ef0bc2070c0d981bf0be60f141d98da308f626bc03988310332065c04d827d09c204242ab85110d06371c330862f13be26cc4ed847f0b0a1a4c34b89e700961be42938a4924b118be3418557135e01ec2708109038606cc0df862f137a27bc1ad81fb0d261a5c4ea89ff14020c4414386f90e6118be34183c1038606cc0df83bb00ee26e40fd86930d2e26c44e2804b05960c4414386f924b226dc4378355154d155e03d89af09c2042c0e181bf136913860e181c1134e268c4d043e587b20f3e02183458a7a36521a1c06f00f6070c0e08c171b4632fc08d89c880eb269c03a8b3080e706fc4fd89e100ea01cc586413380de1dac5748da481af01bc076807b19fe046c64540438086035c6ce8a2f0e2e010c06b87ff19ea0d146d687e909be0f3c1a183e51b62132409943e599ea01bc03d83c1037a0eec1d981c101da12fc614865b1b720b3c17c89cc8687010c06b8cf5145e1c3c3a2834309be01bc42e84af1b7236c40768c28879f010c06b8cf5145e1c3c3a28343098a21742578db909ae36c21a2c04301ae01bc09b8ae5095e131402180d700f601bc09b8ae509da36f41a18a2f037a070467a84c91b720d145658b03021e362451c8ba508520f5a1a2c04301ae01ec037813715ca13b46de84c91b72195c26282b1057219fc6b481eb07520f5a1a1c04301ae01bc09b8a2f00f604346ce834315ca1c5c56587ff095e03e467a43438086035c03d8d9d021a28bc6d687170e2633d43ff87e90f660c14099cdb924de0f5c60184c5095e36c204aca2f23b6025206bc0d709be000c90740d78266137c06b41339b4601bc0e181bf0be617a42008ae30265035e907806f037e137c0de800502c610041f6842507a502562118cb08087))) (q (ReplayFast.packedGroup 6 0x1c40db81a90bf6320c33f893d01aa23f4124820d089a3c4a106c9330cc624ec30583d4835306a46418071036e24f400585910b1208342a588fd0126092439885f900161b4c262835f0ae6197c26a86d910c21c74381420d926e24f4006800b125605a409e86bf21b506de0388c830bca17640db82fd035d06a603888b7190603540db859103520ee41db87b9152506de2fd867f035d06a603888b7190623142fd81af0cfe16242fc800b0da60034199816906ea06a206acc8301a906be0d782b9147d06be7f882bb202d06a67e090072032154c168896081ab01c42b9800d001617e41ae84490da616442c481a9065606bc49e88b711c224bc49b835f041a08440538333026e058c1b18189012623f41248f0d02f210743b783cf1262291406a8e9f015621ea0d7c1a9089216242c885f900161b4c1ae81af041a083c0e58251122222cc482890d036e0a74486891112261aec053917b026e0ae415d857a853b0d6437b8573053a243c319863111f6241c13582690b4211fc20e8aa70fea116214ec3590912192c928882d04d21e6447d86d90c7a0aec483841d22cd094600581c506c61dcc047829d04b106be0d782510662152e1b18333801a002c5f643318016024c77c425180da09243b988dc835311242c4835d00e2003400581690352238447b88b111ca23c409e86bf217206be15c82bb035d06a6005800d0b1205a42c88071041a083c0d4809304a2072c48888b312022434198813d0d7e0ae485c4251925623f412487d88353083c106858900e215cc0d481d3127a22dc495835f06660cb41284331801600342c481690ae60d341288335066e3f1a128c00b001a05a419882510dee0ccc46186bf0dae36a465243338dee06dc3a5879924a6152c19d817684a323144ca81b7027a19446a2928083531624106820f0352002c00681690bf21b4c0388251127a23144b3899505720afc09e90af21721efc2a684d521610946107820d001600342c481690b2201c42b986f706ea06dc1af8251125624dc09e86bf0a9642e4431832d154d094637b820f041a071c15c82bf0db2215c42f88630fe21d7c5538269066225844ac891904a2025c32589630c6a256c2d0847f083a1162198c331066642e21bac00b001a16240b485f90da601c445b88bb11860ae415f86bf22da42e48bf854f09aa45d20d4c0710ae60dd43b9806d035215c437b859b116e22ec461835905720afc35f8da9194a1b622cdc6f700e215cc0db835f0e961e6492986d90a9605e42c3c2bf067624aa2b8c00b001a05a40388573127a23144b3899506ae0ae40db813d1a8a4a040bc41a9801600340b480710ae224f44628967132a0d5c09e81a91ac20cdc6a24571801600340b480710ae61bdc40d88b71176230c1ac86bf0dae218c5538da9066a3572224c60306ba01c4224857111c222c407e88ec8ae301c4106820f0ae2161c49e80fd130d161e0db80710ae61bdc1af86d910c62a9c134858705720b8419691ea8b0f17ec33f91768ae301c42fd867f116e0ae48bb444980e217ec33f9016835f071447b88b1035e161c09b833500da092447288dd06c60cfc1d8825686bb180c1ae85e50bb2071c22485710b360ae417e91328b3701c42b9893d116e0d7c36c88610e3a05e403682490ee623f22b8c0710bf6071c2b8444986ba01c409b844905720cd4053892a8ae319fc8a64449838e44c21aec60300e217942ec85fb038e3f9417e867e835f23dc2bd88b080e315c4038833b0f42162c41281af001600341b081690e4601b43ac40718ae220943d0858b0e460d840d7835d0b361124036800b001a05a42fd85f1117601c443f87330eb309343c1473392c20034003800b0bf2154c2a8816f0276345453880ab086a4012224c00b001a05a4463899712d204f435f84488b370d7441287a10b160d842b886bd0d7625822b8c723035e07141268249224511260e2844886bb06bc005800d104a1e842c5836102d21c8c3d881c5118a259c4ca813d06ba267c36084498492426a1aec7b10e66261c3d0858b132a002c006882506c205a42fd85f112ce231409e83dd0952263c3ac8679064617640e2868f1ac61bc20d7c00b001a20943d0858b06c205a42fd85f10f621ccc3ac86790bc617640d788c5130e259c4ca813d07ba0d7425486c1131e267c347850c835f20943d0858b06c21ccc22481af12ba260c09e86bf06b91126005800d104a1e842c5836102d21c8c2fd85f1038a22ec46186bf06ba20c42248c6d066a092c8bd435d8016003441287a10b160d840b487c90e4506be391835d0f42162c2fd87b10e661d6433c83230bb215cc0e281af0ae20b2c1d6859b0d7e1af446d899706f604e437881790d1e1a443b48989129a28ec2d5810f0339166e0e285fb0f621ccc3ac8679064606bc2b882cb075a1c8c1ae88250f42162c1b085d90ae6258446986bb0b4a04ec4b481790de21da4341868f0d22201c4af89410952043c28b84f68ae306bc3d0858b0f621ccc3ac859b0d7e1af42b889968b3720943d0858b06c21ec4399875912c21aec4b48571970e12d20d7c72306ba002c00688250f42162c1b081690bf61ec439987590cf20c8c32f859b0bc617642b981c50ae2218438e817902f603cc16583ad10862584452813924ce236c0d7883100162772421c00d000e002c09e83e91a99) (q (ReplayFast.packedGroup 6 0x1ec647588e707b623ba3d0c039007e22023ccce331c520cc470f478389aa065a3b9c3db17011dbe17182e51f611da6471803f12851d7e471810d11dd1d6648383db12151d2e3a5894b021223623a5c10b021a2342399c0f901e222fa398c0ad0e291c8e0e288e30c72340c4a646e5a092414c274904c8ca322440f788948c7323fc04288b8879f0cb42d883ce8b2b071c5bc43cf866a0cdc0ce8b2d0dc90c3e333830f0d490d760e382fa814302842b940b1866a0cdc87040a18142170c2ee80710bb6054c2da80b106ba0f3c398847322c10f3e13584731f090d7605881c705f617ec00680a10b7616d426185c30bba01c42ed815306ba0b8c398894b04d613ac7cb435d816217ec00680a10b7616d426185c308a23dec399917304d60cac91b8820816311e4050c5fb001a001c0e380a10c720fcc1e785950b7217140d284c305f60d74171894b129a02c4861854f231d02c617185f909d6434c19a80b10c8d0d7605085950c720d722cac0a10b2a071c003800b0142031417d8263079e025c2ce800d05c62344552837b06560cd419b819f0ef621b437289550b6e19421e7c0070142002c0e290fd0eb21d2c1958723017a0dd41e78efd01be39d2391c5b9034a1c8a3acc007001617e413187bd01891d2e003863907e645840e290fd014209043cb91b703ea07e410582111cea418412087972382071487e85fb001a001c005874b22e6130c2b085b9014e257c0878d148e97202c1ba83f5169a3bf231cc0a1000e002c0e285b30b7e16f406282630c721cc487e860122f11cce006800b02d61c8a398c1c705f6003400582e3129a23444aa8aa506561b0409f865182d6438231cc0a10b7e16522b8c00d0016029c1c68638814300340e3800b0bf202842d985bf0b7a15c4131863f05322bb413e838d02d61944844833120611946006800b02d61944391d181066242da328c2e3129a25544a08c410d8243822b8c0a10b7a05ce2fc8646814302842fd800d000e17e41f98f8504d605cc32385b72332130c490854d231d05ce050800707e645842ed81c70e2a0bec83582e3129605cc2dc88d1021604c444c41738bf60034261894d231e15348cc40a18e4602840e3800d001617e426f85b30b7e16f431f829904fa0e340b5817308ae2b3c46b897f12b61b0409f90e082e73e841988f4a81431c8c2fd800d0ae2115c4bc80a1098625ec0b9854d09d642220b9d173038e0bec328907a8143115c131859d038e14f42db85b92466108c4bf88d706f61f843f486f524ae0bec91591b70e3221bc4a380a103ea05cc56e4571838a3d743988f970ae2135c3018f9e8e633dec0e382fb1e760b8c275894a8e4717ec00685f90e4609ac7bd86470b7a16dc7d084c31e760cdc7cb854d17e11c8e2fd800d0bf2247422b86470b7a16dc7d084c3124215347cb470d965a495a381c3391b4d166e2fd800d0b35101620281968daf0ae48f3465185c6251a325c05317a918a64a583db1285168614a827c8b3714c429584be8b2b071c82981c52086001c00580c5017a098c1ba83cf16ba3b222c9c53d02d115ce0e290430c0242022b8c5fb001a12fc2d984c089ab17ec00680070a020fcc2da84c2879f084400a8a4286eb092400c8c6486bb062483081c5208617ec00685b9034a130c818907b0a9e0cd40a2876719710c8601d8039125a182c47040fd81fa03e4446429d9336261c333893c84a317ec0e2805306422ffa0dbc00d000e002c4b0813b1a29035614d8a9280ef0d9c1a0407180e216442c981b704a203541ba8975122201dc14e40d580e2164c2c881b704a216541ae80d5038a22cc38690f909b6447c15e8fd286eb0dd414e835d01aa07141e7866b223d0f3e0db82510bf2002c03886d30b220d7406a81c5049a241421d83ce86eb136c038429d801601c42c88595036e094404980d5038a136c2b841b780e216240db829d06ea0cc400680710b12331c2fc800b0da613521bac00d00e216240db8cc706ba03540e290ff1fb20af4893429d801a01c42c481b7198e002c2ca816906ba03540e2908d212e0af47da425180e216542c88250836f17e400580710da616542c480d5001a05a41ba844912c101c6640835d01aa01c42fd81c50cfe4b8c2b98fd50b3606dc14e459b8ae601c42fd867f01aa071488f81c500e217ec33f80d50ae609342268ee08ae711342b94449838a11222b9d2e306ba15cc33589868af70af487c457386ba03540e2866d118a03f412d854b122115c6770835d01aa071475382bd1dad13561ae80d5038a0f3e87a9111057a3f3a1aecc8306ba4b8c1ae84d5079d152e7e9824d1d4d1356038800d126617ec33f893d01aa071492a84c106660edc26a8fd9224e132488e44d580e222dc49980d5038a135444b80f31faa1b2c7e944d58bc62ea493343cfa4aa0f3a224cd71038a43fc19a909a879f01c449588b7127a0354006800b038a24dc0b4813d0d7e426a1aec0d500e2003400581c50b1216541e7892b06ba05a419a833721350f3e038893d00e2165445b8591125e035400581c504a223f4049862900ee3b7a1bac00d001607140b48c6c86bb24ac45b893d001a002c49b8169027a1afc85c43318aa6083a14ec90901fa22ca107c33b12c1035630080d4841b3f0c15c90b483531e743b3814281ab4b940e281a901aa06de226825a81ab) (ReplayFast.packedGroup 6 0xe9c3a5888f021e228a1d3c1c5074e10e401c8897115a20944514439838a222c443882510f50e9e0158071038a0efc39880e9068a0e9c10881ef2086249c345891e874f071c0e286e5206a411c82882bb12690d5e01585f9077e226401c887d0de603a2148c2870d6a0c7401e85c10bf616ec35083290b86001c19383230eaa071c0e28291043610e43a68e228523071444c89290e960a42190c537092a065a143c03d00e20c9c35b87f5032d095e3d087c910e10866173928e82f717e4375863e807b00f435a8007038a0c9c191831d06521ac410c817b0c0a017410d81e18bc224a20bdc2190d6e1ac401e86b503c205ec10dc651182638c20bdc3bf102a0c84194831d06461ad406c803d0d6e1ac40f080e901d601c40cb8301076e22644948947129e05ec054828683c31054608417b838a24a44a78917051e078441a88370e3a0e9c10d81cb11fe095c044806d0c7225141ab80f10b0a05ea10cc03d01b21ad400381c7038a0c9c191831d06520c043918929128e10e402e8605129e0a3c24182190f1a20bc32747238d6200f4003832706521c8c3aac41500b91c8e0e3833f1cb50c86358803d0d6a001c0e381c5064e0c8c18e832900ae0c8472d843912520cfe3ec8e2286430ca4003832700ae205403886b7032e1ac401e85fb001a002c2fc831d076e0ebc19080bd0e7216fc0d285b90c0a0fcc19f843509861e6432889471286252c3b9894c8ca3071c3ec82ed1ce90c8606c831d0e2a2c5c18e80d90e2a0c841948327000e015c01e86b5038a0c8c3288929122e02747028df9057637f2328c1c50bc220aa190c94703de247204ac651113100f640a80d900e20ca435b8197012a0c84438803d113a18143918739800e002c2fc80bd0b8a18fa391c5f90e2a190a190c81500e21adc0cb80950642036435a85f9063a0ca43d086b10c0a211401c887d0bf6003400381c7001607141f98887021a201c345888b0b6e171426180bd0dca1c540f78754842f141c1f94095877e205401580e906420364006800700160c9c18e832906020edc1d78095042e226444f848310be223c0da8739051e0ddc2e9c34d24a1085e1df8815005603a404a864910ae036414780eb06421ad403885fb001a071c00585f9038a0c9c18e8301076e0ebc0dc82870b8a06942dc80a9067e10d426186dd042e174c39189890b9e265a391cb5f042231b22e9c06d12aa245c4a98723070e03c440d42878c92215c06c828f0df6167404b806d0d6a01c42fd800d001617e4193831d06020edc1d7863f0b6e1b741a08435098605ac10b8287128e252c468894d0e46120c28e8760850f06e437d800d000e002c2e988d71a2a120c1bb9250842f0d341ac8966812b16741df8815005603a404b832101b21ad403881c5064e0c741948301076e20b444c889f114e217445686f50706217c44781b50dba0964455889306b2072c14380950f821e349618a3b042e496417681a090bf17ec00681c7001617e42df81a50b7202a421a84c3114a19445af482d8d620efc40a802b01d20c8406c86b5064e0c740dc803f105a18143b4885f021a04244b585bf11a9217e42e897307061bd400383ef0b3a17ec00681c70016217c062891b0b7e16e40f7896b09861b9242fc09700e20034003800b038a0c041db83bf015234b436e8259034225c44818a3b06b20a1c3e0485d800e002c2e28633018920b62fd800d000e071c0e2894f10ae0fcc4c5810d100e1a2c4cc85b709861b941088b38864300ac40a80d900e20c8c18e8329077e225c190803f10f624b40748537032e20b43028938905b16744988897125217e4324828f0906215c49a810d0c86025c05488cf0c9e0e0451e81a0905721ec4988007038e002c48a80bf03de02746fd4815881a0c9c3afc6530c211d5644a803910f11cfe2fc86530c8510e672d8e65057639220c9c5f90ca618fa06cc6b5064e0ca4358843910560364193882b11d61ac435a843903260ca444881b90646238418e88e300e2002c2fc81c50602065c2ce882d0c0a23cc37d848310ae23bc3af851d100e04a43458755028e23e451d88150b6e171421a88f111921cfc2a283810339215e2fc88458b7a18fa416c007038a01742f0482b88720c8c19388e10d6a0c7419487f5105910e60c98323064e238435a8007063a0ca4296853700ba10e23fac495092e184239fd07320760aec82c4439912207143af82919c42389415d8e2e83271ac419383291122064c3fa86b70d6a036606c85dd000e30bc28840d991d611f444881b90bf223bc2d3851d0ca6190c4798c110e2a1bec251849b012e21d4474829114ce20ac41a87f10e7e207422c843901b1064e35b8323064e23841948891063a238c35a80710bf6003400381c7038a065c41686b103260fcc477875f100e1a2c47c85b709861b941728843a0ae13a482d41938d6e1ad41938329063a0c8c470882d00e2065c2ce889111c617e42df85bd0b66232447c88f102120e040c988e70c0a18fa0c9c6f5119223ac01581b907ea149401d84810c2221d43ed809703421de451d877b0fe61f1c43681930a861162416c071032e17ec0a98b9b1122238c03881c5032e054c2e185bb11f21d2c47788258d16201e8309043057642123fac499092a21d43f0c03b11cd1f6617382e31ccd1f2601e889c8f7f253449b82a712c1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17e4240877d035912e6424915f097243ca44ec1c500a6228c4548897113a22ac44f866507b621248af439d873a06b24d1c1bb037221c2476c2e31489228629c860c91231ccc4d18896910b19f407e4875838e2fea403ca51032d1f862fc863e84af095c43a87e11121199e45088ed0072221207ec5fb0d3a03f440388a9112e228444c86670e661ba2403c80712a224a44a4866701f2406a403c1c7038a04348298809100e268c45b40fd931a252c4c089350cce03f43744abfa0d6201c5ea4a7b800e0fcc0e386e5038a210c086906b2086418453d88088e6703f439988a0953700f43094a918a62184a546c9a51f4d2a0e42186e495030bf433e4a03838e0e5466d499d940626744c64a7b85722f52501ca0313221a1c4a54a77872a1652481c7591205144e01c85128a97152c124824b1d6529ce43e82a710fd224e1dc879e847308e443b803b112529ae0e381c50542013c11b4881838a221c43b888311020f6c21c4a69881a1832533c6530c1e183414a84950e7d29960e385f9093228cc3214a4988ca001c00585f9017e12943214a45a2c213ac8b944178ca6071c0e2860f0c1a105c11b4a3f87d2277a3fac007038e002c0e28295046e1fd413e4873947e233404e8872947f027c04d8878947b412c22b8f2e8943001c25284a100b528e6471810f119128d6003800b017612640624a33852e09f2517c20b0dad2886128867c8dcb1b94510913d09d64522510c4ed09ea44e2421c2e505da210a50fc0a11f1d287683d82e520b5277e4ef874b111d186e30d81969437233408588949433184c250860e9247408c17290308d0b249c3428922942f25a43428964861728ec185484990920ae415d8ffe909321247e64a0d927e1a1449d4a038d0a1a244aa499d933a1a2c4a84a018c0241724ffc4a50c7d1a4e003869293fb1c4c65c49fb814241d24f7c10f066a257a349c3f10a721a4a45ec2fb12811a4e03880071a321a4c1f942f7838e0bda2c0c5810afa22f22bdc38b1a9d13e627c87c6835f07140d78fd30af6447a4f3c465032d06de0db813d0272236a17bc38b05ed27860dc85a702161a524efc18909be1d2c087889893bb162c2d9819693b741ac83a84571e7513de34584f709cd27562d985110bc615b24e7c2f305e204ca4e6ce9b049a3d624d0c9a1057a0aec75349c98aa22dcc53d41a985160cec0d449c58f722ea420a80d1141e08c404489c198b6017a4dfc02507dd26f600e806101be294a080c013020126e60138204936f0be4099829f01b926d62b1842e93670b940fb49b18802183429980489213100448449af970e2cac1eb836d08e9203605e880d017d26b600484e09357410481b82bd1f45139e34584e69353176c2f18d52934f16e40b049a585720afc82f42cd86da0b324d1c0f101e624ca404c76f1f4d079637181e489cf0e0c27344f7901213da4d0cee114323bea339c6f50b521a2c54144758b2e1b7a166c3230ce60b32144c2890b6611d24ccc52b0936140c5c38597032d262e2ee85eb0a15261e220819692eb16d42dc80c4824f1aac0938613054608da49cc4d7186d1406280852189a6065a048c08f1a7e0242095c5210255030627680c0925f125425180bc92230f54093849d05f9243e22f843092130fc42cf83ee920b15841d948fd80ca0ca247bc591032d23ce10886d68e77126439d48eb89d212b2474c2eb0e91237627d819691ab14f4567471183161c42463ce530bfe395213ac02304e923162d9856c917f008c1a348b3866e309a458c21f05e2080a456ce7d0bfe39fa453c13304a608ac0f3488d85f20eb4167488b8bd64b42431c7d523a6219a1abc3f316c60d5a12cc29304b121862dc8ce690bf0b5c565458987e634642da8589171e065a42ec5391a711946028865090af16d424981968cc314dc35c45058b7606fa12fccf917521dc412f85290b2216ec181819687db1004282865b07e20fb400280490cc2130a422c533172d1c8626287208f570aac3d58104814710540518ba8906f0eb41dc827c906b07ac0f382b104160414570804686272af4189482f94ee2a0463d482d8cb6130425f855909fa065a2ccc16b02c60d942cc473b815a1cea415c295046e0ebc13e48259a86017240dc2f105e6094a404c80910d120560b1838f02d10eee1dd84c08feb038c05e45f187e634640a944bd897a0f5a2f2c5b508f617942b3411f8006185c21980050cb617c408f4651852e2a32240c39d0ca1116e240845a8fb302ac24547a9a4ae1ea413747c9870216bc0d042198ede08647d247a587361bc23d0c2b9057a425a3c6c601217d1dce30090d68ec308443aac2e50dad1d361728aca8e6316dc2b344ab8ffa12aa06dca670f4a036a391c41107a91c7635981968d6f0dec0cf46b58a72014493343cd879a2ea228fc6710d710c3e28f830e871f0e3c0d846518b8a06b2327c5910c73126c0cb407b893e01ea22dc5a708b5036e24880da887310e4882824d1db110e612582491e0904a608581288767196c28184c28187009c1028d7d03d2079c1c980c2874f133c0cb4357a41a0d6c21743298c2e111c0e04327899e0c7629c83d485230bb427a8114850f135c1d940d9893235ca01ec32706460c74194800d0bf61ad406c803d050e17742ed85b50b8617042dd84c305220e9c44c87690c0a0d5a1d3c5fb0d42) (ReplayFast.packedGroup 6 0x269481b404b9866029c038800d038a38e4736833106760b142b685b31852178402540cb9866029c0d7820f0b0e31cc63580cb12c131ae2a685532161032e06581af041e161c6398c33014e31d4198897b18e642c421684df19f242b41ed841512d908362078c33038a014c1068c6b126e31d62a6855307b931ce6198071001a071449c840f00a631c6635820d126e1afc36d893c841b103c61980a7057e0cc41064c6b9866029c4b0892b0aa631a615f90b48b0f30cc053800d038a42bc19d8961169e24e47f6805318d245a2107c0cb035e30cc0538071001a0714162856d0b7216cc26a8c2900a6317410790af1fda161c8b44c69857e24aa62ec1c500a6029c57f88af897224aa107cc33014e083c19d87378c0642d2107c1c500a6001c005895b1256115c39b88af018906be0538071001a07142248b59058a15b42d98c2900a606ba065c0a7001a0714065820f058a16cc614805318ba11240d7d0fb125617fc0d74c5d8036180c7f94b599866029c0e2908d066243d2107cc33014e0714107840f00360cc4846440f9866029c1988fb8841f07145ac90f4819701c42fd800d000e15b4107802d0986148420783d3093e016c0658058841f01c42b68c33014e31748578b4f041d31760e28c5d211a006c7dc4c5d9866029c1984c3b80e2002c2fc8bb3088e309421981990826117a61bc60122f530ce8bd81c50c0243fa610cc21066e0cd486d4c21a2f60cec859466b8cd619bc6434c178092304e21b84c508423046930815a97ff2eac16d8bfb89be114440c482d8cb620b42af84c097e30194048446f81da332c788445f88be11ba252c4a5017d2fb630b8431086611742ac45918b220e9a1e8c1970a5a14cc1e84beb899e15625f1c3a90dbe0db40f54aff95fe0cd419d916295ff42b419b90c48af31b8c25dc36904b905be0b781a886bf135c32c84ba816b02ac05a805882f30b8c3d5413d83d627cc57f40cd86be15e409e818d019a05e22ccc44700d603b42cc4615853e1852290c5290a4129365268f0f0492445a526c24d04963b7214dc29b14992f760d98bb297a70ebc11b4bc99742065a5dec44b07a52e86269844c91d32db4474804697371d445b64b0586462c1227fc50709fd03ae40680eb198a0ec46394987888a261a5ccc33b030a49cc5b4490f80d2243a58ec48b163911a668c846907e12e5e258921516d92e5600b8019002238322acc55f0ab12e3619b82c097073f2400c8ea896ff0934124911e88d310240cb40d788020f5430b846901ad0d2610e821f06922cd61648132964b10044df4a899dc2092c789476d87aa36341e9417782ee29b43b64a4383ce07a412182b111651b4e3698531032d277600984e909922eb246ac45715111f8e1728b248bcf13a42f34771985224e426f88d48e6313ac08b46b18a7a48e2339c52f13b9146628c86728a17237c007404f864a013c933408981121f8a235c0670189119e19b8f7683f70c640fd442b8a56142a1abc2270d62183c2fc85f70c4e22c2047c26b14850236046808f048636ba169c4b502c205ac2c78730826b00140048447241a2ecc16981350ee22e3c1fe846b08ce2cd40cb42d3800a0b4c215835696f304dc0774b73801248345d98c250da614c4237c46f032d1c9e3938ed496c7134427e84ba8be717cc08a41078026041a5aec44715d12d6e39e81ab0b860fca5acc01b1fd92d3e59f91750aa6459259fc54f0aa245b2575c45107c52b9638b870f15961ffc3a28aea820b2fd43a281048ab315640cb46558caa183a533c22b02650eae29883aa92470e540d6486b8b461b9a3f7c58b0e3e15b23d4c86b0fdd07ee14a81fb046d1b561c387a886a70d4c36a45a99612248a27bc5a909ed223618b888c80eb177403a466d898a19b220bca67082d04a628e812893530e2457248579352215a593c657164d147e299851e967b16d463549bf88ee26fa42bc58b10ad193e298864e842b084410a4b398d56195c33c836d165507f610381fd04052cc634e85bd0d352cb600289088653470419483e0963b1a8434d87eb131616fc3fcc52d032d00d63ff80350e2d0f8e002800904f20312194d1b7257e045401f81f6806b005400987ff0f6a1fe48df8005006a0ca47e58fd90aae08241318a84865300d401bc005068d00d63fb84eb002600d47ed80111d5200543fc884f237e00241948fdf1fd20cdc40c854d163900d600991b7257e4704002800907c20f8c01b803508a207dc0fa811305c6098c0c4809f018a3c6a58ec6c51516090411f845305024b4a58bc43b16b1241e2c585b5084a159c0768c6a919718d43064315860e0c544a84247848e2a9a43bc8cb120e026c43b4621838e0e3431049cd939a09241258e9e94cb17e432184a510e527fe2dd85bd0c8d24ee3008f68911f0cd452041b9836a06e4447466d8cda0a74331893a8e9f1d3c0cb45a1838e1682232c46513fe220a2d0c38d0b4123fe2608c5c8cdb19b414e44a191fe072c49440e3800e016c25080e314c92c361c6864695eb125c3064ae58b6206824f3c52b0946065a46bc8d1128e027c48b4883817a11e44f344ff89fe065a439c87311ae220c04c891c91a7234c43f809912312b8e01e860c9467071c5194add8bd606fa567c5fb038a19e402948b78c02385a448c1c7038a39241248de88e671ccc44888b69157)) (q (ReplayFast.packedGroup 6 0x93e00585f90f9610d4038856b0b6e012c05385fb038e07140b988370e2a18fc12c83bd0c0a1a844ce904320623cec8448335160e076c480420f801617e405f8007086a01c42b585dd0862083c12780590542111c07342518e960b8c4ef8aa0849f083c00585f9017e10d4038856b0b6e071c0e2882b0c8d083e003805d041e1f6c308420f800e017400585f9017e1f2c21a80710ad616e41f985b7038a095c3098611007a2ecc12d820f139a240c6ff420f838a096c00383f30bf6071c4398877106e0ef421c88910d42086c0d740bf8bf2002c21a84310abe02fc4c340f18c0239f205fc5f9001610d42fd800d017e134425f852d0cfa19e41b68a6e817f001c2cd83ef017e2bfc2f5804b0bf600340e381c500a603c425f8bd50a660a9c0d782fb05aa1a641cb82f50632017469882570bc106be314894681e317e400584350abe166c56e40bf800e166c1f785f9001610d402580a7001a071c0e289571a9a256c05f805318ba24ac1ed895f096613f44ae82fb01f208644a040bf8bd6012c05385fb001a071c26884bf105a257429682fb0cf225042f4821901e622ea025c0a700e217ec006800b0bf2012c12880f104c6114c05f820f0862190c323849d0b6e29c40cb856b049e361425f84d1035d083e07880bf08a6094402580a700e217ec00681c7001607142da8b3d0ad62fb425f8d8509a206ac02981af041e24d444b88cf0216411c1358f30817f012c2388453001a17ec128807101e2098c212856b097e012c2fc862b014e001c0058431017e093c327849f12ae256c4af819707b6134462e4425800e002c4ba441192ba03e449542cd800e071c00581c514a601645e942a5800e002c1d882a514a503c612880f100e21092078c251009601c42fd800d059a03c42da845d0ad60f366c3819681e3029c078804b001617e421881c5088e096c48082ef17f243e2177c24b04923be2168c25b12010b3605380f11232094402580710bf6003400585f9059a16dc31e86330ad610c425f864f0c190b3605380f112be2464128804b186601c42fd8699142e42dc0c28797236e0b342da845d0ad6065c2cd88ca859b071c89a81c521fa257c003800b0bf210c41f9895b22c20f6c0fa895704220f3473a40f1986617ec0e3841108a60bbc078869905f6267428440f184a230cc3f0860501e216341d086ab059903c600383f3014e032c57f82d10d7a03c44c742d193220f6c4b942cd807a30cc0e282cd0a3e0fa439982d085df114c2088251186601c42fd800d0b6a15ac25f82ef124e1af449285870ce216322c3c453123e104461985fb0d321a14284c33b216d0bbe128804b0b6a00342fd80710ad612fc177845d032e14cc465445380e20944212c5b30bf615ac00684248823094403885fb001a16dc2b58411084b12cc016441184a201c42db856b009617ec006800b0bf212fc1278431081f0f4c177c00b0bf21254369424f800e0944038856b001a17ec25f858915fe112402581c5084a193c207834305de3084418825b049e1d62207c00704a200342fd84bf0b122bfc0e284d100a6083c5ea42ef838a0d0c610883104b62f32128cc33014e09444b0833b05dd0dde29d88a085df029c12889610892012c2fc800b086610d461981c7213a0eec48683a9132a1af44cb863d124211c41358f4284a3029c619804b041a17e40058433086a0714207825104c618f44b486bb12ce0ea448082ef211a092c85942ef838e07142a8818521ee44bc3cb91b7039e07d2128c40f009608342fc800b086a30cc05381c7123209442a8912f04d611c47ba4251881e029c177895f009608341bb8251216213ac812440f809617e40058433086a30cc0e384490d821afc19d909d0776103c31e84711e8609ac49283a911f5103e4cf83a912250eee1258c2086ef001c3c542ef8bf201c4005804b086a06cc2dd8d0b037d0946025820d1866029c8568aff22b615444b0420d8bf6003400585f90776130a09cc071000e11a2092c0710b6a15b2025c04b00e217ec00681250a4e16ec0d9856d098214a43a74125814e0b14619812518d625845ac86011841049616280a7215e04945a78960824b30cc19d90ae81e3029c4b3897107b62bfa065c95b12fe1af44be404b80e200340e280cb009643d42c382c50ada16cc2ed8c2918d1012e065804b1866029c038800718e20b146358b5912c225ec00a80f113120fcc57f845708a60f6c4b6840d0822065c1068125132a17a4461813911b6171459381c70dca0bec0508843129904e609c90b124324092092c40f186631ac4c480a712c21bdc35e89970b8a236c1bd812f114a147408d89e120b640942bf85d4824701c41ea83d70a5618e2078cc3318d601c4106840f024624dc07888c30f3e0ee41db836f152624340e588f081e303c441f88a48247029c4b08c3300e2071409183d507ae260c295849b032e16f44cb86bd132a17a416688c304a203cc45241238cbe01c400384d91a7619d433b88a51326265408d812502461af44cb864d0b7a25340cb8377185e142434186a50f760bba638c0cb186601c42fd800d038a00b426784d700a631a45ac8c71081d31a60e280531866029c038856d0b7216cc09781af041e233c49a889702160cec812420f889230cc19d8c6905a106be0e28053001a001c005892b1a2a257c6a6810b1f4e) (q (ReplayFast.packedGroup 6 0x149c1e182d103663d1423e8499092e255c3e3887f12c60fe406d44438336029c20389190136234c1358499041e027c16844078136101c04d809f049d06de19b826b1e99066e0c0809b08a2098c31e8635036e0f0c57f841d08620b442dd809f048a0b5c0cd8cdf14bd10c6181809a883b012c0e38b0e878711cc23082d0836f071c04d86350c7a20dc09280a700e20034003800b1a2a25844b48963036a16941c484310aee122420e83c310fe1ea435d81b68863029c04d818112b2124c168809f05810f0e31e8969038e1c5441b84990ca20f0c1688957128216ec28c895e883b01c430e81b78dbe259a0c0c1b701360604203c30305a106de04d8071030217ec00681b71b0a0ef60cb8495041a2cf41e941b7830201c406782588303012c19a809b014e01c400585f90b6a170c0db88bb077a10cc2238180877b029c0258335013616d44b0809f0b8216ec2fd820f077a0cc42a88f891956324c354919e877b026c04f800d0016029c0258335000e170c68a85b503162582168c071000e065c23d852f0a720fc212cc85d032d091e2da8246819f01c400585f90bba15ac685409f8bf600343fd409b8096026c19a809f0136012c0e3833708923d34855826b123a20dc38a804b038a0b2c7e382b91261027e04d809f15fe033c0258335066e3d3422b90ce813f027c067800709aa0fcc2df84b2813f026c025833504b201c4067809b013e012c2fd800d000e0b446c28509032e0cdc7a690cf08ae2bfc1f7840714ca1c5493442d18136033c1274259819e026c1278071019e15b44bd809f0bf600346c28197032601c4067856d0a1200342fd84c30136193420e8588819f17e400584350862026c04f8007019e19cc12383f30abe16dc2dc8aff08a6091602580a70bf6071c3508589048a252c2d489ef11b1091602584eb01c70cd41ee40cf8bf2002c21a8431013e17ac24e849b017e1c54430863f07361fd40719266817f17e4321409b813e029c00585f9038a256c0678431086a026c48c824504b2091c22180bf05a10966067800b0bf210d404d85b70c8d091e03885fb001a15ac6c28196817f090c00383f3001617e421881c50886127c24d80bf110109160e286730886127c12d887f120202fe04e89cc813717e400580cf086a10c4053895b013e071c0e2883704b2240404d863f017e1274339409b801a002c053800710c2345403885fb038a16dc1cd856b1466361443f83430136273205fc0a712be003400580070bf2033c21a88611a2a06d40e281c7106e0964480804b0bf625a405f86f507122504350810f0d16139c829904310de091416c8246819f029c4ad809f00e217ec00680070016033c68a83bd0ada175434985b712be25a426880bf12821a84087868b13b513461de80710ada16dc0b943bd819e027c03883bd0a5e13442de819709ee01c4297873f032d13de2de87150f4a0e6c34787f51431134604f83bd0a5e05cc38a8130884b029c4b0804b0bf600340e386e724ae1aec34182e50d0e259c5af89650a3e13021dec00d019e17ec26184b2819f029c4ad804b0bf6001c284820f16b61cf494a895f072a250458e82e31086276a05fc1c70bf220dc38a83bd0c7d027e05f80a700e20034003800b0bf213442538509084a353468a809f12c215b42ea85b712be25a4085851d0c8e161c27b8940813f029c4ad800d001614240038d150bea246404f85fb0a7a130c314862b12820424067863986623cd2315c00d0bf6130c2fc86968c53256c48c809f0bf23cf40848697128117d629e800d0016029c28480071a2a01c40e388370b0e250408485f5019f012c00681c7205216a47958457019e409a2fac1b70f3e22ea212c4d10a1202fc21285890bea161c20ec00d0bf614f426184c10a52012c03881c7066a0cdc8678f4d21560b8c4a388d1083a115c04d894515fe21f424f87828b0f071c2c345f58b1214f4284804b001a071c19a8337219e3d3485582e304d6235c48e82fb019e115c57f458980960cd40258337206510962688509017e10943ab85890baa25ec46d809b111217d404f89208beb17e431485f5146518a638a81c7106e012c05381c505320ef413e8d650f7d175603888c48b131d5c26884a7017e012c03885fb001a001c0e385f909860fcc2b68aff0b6e05cc41b87150c7e0ef43508589147a115c4ed87e320ed16260068007001625e41e5897f113e147427b442589a202fc03884250ada13542d9858915fd163650d891e8b13134428480bf0096071c19a8337219e3d34855826b08ae094448e858785aa2bb2212c4d10a1217ec00681c70bf2130c45288db0212253416a864d084914262fd800d0eb61cf426144d1817e17e42598a710efa4a52259c20f058a012c053800d000e002c12789611a2a0b040c585530aa241bc5c68f88831712cc2a78f99031641f2259cf91031641da160c0a7058a2584107804b096640cc1608f4c896712cc7a48b8d205512ce2a6902905823d1a127c20f00960cd419b844920663d34523801b1f8d083e162804b014e071c5af8961066a2c3a05fc04b014e01c42fd8007038e002c2fc8435017e15ac3e585b707e612cc350820f0dca257c4a583350b51083e259820f001617e405f87cb086a01c42b585b90096094412744b3801617e405f843500e215ac2db8453838e0b54212caed0c8d) (ReplayFast.packedGroup 6 0x1340538691019a25a2085c0db009a029c2fd86a30d32042c31e863112320a144b1410b809a17ec35186990dda036c04d80a7000e071c00580cf05ea031418c863311ca0a3c4b140db814e036c4b48481014e013406d89690dda353c006800b014e001c68a804d01b625a434889650df219344af86830136025c025830106360c5c6a6810b125604241c289190c7a18cc4ad8963090602ba084c5ab036a06843bb8a3b028e1f0415a85c681b70134341809b0096029c2fd800d000e071c00586e10dea02a448c827b019a259434c853f1a2a06d42d8838924ae21a496192eb05ea0c0418d83170f82353449582b70ad1033604d80a70152246413d80da81531b8402686830136029c03885f904c60e1c524864708e211e4092819712c2168c92b886925d61abc053809b00e211e40cb804d0d0617ec00680070016259434c852f031e3532026c09b0096029c03885fb001a17e40e280cd096a25a405489190f7a29243238387032e11c40558515024a21fc4b081bb050604244a0853f10ea257c2938301007a0c5c6368965142e01344954109814e033425a89690bf202a4323809b08e204944b085a3123201c43de8a49032e14541c386410096042417282d903de495c47288690c0e4bac35389648213029c06684b512d217e40548647013611c409289610b462464055887f050629243de809700e2003436a820f0d0e0f444b240a9819a026c02580a70bf600340e3839901520bec0d689410b7e16e4171895f1546130c37240a9814e033404d80b912b602a443f8485012e0034003800b0212280c43a8a771a9a00f44728965051a144a084c0a7019a026c05c80a9000e002c4a0880d014e033425a8969013617ec00681c7001616fc2dc895f1546130c64a868b13f61b92066c04b014e01c42fd800d000e071c0058d15019a25a4084863d0f4a176c2de85b70be2257c1ae84c3192a2504372810f05ca27ea084c0a7019a25a4006800b000e345404d804b00e2071c48c80c5017628d423884790c62054c0928a370de2258c28a896112820ebc1d882850b4a0524584810913de14bc44d4149814e250448c83850136025c025800d000e002c0e281a10eee1de40a387a704de0b640f788e514d605243b58d4c819b029c0e38155019a22f20c6c1b3037d0336006800b014e001c68a83890b621b8404d8097009601c42fc82e70d161a1c4d4895f12ca1dec296803d10da03344418465015a065c2d98c9508490556006800b014e001c68a83890b62026c04b804b00e2071c0e2925710da1dec4d4819f05f6250408482e313de226c877852f019a220c131804f148223940e681d1184504e60ed81dd1165013637c82bb0566013206dc03d1a9d033e0e382fb0bf612041ca8699007a0bd2066c071000e002c0628a350b76065a04dc09b00e203340d9813908ba1412066c139013611b409c809b0bf60034066820d097e2cf420740cd82aa03340d581390096029c03880cf0ad6065c0c6819b0b0e091c2c6810b15fe038c275898911b204fc06d40e381c6012a085c00d000e002c0858d4c848f071c04d81ab00e204e40678197031a066c16a85870bf2002c2b58433014e07142c48447069e096c46989cd120106de18c860e833717ec357869c831b01c42b58155019a06ac02580a7038e0bec0c5858912c225044af85a90dca287417285512111062e3a589df11450556003878b0273026c0928007019a055424a849900b204e40e281c71056095c0cd85dd19ce012c2c3818d0316137c128419b814e071c7348e370662397a0c5c09b0272055423084950932098c09280cd08a2012c0538587031a0b8c4a089ed15fd055609c809b0c6a01c40aa81b30b7633f40cb41558316083c04d81390c7a033402580a70bf6066c2e1858704a21a842c4815513f5066e0c5820f013604e431e80cd009601c400381c708f6066c0d583f105f60c84128899d0ae504e6218818b0272083a0c5c09b00e217ec006809f0a4e237423d4139827210c404d80cd0096029c038818b05c606dc12385bb08f6065c27d824e848f029c04d80cd086204e40c5804b05c606dc2fd800d0a4e093a0dbc00d000e071c0058d4d12820bec0cd85bb0b86042e4af810b1a29066e03885fb000e11ec27f869906420fc20c5c09b024a029c2c4891912c209ac79a8f2b0aa63cf209cc4310136049405380710bf60034003800b02a629c44458b8f0982083c09c85891a2a24644b082c1031609ac31c41398bf6026c092800d000e01c4218815311162e3c260820f0096029c17181390c9a093c4a041398136170409c418d800e0164053800d001616243cc81819a9a255c01d887e81b706dc20e40cd819a026c2e1807106060962066c0cd01b6026c038845d0c6a11b41bb8196819b036c0c0809b009601c42fd800d05a2066c20e81b7119a03346c2809f07790336025832d0892107420d800b0bf2033c12384330776248447d85a507522aac49288b5031a0334408801907d6291c0ce419b814e01c40e3891911a609ac24c824708da08344b08197214614bc29a819a85a3060404d804b014e01c47a6833708da11741238197041a258429785351e92066e4af84a912b9036e0c0809b014e01c42fd800d000e002c092819b080e34544b08919036a16941c284431e8e3d340cf8cc90a9a150c51d8c6f013e)))) (q (q (ReplayFast.packedGroup 6 0x25c003805d07e200e409b81c7038a184c0cf8129024a068401f86e5012a287442183070a3a34d483590612112410c27282e1066e084447388df11920fdc1328695021217242a084c7240500fe47788a3007e25aa0d0c0710bf6003404f83cc8253062c0e38e271c4604a404a419f80e217ec35086af02a504a60e38e23007204dc0678e3111c6245c4a588d109de0c4413487410251066e0c6800700ba167c00582570c2618440cd86350175066e24b803900e217ec0e281a50c62067a0c6c18d0c6a18420c6c00700ba063412b859f001a071c0058611092e066c30981a1031638947198e231bea0cdc04a826b0fc62c8c183891b10f2142c7188525091e0a3416f86ab1c5d068603885fb038a170c245819f832e1a8435980cf00a607820cdc611092e071c2cf80710bf60bec04d8149032e18c431d419381361a820c6c59f00e2071c2fc84990e7603a43ed83b107720b541a08149032e19040cd86f0829300e4006800b0b6a170c0b540e3807200340058161073e038a09fc91b112a00ec43c41258ed22262067c1c70436033c72d40e382fa04ca067c1c704360cfa054c76f15fa202204dc04b0af5015e0e381c5052a232c01e8236809b0924694404b875e0edc1a04045a0ae0cdc836403980e2001c0e3804b013601340a480a904c6011422880ad0b120b8c02b803909be27b457f834508c613fc29782fb00b221f44a188990076049201cc0570292012c026858905c6026c0548045015a02e4228826300e217ec006800707e22bfc4f684eb01c6027c29384bf08be14d401c84270315015e0a4804b009a162417180a901360114228826307ea297c23b8afe808b02a402b8393008a353c2138a9a80af05240268007008a0fbc57f80cf0b3a02a4131809b012e012c2c482e3035e137c2de85b30c5e25544a6837b0d8204fc35b877b10da21aa022c057029201141088415024901160c68193008a08d409240458292012c026818d0152033c2c482e304c607c43c4872b07ea015c04d80150c1201140638738832706340548295082a2a4a0c7c3250e6906360a4804d0096063c067818d07ea238c0548263029201342fd8007038e0bec6a781f115e21bac01e878915fe1a643ea8ca8831b02a413d809a80af11240264039800e015c0928257009a01c4298859b0cce038c2b584a911e2229401c8888824b01340258335175d033e054809b04f6098c0a4804d009601c400381c5019e082c0928197032630bc3788aff03ea1e243ea818d0d22182c355868f035e0a9c325418d8ca617ec20b860d06320fd46548d56824b033c054809b04f60524026804b000e04941f78aff02aa18cc303818d0b2a2b740d7818f85c616220c6c5fb084e1a6a0aac5f90c7e183435786f0824b17ec2fc81c50a6e182420c852b0c7e07ec6ab40cf80e2033c01e8a190c35033e45580ce8217194c64b40cf8152026c13d8071000e071c00580bd0216065c17a80ce8217128c3af40cf8292013402580cf0a5a14ec1288588819f02a402680710c1e184c319840913ce166c1228afe815317e40548643009a026c23b8aff009602a4026809b00e217e419a833708922924321864108a211c40a990cf019e0fd420987cf002a391a067c451009a11240258337066a0f4c21b8fc700362b22054c04d01521622066c36d159d02a6038809b019a04940cb80a9009a001c152815508a2033c57f840908d2184c29782cd0156042a0aac09b000e002c45580c4819f052402582e300e2026c092804d0bf60034003800b02aa137c27580e3098615b40c680c5019e0f2a0c6c471013505560a4804b05c61c940c4810a8293013402583350839042e04d80cd01520494003800b018a042c038818c821718c40388197009a17ec00681c70d32042c6c2858905f6062a085c5fb0d32013404d84770215051e5358612824b026c003800b01b611e4062410b95fe0d7412240db8bf21ef2066c0070016125c25240a9809a026c038800d000e071c0058a4901520314238847708f218c41e88aff032e14b412286af05f502a604d8a4900e217e43de8806809b026c0538007001602a406d804d12c618c424080c4809b029c02685fb019a01c405486eb0136036c5248197108a257428a894112320dfc341809700960034003800b0bf21924142864308e204944b084c1041e0b8c0f788e5021621fc05582a11a2a16940d081490eee00f418f92eb12ca0c3c495410b8136036c02680a90dda001c00580c714a5036e06d804d01521bac1ce40db814e02a431e895b01b6257c2d3804d0dd617ec06686ed1aae250404d809700e20034003800b1a2a0e0408781a10ef21fcc22d89570a6e24bc0cb40db814e02a431e895b0c66258c24186fb009a1bac06689410d06026c04b8071001a001c005868f12ca0c2406d8d15017a06d42d7838113ce255c1308523107a211c3f88a3b103a11640cf841b0a8a15b44b040db809a02a43768d368153029c066804d013617ec4b486a10152246413d8d37014e25a40548919019a17ec026869b0d4214b44a083830d06026c04b804b00e20034003800b0bf2345444184650b6202b40cb925712b6140c43687cb0ef6083c17187c8819b0134341809b014e003400381c70016036c1d280cd12ca042c326853f12d2345405485b11232495c13d886905ea0c6c5368d4c819b) (q (ReplayFast.packedGroup 6 0x5220bac039001a002c2db839102d5054e15c8928829317ec59880b903162674084413f8a56184a079c071075a1b7a071c5fb0a6a288206ac0710dbd02e601d8039001617e45cf409f80e2027c36f40af800e00ec1f780cf035e389a055c03b0072001c00581a50179027e04f803900e20034005837306ce05840b485b90e39027e03886da810f19b4499866d053a19944c24057a2fa0cdc8d94055926a24ac4998915141a24fc49e866d06f215fc1a9403b80e201540e382fb0bf600ec0d9809b02920c8434c83971a9e18c40db405580e200ec0d985fb00aa1a8434e85c10641015601d8071036601541058057010e14dc4ce86310c1d021e02b803b092a01c40d985f902a6065c4ce85b501a9015e02a8057007601c40d980870642170c51f841501c5021e02a805700e200ec0d98007010e027c2ed859b02ea1064071409f8076125403881b3032e170c0578071007612540cb8149009604c2043c057007612540388007001602ac07981970b6a170c04f8149017225342b888d10096014448b80bb10fa021c04c84a91f2d03ce20c803a815701544a880570076125403881b3007204dc05588990172065c298859b1292038c4ef84b512aa04a44a0813f129a215c0a68581117203cc1a88176827f1b0425491ac825300e42fd815d02960d8444240e3838e07148299043042238c205cc071007606cc2e180af831615ca055c03b092a01c429c9269032e012c0a440558076125403881b30252238c305813f133a15cc05581970b8605240c5804b00aa49a2055c071007606cc09488e30c1604fc4ce857300ae25442ed853901c622644ef81b1015602e443e8917050618244a78491015d04fe24a80710b82054c07186f08253015c01d849500e206cc09485c3096a065c09f85730b3601c4003817588d204b60e388ed0dc904a602b8071007606cc01c800d001604a42da85c10292058c1b28341076204b42b9813f933a1a2c30588f8825b062c0c78a388253015c01d849500e206cc19081970a72277c2b9899d0d121bc447a80e3838e07141d783b101c5015e01d849500e206cc2fd81c7038a015c4c885c102a60c846ab8631075e0ec405688ef01c7106411b40ad8416183a02bc071007606cc2fc86e100ae02b44ce832101ab18142e181490ae21902056c071007606cc05688ef00ae17ec37086a11296125400381c70016035405a8539032e05242e1804b0ae2236435a891f110e02ec0f780991ed903564c48039001a002c0e2816906c20ccc49a836306ce242c4c781cb0d7644a2056c05700e200ec0d986e1015a182c4ce83a3016b26242fd86e10d42252c0e380b512be1b048c0915705c6422205ac9890b46252c1c18039026e052c0c588d90e1a0672056c495007201c400681c7001607140b4833302c6012c1dc85c3046e10640cb40578bf601c401d81b30dc21a844a58495038e16d41908197133a14e429888a31302015c46080f31fea1dbc7f340578bf61b84350803902ae05344af818b11b20f3c830403b8076015c19281311a7200ea043cc591291015e30983e90077167c01d80570932038c04385c107220352043c0e3038a071c056803b00ae0a8411b803900e2003400580b50b6a170c0b18365010e05d40c34109838e0422043c0e30136167c05a85c3031616d42b8800b007200340b185fb0d42015c05681c70bf228a404384330c82181c4ce810993f6414a05ac59f038e00ec05681c500ae0a8411b8499000e0fc40388197016a11ec61d8a28816b038c04d85fb0b3e1a8419581c7007602b40e28057054208dc0ba80b50316292c4ce904313c63b22071c1c7007602b40e28057054208dc24c81090b3e01c40a48197025204fc17d812d031a052415081c7036228a413e80e2827f17ec31d412d8252015c24c8149038e00ec05681c5054208dc003859f07e200e417d812d119618341cf81a308f630ec628412d80e2015c24c81491496065a094c057021200e4006800b0fb205ac42b83d281ab17ec0e382f51aae067c37840578076042405680070b3e0fc401c800d038e002c02c8057152630041d883b905aa0d040a480d5033e292422e81b10bca05aa06ac03b015a001c02c8a9307620ee41a08149038e0b54151827f01aa015c2cf86f1025206540cd4129800e0164006800b0252033c09f8181000e016406789a3069a08e44b985cf12d504a64d18917128622644a0887d129e123c18683790ba500ee056859f0bf6001c1d7803d0632012c18f869d02921bc44ce8ae30c6a04a402c819b0076033c73a8e99066e250201dc13f025a250c44c803b10f904b64d181a1114621c4454889b050604b20d0c5fb0d3a068401d828312d625bc4ab812d869a04b20d0c88714e60434830419b800e0164494892d112e21ec01d80ce825302b4094859f007a0c641d7804b029217ec34e86f1133a0c7c1df81c5046a03a4055818b1f62418484490430572066a0c6c149007201c4006800b016a11c42b3816a825300f457a41098b3e042418181a0821300342cf85fb097e027c038860d092e0e9a056c109015a06342cf81290c2600f40d08d4f072628d2094c0ad038e0634094803883370cdc4954109815a026c0e3818d0072003408484f30253068c54d82f482130634056809b029201c42388566815b167c0c6819b0156062c0dc80ad0932) (ReplayFast.packedGroup 6 0x1f6c12b80cf12aa25344a081af0d823a0206dc03b0fc10356528804480eb011403880750b72201a050c5fb038e071433f8733014205247f282111fa902862fd867f0e66386203ac071008a032c01e803b00720034003800b0bf2058406a8d4f01b616dc323863f0c0e0a64302805d026602840be807481ab00e4003803b01aa09ec23540db80e2201c02240d580e2011406a85b7100d03561d88071008a032c01d85f9010e0e4c050863e819716cc3fc40a1808a181c2fd80070d42062c3028d3100ba095c0574055808a197c02a80a08153032c01d8007042e00e42fd80a8819700e400689048153069c0d28d4f16390286022803d0cbe00ec03883d50a6e19840cb860502f5026e01c80710bf6003426085610ff212fa02ac03d00e200342998055032e13741d986b8810f00ec0b94055807201c429981970ac21372022c077007201c40e3804500aa0b5c1ca809b05f60bd41db8319062e02a40d2819701422a4404340a18a2a17ec33d868301962a4405040cb838e07147f98fe5203a3f5419b8965113623941088582814300e403885fb001a1ccc065814d030e130406a813f0141035600389e48143035405080db11e60cdc74b40db8076001c1f9905f22be45c473984eb0236228a06ac1c521f60cdc89340a9838e0bec2fd87c309161a62050c1c701e6455202ac04500ee00e403885fb00aa14f40a685b9032e028433d80a90d3a211427e84df010e1ccc80e86e91fe6146c80840a9814201c402280550b72065c01c814d0e0201dc25a80d506b61ccc05440d58bf619ec01d800707e6267407e8531113a038c0cd810d12be26344c780b5926a199402b40a1808a01542dc8077038a014c17e8ace80ab011403b803900e217ec006800b038a015402986790142065c29880b506c205a205acbdb06d5028601c85fb034e17145988ab501410156022807700e217ec006867b00aa176c2e285bf1662130c4ce80a109ba04a202ac04500aa0e6403b85fb007600e4038800d000e07140cb80db096a03540c683f3098626740a580b502ee15cc298812d148a4b540a980a881b700ec2fd869b0d3a14ac319815480ab01dc2fd804500e2015406d81970246063628a85fb0cf600ec038800d000e12d406a83f30986267407e91e5113a05dc18a898d131e264446089351312199421e4055808a00e42fd814b00aa171459880a080ab011403b85fb00e2065c02a81238d3a21140914085838a0dbc0428d4a80ab00e40a5803b0bf6003400381c5096a03541f984c3133a02d40bb85730a62291496a8055057202a20bbc03b000e0fcc2fd867b113a29ec0cd4045807600e4006800b0bf201140b1816b0ae20d941a083910c8d0116022835b04d903ce0e380cd866e44ca065c411113502a62fd869b038a19e402980cb015225444a9894112aa24a433286bd2039032e2fd8679038e3f947ed8fe9066e1f12022c0770bf60714066804501e6062c34e8177133a032c7d88ec920c2410c195801903030ae46d341778bf61a7401c800d00160f242db81611aae0eb450440f3807217ec00681c70016026c17d81610d3203cc504404580ee033401c85fb001a071c005804501360bec16a81610d3205f41cb83ab02660c643094149838a014c01d800707e623843d884b8808b01dc0668039000e00ec1f980710bf6003400581c503161a74022816100960f240a4899d032e41ac7d89061208614c415c8be917a901162fd869d031601dc0668039000e00ec1f981c502ae05f406585b70756355c1d782cb0cf605dc02288ae82ef00ec0e381c5035e2f544d58a8d134a0862071c03b000e0fcc0e28abe819717ec34e818b000e00ec1f9807700e205244ce819720d642248308531066e032c4ab83db12bd033603885fb001a19e425f80cd03021a74071818d029205da0c6c03902ae0034005920d05a506062fd800d097e01c40e382fb0d3216dc0bbd20d0acd033601c85fb001a071c00580cd01360bec0b08699081603ce1cb83b705e9033601c85fb03161a74071840b02ae0eb41b780cc81c717ec34e81c500a600e4006800b02c203f41e4899c819b03343ee899c81ab00ec2fd800d000e14a447f40cd838a422483090431d920cdc12489008143071c17d800d0072002c0b585f9007610d42df899d0142042204fc039001a002c5e0407781aa0db40798077019a027c03885fb15021b6a066c5c50b6e05da03bc181031e01dc2df812280ef063c2fd809f031a1a6c0c080f300ee003425f899d033e033405c80a113f503360c6809f133a063c2fd8071032e038c0d080cd0cf902d605a8990819b01c406686de834301c436e8d5f06e603f2071c07101c61b6a0c7c18d013e06040c7899d0bf61a6c2b9818d013e06040c7899d0076001c1f986770bf61a6c079807700e2071c0e280a1032e0bf4298819b033a2f540d0913521de0aec8a941a1838a02a4171917d057e43f2050c0390bf6003405c85b9034a130c0cf8a1f014245ac5c691a8833f00ec00383f3038e1b9489a9157066e257a0cec1c720d644f41719160833700ec00383f3038a24a40d7900122c20ae4884418d830203cc04f85fb038e353c0c6818f0d320bea0c7c5bf0781063603885fb076e0c5c33e86dc8303002c006803901e601dc1d0816082ef00e4006800b02c605ac1b98340829317ec0e3869905f6))) (q (ReplayFast.packedGroup 6 0x135c5d48fb51c6a04260098b6481fb425c2ff909481e7180486c40e78c061dca071c60121a1012e41c804a81b7074c56540b9a11a0b9451287e309be2a8c79f40718c024292025ccc100b10096038802507ca088c05c90cd01b642ec1f280250096088c0f49029056242bc0428ae116e9036e1f280250187088c06140d5866e373a067c69d1662032e4c5842b037d02fe3558657004e2eac0658bcb0bbe141c11280bf05fa2ce2065c02705b626e431a8c66817f273c099879319d502f622887cc804b01c401283e5046202f2012ce3d00e2433c0128fbd00260f9432b832f056200e485740bd804a02e61f281e90562271c0f386571896037435590af053e184c09983f508021bb485d8b270d36137c16b8cbd07c102d627582e3030502ae2018021015502be27582e3146102ae1f88c2f0a0e06fa050c0070cae1aac38d81270c260c644ec4025804a028402590a1219a42bc04f825f217502a615c8a3081434244012804b219a2ea412f84c5217623ac3ff871700363ef2012d0cd004a0f9204fcb6f013d009671e80a12196009485d8fbd13ba012a012d0a10096012448484c5004a40a4060826b1e8d028685790a10096028410589b30f121f543fe809f217601242628ce120510286850804b03d20ac43c387ad2382027c85d840117ca012204fc79515c2315202fc2e5168100f6355803d164d015e003865b0bfa088c1a3835703d2271c14382ce8097012c86380570ade026c0384051800e17f2025c0510096431c027ca0f1752316c02f404ba15e4334028804f217638f402590a120520b9c27a8fbd16da4afc11187ad1665012e0288e3d215e433402790bb05ca40a427a83290f5a2ca43c48751009502560098c6280bf08c43dc8415138a1c7c2c8849f00bd014684890c7012a015c2b7805101370d7c60c8c03164e16dc0de4095a12242bc8668051009e42ec8638c191f7a0fd415c9029010b0b9c61a4057812a431c04280570cb60f941118c8d06ae2c4c0f4408587ca0254866808500ae013c85d822303d240a41588b050f460fd461a90ae812b0f9402b90c7010f0a1c1a34085810a015c04390af218e088c0f489c720520b9c866865b191a0d5c1674087810a0b5c02b90c70cb2021c00382231b6e189c06e4087a15e43341739028810b424402882d7215e431c26b828700ae081c113902905ce433403bcb3905962caa03ad2311651015e850805700e3432c2ff90c880b347048db83e117de07da02bd0c700ae433426b83d713320f5202bd0c70cb2013c85d84d7175209b47de8e3d05fe1f4c814924100ab046c148404f809e42ba028c6032195013e863804907da097c26284d7121238f47de90cb004e0af42d487ab2051012e5b68fbc807b1a741cb822f05e900ee0038d548017124c47b4007800e00ec005803d0936127c02c85eb06e100f63dc803b8016194c01d85f90c86012c14a8a93007a29a4005404b992e002a022c33723e100fe00d82b900730cdc6d3400b808a00fc0388039091609642ed8af9001500e6043803f008a1c540988c590639003617282e320e9002e01c800d001605d42db84ca808b00fc01d803900e20034003800b008a14bc0cb85bf0b6611ac2b8816a808b00fc03880450a72065c0558051025d011601f83e9007e17ec0e380450d3a1a6418d839705e9011601d8039000e002c022804b03460312025c04507260e6c0254045808a013c1ae804b933a012a027c039001a002c25a86f10b6e05aa025c0770096011401f85fb009e257c4c6805518b619e44c0866300ad01564c685fb0cf602d2027c039008a00ec00383f3007e01c4006800b038a34e40cb80b9013e06940558109010a21940b5804f0ac228e409684a125a9012e01d800707e625f44c7897112a6266c1ed86890339011601f803900e201140d28258808b00ec022804b000e00fc0058147017901161f4803f80e2011403a803f0c0e015406a880680ab01d4022803f0076181c2fc85a10c8500fe03a8055008a01dc01d8071000e002c05f80a9032e14b4299809501360314357803e81370254003805d00720e342b88ab502ae028204ac00700ba00e40a5815d06c2028201fc007008a01c405481970a5a01d401e82f70a66026c05f805d00760fbc0e3838f031602bc12b803f024a03a43728297012a065453d40a9800e02fc02e803b07de01d4022803d0bf202a417b8611019618843ed8257019e251c43e8917013a37fc4ff81ae819701d4022803d01520bdc05c8007017e017401d83ef007201c40e381a508d615c40658561031602bc084803f15060492054c075008a00f401d803900e217ec00380a901b611ac06a85710c66032c0c940db808a00f40548007017e017403a80550076036c31087db04ae21cc3558e0481b7184405fc075008a01c429b81970c0a02fc06ac03b0072001c00585f9034a02f423585710b6e1bca05fc04500ea181401d81c70bf202fc1a088370c8502fe03a803b0bf20e445864075808a00e4038800d000e002c03a816b017e29440cb85c501aa017430280da81ab011403a80bf14a200f40068039001605ac0388197034a069c0b480070c1608cc02c813302fa039a05fc045007a03543038a93052a00ec05f40d5801a00e4005807502d600ec022803d00e2001c06a8197034e06942e285bf0152353c1f980db0c0a) (q (ReplayFast.packedGroup 6 0xd6e267850086a7165c5f143518aca16621a7c56508dd0d2e22283d6868b492c60384730b22012219fc60122a10cce3008fe28663064c7af432d86762cda192c601226105fe03180ed0bb205fc2ad881481ef13b407ac0f7146212b407a87048643004c7254303800a0c0a18fc7d3238249042f94119898a046218ec12d1c25010608d8040863702a475543198fa6074c51343158a9e0cd46208833155a281a188c28f13f90c3e1248c2286131ff466e430795c22c42181ca05104d0c063dc8ba9140a363217bc415104d0b7e20a8b4c85b7019c15b41f58422005437f41df8422005438987810f121e743d981f503ee077c0ec82a7047d0b5600d8b251c250b4e2758bce85971c4c3ce87890422092416282cb047d077e64f81de85a30b8c3838b03236e0b360e981f685970a9c0fb42c584921c4c565878106ea07bc0ef42c184c6062423542bf8c02461215bc01d001d0ace709812d1d590a9614181ac8547006400d8eb083c700640f142a189d62f0a14ec6010c0645da14cc43715be0bfa14bc6011ff90a361468f78852b3e342ff8f8a81b71c1c8db82e501b626ca147c1db03ba308a146c5ff1eed0a163558b2714f21a6a12bc01504ad0a0e0ed81d519dd09fe3dc8721175109f638b82718fae1fa4433426f8c02459a130c54f15a5096630086031f350086010800e84af18047424225844a3b5a128d1190bfe445a0ccc1991765093e06b90ac848f1804833424597ae3d6211cce5700263f5a11bc003121108d606b8f52846717fc87d4229972a379c0098ea6844f072c38b8225802e3f2a10dced9002e3f3210bcf750e2609ac3ce8afb22dd03a62f6889301d1083e407812c841b1c5c2f341fb85721d320f8c7d50ffa071a0f1c01b1d5507863008f7683a3180477c41cd8c02403a0e5c7ff0fae071e62a8ae111d5071600a86011bdd06e600c81b8837b111c4878b728377180c3009192836b00640da41b9849227a20dac6011e0906b64f481cf011d06ae5d98447184a06640a841a18c0245720c5c6011f0105f63008f9281cf18048c640cf8c0245ba05ec657019d01c6038802502fa02f40d580e703160684051810d0a9a1e342758cad078e289400a8df705ae27aa067c6ab019d068681990270a9a06840518e1e834300540cd8a5b0046115c795418b8146043419b818b1c7e2d4c3d982ad05723efa0c5c33702ba1dcc6e7812481cf06ac01280bd00e2062c25380e7217242b463584eb195a206400c801508a2115c7678e39103e3d0a0c5c0bd02fa42c40ae8736817b05f403880252042423484d818b212631b40d6908f017a068471a40bd835a423c0da80bc835b13ac51283c705ae27ac79f418ba1360cdc03880a302ba38d47da87a1157a27e20bec071004a029c0be9099216e4384818818b094e0b140d6850f218613ac0e241ad804e066c72281a1880633e45fd89f0831742dc87090d303760cdc0cd8dcf050e43720bec02500e205f425382c5034206b428781b9014e028c0c584e9037a071619b854d185906e605181b8835b05f40128071035a009c0518bab17fe137c0ded0331f8e310c72341ad804e2ffc85c41a1894e423484d8d7118da2e14810417d835606f403880a3038a06840be8603205e0b9c0d6418b831630e471d41a1a1aa40ac71f82e7002a2d920bec0710cb2135c60c817d07ea068419b89d10c16089c60e41a1a18a40cc0d08fc6838b42c485690251c7213d400a873719aa30620dec071211a426c6b881bd204106fe38f8590837b028c71a83131f6906ee0518e4483370cdc0cd41b9894e42e471c8c6b215a00540dbc4e9085906d60098fb48367008c05441af9516216c90c41ada182390c8178c451f8506ae03881a7804e24220d0c2b90109067e27583c6833b008c1388bb4817b296c05e842c833700540c74195937e2c2c3048ab883270cdc0c7cb65157629020c6c22913961f420c5d02715fe31ea0bec4c113aa12fa0bdc2e7159505de1738b6482e71f9c211415580361c4a07ec3d509b2209a071c65b0bc6176c2b68b62814b1804859407180e205cc00d87130c021ecc8598c2117bd01c6071802500e2129c636908d213635c407e90970cd60ab490187af0cd2029207ecd71211a195c0aa84370f72425471a8fb500fe2e8a073c6012059038e03880fd01ce038a0bac25f08020282073c0fd02ba039a0b9c6011f8103f684980fd02bb135c4d741578696056a0aacd7108421f948ff8c4d0d91054e15c82aa800f001c429414d800e2e2a041c0070105052e0038d06827f001c5fb412d800e4722094c0070ba1049e00381e281e7001c38d40b9800e4c0a054c007238d003e003800e80e302a4038908a815302a40799098815302e409f8025029a02a4094812709d21e32093c12d0a9a18040e981271752131425587b30f0e42ca093ce39029647dc3c340a9a172431417284e9024e391c5d484c501523f1a0a6c25f029a04b471c8e0b05721e1c3d987fd10b213b470f414d824e391a0a5ce3b09d221620a4cba918261ee20a3c4e9179d04fe05c80e701c6135c5d4812d1c72382c172813180362f82096c211025318047e087552165049e10890b90eaa3f1a092c6011c81043630090da8173043484d8025211a15346b880b9240a423a091cc6723fa26c4604410da136423484a810d0bfe425a086c2e52126) (ReplayFast.packedGroup 6 0x3c0118257036e1a0c103807117022bfc0aa831b20063fac67b8cf319722acc3b391d30ffa050c0a28a591642056c2c285af08fe145c27c819b021e0134159431b8636458c15c8c230492103a0aacff902aa4562103ca4f001e095c0db8023040e400c7f5833703360634709420780460ed41048263040e0dd424042078046081c105820904c6006c8b182b907e6103e0d98f0a87e709243bf8de2876b0b5c1da83f3081e12060d980231de6066c16d8dec881f008c026860322be103c16d8e6a881f2fd48ff84ab02b50fce00d8be122c50ed68c59159009a0ed212bc00f04ae0c567fd91032322456c15c8337184e09240d98f0285f318048ca4257801e293c17c807113d60b5c0db802315fe095c7f58ff9062a2aa403082491d59095e00782f9149e01c45c081b70636095a1dac1b31e010c6e0b7815503663bca12bc00f2006458c8cc80a31d02312483641b7a21644042a689eb05ae43cc0b8c33714221ecc3d791d3084201fc882400f949e003c2408256801f008c0b88481149e01c400789eb05ae06dc1da831107e63e9c414801906350fce2a8801b02de20a40d98ebe876b15441da8fed13763ea21dac551003605bc65681b31d8506de1da83111fee06dc83143b5a2da04c4806415582aa32e2007c02300e209d4636827913d60b5c1f984c7081e003c03083b5002e06bc7d143b59dae0ed475d440f9052064c81b43f3a1fe445482283b589d62aca0b8ca4f090205c412bc07104ae0ed40e68023012e006c389879d07e60a2a1dad01500361c4c65c917484af293c240909318da447419d8fd10046003c03092391db905c6527848102e2103a0dbc01b105105c613c80710fa227ac16b81b70a9e0c441d1817123023fd40b781b31df906de12b83b5167e06dc8b5440f8902293c6368279081d131e88a8fcf20760cec2638e4f247226f476d440f8fa2008c05481c5036e103a252c4f5142a2d1c59d42f9804609e45fe89eb00ce293c3c882f90949135606f880289a3046c55044cb832643da263c4eb172d0be62e68479072a0be2261c601235505be124816e89830cec22d44bf89ea1a3416144b58e122db21d4c3a90c2112ce27a8b6c8957131403b44a98c06180483f44a580462b1423544a1859219fa242c4eb18c111365db9104880b121476d43ff889a2e1c59c86de87fb0f541ff844d15ee101217cc3fd05f1127e8808fcf04be004c727449d9f9a004c7264499866e441422d8ed886fb001406f837c8533135c14c8c0286fb15bc20a837c892f49b4727440d8cb603b401684cf081a493c2b08bc9090f112c2e5440d8a06103424344938cb60142248d115224620ec77240fb8fca03ec3c2446988d23b6a247ca23091713141e2448981be393a03bc5df00ed1216126910e89070cdc0c6440d881a14820d7c4eb0a9a06ba240c02300ce003a23ec01305a511ee935911088ef218c3ce44759fb21e3c8934473a22a1f8c88941278046049a237c27f00e111a600b8fce88bb117472c44598022351c22c44658876005c56444638f9e216c564446197e62cc222ec0131fb1116e6d98a6088b31e7419b82410e1e098c8ef85570411114e00881468893093419b8d4713e9110e87d85ff21f110f62ff90ea886b0b8c40584eb063d0bfe3eb82fe886303b42b28938884f109c890442b969640fa213c5ff224910965d9920d07ea282a20fcfd7213248e4771441d8676272220cc017179d103e7eb912921323b8c20785512471105e00b8ee088230714389440fa2520cec84c440b963e43aa204c4750cfd101e0ad84038a9a131460f43f78092131460384370e2e2eb43f484df083e114492542f980ce0be21c1c3f71ca1036e1c180da87fb159c2c7816085ab048c16a825f1ca2069c874903d08062af43d983fc8807048c16a8fd087fb048c1718a1122390b5612f81a705aa0ff410880150246180437f907887fb069c09183f98c02451a16ac12307b239847468e2b066e2e345b382d51c010fde0098fd087e7092c52680a91f250fc65a98cb887df0cdc1e843ed85ca28921f5c2e303e50fa6300914287cb1e3c7e743d185c60e6a1e7cb51143a41321e6c60121cd0f2e2a9833b240d0f2682a8ad11fd10f1e125828a878709bc87a43c1864a438a1dec6011d250e8619b833520650e761ce82b907410eee121883485f30be40d1816a877341442ff904e8767469c2ff91a2875f005c7e443ab8bfe459a1d4c6610c1d0e3615c870287130e341c443a787fa2ef21d2c3a50026005c6f543a59c22004475543a38642384400a8fca8643006c19042299d52004470741c584522e540e243a1857a43b21cecfc905763f9211dc26b04750e6617283991b550e6e554839984862dea1c8c26b066e08ea1c7c38f1bf2006c6f9438f802a004c78b438d8026005c6f243899c12004475143879cd2004477843859c42004c7d1438385ca07540ee8a2b13650e0672480131f910dfe00d80151c350de61bb8013118d0dde7ea83738bfe3f4a1b8c55317310dbe19c8553140d0db61728b7a86d73c942ff8f22811f27a456d808e86b707a467481ea824730540914345a0ba17fc82f412387da048c02483450ca60d6a1a2c1230ca60d121b3c4c5056204121b2c60320fd0d8e3d9879d066e29d21b0c45114b10d763009034865f195c19741758b5a1b5205fc0bf02e9))))) (q (q (q (ReplayFast.packedGroup 6 0x1c3c9208fcd1092046c0208657018e027404c855d022610dc26f8ac90d421a7488086eb0d5a0d0a13cc3370872327208fc0d5034e3d4c847827920721274879910b066e0cb40bb8b4515de440488491030a7a047a13cc0d5034e43cc885849d0325076630b81aa81ab069c0d081a70316028c06a40e78f3a1ecc15681d9047d035607380d5034e18048ca8ffd0c0239f400a838d00e203b427081ba825f0c9c09742078ffa200436440e78146069c06a80e704f20aa47fd86010c06384c00a854d0e261c5c52d842d0f3a1ffc3f4845502b6108428b857d099a20143f68207087d0aa60d380e7200509e68c58e79002a09d619b816f8e2632743d9877481cf00fc17c40d581aa05bc073815f89ae4832073c0a301aa069c17c80e71ffa384c19b824b02bd039e22383d701ce131415c801b0c022b9483341d1888e15941a78ba117ba10ba06ac0a303a2069c19b89e305aa37b406a8f071d8205340bb8f0883a3069c17c4199866e278a0c7c01b002a384a0b7c1a70375041e0648b14815300246128447033210ca03cc4c9020d01362ff8e7c808701fc00780a901da002402182750046013413c8ab914a6082c063807903a226f41d187070c021ca482e8ff1008239c203cc00f01da0824038827900fe09d487f90371f9643d476b8553137a0e8c1838e4a809b01b403f800f0086008c03c804c8177154c0b740a9809a003c03f8043004606cc03cc27900f2180430180bb22ed01e687f8ed721f210ec1268fcb002e11940008c9d08a21cb46b8807900ce1eda026c04304120f0a021c07f001e09d4054818f01da09e44f5820905ae01c41548043009a2d241f88f0d137a3a12154c071066a043c00d82b90e261ecc154418f84f21f440c780a913d60b5c30081312031063e01181b3038a064a05dc4d702a902a603f8275001e008c13c8ab90412082c05480bb001203b40388a53066a031c02191231fb2063c4de8c771dc9063e0c7845d0621010e4f582d700850c460c98707064239643948040831f41141c2818e817709e43e88ab9041627ac16b8209004606cc05d81c506220c860c98fd886231c5c3f487070e521c3c92081931cb2124402383db16d902ee822903f1c42112475d40a993d60b5c104827904ea003c2538023222a0cdc15787b30f5e46fc054800901da2a1c7e78a5313a62af42448404815308240d98405047d01fe1b7841b001e01fc0768071001202a40918023017643cc8b190571fd6154c00d816f1de609e44f583070f2239ac1ca8a968177028c05d836f0836003c03f80ed00e202a401183a30e2e1fa413c89eb0f220e541f18361186d02ee1b7841b001e01fc0768071001202a401190ff21fa40dc7e58d710aa609e44f592390f220b5c76b8395094a02ec06f832080ff01fc054800f09c20a7203fc0a906de106c87c90ff036601fc76b80711ae2154c1f34127802a3872054c36f0836003c05480ed00e20c4409343b58c0618048d7412786de106c0078123004602a4076807104f227ac3c882d7072a0f8c2288335055e1ecc8e98a592252442c417904481530dbc093841b00e20cd44f582d7055e1ecc13c87d1004602a42084127824e003a1bac01900363aba1b7c36f0412180c935436f86de0824888860123410dbe4f58279001e008c3c883ad13ee196426b840918050c6e2b78bc88413082452742d5803200546f640d98036005470a407f84f206cc3e880d880870ce403f82ae801f003c02180ee84af154c590843705a901fe1b787b30312474c1b083e2808701fc02180cf00fe010c12b8023066e04e40c74257a02a45d400d82b910be27aa021c00f026e01fc0118fd1223a43dc13c89eb04120cdc16b8a87055e132c3d98013002e2aa48e98e511dba090c8e88043153d01fe03f8b2d001d075e17c910a82eb2ac4210407f84ae075c03f800f057e05d48b18feb20ae153400d831b060f27ac16b814503122bac52d417593d60b5c0ba83370a9a2aa40ec831483af01fc12b800f1572082c4f582d703ae30dc183854d076a13ac40c837509090ed67d3801b067b32b450043079fda416418380a31cd90c1e2758035060e23a20ebc9eb05ae008c19e8337076a15340c98aa903ae0c521dac9eb05ae28443d692bf23821804838873110420dd60c48aea867b04c47d9833d0146387219ec01505a50c6e0518e6a862b0ab490187b3098a474c60f428181460e8a0dbc7ad0f6647041844181803606020bad06d20060ae4301919701463a046248105036e466203fc25713d60b5c18a807f21e644042a6817080ff003c12b89eb05ae0c544f582d704f2008c0f68281012e01fc0ba4281a1ea06560d7903680ff002419b8a110f5a1ecc3d792bf23a601fc2758731144a04540c48fcf0236122405d407fa07640fc2a6807f084105d60ba90f51dae065421d90f882eb0cdc5088aa9154a1ecc3d784050502474c3fe884f0a9a108c363920902e90c5687f910b1fb2411427580f505a50b56004833b0516175c0a142b38c023c5212bc00f0413008c13c89eb010211c430b8d8b02b21ef44914207866e295a0dbc4c502a90676301919683370b5487b4195a1fe40dc87a84eb1515036613c802304121e441ca8067004611ac05d80d90409055613a8023033a177c59c8132828b046c19e400f832a003a087c6012031003e0078315149e) (ReplayFast.packedGroup 6 0x5fe135854d21e60cdc3f18a8522121e743cd8657040d0526063814901ae445487a849f160d052612f83f7074611745c6838481bb15340a440d5a4ee037406a81518a9a305c60340dd82a211ea06ac44d018f032402080d5018e43a487b911d01ba4434431879d04d62a1206ec14d0fc6446a063c0c701aa010406e90f111aa43bc22b90eb1f9211945118ed5021b13141ff40dd8082031c06a80dd21de439c2748617008217bc76a83af028d03760a690e6818f035406380dd01a6115c247912881bb195c22b80f310c61e2413592fd050a082c31680dc818f0354086817f01aa043423981d9018e07c43c482c6818f09ac063417fa1ea43f40ec82271dad0436079814d21ea09ac88a8657066e043468282d704160374355862d0d350356064825101aa0546020840b088607640a891271dc22c1c00b8fd482a3110c2ff9277160e3b7c00b837681ab11ec06a927681930104064812321ca129c885812f171a43ca064c1510c2e001c24980c882e7185c24940c98082102c213817f01920546020815102e6439c88a8b8d207505ce0c3826b02e649dc23b8a84830f061c875419389ae0ffa0c3c173163d05fe3f1927682e7135c1e241518082438c87a826b08ae43fc87c91bd00e203b42708232825f40f40919038823f09cc099409d82460be204cc6010c06405a039c5b903610106039809d023e02647a88041050243d422b8ac9086e300c221411f80e6027402080c982ee110a020c073013a3d4487b8099008243d422b848f21fd010604e80410192007c1d140c9808202740398617023e0892020c073013a43dc04c86171ea20104001801f206e392c0ec90f9195a3b5c126853d0c321cba020c09d00e6185c7a8811f025e1c1c39487130f3a3b5c06490f9091a098c1028fcb0416010481b412f8146392a04ec0a3025e02741c7412f813a01cc0978f2d02a20a1c7ad87130f663d7c19b82ad057a3c5a0a8c073013a02641698f56825f01cc04e8330821b473488a409d8146027206ac457091d031e771912119223f5a04ec073021a027406380ed09c20de2063c09d00e6054404c8071066a125c22b845d0e220e1204ec07302a203540868099013a03b40bf84e10db604ba04ec07302a2043404c80710e261c5c3d987e902e60274063847482e71c4c3d9820d050e0f94888412f80a604bc13e8e4f222a40ec8878fcf2222046c36582bd152903560868151013201cc0e281870e261c1c385879d0f661ca490980d514220cdc54282d7055a3274131820304160a1c0b941878e16484c0c980d59dca445406a912282a3043404c83d90c2e061c22386d1184a05445f584bc830f04340cf861701da01ac2b288131e2211b41a88445102a06c41d68186833f04340398177038a1c4c38387b30e52067c84a909b1c6a3b346b8845a833f0cd4516888f055e0ab413182d70406082c0b9c54b134226ac2f080c90081043603981ab070601cc08681ab0132067c009826f08ae09848228d111032153419b8b61084605cc13387e50fd2477c38c82af055a08fc1aa85ce81a7115c069426f80e63f3a130c45709d6206422e410d83b204320d5c10d04c2076404c80730355098608681d9013201cc130845714ba0a84822426185a640ea106c1932229067e72c8e4f033e38820d5c27d221904360e2810c81a713a424580d2821b01cc086820d1dba0264039870b242606aa106c09908ae01cc38592130836297424841ab81aa445a086c09900e6043488a910d1db6393c6a387b3066e284452082d72076098c101861f041613145dd8106821b01cc389879d021a447419b8a4d047d069e2368986821b02640398617028e1c3c8ff87130f661e740868ba51dc644a472b8449224104360868ea71d76284c770410d821a3f6470684491fa504360868337055a08fc15e8b7e821b4114509912680f30af403c40d588ae20ea039c0a300e50276601843715e501ce04e80d503c202640d581a700e6043404c81ab01aa033c22b860114ba45ea0d5c1a701aa01cc0d5843104dd06ae0d380d50356053413741ab81aa09bc067809901aa01cc03586170c0208348bc41a7853a035606a86011f3a119c0b7410d81da1dc206ac0d5021a01cc092c0ed09c1043604c827d01320354039810d0c0205bc19b91aa821b1c5c300816f066e4694035814d0c2e179c8d840d58c061c4c3d98601235e0cdc5ef901680ef180c06a4073821a0e8c0868073013201c439b81770e2e1ffc3eb90b1029a071c85b4073821a01cc38591bf1efa0f1c7bb4073824a043404c81a703561c5c3f487d709ae0a1c60c83f500e601dc13c4073858601cc82c41ab834e05dc09241a7813204340d387130f3a2d3c569916d0516092c13041a7824a043404c81a70c02053430b917903560a3c19d89e31df10a3e8ba84531dfd069e389879d034e0a2c73b4279a302031c8b54261a2ce09848b741a7849639c2092c29d021b069c08680150249069e147810c81d303a437e85ec80a3185c02841778c2e001a086c9fd0e26043415c8fc7066e039a086c70f23be0ab419b810c823f02a401d40d58c023a3a063c45714b1027600d8015116d026606a81a7013243cc241910a813303540d3849d01aa069c8799039023e442c19b8f531c9a05dc520870f193a442413191df0486284415682d70406082c13c87070e52)) (q (ReplayFast.packedGroup 6 0x17fc7f942458246098409e8245068a004c1908c4f066217fc8bf917d0676103485a4331a2f21034610429f8456079c14f83a8865b08341394327863e023e009808e86432fd43838c9d0e8a1ca41dd41bd837a41c218fce870bfe3a12188d01d0bfe4062183cfad0bfe3eba0abc013158e055c3f4840285c338b42ff8e2e847f08fc808411382264022146d2550acd09ee13d84790dde1912145c3d707aa104c4c34047808e034611880d1141e10545d48579097619d430a42738462034450784150f722ea404489c080b708c40688415138e1d7402d40ff802e0ab42a680ff095d09a617184eb01e9093e1188a42827b04f4023421b9b4e295464e413d81a215e45074047808e04f41d2821b011e2c946fe421b808e04f41d28e6b043639bc03d824484370b4c712413d808e04f20e0ce030bfe381209ec13d0382005c6f883ef1bc9070618f8e1c827b2e9c38983631c6501ee0bb84d709c2300c1ea80ed09361c7c22787ef0bc60d7c4cc8510808f07041d2804700f62c94047828c80d703940358565043615e4669813d02d108fe2ff900e83e3019c7ff41138bfe401a033c5ff1ff9011e02381c1074a01ec38b87070fae1ffc95f81f100ce023c2ff8f771df245745748081044a11048b7856f0ab1019e8af8ff30c2e337408d91710522124c8be40478382093c2ff8ff10382093c2ff917b03820e94389879d00f6023c00082eb051a07c43a18835048608fc195811b049e17fc38392bf051609648ae90b30af2118c03382d903d20d6c076820b02c2011c0c483db0225093e03d81c1074a1c4c047828d03e21e74000874305d61c5c3f4917f22d2457c77d8ff304e620d48b88243047e0a2c19590b500ce03b48bb857908760d6c2c9842083e301ec1a281c180f6050400980111d6a17fc759414184d21c4c5d383630bfe421a03dc07b01ae01ec0a083a502cf023c59281231efa3dd40a88f728283035c18381410246004422d808f174e0cdc83e8b2507ee3e420a0c2e100260c8203dc07b02820e940478707257e185c0a680070622059c03481c103e2458c8ae84c1049d059e7b88f75028e3dea0a0c07b0282059c26b84e118060f54076871f0fde126c2278c5306bd059e1d2816706233bcc77b81471df9059e38392bf02ce07c60d18225028e41820d1cfef22e6015482d41418282135c6018353170d050603d83a50e2e1fa43ff81ed0346050477b8ef5153a3b3a0a0c3a50e2e07c40b38311179e137c117832f0d562c9c16481410dda299c0f3431188b645d426083dc83e31fa43ff916f22ce2a7485941a380f6068c77f8ef31dee3bd40d78ebe834701ec1d287130f3a1e24047816705b2116c246832b04c6068c7be8f7503e23dca0d1c1ed045e0cbc35582c90282079c105822b03ee04cc16b86ed034505060a0865509750b6611a916e82cf458c8ad915d03e24562042c3530cb901ee0f682d90cb20a1c4d684d709c2300c1ea80ed06a60fd433f84a10cf20ac4355860b03ce090c03d84bb02ce308c1d885a914a636ac7a58f2b010a3d1216cc2d90622004c00883219d720c7e1f783888383185c0e084410102158c18cc98705fa1c8a188cba70e26017c1b1814d21110b6632f830705b2004c0088eb91d623abc1b1814f0a9a474c56c430985c613ac18f830904090b665d3871300be1e243ce82d906c64224530907d0cae0bfc35587df179e1a04565430784d2004c0088eb284d32e9c38983632105099619b87170e26290464e88550f6609a4312826524221b14361886f0a92495a170c71305b32e9c1b18eca856b0b8c2758b9b0409099638987b3066e28445208b911b4e0b8416c8265056a2a9a17fc713174e0d8c83642f99822151a16ac12320cd0b2e17191f0858f1c3c385833723be46fc53a414f8a9a0cdc11f8c2710821e743cd87fd10a212bc42c86c50afa145c3118359029e1b62156c54d066e0ab461387b30f5e474c8df884f0a8e108c54286c508fe099496942a98676154c42042a184be39b214dc25303cd0a3e3c48c1a8347068c1cf428584d60faa140d16b22ca41647b980c184d6030213cc5ff22dd09ce77d905f044a39ca137c3350735099e8ce85ff233508ee19a823b0529081e103918484c307648ae4259875645a20c1c3190305091673985ff1ce108e674485ff1d1508d68b3917b035e4172119c7e5044f0ce4364422580220b4a10dc1eb03d20d6c14d8168841b08c420a801d1049081e2ff9186840b1e243d98b2883e3004458b41d98bfe457a0dec5ff20e506c68cc839922c506ae00e84d480ef01dc463419f86ea11a2083c011020d066e12c8244830f0ed493b417f86fe08e207bc2e701ed056e0da821a815306f4054410d801e43a2021c043008101fe03f804081cb134c1a540d581ca0102007c00f0081032600c82ca818f031c7af80c91eae035432c81231ea6135c5d4838f1ea20cdc5c487170a7a0bfa064c041018e3d3c0648f531ebe03540868f550c2e05347ae8f5109d20b942f789cd1a51043606380d501923d4c0638f5f1e2e15347ac80dd1bf20e3c563842d162e1ffc2748e9b02b604347ae40d5818e0912064c0c71ebe0f6411a81511ea9031e06480d5018e05260cd910281ab031c02080d521ca052412f83808293439406b83f721cd035606380d50292442c0bf91010c2e43cc3f180f32211) (q (ReplayFast.packedGroup 6 0x27e00280090c0245e482e809f22b903060058fcb21fa43cc87a903724ba13d41768c4f08a20b744118e4a817303840768005001202042388ae9096e157c22080ea816f138403a409f85da1c4c14784a4811f105c7ea4085810a064c03a408580f601d614e800b0885011e5bf8a888017011c47e800a80bf185c238820e80b30194223920d176604d408e84db01720bf44da80e8803b110418c400b803a002c07f805900be01d47f68049164a121c26d8f1f011e0e64805400b801601d600e804700b2017c7fc8fed00ea401404f900b0d56195c07f86ed065e0ffc593869b056213146e6407580be0164023801d090e3fb42b7809b032d017e023805f00b2007403a8123074e012459280ff09b6023c04281ed04322c940a881f304d63ca2042cf210732404a03ac04700be016403a80851ff601b405b9002810b021404f806d003a02dc80f83ff065e131415880af1f6502de00e865f03920ab452a814e810b40541f78faa80eb007402384e100b2017c243856f01361dbc0768b7b048601d45578fba80eb011c00e8059090e15bc04d805f0ede2dec1218bc909ae03fc1e284d707aa300c32c8353010a19fc30282b104f622cc794405f80b2017c03a81231fde012459284c51f4e030478d407580be011c02c8feb00ea3fbc1aa8fea80eb007426b89c51f4e0f5470884f507ea058c05b884d0ea600cc148405f80b23fd402f812300e9017e02c8feb003a011c7fb819306a23fba02cc05900be1a0c091811300922c94262828105ca0db41218dab022601640918f8916863cd202fc05f00b205041d38113003a012459280ff09b6023c8d483911f1d023e32b86ab0dda13fc34c405f80b205041d38113003a45ac047805f1ee5023e0898059011e0a82089c11300b2097c091816700260fdc5d382c720f9059e592812302ce054471982851c0d059e74683ef1c55044e02c81130026059a089c25f02460f6473781510225050602c800b803a048c0248401180e136438f89110a1a002c925405f95ee0bf41fe40598356017c0a0915900b246241728047003a08bc0f691832312419428782fb138a4a6c27684d11cf106ae02f814122b2011c00e84e1138a03b473c802520ca068e0098b768283017c0a081a30356011c04f89c520de3a0c02a8751040906ae02c81410346017c8cf830920e9068e0a0805f00b2065e00e84e101da0094006826e8283017c02c916b00be011c4e29059189e39b204dc1410135016600e865700be011c02c80ff0d561bb434d869905ae137c832918b003a08bc02f915914222e343d68f7f257e08345b68e7880b30074023865701fe1aac376869b0d320b5c26f80590fee1eb426f801d008e0b5c02f832f0562064c1ff84c5055612b48b241418a060c6a07fc22f04a60a6c0f5822b1669017e0a0827300be011c0a08197003a068c00e848701fe3a047c3801303621c4c32b86ab07fe0cbc3d9846105f903fe0e48363058e1ff400980ff1cf5068e32c84e11806135c076835307aa19e457f867f0c160ac40f38243184d050602f8197008e0074117820d02823a0400982fe82830074117820d02820b1c00981aa8283121c11786591806135c18d835307aa19e4250860504f6229a02fc14104e6017a0a0c04700be08c416f405f808e065c0d181c10026007438391b704361f7c56582d7174e017c16384872112195c355814107fd07060e081ab058d070674683091c6506ae0e4836307de1ff407f8e2a8347065c023801d045e196460184d7090e0c6c21b835307aa128433c83f5114e1814678827b02c648c43da8ac7165237d20cbc1a3032e458c0d580dd22b506ae0cb81a322c6011c00e81ab1ee209ac0e084e0835708b411881aa838303b482b81a586e242b20d1c1971cd6458c0d1815722b5068e735801d20ae004c270832101da2bfa0cbc047138a065c0e0870f248200740d281a3028e055c8c081f120c5068e00e905b034607c61ff8367065d070600981a59cee39bc0d78e24832f0074243822f0cb2300c26b89c5086e0d4c1ea84a1063619e41fa88a70c0a33c413d8dfd158e058e3f487d7003a196414c414196620bf209ec231141e10545ec832c81d70a2c07541139cee097c8b140e181c2483200ec01d11fa011a070c4cf03a20394223845f085e2fac0708bf080eb3fbc0a88ff6803b0c4400e8075052a0c9c0894075827a01d400e811304ce2c9410381bd056a0c7a09ec075003a04f40f68123028208ec0128029025105060918075003a04f40de8207090e2e842b7819700c20b8c1028b7b04de1f5401280ed081a15840d283b302c60b0c27182e880eb096400ec13d138a007403a814106d609ac1f583068283007403a834b038209ac1f582e080eb007403a814106962c940f84141964a22b203ac245003a050403a8013060e08143ea87fd19ba08fa03ac075069d05060a0801c80eb08e40a082d90f6a01d417042d983921f5c3ff80ff19ba38ca00ec13d003a271419882d90bfe39c40478f7685b339cc0478f78803b091409e82d9003a0c0216cc2d9164a098216cc24505b20d0c7f783559fee0d460d78fa6868717fc8b88e7302ae45fa122c2450623271409e4245848a0d0c188833707a20c1a1a7ce170bfe38621a1c3430697004c0a04343869617fc1a18e9686973a4c1a1c3ef05c1091612283319fe2) (ReplayFast.packedGroup 6 0xdc007417782f603fa0b4c6cd01f1058e00380ea82ab0334016c5ff227500362ff913b0c0617fc26484c500261c5c3eb9147001a03e40b98154801b2af40b1865b21d6454401683630019058e00987170fae0556597914e8277008c0204129843a0792092c2230309012e27482e500950226044822881f7001c0b440e3800e033404dc5ff1fc5022600980171bd1021e531860e80f7001c93c400d81da42747ed800d0e2e1c2c3f48763237e44dc12b83cb1dcd003600980171cb627147734007850e135c071800702ee300c21b800d00f6002c270826d01da029c1a380f91fb6427419d8b210aa62d5c07d8c2a80f700340bb808703ae021c0068c03086e05dc0718123024a01c405b90e303c2078a006c4d71752300c21b8177000e137c071865909ae0a1c091800d001613841ea80ed07ea0d1c07c89990112074484f400d980610dc0bb800701c6196426b828700f604a42258289014e01c418d856f01360ce42de85bf02ba0bec04480f9001a302c5b88c0f02761aec58d85e9181902262a9816280f7048c03d408789ae055403f400789ae0d7c1eb800709ae19641eb835f0b1614f40718c29120e03b44d682870ada16e4043808901f20d1c0f84089804a002c05b8335044e1e6c5aa824104c6031406381811e3d021e61480ed01c6135c32c83d706be10dc29e808702c60224038416384662c82044c42123a60d8a043cc2901da0a1c05b808700e20d1c84e408781c630a407684d707ae10dc05b835f0b1615b42dc853d120e26b41438b210fca1fa43b28719011207cc1a3904702c60cec1318b69018a021a0f9c1f121c50226044871683e30f8c02041e39fb6010c7f5408983920e8c0f1801b153202247ed41e180362d5a0ebc0b701f1057e14b8fcc82ab055402040e381c60a1c091834700860274885415d868e01fa071c15d1fd230fc734801301c603e4218815f22a242ac778824d145a44da071c41b02ba3fa461f8e690026048c89f905509ae138460183d501da0fd424d87170fae0b0c8ab807b01c6026a044c0411b960884560808883a3427481185a91f6e12d471b415d8246002c0eb815d03c2074426b8ba91c3a049c74c81fb1ced07860e8800b09ae2ea472c41d1801607447ec904502ba313c89441d18056135c093815d02ee300c1ea843707ea213426f835f0a7a477480691a90ec245b2003c429000d06ae08d8b9d17e9066e2ff914682d702dc8954073868201ca0b4c5ff0199040e580913a82030cac0b4816b02da062408082a70289037e0b684e32446040a066c0df21da033473291551fca2c6489940cd81be04f4876409381ca45548a680cd1dde019422381d1214e0cec0cd8c9d0486092c04990ed10961e7a066d14d22aa3f9400b824d019a32720cdcfe50026005c73285551ddd03e68a183cd225a03e472f81c90356066a07cc0f9228618044e290e681f30fa406890e681ef03dc17384eb0c3e2b2c07c8acc836308c465a41ab80263f7a0cdd0e70e260d8c8a2417b8d561a741cb8b268267143c988407382d201cc0b04113853e04ca042cf69010a044c7b38f6f02f63d940ac8f6082f706ac0138f6902f605347b6417b81ae05ec6fd8f631ec2044c7b38f6f0242111c2248e9c82f709cc0d84051951e0142043c00b010e044a013c19b00163dac1fd8e05004e004c79240278336002c7b5822303d20ac41a380271f063ce41698f9500ae3e7c0bd8f7883830044163406b81da13840e8806a836324ec06341139ede044c0768f611e823c6419c8181018e0b1c00981b11485044e27081131ed106c61188dfa835717fc7b441a9841201020d0c0630d9d065e1a38040832b2b041a4829a8327087c56088b1030b080c44681e882eb012c3d640898112200a087c00b05c6031c16682aa817f10040c2825f077a10040c2810f017e1d8461b40bf880206140058175017e18048d8410f8802043c0c241278036049a0c2c00b137e031a0bac00b030d059e85385ff2149058e89b8185213905660a08362829f0fb4028414387b2413475e86e508323e920a0d1d30ffa101a09ad049026a035c825413584be388c091904d07ee004c7d2411d9cc617fc73241138bfe3daa075c60301bf18048a640c18c0244ea046c1c900362e0a030c0df00c2154c19d808c816f014412f80eb00a2047408980c1016d047607580b703c6044c02881ad1efa054406b8f72822702dc02881231fde006c10b80eb964a0142060c0c1035a18042008bb31f3a05447c540c180160a0c1c740b780160144052cb25018d027e18e8f1c80a302940058051013d0296005805103c2031a04fc2a5018d021630080c680a3014404f808501822de4052800b01d61c4c3ce800516ba020423882ef02b202dc11e40eb874615540f140c1818203ac7f5916322b2055c06e8e6a81d70304075808481830214028811322b502de1318d8a810b014400590f721e63f2c0428b5d01023b5c29e8017016d02160058084811b02340b6814303521d9412187e502e9027e028809f0342002c0608113010214f419e80ce8227033c075c601046903061d1812d03c5027e028800b21ee43cc04f814b01020e8c29e80b7995a40da04fc00b00a2021687b800b21ea43cc0ca90fe80eb002c1284051810a02dc03a865900a201d460184d700f60f541fa84370016030404f8ba90745)))) (q (q (ReplayFast.packedGroup 6 0x18402e805521e2016c04ec13d1cd1016e02a805d013a00740068005121244fc27580351762033402f84a701ee0f2402d9156813b015402e8fe88013007400684eb00ba01540048b1110b212c426280f90a7a0f5c39181a719290186002890900ba0154060806100aa017c19b89e300ba027407c80af016b180477640af801a109400e409d801a00740d7806180ba015419f405d80be0034030801d013a10d4002890905c602bc0a9801b0572180436b87b3041608443a3805d1cf902be02f800d00c2007404e8435000a242400580c71ace02bc726841517520c0c0ad910504ca442a057c00b000a242402f800d00c2007404e843505c6004c053cb6522150276030800d094e0074077805f05c6002c05384eb013a02d41f092190fa615d492091df17261cc408a82ab055e0dec186866f03a60d340958ce50429029e00289090016057a030c00d094e007407780051212017c171800b07ea0f541e984c5013a018422080a7055612e417e8563011a054c14b40a78016001448483f500c200341ea84c50f66129c077809d1766056c389408d8102031a030c00d094e007407783d5098a0274002890900be0b8c00580611ff244040a9801b05721ecc0bc87471cf228bc02e4061800a2424030808c813b017c00e82e3001a00142758b11102e1fdc3ff8451257e46dc3da811703f20b04087408d87a610dc1ea84c5001a0074005805f05f2400c05782d303ba3f62030c3d3086e0f5426280051212017c00e82e30016003417c8061011a2b2c00d849d02b60c0c063408d80be0ae4885406180be003400e826905a5017e05b805507820154002805f18be396a02fc055000a24240b5800d003a11f47ed405b85ae02f202ac1f1001b003405b8055001a002c02d8007013101560758055001900de0038e94801b0034002805b011a078401b400d80b6038c04e805b011a03b400680a71c9243c4063908b0672018407c805f01021ac476a40618672031c2a9923900c23b52053c0a7025e001c08e40a98bfe398a006c09d00b6001c0668123057a003400e40a7800e03b40b3400d801a041204ec05b011a00dc0f1807a806f048c002803722560d1c87940378246001401b8fdd068e3f3201bc0ed0246027401b80c7211e06a44f5910b22020b5c2a98170806f00dc04ec12321ca03b4091909f066a311c65a8abd04623972047c0fb2275023602d81c9011a010c04e81c9011a016c07680a7083601c404781c90082010c02d812301d632e40038b531ffe384c0c880611d59029e04681c90082010c02d812301d63fe400384b9014d023e02d81c90086048c08c8fea811b023408c8fda811b016c076808d01d63eda046c05b066a023c046816e811f023c07c86170151023e0478a2d0e2e1c4c387824b0fd21e743b2825722a1023e00d80071fc62a3c066407583b62aa202dc05b00ea43dc0678fee80eb01d402d80ef039a29f203ac07500b606147f080cf021900f632b803c80b706140058fe1225e007402d808f05ae00dc05e8b50811f00141a3805b229608bc19681091cc1016e002805b068e066a02dc00500b501d6075805580aa023c03a4055803a0b8c00580eb011e447419b82af0f5a20e48db91c100aa394412f910303ee082c20a84bf17a2446a02ac0eb0016052400e811b05c60abc3d692bf0222062400580c7000a00248f782630652137c062814300aa446a0a1cb270c6e03ca05cc01305c62b440a28b670dfe13c435b837b04260c2a047c00b018e007407680b900e2050c15e81a30016031c003801d05c617841be808f02e635420a1c00b018e007417182ab02861eb400991b703ee05ce10580b9000e01dc2b7810b0f722ea417b81be81d7033c08c80eb000e007417186d70422082c15c801b03920aac3d9874700ba01da075c007024603ac0dd40a7800e014c076812301c2029c57f843904b62f12075c0070392010c07541439606007208cc0cf000e0a72067c0cf0232050a05ecb2d0179050e0e4800f07f1046600e82e30dae084410582b900360aac3d986010e8e3a2402ec005082a2ea408c805c826f1554068412f866a06c2028c3bf076e09744f9401d80a2007409b84a70286180481a8043025d050e09b801d000a001c103405b868e0332028c01d026e048c0028142803b04dc003800b003a0d9481f401d826e0074076800b00e207b402d800702462d2c125805118460ae47d7413782ee05cc0778137001600743008fa3158640ec822815701ba38820bbc17303da016c005801d20e241e481f8fad0572420c2a68337062905ce002817303a2016a0b9c00502e607448264173803a00140e8904b209e41540ac835c82bb004c7d9414382e6080a02dc0b7208d00760a1801d01ae016c840905d0406036c81f4143803a00140bb401d80b600140ae85ff0c2e02a402d801d001604d40668007028500762ff8601018e41045748081017203bc2b1801c82ef002c0b9c347209d016e0b9805b03e607ec1028005165a0d1c824904d209e3af405484470bee2b5426f85ff02ee033202dc1f303f60814002806d041a0d1c02d9055209e1124711420d800a0d1c8234207868e0ee2102c00f2069080e827804320cd07ce0f981fb829a12a20f9c00b029a10aa0f8c4a70309079682d812320ad078e00281e1868e010a04cc09906ed07461a3800e830b) (q (ReplayFast.packedGroup 6 0x30f4001897706d2001c37184bb048636dc13b8263002227ac09183d7086e022c002808100d645648b181a501d901ae03f805f12ee090c01884c507ae10dc1b489eb187a000c6db8277000e1b8c25d808b000a020400883fb00d601da040c01120c64164154902480d701fc6db826300d637f473b8e6d06e238e203bcfed078a3c6a035c07f157a1e74028403180fe017c6db827712ee00c419187a307ea0fec00882b100ee01ac8308ff5020a39d203bc0110246129c0f28e6b020a3faa035c223000e014400881ed0f2e470416183df04b2115c573405f800e2232014c011016d0096067802480470a0c02f401180520044021806b0046088c4bb849306ae206c14d82771b6d008e014801100860fec0118043044607a415880378e262b2c3ce82d700a1008e0148011004600dc1738043044607a415882ab0f5a470441c8076806f020401b85ff1d21020600980290022010c1118a43203d01de17384be80d7004401480430446015c032c97703d22f9c25d40519b6e2adc4bb404f80ca01ac22380e507a603a42518495012210ba008c0290022013c091805102123c2a028c029009e0144011812304460d1c2438109196a000c18d8e8115fe158406e900280a3013c1fd8028809f00440778029024601040658ed8802303bc014812300220cdc084818d02761164726401181de00a4091910b0022015c8cc401181de048c885802900460b9c1fd82231d02004462b8aca8053013c01480230016001c02880c700d202f45ae81c516ce01ce19b818680a300a40038073004500a6027802900a201dc0638ed521d6008422480af1c9101de010833713c602d2028c0210052013c00380930bfe014419680759dda070473140298052027403a8163018d01d6014824f004100a6027812300ea00a401d407581c2013a02cce490c02398a027c059009e048c0474059809e008c171807500ee01640918b65000e067202cc123002a006c04f8059200501de03a800b009e048c063809d00de048c005804f00460b8c3898b650f6601dc1828fcc80eb008c171800b009e048c03a87130f66284403b830501663f3203bc123000e465a03ac00b0246056a027c0810046013c003800b030e002c03980c7066e0b2c1058077013a2ea43dc810b037d01ce1718073026203ea039c33700ea2d92027c007019a01cc00380cd010217fc0278e628103001c0118081001603342ff8021058e004c7f1408181be0b8c040809503ea0dcc040c1f500a635dc6ba8fd500c30b8c0098acb00c202e2011c023010203f402a903b0c06001c83940fd8046020407e8043021241da040c10f0102041c0918029000e00ec1c4871302220cdc1b18c9d1b4e031c12482bb1d8d04460838081024600a401d83891e7a415400581ad018d043e08380fd0086043c0358e330742057410d410f81fa042402140818102157c574856f130d041e0118107000e06f2083c137000e02bc25480c68047041c0058023000e0ee2084c2231485008e08380fd07f6088c1a38cb500460cdc79e8e3302ba09f2083c1070212001c21541098c06001c01f9086820f3e8c7d98101866e04e40b740fd82460b5400385ff20d103ee005901d0c063f6207bc0b721c503be0918007037503b60918f7081d71cbc42d810681c73ccc79b81c71e75037e06680738c0610f2006c00d04e10016002807281bb001408040cf800a068204fc005013d032e00281b2819300145df40c5800a0b6a05ec005056d00ee002803a8107001404140af800a052a054c005027d0276002812c810f00140b04035843e021a010c03500030084000913e8137035c89f4097948e02da03cc0d9070501be0c7849c80c72df405b406196ee02da02fcb07016d0176005819e80b7195c0bd4059971a02da02ac00b01f1014e04b80c6807b032405b402d83be02da010d14b20aa00b40108ef1138a3fa423e8e68804300f401090f0807b089404e4021844a39a4275801917722ea2000c2370002035c07c4001800a0004091914b00420e1c1fb4035800e01ba016d1510c0243c2000cfe9000a04fc12f8e69226e048c8a58013000242ac03c80cd00b205a2000c005027e097c734913700c6415419f80c7000a046c009812300020c8417587430656040406b8835051a037c4d3401d801e4392006c0890e2d002613f80f8800b0014484805d00aa0184016800921ca04f472e400980aa017400480cd00b6018402f800d094e0074275803501f200f43dc8415175204f4222876d21d60e7402986db0a521b2c602403d80ba01540168009023900d6016805500ba002406680a900b60374006402d80aa017400480cd001a007401684eb006a2ec404d402d80aa017400480cd000a24240164009800a242402e805500be0034253801d015e00ac004822f253603147ee811b007a0bec3728133227900f600e811b00260034253822f01de00144848055007a02f426f80cb0fd6262c0e185bf05ae0bd45b6838b0e920594175874301be20d2062c00d003a02bc015805b00ba0154275803510b203e421280c48013016c03080051212017402a800d003a439401a8008815f016c03080051212017402a80af21ca031c7248009082a1ffc07e87271f9102be02d805d00aa003402f80af02b203e2057c01d00ba01540028909045e0cb472e800d015e031604482d280b7) (ReplayFast.packedGroup 6 0x7406b80070006003c005801d04be08dc0248135098a00448a48e61225e3f841738013062606ac0a28a7f065605b40c4808721450046001800b001e0154004c1510001001e004813d000d002600180c7000e027406280af00e200240088fd122363b7400b80628023031c003802b00ae02bc0048029018a01c419a809d0a9e481420f40098006031c05780c500e2003c004810c800f000c1ec8007003e0044012802f1ca2395c17284e91cb2053c28d8e4f0a7a0232017c003004a00440178fd12236313c81e402f8022001c00f802500a600bc7eb8d791af60184821402f80961c1a014c003221a444c27482e5222a05d45084025801e004400390ef0006051c0864011800e007c00580110006003c1e78b650001007e001800f016e007a003c00f000e009407b40078006001c014807902fe0b9427481cb070a03d43a9923113860a440198e0c8053003c1c040078006003c0058029000e3982014c00b001e004c01380078112000c005800f11fa001c07c40278006002c0078fe0804b002c0078e5b00263f6a00fd12f028e44d2008c00b001e051c1699052801f000c0078977003e0044001800f044632dc6db40118006003c12a80251582007c00840258006003c1fd8003004a007c00782231b6e07a44e3804f05620b3c0188a63006a18cc014802706d617fc7bb80371c0500a6001800f0446184c1fa801f1b76007402887970f3a470443183e1037a137c27a880b0d3e467a012c00300d5007e001800f117e000c00780c30006003c1398025003e0b5c014801d005e0b4c1a2402f800609e48b8402980060074017827d0e1e49040148e6f1fde416c8b28b6d09ea0534522402985a6051c0149060805f000c7ba82d31e610096012801f0006003c01782f105e60e94111829a805f000c007802f068e088c10089c70326044a017c003001e0e4c09240258006007c00e82d7001e0e940ca83b105e6143c01280131bfa39bc73a80d300b200c473640258006003c78d8fef1f4e3fd470884eb005e072c3a981150446035401989d6803f000c00e82d7001e0134560806500da0654179801f004a01bc01d801300ce218c3d98c4705560ac40f481eb03fe020c067804302423efa033c003001e2b040ca801f05e600ec00983b1068e000c16b800f03fe07a415882ab0f6a00c4001900b0396401201dc003001e06541d882d7007601640f482b105561eb43d991c10ffa00c47418cdd1c5100ee001800f05ae218c03d40258006013400780651582009400fc003001e032400f822100cd0096001800f00ca007416b806f0e2609f45658c47056207a40ff803b004901be001804d001e01940ca82f305ae01bc03dc7b305560ac4618406f800600743ea87510ffa038c66e8f971c0212cc7904065809a01bc001800f00520192037c1ff032d01660018223001d0136001800f009a0c5c1678223138d01360018c31001d01060c183e08037002c0e24005864a0ccc00d82b9000900f60ed81dd184d0076001804d001e040c026803d2216000c01e804d003a01ec02091030a9a02dc19b83e7220900f600e807b016e00f402c8199231500f6001801d00f6092405b803d23223fec15c88b2807b013400e807b007a06e420d806f1f0e01dc740406f833202da00ec003003a01bc03e80b700fe0cdc04081811ff5020619b814101cd01fe00e806f016e400c00d82b9160641b2037c01d009a031c05b809d00de40e417180a680fb010400ec003009a007400780c08083000c020804d001e01648808e7903ae08448c583370596419203dc003009a003c77480b71db23c2c19b81811d59019e401807d1b950136001800b009a44e405182231cf607a48ad82b1006e3fea026c04d0016019c02080f91cf2088c0f49159056200dc7fc406780ce05ac033800b0071019e05180671fd639ac5fa8ac723fe1fa4203916280cf088c0f482b102b2400c05180371d010136033804d11fa3bca026c067009a01fc20d80411cd608248ae8f71049a03ac105807a80ff05ac033c06708360104005807f1cba004c00582c7013501fe026822300f700a447e806480cf002c7f58fdd0212400a026c41b008201ec03f80670026013203fce7f00263ffa03dc26100f60b1c8cb407b84c201ec20d804100ce0af401b804c80f7002c0aa401d8006007202cc041001602dc02c807b221639345ae849880f702dc300807b066e465203dc0b701e20844165824680b3002c0638601054a3e02020c02b014601640578041018a075c02a807122020c3c15c8ff880b309cc06380a300b2155415f4059818e10e406081b513d2062a02bc05900ae017e04e80d080af000c02c8057016e003c07c805f00ef03142374059816e01dc001800f00b101de05b88bf1cb5017e00180b700ae017c730806b917e003a02fc0c5013a0344001800f021a01c407c8eeb004202ec7f04057816e02bc1048e5a809f000c00782930251010e7e280cf1d6d0106780809d1cf100e60ac8020806f000c0078013006d00c60f381e911fa12ea014c003001e088c0fe82f105e630c416489b712ed0046001800f1b6e09dc08f400782b20002001c0030052004403d400580720082001c003157200141118042800b048c008915d000e0762001c04100ae01fc11181e900be27ac03f83fb000e1b8c4bb84bb009e00c4262805f00fe))) (q (ReplayFast.packedGroup 5 0x36c00240038002001c00180090016036413a800100060024261400b800e000400280030012002c15182d10006001c000800b00120a8c13a907c801b001415280008017000400280030012002c141800d012e41f2006c00100460012005c001000602740be4009800a0004005800d0012027412f801d054a18040078001000a001c17184eb00820fd45d98f8a801f02742aa8f348013000400380050c020a9400780091d8a0b8c37f801100ba02bc750400f8002001c00281cf03a6075463281ef159500360028001001a004c016800e802700040038005024e0b42006c007000a003400e801305c606dc50840138002003c00a800704ea0002008c007008a0012007c0010c0238b2006c001000e040405f80048017000400380810016001c0008005024e00b41688e3280170004003800500160204055809d003a0a9479e8f2904d20b42005c0070002002c00683371166076c0b7400d80020024159400b8002001c00482b900160cdc75c400b800e00040ee816e801300240038001000a00640b782a703a63542004c007000a000400c82c4800f02dc002c00f000a0006000800700be0042000c01f0022003c00b8055001600e4001801f0022003c00b80550016396c7ed80130e2e1ffc3f484070001001e004801d003e0044007801700aa002c0038085001a006c2ff80cd01fe016c26f8ad680370044007827300160214004801d002e015400d8270801b0044005800f010a002400e801700aa09cc00640098006007c008800f002e01540058008803f000c008800b001e007c0108e60803f000c008800b001e007c4e28eea8043000c008800b001e44bc0108013058e0002010c0270021007e001800f0022002c010806d01a239840e0912e802f004409b80110016003c47e8017019a00842ff80110016003c03a913080370044005800f1cc62b1c7f14017829a001a008c003018e003c008810d164a43c400e801711fa08140d780f8802f000c063800f00222c9400e810d1f923b5400b8717003603e40348617178e081200dc003001e00440868fc921e2005c58b90ea8023000c05b80111fa2447419b801b1dba005c5268c9c8037000c008911d016e031c04e807916d640f2008c0b700a6031c008809d0152007447e801b003e360c6bf8e59208a01847ec401f835e38840ab8fa2803702dc727903b222a0b8c27583290f5a2842008c0c7002203140578ba900e201dc2628fcf1db6107488a4011814a0074007800700361c4c3c4801101e6195c35580a107ea213426f869d164e0b5c31680ad03ed004604c80b7003600446eb80471939004603980b6800f001c00e80a5000e) (q (ReplayFast.packedGroup 1 0x3419b800680170014000800701b6002c006c007000200f40b7400b800e000c00580c50161002e004800d000e00040018f27007e3e82004c001000e) (ReplayFast.packedGroup 0 0x18001005a0012001c007000600240058e98800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38734 : (runProg 6 (evenMask 217) (s38734,get4 s38734 0) p38734).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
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
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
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
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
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
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h50 h66 h74 h75 h85 h89 h98 h116 h118 h119 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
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
  have u115 := (R u119 (R u116 (R u113 Z2602 113) 116) 119)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s38734 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3708,(R Z7263 u74 74),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z979,Z4875,Z979,Z979⟩,⟨(R u116 (R u98 Z1847 98) 116),Z5603,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u50 (R u49 Z2529 49) 50),Z6741,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩⟩,⟨⟨Z282,Z4010,(R (R Z7390 u75 75) u118 118),Z282⟩,⟨(R u32 Z1203 32),Z4977,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2035 48),Z5980,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2998 u114 114),(R Z6855 u125 125),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z480 u9 9),Z4326,Z7531,(R Z480 u9 9)⟩,⟨Z1413,Z5072,Z1413,Z1413⟩,⟨Z2226,(R (R Z6214 u74 74) u118 118),Z2226,Z2226⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7001,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z719 u74 74),Z4650,(R (R Z7732 u89 89) u125 125),(R Z719 u74 74)⟩,⟨(R u32 Z1578 32),Z5263,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2361 48),(R Z6398 u125 125),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3495,(R Z7140 u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3764,(R Z7293 u75 75),(R u65 Z118 65)⟩,⟨Z1018,Z4920,Z1018,Z1018⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5712,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2750,(R Z6765 u75 75),Z2750,Z2750⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4094,Z7415,(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1244 96),Z4996,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2073 112),(R Z6038 u75 75),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3051 u115 115),(R Z6900 u125 125),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z574,Z4402,(R Z7559 u118 118),Z574⟩,⟨(R u96 Z1451 96),Z5138,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2255 48),(R Z6260 u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3337,(R Z7046 u74 74),Z3337,Z3337⟩⟩,⟨⟨Z749,Z4733,(R Z7809 u118 118),Z749⟩,⟨(R u32 Z1627 32),Z5308,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2403 48),(R Z6506 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3528,(R Z7172 u125 125),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3860,(R Z7317 u75 75),(R Z162 u3 3)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4936,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u98 Z1951 98),Z5788,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u119 (R Z2835 u115 115) 119),(R Z6788 u118 118),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z350,Z4166,Z7458,Z350⟩,⟨Z1328,Z5017,Z1328,Z1328⟩,⟨(R Z2134 u97 97),(R Z6104 u74 74),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3121,(R Z6923 u75 75),Z3121,Z3121⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4470,Z7605,(R (R Z639 u5 5) u9 9)⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),Z5183,(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,⟨Z2301,Z6298,Z2301,Z2301⟩,⟨Z3399,Z7069,Z3399,Z3399⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4762,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1653 96),Z5429,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2435 112),(R Z6598 u125 125),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3614,(R (R Z7197 u74 74) u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3878,(R (R Z7351 u75 75) u89 89),(R u65 Z221 65)⟩,⟨(R Z1147 u118 118),Z4952,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u119 Z2009 119),Z5868,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u50 Z2957 50),Z6811,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z383,Z4262,(R Z7488 u125 125),Z383⟩,⟨Z1371,Z5053,Z1371,Z1371⟩,⟨Z2191,(R Z6176 u74 74),Z2191,Z2191⟩,⟨Z3211,Z6956,Z3211,Z3211⟩⟩,⟨⟨Z665,Z4534,(R Z7703 u89 89),Z665⟩,⟨(R u96 Z1546 96),Z5224,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2334,(R Z6347 u125 125),Z2334,Z2334⟩,⟨Z3443,(R Z7096 u89 89),Z3443,Z3443⟩⟩,⟨⟨Z920,Z4805,Z920,Z920⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5496,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2476 112),(R Z6710 u125 125),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3663,(R Z7220 u74 74),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,(R Z7269 u74 74),(R u65 Z28 65)⟩,⟨(R Z988 u115 115),Z4905,(R Z988 u115 115),(R Z988 u115 115)⟩,⟨(R u116 Z1852 116),Z5652,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2673 116),(R (R Z6748 u74 74) u75 75),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z289,Z4030,(R (R Z7397 u75 75) u125 125),Z289⟩,⟨(R u32 Z1215 32),Z4981,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2044 48),Z5998,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3009,(R Z6864 u118 118),Z3009,Z3009⟩⟩,⟨⟨Z518,Z4342,Z7537,Z518⟩,⟨(R u32 Z1420 32),Z5091,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2236,(R Z6226 u74 74),Z2236,Z2236⟩,⟨Z3320,Z7007,Z3320,Z3320⟩⟩,⟨⟨Z724,Z4674,Z7774,Z724⟩,⟨(R u32 Z1582 32),Z5267,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2375 112),Z6414,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3505,Z7145,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3823,(R Z7299 u75 75),(R Z139 u75 75)⟩,⟨(R u116 Z1025 116),Z4924,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1905,Z5727,Z1905,Z1905⟩,⟨Z2754,(R Z6771 u75 75),Z2754,Z2754⟩⟩,⟨⟨Z334,Z4110,Z7421,Z334⟩,⟨(R (R Z1275 u9 9) u17 17),Z5001,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2084,Z6048,Z2084,Z2084⟩,⟨(R Z3078 u52 52),(R Z6904 u74 74),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z590,Z4422,(R Z7566 u125 125),Z590⟩,⟨(R u96 Z1458 96),Z5142,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2269 112),(R Z6268 u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3352,(R (R Z7052 u74 74) u125 125),Z3352,Z3352⟩⟩,⟨⟨(R Z771 u75 75),Z4743,(R Z7817 u125 125),(R Z771 u75 75)⟩,⟨(R u32 Z1636 32),Z5342,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2407 48),(R (R Z6529 u89 89) u125 125),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3543,(R (R Z7180 u74 74) u75 75),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z173,Z3864,(R Z7323 u75 75),Z173⟩,⟨(R u21 Z1101 21),Z4940,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1959,Z5816,Z1959,Z1959⟩,⟨Z2840,Z6793,Z2840,Z2840⟩⟩,⟨⟨Z354,Z4190,(R Z7463 u118 118),Z354⟩,⟨Z1351,Z5021,Z1351,Z1351⟩,⟨Z2146,Z6111,Z2146,Z2146⟩,⟨Z3158,(R Z6930 u75 75),Z3158,Z3158⟩⟩,⟨⟨Z646,Z4486,Z7616,Z646⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),Z5189,(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,⟨Z2307,Z6314,Z2307,Z2307⟩,⟨Z3422,Z7075,Z3422,Z3422⟩⟩,⟨⟨Z883,Z4769,Z883,Z883⟩,⟨(R u96 Z1657 96),Z5453,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2456 48),Z6624,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3618,(R Z7202 u74 74),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3883,(R Z7367 u75 75),(R u65 Z233 65)⟩,⟨(R u21 Z1159 21),Z4960,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u119 Z2015 119),Z5879,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u50 Z2963 50),(R Z6817 u125 125),(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z404,Z4278,Z7494,Z404⟩,⟨Z1377,Z5058,Z1377,Z1377⟩,⟨Z2203,(R Z6182 u74 74),Z2203,Z2203⟩,⟨(R Z3236 u55 55),Z6962,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z669,Z4550,(R Z7709 u89 89),Z669⟩,⟨(R u96 Z1556 96),Z5235,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2343,Z6366,Z2343,Z2343⟩,⟨Z3451,(R Z7102 u118 118),Z3451,Z3451⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4811,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1800,Z5505,Z1800,Z1800⟩,⟨(R u112 Z2480 112),Z6718,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3670,(R (R Z7226 u74 74) u125 125),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3741,(R Z7275 u74 74),(R u1 Z36 1)⟩,⟨Z992,Z4909,Z992,Z992⟩,⟨(R u116 (R u98 Z1858 98) 116),Z5679,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R (R Z6753 u74 74) u89 89),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩⟩,⟨⟨(R Z296 u66 66),Z4058,Z7403,(R Z296 u66 66)⟩,⟨(R u32 Z1221 32),Z4986,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2050 48),(R Z6012 u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3032,(R Z6876 u118 118),Z3032,Z3032⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4362,Z7543,(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1430 32),Z5101,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2240 u75 75),(R Z6237 u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3324,Z7020,Z3324,Z3324⟩⟩,⟨⟨Z738,Z4690,(R Z7781 u125 125),Z738⟩,⟨(R u96 Z1602 96),Z5287,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2385 112),Z6424,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3514,(R Z7151 u125 125),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z154,Z3829,(R Z7305 u75 75),Z154⟩,⟨(R u116 Z1031 116),Z4928,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1920 u97 97),Z5742,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u119 Z2821 119),(R Z6777 u75 75),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z342,Z4126,(R Z7437 u89 89),Z342⟩,⟨Z1307,Z5007,Z1307,Z1307⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6070,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u116 Z3087 116),(R Z6910 u74 74),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4438,(R (R Z7583 u89 89) u118 118),(R (R Z614 u74 74) u75 75)⟩,⟨(R u21 Z1480 21),Z5146,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2279 112),(R Z6284 u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3384,(R (R Z7057 u75 75) u89 89),Z3384,Z3384⟩⟩,⟨⟨(R Z775 u75 75),Z4752,(R (R Z7848 u118 118) u125 125),(R Z775 u75 75)⟩,⟨(R u96 Z1645 96),Z5375,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2411 48),Z6574,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3559,(R (R Z7186 u74 74) u75 75),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z185,Z3870,(R Z7329 u75 75),Z185⟩,⟨Z1121,Z4944,Z1121,Z1121⟩,⟨Z1977,Z5852,Z1977,Z1977⟩,⟨(R Z2866 u52 52),Z6799,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z366,Z4206,(R Z7469 u118 118),Z366⟩,⟨(R (R Z1357 u74 74) u89 89),Z5031,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2165,Z6142,Z2165,Z2165⟩,⟨Z3175,(R Z6941 u118 118),Z3175,Z3175⟩⟩,⟨⟨Z651,Z4502,(R (R Z7626 u118 118) u125 125),Z651⟩,⟨(R u32 Z1522 32),Z5197,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2314,Z6322,Z2314,Z2314⟩,⟨Z3428,(R Z7084 u89 89),Z3428,Z3428⟩⟩,⟨⟨Z897,Z4779,Z897,Z897⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5463,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u48 Z2463 48),(R Z6650 u125 125),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3645,(R Z7208 u74 74),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z261,Z3974,(R (R Z7372 u75 75) u118 118),Z261⟩,⟨Z1180,Z4968,Z1180,Z1180⟩,⟨(R u119 Z2019 119),Z5954,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2984,(R (R Z6834 u89 89) u118 118),Z2984,Z2984⟩⟩,⟨⟨Z471,Z4294,(R Z7500 u125 125),Z471⟩,⟨Z1395,Z5063,Z1395,Z1395⟩,⟨Z2207,(R (R Z6192 u74 74) u89 89),Z2207,Z2207⟩,⟨(R Z3260 u125 125),(R Z6970 u125 125),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z688,Z4582,(R Z7715 u89 89),Z688⟩,⟨(R u96 Z1560 96),Z5247,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2347 u125 125),Z6376,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3456,(R Z7119 u89 89),Z3456,Z3456⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4848,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R Z1815 u97 97) u115 115),Z5541,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R u112 Z2484 112),(R Z6730 u125 125),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3680,(R (R (R Z7243 u74 74) u89 89) u118 118),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3760,(R (R (R Z7286 u74 74) u118 118) u125 125),(R u1 Z41 1)⟩,⟨(R Z1014 u52 52),Z4913,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1864 116),Z5697,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u50 Z2745 50),(R Z6761 u74 74),(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨Z308,Z4074,Z7409,Z308⟩,⟨(R u96 Z1236 96),Z4992,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2065 112),Z6030,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3046 u115 115),(R Z6883 u125 125),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z565,Z4378,Z7549,Z565⟩,⟨(R u96 Z1444 96),Z5110,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2247 48),(R Z6244 u75 75),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3328,(R Z7040 u74 74),Z3328,Z3328⟩⟩,⟨⟨Z742,Z4718,(R Z7796 u125 125),Z742⟩,⟨(R u96 Z1606 96),Z5303,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2389 112),(R Z6446 u125 125),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3521,(R Z7157 u125 125),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z158,Z3852,(R Z7311 u75 75),Z158⟩,⟨(R u21 Z1044 21),Z4932,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1933,Z5746,Z1933,Z1933⟩,⟨(R u119 Z2828 119),(R Z6782 u89 89),(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z346,Z4142,(R (R Z7443 u89 89) u125 125),Z346⟩,⟨Z1315,Z5013,Z1315,Z1315⟩,⟨Z2119,Z6090,Z2119,Z2119⟩,⟨Z3101,(R (R Z6916 u74 74) u125 125),Z3101,Z3101⟩⟩,⟨⟨Z621,Z4454,Z7598,Z621⟩,⟨Z1485,Z5164,Z1485,Z1485⟩,⟨(R u112 Z2286 112),(R (R Z6290 u75 75) u125 125),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3393,(R Z7065 u75 75),Z3393,Z3393⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4756,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1649 96),Z5414,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2431 112),Z6590,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3566,(R (R Z7191 u74 74) u89 89),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3874,(R (R Z7345 u75 75) u89 89),(R Z189 u66 66)⟩,⟨(R (R Z1143 u85 85) u118 118),Z4948,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R Z2001 u55 55),Z5859,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u113 Z2927 113),(R Z6805 u125 125),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z377,Z4230,(R Z7481 u118 118),Z377⟩,⟨Z1362,Z5036,Z1362,Z1362⟩,⟨(R u98 Z2176 98),(R (R Z6170 u74 74) u75 75),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3184,Z6950,Z3184,Z3184⟩⟩,⟨⟨Z657,Z4518,(R Z7697 u89 89),Z657⟩,⟨(R u32 Z1532 32),Z5213,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2326,Z6338,Z2326,Z2326⟩,⟨Z3434,(R Z7090 u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u50 Z901 50),Z4799,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z1765,Z5484,Z1765,Z1765⟩,⟨(R u112 Z2472 112),(R (R Z6686 u118 118) u125 125),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3654,(R (R Z7214 u74 74) u125 125),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3994,(R (R Z7378 u75 75) u118 118),(R Z270 u5 5)⟩,⟨(R u119 Z1193 119),Z4972,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u119 Z2023 119),(R Z5962 u74 74),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R Z2993 u114 114),Z6848,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z475,Z4310,(R (R Z7517 u89 89) u118 118),Z475⟩,⟨(R (R Z1409 u75 75) u89 89),Z5068,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2214,(R Z6200 u74 74),Z2214,Z2214⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z6987 u89 89) u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z695,Z4626,(R (R Z7725 u89 89) u118 118),Z695⟩,⟨(R u32 Z1574 32),Z5259,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2351 48),Z6393,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3464,(R Z7125 u89 89),Z3464,Z3464⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4858,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1827,Z5583,Z1827,Z1827⟩,⟨(R u113 Z2517 113),Z6734,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3701,(R Z7257 u74 74),Z3701,Z3701⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R (R Z7264 u74 74) u125 125),(R u65 Z24 65)⟩,⟨(R Z984 u115 115),Z4900,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R u98 Z1848 98),Z5624,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z6743 u118 118),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z283,Z4018,(R (R (R Z7391 u75 75) u118 118) u125 125),Z283⟩,⟨(R u32 Z1209 32),Z4978,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2038 48),(R Z5988 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2999,Z6856,Z2999,Z2999⟩⟩,⟨⟨(R Z481 u9 9),Z4330,Z7532,(R Z481 u9 9)⟩,⟨(R u32 Z1414 32),Z5077,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2227,(R (R Z6216 u74 74) u118 118),Z2227,Z2227⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7002,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z720 u74 74),Z4654,Z7769,(R Z720 u74 74)⟩,⟨(R u32 Z1579 32),Z5264,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2362 48),(R Z6399 u125 125),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3500,Z7142,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R Z7294 u75 75),(R u65 Z126 65)⟩,⟨(R u116 Z1019 116),Z4921,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5721,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u50 Z2751 50),(R Z6766 u75 75),(R u50 Z2751 50),(R u50 Z2751 50)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4098,Z7416,(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1245 96),Z4997,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2074 112),Z6042,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3052,(R (R Z6901 u74 74) u75 75),Z3052,Z3052⟩⟩,⟨⟨Z579,Z4410,(R (R Z7560 u118 118) u125 125),Z579⟩,⟨(R u96 Z1452 96),Z5139,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2259 48),(R Z6262 u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3339,(R (R Z7048 u74 74) u118 118),Z3339,Z3339⟩⟩,⟨⟨Z764,Z4736,(R Z7810 u118 118),Z764⟩,⟨(R u32 Z1628 32),Z5309,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2404 48),(R (R Z6516 u89 89) u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3530,(R (R Z7174 u74 74) u75 75),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3861,(R Z7318 u75 75),(R Z163 u3 3)⟩,⟨Z1095,Z4937,Z1095,Z1095⟩,⟨Z1954,Z5810,Z1954,Z1954⟩,⟨(R u119 (R Z2836 u115 115) 119),Z6790,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z351,Z4170,Z7459,Z351⟩,⟨Z1329,Z5018,Z1329,Z1329⟩,⟨(R Z2135 u97 97),(R Z6106 u75 75),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z6924 u75 75),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4474,(R Z7607 u118 118),(R (R Z643 u5 5) u9 9)⟩,⟨(R (R Z1515 u89 89) u125 125),Z5184,(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨Z2303,(R Z6306 u89 89),Z2303,Z2303⟩,⟨Z3412,(R Z7071 u89 89),Z3412,Z3412⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4763,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1654 96),Z5430,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2436 112),(R Z6600 u125 125),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3615,(R Z7199 u74 74),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3879,(R (R (R Z7352 u75 75) u89 89) u125 125),(R u65 Z225 65)⟩,⟨Z1148,Z4956,Z1148,Z1148⟩,⟨Z2010,Z5870,Z2010,Z2010⟩,⟨Z2958,(R Z6813 u118 118),Z2958,Z2958⟩⟩,⟨⟨Z386,Z4266,(R Z7490 u89 89),Z386⟩,⟨Z1374,Z5055,Z1374,Z1374⟩,⟨Z2193,(R Z6178 u74 74),Z2193,Z2193⟩,⟨(R Z3233 u55 55),Z6957,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z666,Z4538,(R (R Z7704 u89 89) u125 125),Z666⟩,⟨(R u96 Z1547 96),Z5225,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2336,(R Z6348 u125 125),Z2336,Z2336⟩,⟨Z3445,Z7098,Z3445,Z3445⟩⟩,⟨⟨(R Z930 u66 66),Z4807,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5497,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2477 112),(R Z6712 u125 125),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3665,(R (R Z7222 u74 74) u118 118),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3724,(R Z7270 u74 74),(R u65 Z29 65)⟩,⟨Z989,Z4906,Z989,Z989⟩,⟨(R u116 Z1854 116),Z5658,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2674 116),(R Z6749 u74 74),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z293,Z4046,Z7398,Z293⟩,⟨(R u32 Z1216 32),Z4982,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2045 48),Z6002,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3018,Z6866,Z3018,Z3018⟩⟩,⟨⟨Z519,Z4346,(R Z7538 u125 125),Z519⟩,⟨(R u32 Z1424 32),Z5093,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2237 u75 75),(R Z6228 u74 74),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3321,(R Z7008 u125 125),Z3321,Z3321⟩⟩,⟨⟨Z735,Z4678,(R Z7775 u125 125),Z735⟩,⟨(R u96 Z1599 96),Z5272,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2376 112),Z6416,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3506,(R Z7147 u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z141,Z3826,(R Z7300 u75 75),Z141⟩,⟨(R u116 Z1028 116),Z4925,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1911,Z5733,Z1911,Z1911⟩,⟨(R Z2758 u53 53),(R Z6772 u75 75),(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨Z335,Z4114,(R Z7422 u125 125),Z335⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5002,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2104 u33 33) u57 57),Z6052,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R u116 Z3080 116),(R (R Z6906 u74 74) u89 89),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z591,Z4426,(R Z7579 u89 89),Z591⟩,⟨Z1466,Z5143,Z1466,Z1466⟩,⟨(R u112 Z2273 112),(R (R Z6274 u75 75) u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3357,(R Z7053 u75 75),Z3357,Z3357⟩⟩,⟨⟨(R Z772 u75 75),Z4745,(R (R Z7826 u118 118) u125 125),(R Z772 u75 75)⟩,⟨(R u32 Z1642 32),Z5353,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2408 48),(R (R Z6532 u89 89) u125 125),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3553,(R (R Z7181 u74 74) u75 75),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z174,Z3866,(R Z7324 u75 75),Z174⟩,⟨(R u21 Z1102 21),Z4941,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u98 Z1963 98),Z5834,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R Z2862 u52 52) u55 55),(R Z6795 u89 89),(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨Z359,Z4194,Z7465,Z359⟩,⟨(R (R Z1354 u74 74) u89 89),Z5028,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2158 u34 34),Z6116,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3163,(R (R Z6931 u75 75) u125 125),Z3163,Z3163⟩⟩,⟨⟨Z647,Z4490,(R Z7617 u125 125),Z647⟩,⟨Z1519,Z5192,Z1519,Z1519⟩,⟨Z2311,Z6316,Z2311,Z2311⟩,⟨Z3424,Z7080,Z3424,Z3424⟩⟩,⟨⟨Z894,Z4773,Z894,Z894⟩,⟨(R u96 Z1658 96),Z5455,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2457 48),(R Z6636 u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3619,(R (R Z7204 u74 74) u89 89),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3884,(R Z7368 u75 75),(R u65 Z238 65)⟩,⟨(R u21 Z1160 21),Z4961,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2016,Z5883,Z2016,Z2016⟩,⟨(R u50 Z2964 50),(R Z6830 u89 89),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z405,Z4282,(R Z7496 u118 118),Z405⟩,⟨Z1379,Z5059,Z1379,Z1379⟩,⟨Z2204,(R Z6184 u74 74),Z2204,Z2204⟩,⟨(R u119 Z3254 119),Z6964,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z670,Z4566,(R Z7710 u89 89),Z670⟩,⟨(R u96 Z1557 96),Z5236,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2344 u125 125),Z6368,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3452,Z7104,Z3452,Z3452⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4812,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1809,Z5508,Z1809,Z1809⟩,⟨(R u112 Z2481 112),(R Z6720 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3672,(R (R Z7239 u74 74) u89 89),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3756,(R Z7276 u74 74),(R u1 Z37 1)⟩,⟨Z995,Z4910,Z995,Z995⟩,⟨(R u98 Z1859 98),Z5692,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z6755 u74 74),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩⟩,⟨⟨(R Z298 u66 66),Z4062,Z7404,(R Z298 u66 66)⟩,⟨(R u96 Z1229 96),Z4988,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2058 112),Z6020,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3035,(R (R Z6877 u118 118) u125 125),Z3035,Z3035⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4366,Z7544,(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1431 32),Z5104,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2241 u75 75),(R Z6238 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3325,(R Z7028 u118 118),Z3325,Z3325⟩⟩,⟨⟨Z739,Z4698,(R Z7788 u118 118),Z739⟩,⟨(R u96 Z1603 96),Z5290,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2386 112),(R Z6432 u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3515,(R Z7153 u118 118),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z155,Z3830,(R (R Z7306 u75 75) u125 125),Z155⟩,⟨(R u116 Z1034 116),Z4929,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z1922 u97 97),Z5743,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u119 Z2822 119),(R (R Z6778 u75 75) u125 125),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z343,Z4130,(R (R Z7439 u89 89) u118 118),Z343⟩,⟨Z1312,Z5009,Z1312,Z1312⟩,⟨Z2110,Z6074,Z2110,Z2110⟩,⟨(R u116 Z3092 116),(R (R Z6912 u74 74) u118 118),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R Z616 u75 75),Z4442,(R Z7585 u89 89),(R Z616 u75 75)⟩,⟨(R u21 Z1481 21),Z5147,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u112 Z2280 112),(R Z6286 u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3385,(R Z7059 u75 75),Z3385,Z3385⟩⟩,⟨⟨Z777,Z4753,(R Z7852 u125 125),Z777⟩,⟨(R u96 Z1646 96),Z5376,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2428 112),Z6576,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3560,(R (R (R Z7187 u74 74) u75 75) u125 125),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z186,Z3871,(R Z7330 u75 75),Z186⟩,⟨Z1133,Z4945,Z1133,Z1133⟩,⟨Z1978,Z5855,Z1978,Z1978⟩,⟨(R u119 (R u116 Z2872 116) 119),(R Z6801 u118 118),(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z372,Z4210,Z7472,Z372⟩,⟨(R (R Z1358 u74 74) u89 89),Z5033,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u98 Z2167 98),(R Z6152 u118 118),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3176,(R Z6945 u125 125),Z3176,Z3176⟩⟩,⟨⟨Z652,Z4506,Z7630,Z652⟩,⟨(R u32 Z1523 32),Z5198,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2315,Z6324,Z2315,Z2315⟩,⟨Z3430,Z7086,Z3430,Z3430⟩⟩,⟨⟨(R u50 Z898 50),Z4782,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5473,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2464 48),(R Z6652 u125 125),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3647,(R (R Z7210 u74 74) u118 118),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z262,Z3982,(R Z7374 u75 75),Z262⟩,⟨(R u119 Z1181 119),Z4969,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u119 Z2020 119),Z5956,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2985,(R Z6836 u89 89),Z2985,Z2985⟩⟩,⟨⟨Z472,Z4298,(R Z7513 u89 89),Z472⟩,⟨Z1404,Z5064,Z1404,Z1404⟩,⟨Z2208,(R Z6197 u74 74),Z2208,Z2208⟩,⟨Z3264,(R Z6983 u89 89),Z3264,Z3264⟩⟩,⟨⟨Z692,Z4586,(R Z7716 u89 89),Z692⟩,⟨(R u96 Z1561 96),Z5253,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2348,(R Z6384 u118 118),Z2348,Z2348⟩,⟨Z3460,(R Z7120 u89 89),Z3460,Z3460⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4850,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1817 u97 97) u115 115),Z5557,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R u112 Z2485 112),(R Z6731 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3684,(R (R Z7245 u74 74) u89 89),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3761,(R Z7290 u74 74),(R u1 Z43 1)⟩,⟨(R Z1015 u52 52),Z4915,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1871,Z5704,Z1871,Z1871⟩,⟨(R u50 Z2747 50),(R Z6762 u74 74),(R u50 Z2747 50),(R u50 Z2747 50)⟩⟩,⟨⟨Z309,Z4078,(R Z7410 u125 125),Z309⟩,⟨(R u96 Z1238 96),Z4993,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2067 112),(R Z6034 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3047 u115 115),Z6887,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z567,Z4382,Z7550,Z567⟩,⟨(R u96 Z1445 96),Z5127,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2248 48),(R (R Z6250 u75 75) u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3331,(R (R Z7042 u74 74) u89 89),Z3331,Z3331⟩⟩,⟨⟨Z746,Z4722,(R Z7798 u118 118),Z746⟩,⟨(R u96 Z1607 96),Z5304,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2390 112),(R Z6448 u125 125),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3522,(R Z7164 u118 118),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z159,Z3854,(R Z7312 u75 75),Z159⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4933,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1934,Z5748,Z1934,Z1934⟩,⟨(R u119 Z2829 119),Z6784,(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨Z347,Z4146,Z7453,Z347⟩,⟨Z1316,Z5014,Z1316,Z1316⟩,⟨(R Z2130 u97 97),Z6094,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3108,(R Z6918 u75 75),Z3108,Z3108⟩⟩,⟨⟨Z622,Z4458,(R Z7600 u118 118),Z622⟩,⟨(R u21 Z1486 21),Z5167,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2287 112),(R (R Z6292 u75 75) u125 125),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3394,(R Z7066 u75 75),Z3394,Z3394⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4757,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1650 96),Z5417,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2432 112),Z6592,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3579,(R Z7193 u74 74),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3875,(R (R Z7346 u75 75) u89 89),(R Z190 u66 66)⟩,⟨(R (R Z1144 u85 85) u118 118),Z4949,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R Z2002 u55 55),Z5862,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u113 Z2933 113),(R Z6807 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z378,Z4234,(R (R Z7482 u118 118) u125 125),Z378⟩,⟨Z1363,Z5042,Z1363,Z1363⟩,⟨(R u98 Z2179 98),(R (R Z6172 u74 74) u75 75),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R (R Z3205 u118 118) u125 125),Z6951,(R (R Z3205 u118 118) u125 125),(R (R Z3205 u118 118) u125 125)⟩⟩,⟨⟨Z658,Z4522,(R Z7698 u89 89),Z658⟩,⟨(R u32 Z1533 32),Z5214,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2328,Z6342,Z2328,Z2328⟩,⟨Z3436,Z7092,Z3436,Z3436⟩⟩,⟨⟨(R u50 Z902 50),Z4801,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨Z1770,Z5486,Z1770,Z1770⟩,⟨(R u112 Z2473 112),(R (R Z6688 u118 118) u125 125),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3656,(R (R Z7216 u74 74) u89 89),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3998,(R Z7381 u75 75),(R Z272 u5 5)⟩,⟨(R u119 Z1194 119),Z4973,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2025,(R Z5964 u74 74),Z2025,Z2025⟩,⟨(R Z2994 u114 114),Z6849,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z477,Z4314,(R Z7519 u89 89),Z477⟩,⟨(R (R Z1410 u75 75) u89 89),Z5069,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2217,(R Z6202 u74 74),Z2217,Z2217⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6989 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z697,Z4630,(R (R (R Z7726 u89 89) u118 118) u125 125),Z697⟩,⟨(R u32 Z1575 32),Z5260,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2352 48),Z6395,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3465,(R Z7126 u89 89),Z3465,Z3465⟩⟩,⟨⟨Z967,Z4868,Z967,Z967⟩,⟨(R (R Z1844 u34 34) u52 52),Z5592,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u113 Z2519 113),Z6735,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3703,(R Z7258 u74 74),Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3712,(R Z7265 u74 74),(R u65 Z25 65)⟩,⟨(R Z985 u115 115),Z4903,(R Z985 u115 115),(R Z985 u115 115)⟩,⟨(R u116 Z1850 116),Z5641,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2671 116),Z6745,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z287,Z4022,(R Z7395 u75 75),Z287⟩,⟨(R u32 Z1210 32),Z4979,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2039 48),Z5994,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3005,(R Z6858 u118 118),Z3005,Z3005⟩⟩,⟨⟨(R Z483 u9 9),Z4334,(R Z7534 u118 118),(R Z483 u9 9)⟩,⟨(R u32 Z1418 32),Z5078,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2229,(R Z6222 u74 74),Z2229,Z2229⟩,⟨Z3317,(R Z7004 u118 118),Z3317,Z3317⟩⟩,⟨⟨Z721,Z4662,(R Z7771 u118 118),Z721⟩,⟨(R u32 Z1580 32),Z5265,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2363 48),(R Z6400 u125 125),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3501,Z7143,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R (R Z7296 u75 75) u89 89),(R u65 Z127 65)⟩,⟨(R u116 Z1022 116),Z4922,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1899,Z5723,Z1899,Z1899⟩,⟨(R u50 Z2752 50),(R (R Z6768 u75 75) u89 89),(R u50 Z2752 50),(R u50 Z2752 50)⟩⟩,⟨⟨Z332,Z4102,(R Z7418 u118 118),Z332⟩,⟨(R u96 Z1247 96),Z4999,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2076 112),Z6044,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3075,(R Z6902 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z580,Z4414,Z7564,Z580⟩,⟨(R u96 Z1456 96),Z5140,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2260 48),(R Z6264 u75 75),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3341,(R Z7050 u74 74),Z3341,Z3341⟩⟩,⟨⟨Z765,Z4740,(R (R Z7811 u118 118) u125 125),Z765⟩,⟨(R u32 Z1629 32),Z5310,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2405 48),(R Z6524 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3533,(R (R Z7175 u74 74) u75 75),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3862,(R (R Z7319 u75 75) u125 125),(R Z164 u3 3)⟩,⟨(R u21 Z1096 21),Z4938,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u98 Z1955 98),Z5813,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u119 (R Z2838 u115 115) 119),Z6791,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z352,Z4182,(R Z7460 u125 125),Z352⟩,⟨Z1333,Z5019,Z1333,Z1333⟩,⟨Z2136,(R Z6108 u75 75),Z2136,Z2136⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z6927 u75 75) u118 118),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4478,(R Z7611 u125 125),(R (R Z644 u5 5) u9 9)⟩,⟨(R (R Z1516 u85 85) u125 125),Z5185,(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨Z2304,(R Z6307 u89 89),Z2304,Z2304⟩,⟨Z3417,Z7073,Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4765,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1655 96),Z5432,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2437 112),Z6604,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3616,(R Z7200 u74 74),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3880,(R Z7362 u75 75),(R u65 Z227 65)⟩,⟨(R u21 Z1149 21),Z4957,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u119 Z2013 119),Z5871,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2959,Z6815,Z2959,Z2959⟩⟩,⟨⟨Z401,Z4270,Z7492,Z401⟩,⟨Z1375,Z5056,Z1375,Z1375⟩,⟨Z2200,(R Z6179 u74 74),Z2200,Z2200⟩,⟨Z3234,(R Z6958 u125 125),Z3234,Z3234⟩⟩,⟨⟨Z667,Z4542,(R Z7705 u89 89),Z667⟩,⟨(R u96 Z1548 96),Z5230,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2339,(R Z6360 u89 89),Z2339,Z2339⟩,⟨Z3446,Z7099,Z3446,Z3446⟩⟩,⟨⟨(R Z931 u114 114),Z4808,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1796,Z5498,Z1796,Z1796⟩,⟨(R u112 Z2478 112),(R Z6715 u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3666,(R Z7224 u74 74),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3733,(R (R Z7271 u74 74) u125 125),(R u65 Z31 65)⟩,⟨Z990,Z4907,Z990,Z990⟩,⟨(R u116 (R u98 Z1856 98) 116),Z5661,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z6750 u74 74),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩⟩,⟨⟨(R Z294 u66 66),Z4050,(R Z7400 u89 89),(R Z294 u66 66)⟩,⟨(R u32 Z1218 32),Z4983,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2047 48),Z6004,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6868 u125 125),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z522,Z4350,Z7539,Z522⟩,⟨(R u32 Z1425 32),Z5094,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2238 u75 75),(R (R Z6230 u74 74) u125 125),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3322,(R Z7011 u118 118),Z3322,Z3322⟩⟩,⟨⟨Z736,Z4682,(R Z7777 u118 118),Z736⟩,⟨(R u96 Z1600 96),Z5277,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2377 112),Z6420,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3510,Z7149,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z152,Z3827,(R (R Z7302 u75 75) u118 118),Z152⟩,⟨Z1029,Z4926,Z1029,Z1029⟩,⟨Z1912,Z5738,Z1912,Z1912⟩,⟨(R u119 Z2815 119),(R (R Z6774 u75 75) u118 118),(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨Z336,Z4118,(R Z7435 u89 89),Z336⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5004,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6058 u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3081,(R Z6908 u74 74),Z3081,Z3081⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4430,(R Z7580 u89 89),(R (R Z612 u74 74) u75 75)⟩,⟨(R u21 Z1477 21),Z5144,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u112 Z2274 112),(R (R Z6276 u75 75) u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3372,(R Z7054 u75 75),Z3372,Z3372⟩⟩,⟨⟨(R Z773 u75 75),Z4746,(R Z7832 u125 125),(R Z773 u75 75)⟩,⟨(R u96 Z1643 96),Z5362,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2409 48),Z6570,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3555,(R (R (R Z7183 u74 74) u75 75) u118 118),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z177,Z3868,(R Z7325 u75 75),Z177⟩,⟨(R u21 Z1105 21),Z4942,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u98 Z1968 98),Z5837,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R Z2864 u55 55),Z6797,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z360,Z4198,Z7466,Z360⟩,⟨(R Z1355 u89 89),Z5029,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2162 u34 34),Z6134,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3167,Z6932,Z3167,Z3167⟩⟩,⟨⟨Z648,Z4494,(R Z7624 u118 118),Z648⟩,⟨(R u32 Z1520 32),Z5195,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2312,Z6318,Z2312,Z2312⟩,⟨Z3425,(R Z7081 u125 125),Z3425,Z3425⟩⟩,⟨⟨Z895,Z4775,Z895,Z895⟩,⟨(R u98 Z1749 98),Z5459,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u48 Z2458 48),Z6646,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3620,(R Z7206 u74 74),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z247,Z3885,(R (R Z7369 u75 75) u125 125),Z247⟩,⟨(R u21 Z1162 21),Z4966,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u119 Z2017 119),Z5895,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2965,(R Z6831 u89 89),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z450 65),Z4286,Z7498,(R u65 Z450 65)⟩,⟨Z1380,Z5060,Z1380,Z1380⟩,⟨Z2205,(R (R Z6190 u74 74) u89 89),Z2205,Z2205⟩,⟨(R u119 Z3255 119),(R Z6966 u118 118),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z671,Z4570,(R (R Z7711 u89 89) u125 125),Z671⟩,⟨(R u96 Z1558 96),Z5241,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2345 u125 125),Z6372,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3454,Z7105,Z3454,Z3454⟩⟩,⟨⟨Z936,Z4817,Z936,Z936⟩,⟨(R (R Z1812 u97 97) u115 115),Z5537,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2482 112),Z6722,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3675,(R (R Z7240 u74 74) u89 89),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3758,(R (R Z7277 u74 74) u125 125),(R u1 Z38 1)⟩,⟨Z997,Z4911,Z997,Z997⟩,⟨(R u116 (R u98 Z1860 98) 116),Z5694,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z6757 u74 74),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨(R Z299 u66 66),Z4066,(R Z7406 u118 118),(R Z299 u66 66)⟩,⟨(R u96 Z1232 96),Z4989,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2061 112),Z6024,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3041,Z6881,Z3041,Z3041⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4370,(R Z7545 u125 125),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1432 32),Z5106,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2242,(R Z6240 u75 75),Z2242,Z2242⟩,⟨Z3326,(R (R Z7030 u118 118) u125 125),Z3326,Z3326⟩⟩,⟨⟨Z740,Z4702,(R (R Z7790 u118 118) u125 125),Z740⟩,⟨(R u96 Z1604 96),Z5293,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2387 112),Z6440,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3517,Z7155,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z156,Z3831,(R Z7307 u75 75),Z156⟩,⟨(R u116 Z1035 116),Z4930,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z1923 u97 97),Z5744,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u119 Z2823 119),Z6779,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z344,Z4134,(R Z7441 u89 89),Z344⟩,⟨Z1313,Z5010,Z1313,Z1313⟩,⟨Z2113,(R Z6082 u118 118),Z2113,Z2113⟩,⟨(R u116 Z3093 116),(R Z6914 u74 74),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R Z617 u74 74),Z4446,(R Z7586 u89 89),(R Z617 u74 74)⟩,⟨(R u21 Z1483 21),Z5152,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2281 112),(R Z6287 u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3388,(R Z7060 u75 75),Z3388,Z3388⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4754,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1647 96),Z5379,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2429 112),(R Z6582 u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3561,(R Z7188 u74 74),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z187,Z3872,(R (R Z7331 u75 75) u125 125),Z187⟩,⟨Z1138,Z4946,Z1138,Z1138⟩,⟨Z1981,Z5856,Z1981,Z1981⟩,⟨(R u119 (R u116 Z2873 116) 119),Z6803,(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z374,Z4214,(R Z7473 u125 125),Z374⟩,⟨(R Z1359 u74 74),Z5034,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2168,(R Z6166 u125 125),Z2168,Z2168⟩,⟨Z3181,Z6946,Z3181,Z3181⟩⟩,⟨⟨Z653,Z4510,(R Z7631 u125 125),Z653⟩,⟨(R u32 Z1530 32),Z5203,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2318,(R Z6330 u118 118),Z2318,Z2318⟩,⟨Z3432,Z7087,Z3432,Z3432⟩⟩,⟨⟨(R u50 Z899 50),Z4790,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5476,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2466 48),(R Z6680 u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3649,(R Z7212 u74 74),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z263,Z3986,(R Z7375 u75 75),Z263⟩,⟨Z1191,Z4970,Z1191,Z1191⟩,⟨Z2021,Z5958,Z2021,Z2021⟩,⟨Z2988,(R Z6837 u89 89),Z2988,Z2988⟩⟩,⟨⟨Z473,Z4302,(R Z7514 u89 89),Z473⟩,⟨(R (R Z1407 u75 75) u89 89),Z5065,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2209,(R Z6198 u74 74),Z2209,Z2209⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6984 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z693,Z4614,(R (R Z7717 u89 89) u125 125),Z693⟩,⟨Z1572,Z5256,Z1572,Z1572⟩,⟨(R u48 Z2349 48),Z6389,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3462,(R Z7121 u89 89),Z3462,Z3462⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4854,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1818,Z5558,Z1818,Z1818⟩,⟨(R u112 Z2487 112),(R Z6732 u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3688,(R (R Z7246 u74 74) u89 89),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3762,(R (R Z7291 u74 74) u125 125),(R u65 Z115 65)⟩,⟨Z1016,Z4916,Z1016,Z1016⟩,⟨Z1873,Z5706,Z1873,Z1873⟩,⟨Z2748,(R (R Z6763 u74 74) u125 125),Z2748,Z2748⟩⟩,⟨⟨Z310,Z4082,(R Z7412 u89 89),Z310⟩,⟨(R u96 Z1241 96),Z4994,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2070 112),(R Z6035 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3049 u115 115),Z6888,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z568,Z4390,(R Z7551 u125 125),Z568⟩,⟨(R u96 Z1446 96),Z5132,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2249 48),(R (R Z6252 u75 75) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3333,(R Z7044 u74 74),Z3333,Z3333⟩⟩,⟨⟨Z747,Z4726,Z7800,Z747⟩,⟨(R u96 Z1608 96),Z5305,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2401,(R Z6498 u89 89),Z2401,Z2401⟩,⟨Z3524,(R (R Z7166 u118 118) u125 125),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z160,Z3858,(R Z7313 u75 75),Z160⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4934,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1946 u34 34),Z5749,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u119 Z2833 119),Z6785,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z348,Z4154,Z7454,Z348⟩,⟨Z1317,Z5015,Z1317,Z1317⟩,⟨(R Z2131 u97 97),(R Z6100 u125 125),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3109,(R Z6919 u75 75),Z3109,Z3109⟩⟩,⟨⟨Z628,Z4462,Z7603,Z628⟩,⟨Z1489,Z5181,Z1489,Z1489⟩,⟨Z2295,Z6294,Z2295,Z2295⟩,⟨Z3395,(R (R Z7067 u75 75) u125 125),Z3395,Z3395⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4759,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1651 96),Z5422,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2433 112),Z6594,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3589,(R Z7194 u74 74),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3876,(R (R (R Z7348 u75 75) u89 89) u118 118),(R Z191 u66 66)⟩,⟨(R (R Z1145 u85 85) u118 118),Z4950,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u119 Z2006 119),Z5864,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R (R Z2942 u89 89) u125 125),Z6809,(R (R Z2942 u89 89) u125 125),(R (R Z2942 u89 89) u125 125)⟩⟩,⟨⟨Z379,Z4254,Z7486,Z379⟩,⟨Z1368,Z5044,Z1368,Z1368⟩,⟨(R Z2185 u74 74),(R Z6174 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3207 u125 125),Z6952,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z660,Z4526,(R (R Z7700 u89 89) u118 118),Z660⟩,⟨(R u32 Z1534 32),Z5216,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2330,(R Z6345 u125 125),Z2330,Z2330⟩,⟨Z3437,Z7093,Z3437,Z3437⟩⟩,⟨⟨(R u50 Z903 50),Z4802,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5487,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2474 112),(R Z6706 u125 125),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3658,(R Z7218 u74 74),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z276,Z4002,(R (R Z7382 u75 75) u125 125),Z276⟩,⟨(R Z1195 u85 85),Z4974,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2030,(R Z5966 u75 75),Z2030,Z2030⟩,⟨(R Z2996 u114 114),(R Z6851 u118 118),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z478,Z4318,(R Z7520 u89 89),Z478⟩,⟨(R Z1411 u75 75),Z5070,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2218,(R Z6204 u74 74),Z2218,Z2218⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6990 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z705,Z4642,(R Z7730 u89 89),Z705⟩,⟨(R u32 Z1576 32),Z5261,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2359 48),Z6396,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3467,(R (R Z7127 u89 89) u125 125),Z3467,Z3467⟩⟩,⟨⟨Z968,Z4870,Z968,Z968⟩,⟨(R u98 Z1845 98),Z5597,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),(R Z6737 u89 89),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115)⟩,⟨Z3704,(R (R Z7260 u74 74) u118 118),Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R (R Z7267 u74 74) u118 118),(R u65 Z26 65)⟩,⟨(R Z986 u115 115),Z4904,(R Z986 u115 115),(R Z986 u115 115)⟩,⟨Z1851,Z5649,Z1851,Z1851⟩,⟨(R u116 Z2672 116),(R Z6747 u125 125),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z288,Z4026,(R (R Z7396 u75 75) u125 125),Z288⟩,⟨(R u32 Z1212 32),Z4980,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2041 48),Z5996,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3006,Z6860,Z3006,Z3006⟩⟩,⟨⟨(R Z484 u9 9),Z4338,Z7536,(R Z484 u9 9)⟩,⟨(R u32 Z1419 32),Z5083,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2232,(R Z6224 u74 74),Z2232,Z2232⟩,⟨Z3319,Z7006,Z3319,Z3319⟩⟩,⟨⟨(R Z723 u74 74),Z4666,Z7773,(R Z723 u74 74)⟩,⟨(R u32 Z1581 32),Z5266,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2364 48),(R Z6408 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3503,(R Z7144 u125 125),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3817,(R Z7298 u75 75),(R u65 Z130 65)⟩,⟨(R u116 Z1024 116),Z4923,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1900,Z5724,Z1900,Z1900⟩,⟨(R u50 Z2753 50),(R Z6770 u75 75),(R u50 Z2753 50),(R u50 Z2753 50)⟩⟩,⟨⟨Z333,Z4106,Z7420,Z333⟩,⟨Z1255,Z5000,Z1255,Z1255⟩,⟨Z2083,Z6046,Z2083,Z2083⟩,⟨(R Z3077 u52 52),(R Z6903 u74 74),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z588,Z4418,(R Z7565 u125 125),Z588⟩,⟨(R u96 Z1457 96),Z5141,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2261 48),(R Z6266 u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3351,(R Z7051 u74 74),Z3351,Z3351⟩⟩,⟨⟨Z766,Z4742,Z7815,Z766⟩,⟨(R u32 Z1633 32),Z5312,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2406 48),(R Z6528 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3540,(R (R (R Z7177 u74 74) u75 75) u89 89),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3863,(R (R Z7321 u75 75) u89 89),(R Z165 u3 3)⟩,⟨(R u21 Z1100 21),Z4939,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u98 Z1957 98),Z5815,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u119 (R Z2839 u115 115) 119),(R Z6792 u125 125),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z353,Z4186,Z7461,Z353⟩,⟨Z1348,Z5020,Z1348,Z1348⟩,⟨Z2143,Z6110,Z2143,Z2143⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6929 u75 75),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z645,Z4482,(R Z7613 u118 118),Z645⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),Z5186,(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,⟨Z2305,(R Z6308 u89 89),Z2305,Z2305⟩,⟨Z3418,Z7074,Z3418,Z3418⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4767,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1656 96),Z5448,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2453,(R Z6612 u118 118),Z2453,Z2453⟩,⟨Z3617,(R (R Z7201 u74 74) u125 125),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3881,(R (R Z7365 u75 75) u118 118),(R u65 Z231 65)⟩,⟨(R u21 Z1151 21),Z4958,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2014,Z5872,Z2014,Z2014⟩,⟨Z2962,Z6816,Z2962,Z2962⟩⟩,⟨⟨Z403,Z4274,Z7493,Z403⟩,⟨Z1376,Z5057,Z1376,Z1376⟩,⟨Z2202,(R Z6180 u74 74),Z2202,Z2202⟩,⟨(R Z3235 u55 55),(R Z6960 u89 89),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z668,Z4546,(R (R Z7707 u89 89) u118 118),Z668⟩,⟨(R u96 Z1549 96),Z5233,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2342 u125 125),Z6365,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3447,Z7100,Z3447,Z3447⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4810,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1798,Z5501,Z1798,Z1798⟩,⟨(R u112 Z2479 112),Z6717,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3668,(R Z7225 u74 74),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3735,(R (R Z7273 u74 74) u118 118),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z991,Z4908,Z991,Z991⟩,⟨(R u98 Z1857 98),Z5662,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R Z6751 u74 74),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩⟩,⟨⟨(R Z295 u66 66),Z4054,Z7402,(R Z295 u66 66)⟩,⟨(R u32 Z1219 32),Z4985,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2048 48),(R Z6010 u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3031,(R Z6875 u118 118),Z3031,Z3031⟩⟩,⟨⟨Z531,Z4354,(R Z7541 u118 118),Z531⟩,⟨(R u32 Z1426 32),Z5097,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2239 u75 75),(R Z6234 u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3323,(R Z7017 u118 118),Z3323,Z3323⟩⟩,⟨⟨Z737,Z4686,Z7780,Z737⟩,⟨(R u96 Z1601 96),Z5284,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2378 112),Z6422,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3512,Z7150,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z153,Z3828,(R Z7304 u75 75),Z153⟩,⟨(R u116 Z1030 116),Z4927,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1919 u97 97),Z5741,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u119 Z2817 119),(R Z6776 u75 75),(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z341,Z4122,(R Z7436 u89 89),Z341⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5006,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6066,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u116 Z3086 116),(R Z6909 u74 74),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4434,(R Z7581 u89 89),(R (R Z613 u74 74) u75 75)⟩,⟨Z1479,Z5145,Z1479,Z1479⟩,⟨(R u112 Z2275 112),(R Z6282 u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3375,(R Z7055 u75 75),Z3375,Z3375⟩⟩,⟨⟨Z774,Z4751,(R (R Z7847 u118 118) u125 125),Z774⟩,⟨(R u96 Z1644 96),Z5368,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2410 48),Z6572,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3557,(R (R Z7185 u74 74) u75 75),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z184,Z3869,(R (R Z7327 u75 75) u118 118),Z184⟩,⟨Z1114,Z4943,Z1114,Z1114⟩,⟨(R Z1974 u118 118),Z5849,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z2865 u52 52) u55 55),Z6798,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z365,Z4202,(R Z7467 u125 125),Z365⟩,⟨(R (R Z1356 u74 74) u89 89),Z5030,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u98 Z2164 98),Z6138,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3168,(R Z6935 u89 89),Z3168,Z3168⟩⟩,⟨⟨Z650,Z4498,(R Z7625 u118 118),Z650⟩,⟨(R u32 Z1521 32),Z5196,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2313,Z6320,Z2313,Z2313⟩,⟨Z3427,Z7082,Z3427,Z3427⟩⟩,⟨⟨(R u50 Z896 50),Z4776,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5462,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u48 Z2461 48),Z6648,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3644,(R Z7207 u74 74),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z258,Z3886,(R Z7370 u75 75),Z258⟩,⟨(R Z1173 u55 55),Z4967,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2018,(R Z5951 u125 125),Z2018,Z2018⟩,⟨(R u50 Z2966 50),(R Z6832 u89 89),(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u89 89),Z4290,Z7499,(R (R (R Z455 u74 74) u75 75) u89 89)⟩,⟨Z1383,Z5062,Z1383,Z1383⟩,⟨Z2206,(R (R Z6191 u74 74) u89 89),Z2206,Z2206⟩,⟨(R u119 Z3257 119),Z6968,(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨Z676,Z4578,(R (R Z7713 u89 89) u118 118),Z676⟩,⟨(R u96 Z1559 96),Z5242,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2346 u125 125),Z6374,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3455,(R Z7106 u125 125),Z3455,Z3455⟩⟩,⟨⟨Z941,Z4840,Z941,Z941⟩,⟨(R (R Z1814 u97 97) u115 115),Z5540,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u112 Z2483 112),(R Z6726 u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3677,(R (R Z7241 u74 74) u89 89),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3759,(R (R Z7284 u74 74) u118 118),(R u1 Z40 1)⟩,⟨(R Z1011 u52 52),Z4912,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u116 Z1863 116),Z5696,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R (R Z6759 u74 74) u118 118),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z300,Z4070,Z7408,Z300⟩,⟨(R u96 Z1235 96),Z4991,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2064 112),(R Z6026 u125 125),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3044,(R Z6882 u125 125),Z3044,Z3044⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4374,(R Z7547 u118 118),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z5107,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2243 48),(R Z6242 u75 75),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3327,(R Z7039 u74 74),Z3327,Z3327⟩⟩,⟨⟨Z741,Z4706,(R Z7795 u125 125),Z741⟩,⟨(R u96 Z1605 96),Z5298,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2388 112),Z6444,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3519,Z7156,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z157,Z3832,(R (R Z7309 u75 75) u89 89),Z157⟩,⟨Z1036,Z4931,Z1036,Z1036⟩,⟨Z1924,Z5745,Z1924,Z1924⟩,⟨(R u119 Z2827 119),Z6780,(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨Z345,Z4138,(R Z7442 u89 89),Z345⟩,⟨Z1314,Z5011,Z1314,Z1314⟩,⟨Z2116,(R Z6084 u118 118),Z2116,Z2116⟩,⟨(R u116 Z3098 116),(R Z6915 u74 74),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z618,Z4450,(R (R Z7587 u89 89) u125 125),Z618⟩,⟨(R u21 Z1484 21),Z5157,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2285 112),(R Z6288 u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3392,(R Z7061 u75 75),Z3392,Z3392⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4755,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1648 96),Z5380,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2430 112),(R Z6584 u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3564,(R Z7189 u74 74),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3873,(R (R Z7344 u75 75) u89 89),(R Z188 u66 66)⟩,⟨(R Z1142 u85 85),Z4947,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1990,Z5857,Z1990,Z1990⟩,⟨(R u113 Z2921 113),Z6804,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z375,Z4222,(R Z7480 u118 118),Z375⟩,⟨Z1360,Z5035,Z1360,Z1360⟩,⟨(R u98 Z2170 98),(R Z6168 u125 125),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3182,(R Z6948 u89 89),Z3182,Z3182⟩⟩,⟨⟨Z654,Z4514,(R Z7632 u125 125),Z654⟩,⟨(R u32 Z1531 32),Z5211,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2319,(R Z6332 u118 118),Z2319,Z2319⟩,⟨Z3433,Z7088,Z3433,Z3433⟩⟩,⟨⟨Z900,Z4793,Z900,Z900⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5480,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2471 48),(R Z6684 u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3651,(R Z7213 u74 74),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z267,Z3990,(R (R Z7376 u75 75) u125 125),Z267⟩,⟨(R u119 Z1192 119),Z4971,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u119 Z2022 119),Z5960,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2991,(R (R Z6838 u89 89) u125 125),Z2991,Z2991⟩⟩,⟨⟨Z474,Z4306,(R Z7515 u89 89),Z474⟩,⟨(R Z1408 u89 89),Z5067,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2212,(R Z6199 u74 74),Z2212,Z2212⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6985 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z694,Z4618,(R (R Z7724 u89 89) u118 118),Z694⟩,⟨(R u32 Z1573 32),Z5258,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2350 48),Z6391,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3463,(R (R Z7123 u89 89) u118 118),Z3463,Z3463⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4857,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1825,Z5582,Z1825,Z1825⟩,⟨(R u113 Z2515 113),Z6733,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3699,(R (R (R Z7247 u74 74) u89 89) u125 125),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3763,(R (R Z7292 u74 74) u125 125),(R u65 Z117 65)⟩,⟨Z1017,Z4919,Z1017,Z1017⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5707,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2749,(R Z6764 u75 75),Z2749,Z2749⟩⟩,⟨⟨Z320,Z4090,Z7414,Z320⟩,⟨(R u96 Z1242 96),Z4995,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2071 112),(R Z6036 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3050 u115 115),(R Z6896 u118 118),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z569,Z4398,(R Z7558 u118 118),Z569⟩,⟨(R u96 Z1450 96),Z5137,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2254 48),(R Z6258 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3335,(R Z7045 u74 74),Z3335,Z3335⟩⟩,⟨⟨Z748,Z4730,Z7801,Z748⟩,⟨Z1624,Z5306,Z1624,Z1624⟩,⟨(R u48 Z2402 48),(R Z6504 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3525,Z7170,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z161,Z3859,(R (R Z7315 u75 75) u118 118),Z161⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4935,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1950 u34 34),Z5785,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u119 (R Z2834 u115 115) 119),Z6786,(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z349,Z4162,(R Z7456 u118 118),Z349⟩,⟨Z1327,Z5016,Z1327,Z1327⟩,⟨(R Z2133 u97 97),(R Z6102 u74 74),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3115,(R (R Z6921 u75 75) u89 89),Z3115,Z3115⟩⟩,⟨⟨Z634,Z4466,(R Z7604 u125 125),Z634⟩,⟨(R (R Z1513 u85 85) u89 89),Z5182,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2300,Z6296,Z2300,Z2300⟩,⟨Z3397,Z7068,Z3397,Z3397⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4760,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1652 96),Z5427,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2434 112),Z6596,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3613,(R Z7195 u74 74),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3877,(R (R Z7350 u75 75) u89 89),(R Z193 u66 66)⟩,⟨(R (R Z1146 u85 85) u118 118),Z4951,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z2007,Z5865,Z2007,Z2007⟩,⟨Z2946,Z6810,Z2946,Z2946⟩⟩,⟨⟨Z380,Z4258,(R Z7487 u125 125),Z380⟩,⟨Z1370,Z5046,Z1370,Z1370⟩,⟨Z2189,(R Z6175 u74 74),Z2189,Z2189⟩,⟨(R (R Z3208 u118 118) u125 125),(R Z6954 u118 118),(R (R Z3208 u118 118) u125 125),(R (R Z3208 u118 118) u125 125)⟩⟩,⟨⟨Z664,Z4530,(R Z7702 u89 89),Z664⟩,⟨(R u32 Z1535 32),Z5217,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2332,(R Z6346 u125 125),Z2332,Z2332⟩,⟨Z3439,(R Z7094 u125 125),Z3439,Z3439⟩⟩,⟨⟨(R Z904 u17 17),Z4804,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5495,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2475 112),(R Z6708 u125 125),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3660,(R Z7219 u74 74),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z281,Z4006,(R (R Z7389 u75 75) u118 118),Z281⟩,⟨Z1201,Z4976,Z1201,Z1201⟩,⟨(R u48 Z2032 48),Z5970,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2997 u114 114),Z6853,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z479,Z4322,(R (R Z7521 u89 89) u125 125),Z479⟩,⟨(R (R Z1412 u75 75) u89 89),Z5071,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2223,(R Z6206 u74 74),Z2223,Z2223⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z6991 u89 89) u125 125),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z706,Z4646,(R (R Z7731 u89 89) u125 125),Z706⟩,⟨(R u32 Z1577 32),Z5262,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2360 48),(R Z6397 u125 125),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3488,Z7137,Z3488,Z3488⟩⟩,⟨⟨Z970,Z4873,Z970,Z970⟩,⟨(R u98 Z1846 98),Z5602,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u50 (R u49 Z2527 49) 50),Z6739,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3706,(R Z7262 u74 74),Z3706,Z3706⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38734 ok38734)
