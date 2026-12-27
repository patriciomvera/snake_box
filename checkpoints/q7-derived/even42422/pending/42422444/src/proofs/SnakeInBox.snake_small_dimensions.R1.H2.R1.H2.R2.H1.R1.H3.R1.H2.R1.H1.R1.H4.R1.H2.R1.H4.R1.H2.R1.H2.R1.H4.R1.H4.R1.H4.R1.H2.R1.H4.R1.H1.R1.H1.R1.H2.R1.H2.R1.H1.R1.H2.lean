import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s35498 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 6862873421732043227152) (lf 2113540) (lf 2113540)) (node (lf 101716168319113) (lf 8043618184630142189620) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928551710733) (lf 141301337702474) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135041812513849524) (lf 90164919828502) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 112710479093899) (lf 8043483061248158040088) (lf 112710479093899) (lf 112710479093899)) (node (lf 855780697969082510) (lf 9298140915524447191126) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 16443482325) (lf 9002704737087451774984) (lf 16443482325) (lf 16443482325)) (node (lf 9445872513900345000124) (lf 747682207921127450) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1243039680132481028) (lf 7822257242551085383708) (lf 1243039680132481028) (lf 1243039680132481028)) (node (lf 12416622761) (lf 725164211931660302) (lf 12416622761) (lf 12416622761)) (node (lf 8389369947) (lf 76973196099596) (lf 8389369947) (lf 8389369947)) (node (lf 3408153) (lf 90167201841188) (lf 3408153) (lf 3408153))) (node (node (lf 52228882882575) (lf 8855419026968287068190) (lf 52228882882575) (lf 52228882882575)) (node (lf 516153) (lf 1157562553523453978) (lf 516153) (lf 516153)) (node (lf 16577781959) (lf 7748326143371455447054) (lf 16577781959) (lf 16577781959)) (node (lf 3391821) (lf 9002956957358282653738) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13356032135) (lf 6346391609265000529936) (lf 13356032135) (lf 13356032135)) (node (lf 129205167022219) (lf 9298122883533751631926) (lf 129205167022219) (lf 129205167022219)) (node (lf 999913480378695822) (lf 1157562557281550418) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 9372063017957968363734) (lf 891806189405683734) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1216014782356914191) (lf 8043681219631762702360) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 11879686289) (lf 725156514947497992) (lf 11879686289) (lf 11879686289)) (node (lf 999917878962176198) (lf 747672312182259720) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2105473) (lf 9002902905366661087258) (lf 2105473) (lf 2105473))) (node (node (lf 84628054252200188107210760) (lf 9371873816738053865500) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325099) (lf 1098966829294845966) (lf 12819325099) (lf 12819325099)) (node (lf 6376087631) (lf 738667311950757900) (lf 6376087631) (lf 6376087631)) (node (lf 3309861) (lf 1125990074984284196) (lf 3309861) (lf 3309861))) (node (node (lf 1319071) (lf 7600842279266732589100) (lf 1319071) (lf 1319071)) (node (lf 2105521) (lf 1157560355171254308) (lf 2105521) (lf 2105521)) (node (lf 8389533805) (lf 7748380186566983991310) (lf 8389533805) (lf 8389533805)) (node (lf 3539297) (lf 945864780647383110) (lf 3539297) (lf 3539297)))) (node (node (node (lf 92918464454791) (lf 7527055287578597376016) (lf 92918464454791) (lf 92918464454791)) (node (lf 97318390292645) (lf 8855419042361449857082) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448521) (lf 630578716099051528) (lf 14027448521) (lf 14027448521)) (node (lf 2056315) (lf 134148203823126) (lf 2056315) (lf 2056315))) (node (node (lf 7600842263877932630150) (lf 6715326497336932417564) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1482805) (lf 141296371859464) (lf 1482805) (lf 1482805)) (node (lf 14564368585) (lf 9076689871766028861448) (lf 14564368585) (lf 14564368585)) (node (lf 3318163) (lf 1125984577426128922) (lf 3318163) (lf 3318163))) (node (node (lf 120407060603027) (lf 9297933719155262193694) (lf 120407060603027) (lf 120407060603027)) (node (lf 8389107757) (lf 115459526115350) (lf 8389107757) (lf 8389107757)) (node (lf 17114587295) (lf 9002776796880513089548) (lf 17114587295) (lf 17114587295)) (node (lf 3391789) (lf 945847186716442662) (lf 3391789) (lf 3391789))) (node (node (lf 1368103) (lf 9298140892434703007788) (lf 1368103) (lf 1368103)) (node (lf 118211393167559) (lf 1157560355305472038) (lf 118211393167559) (lf 118211393167559)) (node (lf 1648379043718479918) (lf 945833992576909326) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3506545) (lf 115456103563338) (lf 3506545) (lf 3506545)))) (node (node (node (lf 11476885643) (lf 9371864802941729341456) (lf 11476885643) (lf 11476885643)) (node (lf 25841409253391) (lf 8855401038958056620110) (lf 25841409253391) (lf 25841409253391)) (node (lf 120410953392339) (lf 9224011622776840503304) (lf 120410953392339) (lf 120410953392339)) (node (lf 9372081034555501134042) (lf 1126034055449444374) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 7674566190327676371080) (lf 7895981168451274506268) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12819292327) (lf 765700456734605324) (lf 12819292327) (lf 12819292327)) (node (lf 104576584825608357357895706) (lf 1098953083654619144) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211535) (lf 7305676355290286866468) (lf 3211535) (lf 3211535))) (node (node (lf 4093878285) (lf 7822257243650597011486) (lf 4093878285) (lf 4093878285)) (node (lf 8523341879) (lf 1157518573057687578) (lf 8523341879) (lf 8523341879)) (node (lf 1777873) (lf 9076743917160580661260) (lf 1777873) (lf 1777873)) (node (lf 3547567) (lf 9224480013630762303526) (lf 3547567) (lf 3547567))) (node (node (lf 1035927981531652230) (lf 7896134300734210031662) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027399367) (lf 1157562554597195818) (lf 14027399367) (lf 14027399367)) (node (lf 2056435) (lf 1107963581578461198) (lf 2056435) (lf 2056435)) (node (lf 3244411) (lf 1108000964973789266) (lf 3244411) (lf 3244411))))) (node (node (node (node (lf 9799024774) (lf 8043465042451602014224) (lf 9799024774) (lf 9799024774)) (node (lf 1400875) (lf 9372026952319524274228) (lf 1400875) (lf 1400875)) (node (lf 14832738445) (lf 134151224066122) (lf 14832738445) (lf 14832738445)) (node (lf 69827109511223) (lf 1098968476816801814) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 112711552966797) (lf 8043492068447412797464) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719377) (lf 9372081014206750490710) (lf 3288719377) (lf 3288719377)) (node (lf 48934106587159) (lf 6272631650169745866760) (lf 48934106587159) (lf 48934106587159)) (node (lf 69827243729007) (lf 7305676349792728727578) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 47832447000599) (lf 9150422815860589019164) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622825) (lf 1157516373229092878) (lf 16711622825) (lf 16711622825)) (node (lf 6241755165) (lf 6125012663782550487052) (lf 6241755165) (lf 6241755165)) (node (lf 3277083) (lf 1125990074983989284) (lf 3277083) (lf 3277083))) (node (node (lf 86441664369572614550765582) (lf 9298239963929923944478) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564861) (lf 891802896977936420) (lf 1564861) (lf 1564861)) (node (lf 16711999657) (lf 6125057700878335901710) (lf 16711999657) (lf 16711999657)) (node (lf 3227987) (lf 1098971775352274986) (lf 3227987) (lf 3227987)))) (node (node (node (lf 40133315338245) (lf 7895918111459421437968) (lf 40133315338245) (lf 40133315338245)) (node (lf 1053944578930204810) (lf 9372080996614564446262) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 122059683840142) (lf 137449758998636) (lf 122059683840142) (lf 122059683840142)) (node (lf 9372063017957162926262) (lf 93465870680086) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 87420906365063) (lf 7896134288639582126104) (lf 87420906365063) (lf 87420906365063)) (node (lf 16174686353) (lf 88519813021704) (lf 16174686353) (lf 16174686353)) (node (lf 1108007568553951430) (lf 7305676339897124077576) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1056881) (lf 84669643702298) (lf 1056881) (lf 1056881))) (node (node (lf 972878685320454280) (lf 9150566931048665137180) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12550758555) (lf 1157562552718147598) (lf 12550758555) (lf 12550758555)) (node (lf 6376054815) (lf 9224110704167666089996) (lf 6376054815) (lf 6376054815)) (node (lf 3260711) (lf 7305676356389798494246) (lf 3260711) (lf 3260711))) (node (node (lf 1351717) (lf 9371765739143089799212) (lf 1351717) (lf 1351717)) (node (lf 14228750536) (lf 1157518573862993958) (lf 14228750536) (lf 14228750536)) (node (lf 68727060930605) (lf 9076545759876487626766) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342701) (lf 9224317901636362715206) (lf 3342701) (lf 3342701)))) (node (node (node (lf 110512261177481) (lf 9371729694952907980816) (lf 110512261177481) (lf 110512261177481)) (node (lf 103915460059277) (lf 9372026955618059157562) (lf 103915460059277) (lf 103915460059277)) (node (lf 16174948557) (lf 630578719588712456) (lf 16174948557) (lf 16174948557)) (node (lf 69827243499579) (lf 115456103563286) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1187857) (lf 7600770212876601507868) (lf 1187857) (lf 1187857)) (node (lf 16443187381) (lf 1107974028146950152) (lf 16443187381) (lf 16443187381)) (node (lf 14564270233) (lf 1098953083654324232) (lf 14564270233) (lf 14564270233)) (node (lf 3449251) (lf 9076897047244492931098) (lf 3449251) (lf 3449251))) (node (node (lf 120409073901723) (lf 7600842271570151194654) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107357) (lf 17247862806) (lf 12685107357) (lf 12685107357)) (node (lf 1056857) (lf 891789699281633292) (lf 1056857) (lf 1056857)) (node (lf 3522871) (lf 1125991174495617062) (lf 3522871) (lf 3522871))) (node (node (lf 161631833489447) (lf 7896026214343152943150) (lf 161631833489447) (lf 161631833489447)) (node (lf 118211393151111) (lf 1157533967294447658) (lf 118211393151111) (lf 118211393151111)) (node (lf 1974385) (lf 1107963581578166286) (lf 1974385) (lf 1974385)) (node (lf 3277175) (lf 7382859850) (lf 3277175) (lf 3277175)))) (node (node (node (lf 42332338626565) (lf 8043744265628499492880) (lf 42332338626565) (lf 42332338626565)) (node (lf 61026049777679) (lf 8855419053356566134862) (lf 61026049777679) (lf 61026049777679)) (node (lf 981902380739747986) (lf 74774038626312) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9298289549712696230074) (lf 738675006250450970) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1269907) (lf 7527055294175667142684) (lf 1269907) (lf 1269907)) (node (lf 1107989974287311014) (lf 88520081883148) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 138003676356819) (lf 6051171644292049518604) (lf 138003676356819) (lf 138003676356819)) (node (lf 3408145) (lf 765702103988781092) (lf 3408145) (lf 3408145))) (node (node (lf 121506572230797) (lf 9150422816960100646942) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325111) (lf 141297579540506) (lf 12819325111) (lf 12819325111)) (node (lf 1712289) (lf 1125976880844734476) (lf 1712289) (lf 1712289)) (node (lf 3260743) (lf 891806192090267690) (lf 3260743) (lf 3260743))) (node (node (lf 10920724719606218145800) (lf 9298086850338686091310) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1777865) (lf 1157540566243360838) (lf 1777865) (lf 1777865)) (node (lf 68727597867093) (lf 765696601867108374) (lf 68727597867093) (lf 68727597867093)) (node (lf 3375485) (lf 1126015363751723090) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 106501) (lf 6641530507245635469328) (lf 106501) (lf 106501)) (node (lf 163831125213227) (lf 7896125297933001785398) (lf 163831125213227) (lf 163831125213227)) (node (lf 52232104534087) (lf 137449758998602) (lf 52232104534087) (lf 52232104534087)) (node (lf 1684415537855774774) (lf 891803990382395414) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 918828892453707914) (lf 9150359763266782461976) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3288670225) (lf 9372063014101892137072) (lf 3288670225) (lf 3288670225)) (node (lf 65426781003799) (lf 738665112927502344) (lf 65426781003799) (lf 65426781003799)) (node (lf 115457138711704186097745982) (lf 765696606430642202) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1252047979033067543) (lf 7600977378459460927516) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 67623924883483) (lf 1157533965415399438) (lf 67623924883483) (lf 67623924883483)) (node (lf 16980353243) (lf 9002704739286475030540) (lf 16980353243) (lf 16980353243)) (node (lf 3391773) (lf 9076743930354720194596) (lf 3391773) (lf 3391773))) (node (node (lf 999903581619609754) (lf 7896026211044618059816) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 2105535) (lf 945846092506480676) (lf 2105535) (lf 2105535)) (node (lf 16711753897) (lf 7748371179367729233934) (lf 16711753897) (lf 16711753897)) (node (lf 3359067) (lf 9076897056040585953322) (lf 3359067) (lf 3359067)))) (node (node (node (lf 22541666230281) (lf 6420241635954756255760) (lf 22541666230281) (lf 22541666230281)) (node (lf 24741897609229) (lf 7896134307331279798330) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465169) (lf 141303619682414) (lf 5436465169) (lf 5436465169)) (node (lf 113643749955258445950812216) (lf 108858899480598) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 96217938911371) (lf 8043744270026546003992) (lf 96217938911371) (lf 96217938911371)) (node (lf 12550840467) (lf 747686057956655112) (lf 12550840467) (lf 12550840467)) (node (lf 5973385241) (lf 765686710825992200) (lf 5973385241) (lf 5973385241)) (node (lf 2105585) (lf 945840591391571994) (lf 2105585) (lf 2105585))) (node (node (lf 50029859676187) (lf 9372080982320913285148) (lf 50029859676187) (lf 50029859676187)) (node (lf 9224227824150619963546) (lf 91270269943830) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14967070927) (lf 747674511339733004) (lf 14967070927) (lf 14967070927)) (node (lf 3424553) (lf 9002776811174164250662) (lf 3424553) (lf 3424553))) (node (node (lf 2751766533) (lf 7896125292435443646508) (lf 2751766533) (lf 2751766533)) (node (lf 1736908) (lf 141298384846886) (lf 1736908) (lf 1736908)) (node (lf 68726792233005) (lf 765690009226657806) (lf 68726792233005) (lf 68726792233005)) (node (lf 3285391) (lf 1126008766681940038) (lf 3285391) (lf 3285391)))) (node (node (node (lf 900812294115631238) (lf 7600896307069098344464) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 846773498580123812) (lf 8855365009061525962828) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16174948497) (lf 9002641686692668473352) (lf 16174948497) (lf 16174948497)) (node (lf 140204713140467) (lf 7382859798) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 82208726765350394861289480) (lf 8855148809891132719132) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 134702591025317) (lf 1157503178955145228) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232909905995) (lf 945830695921139720) (lf 52232909905995) (lf 52232909905995)) (node (lf 3383707) (lf 7305658340891777351716) (lf 3383707) (lf 3383707))) (node (node (lf 8043618172539944263826) (lf 9371729702649489375262) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 12684992669) (lf 141303619682326) (lf 12684992669) (lf 12684992669)) (node (lf 1827033) (lf 945832893065281548) (lf 1827033) (lf 1827033)) (node (lf 3506491) (lf 9076743931454231822374) (lf 3506491) (lf 3506491))) (node (node (lf 100616656707719) (lf 7527109347266800336942) (lf 100616656707719) (lf 100616656707719)) (node (lf 1035945575462789254) (lf 1157540564364312618) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16577896691) (lf 9002956941965119864846) (lf 16577896691) (lf 16577896691)) (node (lf 3408249) (lf 134148204118090) (lf 3408249) (lf 3408249)))) (node (node (node (lf 42334217805837) (lf 9372080975723843518480) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524477583) (lf 9298239990318203011150) (lf 97318524477583) (lf 97318524477583)) (node (lf 1744981) (lf 6051225685288554807304) (lf 1744981) (lf 1744981)) (node (lf 68727329366109) (lf 9002749782979330211866) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3557007385) (lf 6862999529118679597084) (lf 3557007385) (lf 3557007385)) (node (lf 8120639541) (lf 141296640294924) (lf 8120639541) (lf 8120639541)) (node (lf 1126021967399051474) (lf 9002650696090946486284) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3522833) (lf 891802891139465252) (lf 3522833) (lf 3522833))) (node (node (lf 990895282853224588) (lf 7600977379558972555294) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819292335) (lf 141297579819034) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 738668406630432782) (lf 1990891) (lf 1990891)) (node (lf 3457353) (lf 945849385739698218) (lf 3457353) (lf 3457353))) (node (node (lf 92919941079177) (lf 9150548926545760272430) (lf 92919941079177) (lf 92919941079177)) (node (lf 50033081294923) (lf 141300532625478) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104664576213) (lf 84669643309078) (lf 139104664576213) (lf 139104664576213)) (node (lf 3506557) (lf 135247849963628) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 11208302727) (lf 7895909104260166680592) (lf 11208302727) (lf 11208302727)) (node (lf 102815948431499) (lf 9371900852629469298742) (lf 102815948431499) (lf 102815948431499)) (node (lf 61028197523471) (lf 141301337931858) (lf 61028197523471) (lf 61028197523471)) (node (lf 135805995245751) (lf 91266847391766) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 43432789811215) (lf 9371765728147973521432) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879702697) (lf 88521021857818) (lf 11879702697) (lf 11879702697)) (node (lf 135804653068499) (lf 9224110701968642834440) (lf 135804653068499) (lf 135804653068499)) (node (lf 1153061709118619838) (lf 891797393581326362) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 5972893719) (lf 9371864809538799108124) (lf 5972893719) (lf 5972893719)) (node (lf 12685107371) (lf 88520216379406) (lf 12685107371) (lf 12685107371)) (node (lf 14832803997) (lf 6272631652368769122316) (lf 14832803997) (lf 14832803997)) (node (lf 3408159) (lf 1107975676206350372) (lf 3408159) (lf 3408159))) (node (node (lf 270367) (lf 7896134297435675148328) (lf 270367) (lf 270367)) (node (lf 1515697) (lf 90170758905892) (lf 1515697) (lf 1515697)) (node (lf 136354878521512) (lf 9076536752677232869390) (lf 136354878521512) (lf 136354878521512)) (node (lf 3440993) (lf 108859033731142) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9740061028098951421956) (lf 8043555114444149587984) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 33538124849165) (lf 8043735281518988918842) (lf 33538124849165) (lf 33538124849165)) (node (lf 7583965257) (lf 1108019659557224564) (lf 7583965257) (lf 7583965257)) (node (lf 16712130777) (lf 1126008766681628694) (lf 16712130777) (lf 16712130777))) (node (node (lf 113811198697607) (lf 6198817663272125448220) (lf 113811198697607) (lf 113811198697607)) (node (lf 133053390700724) (lf 1157533965012746248) (lf 133053390700724) (lf 133053390700724)) (node (lf 14564384981) (lf 7748524298456525225992) (lf 14564384981) (lf 14564384981)) (node (lf 3227907) (lf 9224317877447106904090) (lf 3227907) (lf 3227907))) (node (node (lf 1270064574955225115) (lf 7527046288075924013086) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 8389107771) (lf 108862456250390) (lf 8389107771) (lf 8389107771)) (node (lf 17114587351) (lf 765688907433328652) (lf 17114587351) (lf 17114587351)) (node (lf 3244331) (lf 891803993067012134) (lf 3244331) (lf 3244331))) (node (node (lf 98967590600869) (lf 8855364991469339918380) (lf 98967590600869) (lf 98967590600869)) (node (lf 1468220762757857351) (lf 91270270533670) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 62129856700463) (lf 891790798793261070) (lf 62129856700463) (lf 62129856700463)) (node (lf 3408241) (lf 9076897071433748742214) (lf 3408241) (lf 3408241)))) (node (node (node (lf 10403029131) (lf 9371783738148436525072) (lf 10403029131) (lf 10403029131)) (node (lf 846773498580074636) (lf 9372026965513663807564) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1522266157846528083) (lf 7305550239107557474312) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139105067163835) (lf 134148204118038) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 82209907429036952849055752) (lf 6862945485923151052828) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11437512784544570728470) (lf 1157509776025010188) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 50033349713947) (lf 74774173548552) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178765) (lf 747687705479266340) (lf 3178765) (lf 3178765))) (node (node (lf 1286173) (lf 9371765731446508404766) (lf 1286173) (lf 1286173)) (node (lf 4228341791) (lf 738678859909857306) (lf 4228341791) (lf 4228341791)) (node (lf 1810649) (lf 1125976880844455948) (lf 1810649) (lf 1810649)) (node (lf 3440961) (lf 1107976775717978150) (lf 3440961) (lf 3440961))) (node (node (lf 819750800968704134) (lf 9297996778346138517550) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14027399367) (lf 1098971778372239402) (lf 14027399367) (lf 14027399367)) (node (lf 16846348531) (lf 1098956382189486094) (lf 16846348531) (lf 16846348531)) (node (lf 3506553) (lf 1126034055449444426) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9887797121271134789636) (lf 6862891440528599253016) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 105015105872015) (lf 9371909876321398472788) (lf 105015105872015) (lf 105015105872015)) (node (lf 14832804051) (lf 693629114372014088) (lf 14832804051) (lf 14832804051)) (node (lf 114852675792886373586534460) (lf 7305658335394219212826) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3557007365) (lf 8043600157037493141532) (lf 3557007365) (lf 3557007365)) (node (lf 12416639157) (lf 1125988426924900364) (lf 12416639157) (lf 12416639157)) (node (lf 1126020867820241050) (lf 891789696731103244) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3211543) (lf 9002902910864219226148) (lf 3211543) (lf 3211543))) (node (node (lf 34636696870927) (lf 9298086841542593069086) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325167) (lf 1157559254988521498) (lf 17114325167) (lf 17114325167)) (node (lf 958501) (lf 1125977980355657742) (lf 958501) (lf 958501)) (node (lf 3244363) (lf 1107978974740955178) (lf 3244363) (lf 3244363))) (node (node (lf 12416524455) (lf 9372026949020989390894) (lf 12416524455) (lf 12416524455)) (node (lf 181425459019851) (lf 1157560357452955718) (lf 181425459019851) (lf 181425459019851)) (node (lf 139104664330421) (lf 1125984577425457174) (lf 139104664330421) (lf 139104664330421)) (node (lf 3506559) (lf 1108019656671527022) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 1138823) (lf 7526956208386795044880) (lf 1138823) (lf 1138823)) (node (lf 12416524453) (lf 9371864822732938641460) (lf 12416524453) (lf 12416524453)) (node (lf 12249052440094493458444) (lf 17247862858) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1135043461982617780) (lf 945846087204503574) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 112711552835723) (lf 6862900447727854010392) (lf 112711552835723) (lf 112711552835723)) (node (lf 855780697969049742) (lf 9371927891819419615318) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1098999269854716114) (lf 9076491713382424199176) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1153060609606779068) (lf 9002758790178584969242) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1243039680132513796) (lf 7896044218846057807900) (lf 1243039680132513796) (lf 1243039680132513796)) (node (lf 12416622745) (lf 1157509776159227918) (lf 12416622745) (lf 12416622745)) (node (lf 6241869853) (lf 1098955282677153804) (lf 6241869853) (lf 6241869853)) (node (lf 3424537) (lf 90167336058916) (lf 3424537) (lf 3424537))) (node (node (lf 86441664234464075638292494) (lf 9150566932148176764958) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 516145) (lf 747687708901818404) (lf 516145) (lf 516145)) (node (lf 16577781927) (lf 693632415188598798) (lf 16577781927) (lf 16577781927)) (node (lf 3457357) (lf 9076743933653255077930) (lf 3457357) (lf 3457357)))) (node (node (node (lf 891803995215036551) (lf 6862900443329807499280) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 837765199746654346) (lf 9371909859828724056118) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 114363102445710) (lf 17247879276) (lf 114363102445710) (lf 114363102445710)) (node (lf 9372063017957968363702) (lf 93463454760982) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1216014783430656015) (lf 8043699234030272217112) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16174686381) (lf 1157502079175065608) (lf 16174686381) (lf 16174686381)) (node (lf 1108007568621101266) (lf 747672312316477448) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1056895) (lf 9076689881661633511450) (lf 1056895) (lf 1056895))) (node (node (lf 101165808427144) (lf 8043735265026314502172) (lf 101165808427144) (lf 101165808427144)) (node (lf 12819325083) (lf 1107974028549603342) (lf 12819325083) (lf 12819325083)) (node (lf 8523604059) (lf 738667312084975628) (lf 8523604059) (lf 8523604059)) (node (lf 3162407) (lf 9076897052742051069988) (lf 3162407) (lf 3162407))) (node (node (lf 1319069) (lf 8855220876281263800364) (lf 1319069) (lf 1319069)) (node (lf 2105505) (lf 1125990077601628196) (lf 2105505) (lf 2105505)) (node (lf 7584194637) (lf 747675610717143054) (lf 7584194637) (lf 7584194637)) (node (lf 3178861) (lf 945864780781600838) (lf 3178861) (lf 3178861)))) (node (node (node (lf 110510650499207) (lf 7600842263873569800208) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318390292621) (lf 9150566947541339553850) (lf 97318390292621) (lf 97318390292621)) (node (lf 16174948559) (lf 6051162634893771505672) (lf 16174948559) (lf 16174948559)) (node (lf 69827377979483) (lf 135247849668630) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 7600842271574581174410) (lf 6862900449926877265948) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 7852171301) (lf 88519813742600) (lf 7852171301) (lf 7852171301)) (node (lf 16711885013) (lf 945830694042025992) (lf 16711885013) (lf 16711885013)) (node (lf 3326211) (lf 1098962979259269146) (lf 3326211) (lf 3326211))) (node (node (lf 102814874558603) (lf 9371720695450234617886) (lf 102814874558603) (lf 102814874558603)) (node (lf 8389107741) (lf 141301337702422) (lf 8389107741) (lf 8389107741)) (node (lf 778329) (lf 9224137725765430362124) (lf 778329) (lf 778329)) (node (lf 3506477) (lf 91266713468966) (lf 3506477) (lf 3506477))) (node (node (lf 30239724216359) (lf 9372026947921477763116) (lf 30239724216359) (lf 30239724216359)) (node (lf 127007486189767) (lf 1125991177113255974) (lf 127007486189767) (lf 127007486189767)) (node (lf 13503584177088541343790) (lf 78072573935630) (lf 13503584177088541343790) (lf 13503584177088541343790)) (node (lf 3539313) (lf 1098993765584617546) (lf 3539313) (lf 3539313)))) (node (node (node (lf 765696608578928779) (lf 8043708236831480463376) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 61026049810471) (lf 9150548944137946316878) (lf 61026049810471) (lf 61026049810471)) (node (lf 118211795902611) (lf 738665108095549448) (lf 118211795902611) (lf 118211795902611)) (node (lf 9372081034555501134010) (lf 6125057707475405668378) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 7674638256168252850316) (lf 8043555121041219354652) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16577454263) (lf 1157518572118163468) (lf 16577454263) (lf 16577454263)) (node (lf 138003542139091) (lf 1107960283043577864) (lf 138003542139091) (lf 138003542139091)) (node (lf 3244303) (lf 765702101572861988) (lf 3244303) (lf 3244303))) (node (node (lf 6241361933) (lf 7896044219945569435678) (lf 6241361933) (lf 6241361933)) (node (lf 4228243487) (lf 891801247240732698) (lf 4228243487) (lf 4228243487)) (node (lf 2105561) (lf 9224317869750525509644) (lf 2105561) (lf 2105561)) (node (lf 3162439) (lf 891806189674348586) (lf 3162439) (lf 3162439))) (node (node (lf 1384489) (lf 8043708253324154880046) (lf 1384489) (lf 1384489)) (node (lf 14564270279) (lf 108862456283206) (lf 14564270279) (lf 14564270279)) (node (lf 1990867) (lf 9076897040647423164430) (lf 1990867) (lf 1990867)) (node (lf 3277179) (lf 1126015363751706706) (lf 3277179) (lf 3277179))))) (node (node (node (node (lf 872488965) (lf 5829873768000938803216) (lf 872488965) (lf 872488965)) (node (lf 32438747504683) (lf 9372080995515052818484) (lf 32438747504683) (lf 32438747504683)) (node (lf 120960239378572) (lf 141303619682378) (lf 120960239378572) (lf 120960239378572)) (node (lf 66528440148023) (lf 1107975676205760534) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 774704907479523466) (lf 7527046284777389129752) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7583703087) (lf 9298239996915272777818) (lf 7583703087) (lf 7583703087)) (node (lf 52232641470487) (lf 7305649318299359805448) (lf 52232641470487) (lf 52232641470487)) (node (lf 69827243728991) (lf 765696604014723098) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 47832447049751) (lf 9297996768450533867548) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622809) (lf 765700456868823054) (lf 16711622809) (lf 16711622809)) (node (lf 8389369885) (lf 7305604284502109274124) (lf 8389369885) (lf 8389369885)) (node (lf 3293467) (lf 945846088949710884) (lf 3293467) (lf 3293467))) (node (node (lf 105014032031887) (lf 9372026940224896368670) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564857) (lf 1157533966891794468) (lf 1564857) (lf 1564857)) (node (lf 16712081609) (lf 6272631653468280750094) (lf 16712081609) (lf 16712081609)) (node (lf 3277139) (lf 1107978974741233706) (lf 3277139) (lf 3277139)))) (node (node (node (lf 22541666164741) (lf 8043492064049366286352) (lf 22541666164741) (lf 22541666164741)) (node (lf 1053944579064422538) (lf 8043681238323460374586) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 5436465229) (lf 137447611514988) (lf 5436465229) (lf 5436465229)) (node (lf 9372058511608756486326) (lf 1098971775351734294) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 96216999387271) (lf 8043708241229526974488) (lf 96216999387271) (lf 96216999387271)) (node (lf 12550856885) (lf 141296371154952) (lf 12550856885) (lf 12550856885)) (node (lf 8120901719) (lf 765686708410073096) (lf 8120901719) (lf 8120901719)) (node (lf 2105599) (lf 84669777920026) (lf 2105599) (lf 2105599))) (node (node (lf 972878685320454280) (lf 9298140883638609985564) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16845856939) (lf 88521021014038) (lf 16845856939) (lf 16845856939)) (node (lf 6375989279) (lf 7305658327697637818380) (lf 6375989279) (lf 6375989279)) (node (lf 3309863) (lf 765703201084489766) (lf 3309863) (lf 3309863))) (node (node (lf 24741763391493) (lf 7527109346167288709164) (lf 24741763391493) (lf 24741763391493)) (node (lf 14228750536) (lf 891803996489564198) (lf 14228750536) (lf 14228750536)) (node (lf 62129722466349) (lf 7305676343195658960910) (lf 62129722466349) (lf 62129722466349)) (node (lf 3211631) (lf 108859034009670) (lf 3211631) (lf 3211631)))) (node (node (node (lf 110512261243017) (lf 6862999522521609830416) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318390243469) (lf 9372026963314640552008) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432081) (lf 7748263089678137262088) (lf 14027432081) (lf 14027432081)) (node (lf 1702429936701104186) (lf 1098993765584617494) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 9346855575561) (lf 7822131141761518780444) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685058213) (lf 1157560353292206088) (lf 12685058213) (lf 12685058213)) (node (lf 16711884953) (lf 1107960283043282952) (lf 16711884953) (lf 16711884953)) (node (lf 3482023) (lf 9224470999834437779482) (lf 3482023) (lf 3482023))) (node (node (lf 120409073868939) (lf 8043564129339985739806) (lf 120409073868939) (lf 120409073868939)) (node (lf 12685058221) (lf 10805428246) (lf 12685058221) (lf 12685058221)) (node (lf 729121) (lf 891789699415851020) (lf 729121) (lf 729121)) (node (lf 3359035) (lf 945847188461338662) (lf 3359035) (lf 3359035))) (node (node (lf 161631833538599) (lf 8855256906177794457646) (lf 161631833538599) (lf 161631833538599)) (node (lf 1035945575865450695) (lf 93469293494314) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 13577380161132323012656) (lf 1125977980356083726) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3309943) (lf 134148204101706) (lf 3309943) (lf 3309943)))) (node (node (node (lf 24740957921293) (lf 9298140877041540218896) (lf 24740957921293) (lf 24740957921293)) (node (lf 61027123585039) (lf 9150566958536455831630) (lf 61027123585039) (lf 61027123585039)) (node (lf 1089988771796639890) (lf 74774172844040) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9372076526007534436538) (lf 7748371185964799000602) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 14161240211) (lf 7600842270470639566876) (lf 14161240211) (lf 14161240211)) (node (lf 3825655833) (lf 141296640016396) (lf 3825655833) (lf 3825655833)) (node (lf 122610245066907) (lf 7305550241306580729868) (lf 122610245066907) (lf 122610245066907)) (node (lf 3440913) (lf 9002776810074652622884) (lf 3440913) (lf 3440913))) (node (node (lf 846764701413228684) (lf 9297996769550045495326) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12819325103) (lf 945844442769276954) (lf 12819325103) (lf 12819325103)) (node (lf 9445732885817342951584) (lf 1098955282677874700) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3293511) (lf 9002902914162754109482) (lf 3293511) (lf 3293511))) (node (node (lf 10920724719606218129416) (lf 9371873826633658515502) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14564270217) (lf 108862456561734) (lf 14564270217) (lf 14564270217)) (node (lf 68727597867061) (lf 891797393312530454) (lf 68727597867061) (lf 68727597867061)) (node (lf 3391869) (lf 9224471030620763357266) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 2483134469) (lf 6862891436130552741904) (lf 2483134469) (lf 2483134469)) (node (lf 163831125229611) (lf 9371864823832450269238) (lf 163831125229611) (lf 163831125229611)) (node (lf 61028197556295) (lf 141304022384714) (lf 61028197556295) (lf 61028197556295)) (node (lf 140204444672215) (lf 91264431472662) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 918828892453732493) (lf 7527055291976643887128) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 7583703081) (lf 9372081028500401651824) (lf 7583703081) (lf 7583703081)) (node (lf 65426780905495) (lf 738665113061720072) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204578889951) (lf 9002776804577094483994) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1252047979033116695) (lf 7896125283639350624284) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 11585104751533025091626) (lf 88520216100878) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 14832853149) (lf 9076491715581447454732) (lf 14832853149) (lf 14832853149)) (node (lf 3473693) (lf 9224317882944665042980) (lf 3473693) (lf 3473693))) (node (node (lf 8191210140627843104910) (lf 9371765736944066543656) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548465) (lf 1157540563961659428) (lf 1548465) (lf 1548465)) (node (lf 136355549855944) (lf 738668411462385678) (lf 136355549855944) (lf 136355549855944)) (node (lf 3318163) (lf 9224471008630530801706) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40133852274697) (lf 6862963493724590800912) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926403964965) (lf 8043708259921224646714) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436448841) (lf 135250735710318) (lf 5436448841) (lf 5436448841)) (node (lf 13872528070710259286072) (lf 108859033698326) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 113811198697611) (lf 9371927857734559154200) (lf 113811198697611) (lf 113811198697611)) (node (lf 16308986037) (lf 1157516372826439688) (lf 16308986037) (lf 16308986037)) (node (lf 8120901705) (lf 9002776794681489833992) (lf 8120901705) (lf 8120901705)) (node (lf 3162371) (lf 945840591525789722) (lf 3162371) (lf 3162371))) (node (node (lf 50031738724379) (lf 6862945487022662680606) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124085) (lf 141298384551958) (lf 4094124085) (lf 4094124085)) (node (lf 17114587355) (lf 9002758782482003574796) (lf 17114587355) (lf 17114587355)) (node (lf 3457321) (lf 891803990651093030) (lf 3457321) (lf 3457321))) (node (node (lf 3020201989) (lf 8043699245025388494892) (lf 3020201989) (lf 3020201989)) (node (lf 1630279) (lf 945847192018108454) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314162220) (lf 765690009360875534) (lf 13429788193594314162220) (lf 13429788193594314162220)) (node (lf 3309935) (lf 1098987168515080262) (lf 3309935) (lf 3309935)))) (node (node (node (lf 900812294652502150) (lf 7822257235954015617040) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 792728653582860428) (lf 9298086866831360507980) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 9076428662987640897544) (lf 1728595) (lf 1728595)) (node (lf 140204713140459) (lf 134148204101654) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 82209907356971112272592904) (lf 9150296715071022415900) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1098981675520925860) (lf 88520081457164) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 52232909905947) (lf 9002956938666584981512) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178761) (lf 747687703063347236) (lf 3178761) (lf 3178761))) (node (node (lf 8043618172539944263818) (lf 8043591150937750011934) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16980091053) (lf 135250735710230) (lf 16980091053) (lf 16980091053)) (node (lf 1827025) (lf 76973062307852) (lf 1827025) (lf 1827025)) (node (lf 3350935) (lf 9224317884044176670758) (lf 3350935) (lf 3350935))) (node (node (lf 127005875314855) (lf 7600896323561772761134) (lf 127005875314855) (lf 127005875314855)) (node (lf 1035945575865442438) (lf 141298653560874) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16846332147) (lf 9076743918260092289038) (lf 16846332147) (lf 16846332147)) (node (lf 3424633) (lf 135247849963594) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9887652997286160605188) (lf 5829873772398985314328) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 105015105904807) (lf 9372026966613175435342) (lf 105015105904807) (lf 105015105904807)) (node (lf 5973385299) (lf 6125012661583527231496) (lf 5973385299) (lf 5973385299)) (node (lf 68727329366077) (lf 9076536759274302636058) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5704491033) (lf 8043591149838238384156) (lf 5704491033) (lf 5704491033)) (node (lf 3825541145) (lf 88520082178060) (lf 3825541145) (lf 3825541145)) (node (lf 999920078253867162) (lf 693631310174011404) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178773) (lf 7748524313849688014884) (lf 3178773) (lf 3178773))) (node (node (lf 1302559) (lf 8855355976573503766558) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 88521021702170) (lf 12819292319) (lf 12819292319)) (node (lf 16242262246) (lf 78070291808270) (lf 16242262246) (lf 16242262246)) (node (lf 3539273) (lf 93465736724522) (lf 3539273) (lf 3539273))) (node (node (lf 11342766245) (lf 9371909855430677545006) (lf 11342766245) (lf 11342766245)) (node (lf 1486237360290627659) (lf 1098987171535028294) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 139104933028053) (lf 84669777526806) (lf 139104933028053) (lf 139104933028053)) (node (lf 3539325) (lf 1108019656671527020) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 13355786375) (lf 8043483056850111528976) (lf 13355786375) (lf 13355786375)) (node (lf 129205167038635) (lf 8043744286519220420662) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912858267791) (lf 1108000967859552338) (lf 114912858267791) (lf 114912858267791)) (node (lf 140204310323415) (lf 1098969576328445974) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 43433863553039) (lf 7527109335172172431384) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879702673) (lf 108862456733766) (lf 11879702673) (lf 11879702673)) (node (lf 135804116164807) (lf 7305658325498614562824) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445881521099733975230) (lf 7748524308352129875994) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 31337759301641) (lf 7896134290838605381660) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685107355) (lf 141296774512654) (lf 12685107355) (lf 12685107355)) (node (lf 16980353229) (lf 7305649320498383061004) (lf 16980353229) (lf 16980353229)) (node (lf 3473695) (lf 1125990074984267812) (lf 3473695) (lf 3473695))) (node (node (lf 270365) (lf 9372026945722454507560) (lf 270365) (lf 270365)) (node (lf 1515681) (lf 141298250924068) (lf 1515681) (lf 1515681)) (node (lf 136355549610152) (lf 9224110705267177717774) (lf 136355549610152) (lf 136355549610152)) (node (lf 3473761) (lf 1098987168514785350) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9740205143287027277828) (lf 9297933711458680799248) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 59926403915789) (lf 8043744288718243676218) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436416017) (lf 1157560360539963508) (lf 5436416017) (lf 5436416017)) (node (lf 16712130745) (lf 115454224449558) (lf 16712130745) (lf 16712130745))) (node (node (lf 113811198828687) (lf 6346391615862070296604) (lf 113811198828687) (lf 113811198828687)) (node (lf 133053122248850) (lf 88519813447688) (lf 133053122248850) (lf 133053122248850)) (node (lf 14564384969) (lf 891787500258377736) (lf 14564384969) (lf 14564384969)) (node (lf 3252619) (lf 84669778198554) (lf 3252619) (lf 3252619))) (node (node (lf 1270064576834273307) (lf 7600833264370896437278) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4094074909) (lf 141300532297750) (lf 4094074909) (lf 4094074909)) (node (lf 14967038111) (lf 7748398199865981878284) (lf 14967038111) (lf 14967038111)) (node (lf 3260715) (lf 9002902911963730853926) (lf 3260715) (lf 3260715))) (node (node (lf 11544101029) (lf 9371873825534146887724) (lf 11544101029) (lf 11544101029)) (node (lf 179225630408775) (lf 141298385141798) (lf 179225630408775) (lf 179225630408775)) (node (lf 69826438094895) (lf 891790798927478798) (lf 69826438094895) (lf 69826438094895)) (node (lf 3441009) (lf 9224471024023693590598) (lf 3441009) (lf 3441009)))) (node (node (node (lf 11476770955) (lf 7600977371862391160848) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 9372062994310682837068) (lf 1433647) (lf 1433647)) (node (lf 185823237144659) (lf 7748272096877392019464) (lf 185823237144659) (lf 185823237144659)) (node (lf 140204578791611) (lf 135247849963542) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 79724190736521) (lf 8043537106642709839900) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639143) (lf 738678858970333196) (lf 12416639143) (lf 12416639143)) (node (lf 67626072694811) (lf 1098953083654602760) (lf 67626072694811) (lf 67626072694811)) (node (lf 3195149) (lf 9002758795676143108132) (lf 3195149) (lf 3195149))) (node (node (lf 1946378253) (lf 7379535385880762466334) (lf 1946378253) (lf 1946378253)) (node (lf 8523341883) (lf 747686059164614682) (lf 8523341883) (lf 8523341883)) (node (lf 1810641) (lf 945832894810177548) (lf 1810641) (lf 1810641)) (node (lf 3473729) (lf 1125991174495895590) (lf 3473729) (lf 3473729))) (node (node (lf 1035927981531660455) (lf 9371783754641110941742) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 14564270279) (lf 1157559256062263338) (lf 14564270279) (lf 14564270279)) (node (lf 16577880275) (lf 1107963581578444814) (lf 16577880275) (lf 16577880275)) (node (lf 3539321) (lf 1126035154961088586) (lf 3539321) (lf 3539321)))) (node (node (node (lf 95117487743115) (lf 7526974227183351070744) (lf 95117487743115) (lf 95117487743115)) (node (lf 7010555477762724118670) (lf 9372026969911710318676) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 134705007206611) (lf 7748326140072920563720) (lf 134705007206611) (lf 134705007206611)) (node (lf 139105067245757) (lf 747682205505208346) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 5704491013) (lf 9371765730346996776988) (lf 5704491013) (lf 5704491013)) (node (lf 12416639145) (lf 1157562552583929868) (lf 12416639145) (lf 12416639145)) (node (lf 1126021967331868826) (lf 76970780180492) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3277079) (lf 9076689887159191650340) (lf 3277079) (lf 3277079))) (node (node (lf 52228882915343) (lf 9371873817837565493278) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325151) (lf 1107974029354909722) (lf 17114325151) (lf 17114325151)) (node (lf 2023655) (lf 6051225688587089690638) (lf 2023655) (lf 2023655)) (node (lf 3260747) (lf 1125993373518872618) (lf 3260747) (lf 3260747))) (node (node (lf 11342766217) (lf 9372062977818008420398) (lf 11342766217) (lf 11342766217)) (node (lf 1679437) (lf 1126008769299300422) (lf 1679437) (lf 1679437)) (node (lf 1135043461982863572) (lf 747687700647411734) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 3539327) (lf 1126034055449444462) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 1204359) (lf 7600743184681767469072) (lf 1204359) (lf 1204359)) (node (lf 11342749833) (lf 8043744285419708792884) (lf 11342749833) (lf 11342749833)) (node (lf 12249124504285802504204) (lf 10805428298) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 2023543) (lf 90167201529878) (lf 2023543) (lf 2023543))) (node (node (lf 95118293082253) (lf 7600770210677578252312) (lf 95118293082253) (lf 95118293082253)) (node (lf 855780147877691534) (lf 9150666042126304673878) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1761367) (lf 9224065665972369047560) (lf 1761367) (lf 1761367)) (node (lf 1153060609204125884) (lf 9076545766473557393434) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 30238650343447) (lf 8043618171436002656284) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622837) (lf 738678859104550926) (lf 16711622837) (lf 16711622837)) (node (lf 6241820701) (lf 1107962482066112524) (lf 6241820701) (lf 6241820701)) (node (lf 3490073) (lf 1098968476817113124) (lf 3490073) (lf 3490073))) (node (node (lf 86441664369572614550798358) (lf 9298140884738121613342) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 499761) (lf 1157516374705487908) (lf 499761) (lf 499761)) (node (lf 15503777959) (lf 9002704740385986658318) (lf 15503777959) (lf 15503777959)) (node (lf 3490125) (lf 9224317886243199926314) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1122313) (lf 7526983229984559317008) (lf 1122313) (lf 1122313)) (node (lf 1053944579064430763) (lf 9372026953419035902006) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 122059751022734) (lf 141303619682412) (lf 122059751022734) (lf 122059751022734)) (node (lf 9372063017957968232630) (lf 945849385739436054) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1216014783430770703) (lf 9298077831044803428376) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11879653521) (lf 725157614459142152) (lf 11879653521) (lf 11879653521)) (node (lf 1108004270019068102) (lf 9002758780282980319240) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1056893) (lf 9224263834251578359834) (lf 1056893) (lf 1056893))) (node (node (lf 118757994471560) (lf 8043744272225569259548) (lf 118757994471560) (lf 118757994471560)) (node (lf 16845889723) (lf 1157560353694859278) (lf 16845889723) (lf 16845889723)) (node (lf 6376087583) (lf 9002749775282748817420) (lf 6376087583) (lf 6376087583)) (node (lf 3211559) (lf 9224471005331995918372) (lf 3211559) (lf 3211559))) (node (node (lf 1319065) (lf 9297942734051098345516) (lf 1319065) (lf 1319065)) (node (lf 9445588753034933305504) (lf 1157562554194542628) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 7584194605) (lf 747675610851360782) (lf 7584194605) (lf 7584194605)) (node (lf 3244397) (lf 9002956972751445442630) (lf 3244397) (lf 3244397)))) (node (node (node (lf 110512261111943) (lf 8043564121643404345360) (lf 110512261111943) (lf 110512261111943)) (node (lf 103915460059301) (lf 9298140900131284402234) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448465) (lf 6124949611188743929864) (lf 14027448465) (lf 14027448465)) (node (lf 69827377979451) (lf 137447141359638) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 7600842271574581174406) (lf 7379409283991684235292) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11363716799950966136868) (lf 141296371875848) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14564368537) (lf 74774039052296) (lf 14564368537) (lf 14564368537)) (node (lf 3350935) (lf 1107970178648227866) (lf 3350935) (lf 3350935))) (node (node (lf 120407060603019) (lf 6715398556030482104350) (lf 120407060603019) (lf 120407060603019)) (node (lf 12685107381) (lf 7248027670) (lf 12685107381) (lf 12685107381)) (node (lf 778321) (lf 891789696999931916) (lf 778321) (lf 778321)) (node (lf 3391797) (lf 1098969576328740902) (lf 3391797) (lf 3391797))) (node (node (lf 1324087980348211239) (lf 9372080991117006307372) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 113812943986823) (lf 1157562554328760358) (lf 113812943986823) (lf 113812943986823)) (node (lf 13503584177088541343790) (lf 78072708153358) (lf 13503584177088541343790) (lf 13503584177088541343790)) (node (lf 3211639) (lf 1108000964973576266) (lf 3211639) (lf 3211639)))) (node (node (node (lf 1155085) (lf 8855364976076177129488) (lf 1155085) (lf 1155085)) (node (lf 34637770743823) (lf 9298122896727891165262) (lf 34637770743823) (lf 34637770743823)) (node (lf 120410819158163) (lf 747672307484508168) (lf 120410819158163) (lf 120410819158163)) (node (lf 9372081034555501002938) (lf 6272631660065350516762) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 7674638256168252850312) (lf 9371720694350722990108) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16577388711) (lf 891801246301208588) (lf 16577388711) (lf 16577388711)) (node (lf 121510733439131) (lf 9224470989938833129480) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293455) (lf 7748398213060121411620) (lf 3293455) (lf 3293455))) (node (node (lf 85837127663781805736280076) (lf 8043618172535514284062) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523341871) (lf 1157533966220705818) (lf 8523341871) (lf 8523341871)) (node (lf 1777825) (lf 76973196804108) (lf 1777825) (lf 1777825)) (node (lf 3211591) (lf 7748524317148222898218) (lf 3211591) (lf 3211591))) (node (node (lf 31338833174565) (lf 8855364992568851546158) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490512009) (lf 141300532330566) (lf 13490512009) (lf 13490512009)) (node (lf 2007157) (lf 738675003700232214) (lf 2007157) (lf 2007157)) (node (lf 3309947) (lf 1098993765584846930) (lf 3309947) (lf 3309947))))) (node (node (node (node (lf 73733) (lf 6346382602065745772560) (lf 73733) (lf 73733)) (node (lf 1342104577880981547) (lf 8043618185729653817398) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1695823) (lf 135250735710282) (lf 1695823) (lf 1695823)) (node (lf 69826975031351) (lf 1125990074983677974) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 918820095555379338) (lf 7895981166252251250712) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3288702993) (lf 9372026973210245202010) (lf 3288702993) (lf 3288702993)) (node (lf 65426781003847) (lf 738665110645800968) (lf 65426781003847) (lf 65426781003847)) (node (lf 69826975227999) (lf 7748398207562563272730) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1252030385236410391) (lf 9371783744745506291740) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1531963) (lf 1157518572252381198) (lf 1531963) (lf 1531963)) (node (lf 14832853205) (lf 7748326142271943819276) (lf 14832853205) (lf 14832853205)) (node (lf 3326235) (lf 945846089083928612) (lf 3326235) (lf 3326235))) (node (node (lf 122606218076303) (lf 9372080983420424912926) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564849) (lf 90170758610980) (lf 1564849) (lf 1564849)) (node (lf 16712081577) (lf 7305649321597894688782) (lf 16712081577) (lf 16712081577)) (node (lf 3293523) (lf 1125993373519151146) (lf 3293523) (lf 3293523)))) (node (node (node (lf 40133852209157) (lf 9297870661063897497616) (lf 40133852209157) (lf 40133852209157)) (node (lf 1417261) (lf 8043699252721969889338) (lf 1417261) (lf 1417261)) (node (lf 5436465225) (lf 141304022384748) (lf 5436465225) (lf 5436465225)) (node (lf 2039929) (lf 108856617779222) (lf 2039929) (lf 2039929))) (node (node (lf 113809185431687) (lf 9298086838244058185752) (lf 113809185431687) (lf 113809185431687)) (node (lf 12282405011) (lf 725164211529007112) (lf 12282405011) (lf 12282405011)) (node (lf 5973401625) (lf 7748398197666958622728) (lf 5973401625) (lf 5973401625)) (node (lf 2105597) (lf 1098962979258974234) (lf 2105597) (lf 2105597))) (node (node (lf 1269787) (lf 9371927859933582409756) (lf 1269787) (lf 1269787)) (node (lf 16845856923) (lf 90170758299670) (lf 16845856923) (lf 16845856923)) (node (lf 8523603999) (lf 7748380185467472363532) (lf 8523603999) (lf 8523603999)) (node (lf 3326247) (lf 765703203366191142) (lf 3326247) (lf 3326247))) (node (node (lf 3020234789) (lf 8043618180232095678508) (lf 3020234789) (lf 3020234789)) (node (lf 1671368) (lf 1157533967026012198) (lf 1671368) (lf 1671368)) (node (lf 8389501005) (lf 765690006944956430) (lf 8389501005) (lf 8389501005)) (node (lf 3244399) (lf 1098987168515063878) (lf 3244399) (lf 3244399)))) (node (node (node (lf 756688309946753158) (lf 9371765723749927010320) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 103915460010125) (lf 9372081006510169096264) (lf 103915460010125) (lf 103915460010125)) (node (lf 16174948553) (lf 630578721870413832) (lf 16174948553) (lf 16174948553)) (node (lf 1702428837122097210) (lf 1108000964973576214) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 26939175837705) (lf 7895918118056491204636) (lf 26939175837705) (lf 26939175837705)) (node (lf 16443220149) (lf 1125988426656464904) (lf 16443220149) (lf 16443220149)) (node (lf 1794139) (lf 1125974681821200392) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 9224480007033692536858) (lf 3514795) (lf 3514795))) (node (node (lf 6862900449933387776138) (lf 8855220868584682405918) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12685058205) (lf 17247879190) (lf 12685058205) (lf 12685058205)) (node (lf 106390194915959185433296928) (lf 9002902897670079692812) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391803) (lf 945847188595556390) (lf 3391803) (lf 3391803))) (node (node (lf 100617059377319) (lf 9150404811357684154414) (lf 100617059377319) (lf 100617059377319)) (node (lf 963883583378350214) (lf 141298653282346) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 13577380161132188794928) (lf 945833994321805326) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3342711) (lf 135247849947210) (lf 3342711) (lf 3342711)))) (node (node (node (lf 42333143965709) (lf 9371927853336512643088) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318524510375) (lf 9298140911126400680014) (lf 97318524510375) (lf 97318524510375)) (node (lf 1089990970819895442) (lf 1098953083653898248) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 2072701) (lf 738675008532152346) (lf 2072701) (lf 2072701))) (node (node (lf 1728659) (lf 8855220867485170778140) (lf 1728659) (lf 1728659)) (node (lf 8120639543) (lf 945844441829752844) (lf 8120639543) (lf 8120639543)) (node (lf 138003676356763) (lf 7748272099076415275020) (lf 138003676356763) (lf 138003676356763)) (node (lf 3457297) (lf 9076563786369625047076) (lf 3457297) (lf 3457297))) (node (node (lf 990895282853224602) (lf 9371783745845017919518) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819325087) (lf 1157540563290570778) (lf 12819325087) (lf 12819325087)) (node (lf 1925351) (lf 1125976880844750860) (lf 1925351) (lf 1925351)) (node (lf 3342663) (lf 9076689890457726533674) (lf 3342663) (lf 3342663))) (node (node (lf 97318121824421) (lf 8043744282121173909550) (lf 97318121824421) (lf 97318121824421)) (node (lf 1646729) (lf 141300532609094) (lf 1646729) (lf 1646729)) (node (lf 68727329169461) (lf 84667361607702) (lf 68727329169461) (lf 68727329169461)) (node (lf 3416479) (lf 9224480037820018114642) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 303109) (lf 7526974222785304559632) (lf 303109) (lf 303109)) (node (lf 102816082665643) (lf 7896134305132256542774) (lf 102816082665643) (lf 102816082665643)) (node (lf 43435743043599) (lf 141301337915474) (lf 43435743043599) (lf 43435743043599)) (node (lf 140204444672183) (lf 945847186716147734) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1171471) (lf 7600842268271616311320) (lf 1171471) (lf 1171471)) (node (lf 7583703057) (lf 9372081032898448162936) (lf 7583703057) (lf 7583703057)) (node (lf 119311441748167) (lf 9002749773083725561864) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204578889919) (lf 9076563780872066908186) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1677910025) (lf 8043699236229295472668) (lf 1677910025) (lf 1677910025)) (node (lf 11585104751533025091610) (lf 141296774234126) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14832804045) (lf 9224065668171392303116) (lf 14832804045) (lf 14832804045)) (node (lf 3490077) (lf 90167336337444) (lf 3490077) (lf 3490077))) (node (node (lf 999903581619609742) (lf 8043618178033072422952) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1548449) (lf 141298250907684) (lf 1548449) (lf 1548449)) (node (lf 136355549855912) (lf 738668411596603406) (lf 136355549855912) (lf 136355549855912)) (node (lf 3375457) (lf 945864778902487110) (lf 3375457) (lf 3375457)))) (node (node (node (lf 40134926016521) (lf 7527046280379342618640) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926403964941) (lf 9298086856935755857978) (lf 59926403964941) (lf 59926403964941)) (node (lf 7583965261) (lf 141303753916526) (lf 7583965261) (lf 7583965261)) (node (lf 13872528070710125068344) (lf 1098987168514752534) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 96217938911367) (lf 9372026936926361485336) (lf 96217938911367) (lf 96217938911367)) (node (lf 12550856851) (lf 765700456466169864) (lf 12550856851) (lf 12550856851)) (node (lf 5973286937) (lf 9076563770976462258184) (lf 5973286937) (lf 5973286937)) (node (lf 3195139) (lf 9002956948562189631514) (lf 3195139) (lf 3195139))) (node (node (lf 50031738740763) (lf 8043537107742221467678) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124077) (lf 93469293232150) (lf 4094124077) (lf 4094124077)) (node (lf 14967070879) (lf 9224119711366920847372) (lf 14967070879) (lf 14967070879)) (node (lf 3162411) (lf 7748524314949199642662) (lf 3162411) (lf 3162411))) (node (node (lf 10773132750418941878276) (lf 9371864818334892130348) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 47834058006599) (lf 1157540564095877158) (lf 47834058006599) (lf 47834058006599)) (node (lf 69826572574799) (lf 891790796511559694) (lf 69826572574799) (lf 69826572574799)) (node (lf 3342703) (lf 1107994367904038982) (lf 3342703) (lf 3342703)))) (node (node (node (lf 900812294652559497) (lf 8043618164838932889616) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 846773498580123788) (lf 8855419052257054507084) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 50033618231379) (lf 6051171642093026263048) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204713140443) (lf 135247849947158) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 82209907429036952849072140) (lf 9297870667660967264284) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1499191) (lf 141296639590412) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 9076743914961557405704) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211529) (lf 7748380198661611896868) (lf 3211529) (lf 3211529))) (node (node (lf 8043618171440365453450) (lf 7896026205547059920926) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4228341815) (lf 141303753916438) (lf 4228341815) (lf 4228341815)) (node (lf 2105567) (lf 1098955282677579788) (lf 2105567) (lf 2105567)) (node (lf 3375425) (lf 91266847965222) (lf 3375425) (lf 3375425))) (node (node (lf 100617059360903) (lf 8043618181331607306286) (lf 100617059360903) (lf 100617059360903)) (node (lf 1646665) (lf 93469293789226) (lf 1646665) (lf 1646665)) (node (lf 16443662547) (lf 9224317870850037137422) (lf 16443662547) (lf 16443662547)) (node (lf 3449251) (lf 137447141654602) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9887797112474236461060) (lf 6346382606463792283672) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 96218744414351) (lf 9372062995410194464846) (lf 96218744414351) (lf 96218744414351)) (node (lf 7852433491) (lf 6272586614173472079880) (lf 7852433491) (lf 7852433491)) (node (lf 114852675792889672658288700) (lf 9224110711864247484442) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5704458245) (lf 6863008536317934354460) (lf 5704458245) (lf 5704458245)) (node (lf 8120639529) (lf 141296640311308) (lf 8120639529) (lf 8120639529)) (node (lf 9224371956933029675162) (lf 747674506507763724) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277077) (lf 891802893421166628) (lf 3277077) (lf 3277077))) (node (node (lf 17044242358287) (lf 8043708244528061857822) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325175) (lf 141297579835418) (lf 17114325175) (lf 17114325175)) (node (lf 958573) (lf 78072573509646) (lf 958573) (lf 958573)) (node (lf 3162443) (lf 93465870942250) (lf 3162443) (lf 3162443))) (node (node (lf 97318121824393) (lf 9371927869829187059758) (lf 97318121824393) (lf 97318121824393)) (node (lf 181424653697099) (lf 1157559257941311558) (lf 181424653697099) (lf 181424653697099)) (node (lf 139104933028021) (lf 1098962979258581014) (lf 139104933028021) (lf 139104933028021)) (node (lf 3359103) (lf 1126034055449444460) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 11208351879) (lf 9297861653864642740240) (lf 11208351879) (lf 11208351879)) (node (lf 102816082649227) (lf 8855401025763917086774) (lf 102816082649227) (lf 102816082649227)) (node (lf 122609439662223) (lf 1157560358258262098) (lf 122609439662223) (lf 122609439662223)) (node (lf 140204310323383) (lf 1107976775717404694) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 43433863667727) (lf 7600896311467144855576) (lf 43433863667727) (lf 43433863667727)) (node (lf 16174686383) (lf 17247879201) (lf 16174686383) (lf 16174686383)) (node (lf 135804653068487) (lf 747672309900558344) (lf 135804653068487) (lf 135804653068487)) (node (lf 1153061709118423230) (lf 891797395863027738) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 48929945346057) (lf 8043708243428550230044) (lf 48929945346057) (lf 48929945346057)) (node (lf 16845873339) (lf 88520216395790) (lf 16845873339) (lf 16845873339)) (node (lf 14832738461) (lf 738667309669056524) (lf 14832738461) (lf 14832738461)) (node (lf 3490079) (lf 1098968476817408036) (lf 3490079) (lf 3490079))) (node (node (lf 270361) (lf 9372080988917983051816) (lf 270361) (lf 270361)) (node (lf 2105529) (lf 1157559255659610148) (lf 2105529) (lf 2105529)) (node (lf 16846250155) (lf 7305658328797149446158) (lf 16846250155) (lf 16846250155)) (node (lf 3490145) (lf 1107994367903744070) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9740205152083120300036) (lf 9371720687753653223440) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 59927477723149) (lf 9298122885732774887482) (lf 59927477723149) (lf 59927477723149)) (node (lf 7583965201) (lf 1126035157578367094) (lf 7583965201) (lf 7583965201)) (node (lf 16712114361) (lf 7248363542) (lf 16712114361) (lf 16712114361))) (node (node (lf 6420178585566483398790) (lf 6420178592157042720796) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 133053390684306) (lf 945844441561317384) (lf 133053390684306) (lf 133053390684306)) (node (lf 16711885015) (lf 891787500392595464) (lf 16711885015) (lf 16711885015)) (node (lf 3260675) (lf 1098962979259252762) (lf 3260675) (lf 3260675))) (node (node (lf 1270064576834289691) (lf 8043555122140730982430) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8389107765) (lf 10805133334) (lf 8389107765) (lf 8389107765)) (node (lf 17114587343) (lf 765688909715030028) (lf 17114587343) (lf 17114587343)) (node (lf 3309867) (lf 9076689888258703278118) (lf 3309867) (lf 3309867))) (node (node (lf 12080971941) (lf 8855401020266358947884) (lf 12080971941) (lf 12080971941)) (node (lf 179226167279687) (lf 1098969579348983846) (lf 179226167279687) (lf 179226167279687)) (node (lf 1648386740367253582) (lf 9002902898769591320590) (lf 1648386740367253582) (lf 1648386740367253582)) (node (lf 3457393) (lf 9224480031222948347974) (lf 3457393) (lf 3457393)))) (node (node (node (lf 10403045515) (lf 8043699229632225706000) (lf 10403045515) (lf 10403045515)) (node (lf 26941189349415) (lf 9372081008709192351820) (lf 26941189349415) (lf 26941189349415)) (node (lf 185823505580115) (lf 639585921125171208) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204578660539) (lf 137447141654550) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 97316511015053) (lf 7527046286976412385308) (lf 97316511015053) (lf 97316511015053)) (node (lf 16577405111) (lf 747686058225090572) (lf 16577405111) (lf 16577405111)) (node (lf 67626072629275) (lf 1107960283043561480) (lf 67626072629275) (lf 67626072629275)) (node (lf 3244301) (lf 9076545771971115532324) (lf 3244301) (lf 3244301))) (node (node (lf 4093878299) (lf 7527109338470707314718) (lf 4093878299) (lf 4093878299)) (node (lf 4228309039) (lf 1157516374034399258) (lf 4228309039) (lf 4228309039)) (node (lf 2105565) (lf 945832894944395276) (lf 2105565) (lf 2105565)) (node (lf 3506497) (lf 1098969576329035814) (lf 3506497) (lf 3506497))) (node (node (lf 1035923583082487942) (lf 7600977388355065577518) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1646791) (lf 1157560355573907498) (lf 1646791) (lf 1646791)) (node (lf 2023667) (lf 1125977980356362254) (lf 2023667) (lf 2023667)) (node (lf 3187075) (lf 115456103776338) (lf 3187075) (lf 3187075)))) (node (node (node (lf 112709673787531) (lf 7600761203478323494936) (lf 112709673787531) (lf 112709673787531)) (node (lf 855780697969082534) (lf 9372081013107238862932) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 16443416787) (lf 693629116653715464) (lf 16443416787) (lf 16443416787)) (node (lf 1153060609606975708) (lf 7748380193164053757978) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1243022086335823876) (lf 7379535384781250838556) (lf 1243022086335823876) (lf 1243022086335823876)) (node (lf 12416639129) (lf 88520215674894) (lf 12416639129) (lf 12416639129)) (node (lf 6241869909) (lf 945832893064855564) (lf 6241869909) (lf 6241869909)) (node (lf 3293463) (lf 9224263839749136498724) (lf 3293463) (lf 3293463))) (node (node (lf 52231030431771) (lf 8043735266125826129950) (lf 52231030431771) (lf 52231030431771)) (node (lf 9371806279240076607646) (lf 1157560354500165658) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1892551) (lf 7305604285601620901902) (lf 1892551) (lf 1892551)) (node (lf 3293515) (lf 945849387484594218) (lf 3293515) (lf 3293515))) (node (node (lf 97318121808009) (lf 9372080992216517935150) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928820162635) (lf 1157562556476244038) (lf 59928820162635) (lf 59928820162635)) (node (lf 1135043461982863540) (lf 765702099425329174) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 5756068777307456864272) (lf 1126035154961088622) (lf 5756068777307456864272) (lf 5756068777307456864272)))))) (node (node (node (node (node (lf 1204363) (lf 7895891089861657165840) (lf 1204363) (lf 1204363)) (node (lf 6789194545579406164104) (lf 9371909858729212428340) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027432077) (lf 17247879242) (lf 14027432077) (lf 14027432077)) (node (lf 69827109511255) (lf 90167335747606) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 112711552868493) (lf 7895918115857467949080) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719405) (lf 9372026971011221946454) (lf 3288719405) (lf 3288719405)) (node (lf 48934106587207) (lf 6125057697579801018376) (lf 48934106587207) (lf 48934106587207)) (node (lf 2089087) (lf 9224119719063502241818) (lf 2089087) (lf 2089087))) (node (node (lf 47830836387863) (lf 8855274910680699322396) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416524441) (lf 747686058359308302) (lf 12416524441) (lf 12416524441)) (node (lf 8389369933) (lf 1125976880844029964) (lf 8389369933) (lf 8389369933)) (node (lf 3244315) (lf 1107975676206071844) (lf 3244315) (lf 3244315))) (node (node (lf 86441664369572614550798350) (lf 9371927861033094037534) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 96718788214909369626001440) (lf 1157518573728776228) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16711999689) (lf 9224065669270903930894) (lf 16711999689) (lf 16711999689)) (node (lf 3195219) (lf 93465871220778) (lf 3195219) (lf 3195219)))) (node (node (node (lf 22541129293829) (lf 7600770206279531741200) (lf 22541129293829) (lf 22541129293829)) (node (lf 1053937981860438154) (lf 9372062982216054931510) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 999913480378695822) (lf 141303753916524) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 9150697582724241866934) (lf 93465736462358) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 113809185431691) (lf 9371864807339775852568) (lf 113809185431691) (lf 113809185431691)) (node (lf 16174686377) (lf 1157503178686709768) (lf 16174686377) (lf 16174686377)) (node (lf 1108007568621101254) (lf 9224119709167897591816) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1056889) (lf 945840589646675994) (lf 1056889) (lf 1056889))) (node (node (lf 118759605141657) (lf 8855419025868775440412) (lf 118759605141657) (lf 118759605141657)) (node (lf 138001528610987) (lf 1125988427059118094) (lf 138001528610987) (lf 138001528610987)) (node (lf 8523604055) (lf 9076536751577721241612) (lf 8523604055) (lf 8523604055)) (node (lf 3227943) (lf 9224480012531250675748) (lf 3227943) (lf 3227943))) (node (node (lf 1319057) (lf 9371729710346070769708) (lf 1319057) (lf 1319057)) (node (lf 14295867593) (lf 765703206922960934) (lf 14295867593) (lf 14295867593)) (node (lf 68727060930637) (lf 9002758783581515202574) (lf 68727060930637) (lf 68727060930637)) (node (lf 3309933) (lf 9076743949046417866822) (lf 3309933) (lf 3309933)))) (node (node (node (lf 110511187435657) (lf 8855220860888101011472) (lf 110511187435657) (lf 110511187435657)) (node (lf 95119232770189) (lf 9371927876426256826426) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027432137) (lf 6272523563778688778248) (lf 14027432137) (lf 14027432137)) (node (lf 68727731871803) (lf 115455969345558) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 7600842271574514024582) (lf 7526983236581629083676) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12416622757) (lf 1157559253780561928) (lf 12416622757) (lf 12416622757)) (node (lf 16711885001) (lf 74774173270024) (lf 16711885001) (lf 16711885001)) (node (lf 3416479) (lf 1125984577426145306) (lf 3416479) (lf 3416479))) (node (node (lf 120409073885339) (lf 6862972508620426952734) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107373) (lf 10805411862) (lf 12685107373) (lf 12685107373)) (node (lf 761945) (lf 7748524300655548481548) (lf 761945) (lf 761945)) (node (lf 3359031) (lf 1107976775717699622) (lf 3359031) (lf 3359031))) (node (node (lf 161631296618535) (lf 7600878309163263246382) (lf 161631296618535) (lf 161631296618535)) (node (lf 118210990497927) (lf 891806195512819754) (lf 118210990497927) (lf 118210990497927)) (node (lf 1648386740299874350) (lf 1098956382189207566) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3252619) (lf 1126015363751493706) (lf 3252619) (lf 3252619)))) (node (node (node (lf 15944059559941) (lf 9371873810140984098832) (lf 15944059559941) (lf 15944059559941)) (node (lf 61026049810447) (lf 9371909873022863589454) (lf 61026049810447) (lf 61026049810447)) (node (lf 1089990970954121427) (lf 765686706262425608) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 9372081034554964132026) (lf 7305649328194964455450) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 7674638256168252833928) (lf 6862972507520915324956) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802505322663) (lf 1157533965281181708) (lf 135802505322663) (lf 135802505322663)) (node (lf 138003542139035) (lf 9224479997138087886856) (lf 138003542139035) (lf 138003542139035)) (node (lf 3375377) (lf 765702103854563364) (lf 3375377) (lf 3375377))) (node (node (lf 103914386186381) (lf 8855274911780210950174) (lf 103914386186381) (lf 103914386186381)) (node (lf 8523341855) (lf 88521021407258) (lf 8523341855) (lf 8523341855)) (node (lf 2105553) (lf 1098955282677858316) (lf 2105553) (lf 2105553)) (node (lf 3227975) (lf 891806191956049962) (lf 3227975) (lf 3227975))) (node (node (lf 22542605918217) (lf 9150512897748741242926) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712329) (lf 945864784204152902) (lf 1712329) (lf 1712329)) (node (lf 8389599349) (lf 747682203089190934) (lf 8389599349) (lf 8389599349)) (node (lf 3342715) (lf 1108000964973805650) (lf 3342715) (lf 3342715))))) (node (node (node (node (lf 2483101701) (lf 6420169578360718196752) (lf 2483101701) (lf 2483101701)) (node (lf 163830319906859) (lf 9371846809433940754486) (lf 163830319906859) (lf 163830319906859)) (node (lf 44535523139655) (lf 141303753916490) (lf 44535523139655) (lf 44535523139655)) (node (lf 1684412239320891446) (lf 765703198936973334) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 918828891648401546) (lf 8043555118842196099096) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7583703085) (lf 9372063002007264231514) (lf 7583703085) (lf 7583703085)) (node (lf 47834326425623) (lf 7748371176069194350600) (lf 47834326425623) (lf 47834326425623)) (node (lf 115457138711704186634616894) (lf 765696606296424474) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1252047977422454807) (lf 8043681221830785957916) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 67624059232299) (lf 891801246435426318) (lf 67624059232299) (lf 67624059232299)) (node (lf 14832853197) (lf 693631315676971020) (lf 14832853197) (lf 14832853197)) (node (lf 3375389) (lf 9002956954059747770404) (lf 3375389) (lf 3375389))) (node (node (lf 855771900802187406) (lf 7600842277067709333544) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1564833) (lf 141298250629156) (lf 1564833) (lf 1564833)) (node (lf 16174882985) (lf 738668409180684302) (lf 16174882985) (lf 16174882985)) (node (lf 3342675) (lf 1107978974741250090) (lf 3342675) (lf 3342675)))) (node (node (node (lf 40134925950981) (lf 9371657637358869921808) (lf 40134925950981) (lf 40134925950981)) (node (lf 33538124898341) (lf 9298077849736501100602) (lf 33538124898341) (lf 33538124898341)) (node (lf 7583965263) (lf 134151224066158) (lf 7583965263) (lf 7583965263)) (node (lf 13872528070710259515448) (lf 945864778902454294) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 113811198713999) (lf 9371873814539030609944) (lf 113811198713999) (lf 113811198713999)) (node (lf 16308953269) (lf 738678858701897736) (lf 16308953269) (lf 16308953269)) (node (lf 8120901717) (lf 765686710691774472) (lf 8120901717) (lf 8120901717)) (node (lf 2105593) (lf 1107970178647932954) (lf 2105593) (lf 2105593))) (node (node (lf 32437673631771) (lf 9372026939125384740892) (lf 32437673631771) (lf 32437673631771)) (node (lf 138001260044443) (lf 141298250317846) (lf 138001260044443) (lf 138001260044443)) (node (lf 14967070935) (lf 747674511205515276) (lf 14967070935) (lf 14967070935)) (node (lf 3408169) (lf 765703203500408870) (lf 3408169) (lf 3408169))) (node (node (lf 3557105701) (lf 7600977387255553949740) (lf 3557105701) (lf 3557105701)) (node (lf 1736904) (lf 91270270238758) (lf 1736904) (lf 1736904)) (node (lf 7315497005) (lf 7748398200965493506062) (lf 7315497005) (lf 7315497005)) (node (lf 3260783) (lf 1107994367904022598) (lf 3260783) (lf 3260783)))) (node (node (node (lf 900803498022609030) (lf 7527109330774125920272) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 6936768500368374268044) (lf 8043708269816829296716) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027399313) (lf 630578722004631560) (lf 14027399313) (lf 14027399313)) (node (lf 1702429936633724986) (lf 1126015363751493654) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 44531361882121) (lf 8043492070646436053020) (lf 44531361882121) (lf 44531361882121)) (node (lf 16443154597) (lf 725157614727577612) (lf 16443154597) (lf 16443154597)) (node (lf 51133398278219) (lf 945830695786921992) (lf 51133398278219) (lf 51133398278219)) (node (lf 3547567) (lf 6272640672762163413028) (lf 3547567) (lf 3547567))) (node (node (lf 8043492070650799079562) (lf 9297942726354516951070) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16980091061) (lf 134151224066070) (lf 16980091061) (lf 16980091061)) (node (lf 1827037) (lf 9076689873965052117004) (lf 1827037) (lf 1827037)) (node (lf 3473723) (lf 9002956955159259398182) (lf 3473723) (lf 3473723))) (node (node (lf 96218610196615) (lf 9371765740242601426990) (lf 96218610196615) (lf 96218610196615)) (node (lf 1035941177416278150) (lf 945849391041364010) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 140753663295664) (lf 945833994456023054) (lf 140753663295664) (lf 140753663295664)) (node (lf 3375481) (lf 137447141638218) (lf 3375481) (lf 3375481)))) (node (node (node (lf 42334217707533) (lf 9372026932528314974224) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318524510351) (lf 9371927887421373104206) (lf 97318524510351) (lf 97318524510351)) (node (lf 1089990970954113170) (lf 1107960283042856968) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 68727732084845) (lf 738675008666370074) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1946361861) (lf 9371729701549977747484) (lf 1946361861) (lf 1946361861)) (node (lf 3825639449) (lf 1157540562351046668) (lf 3825639449) (lf 3825639449)) (node (lf 138003407855771) (lf 639588120148426764) (lf 138003407855771) (lf 138003407855771)) (node (lf 3490065) (lf 9224137738959569895460) (lf 3490065) (lf 3490065))) (node (node (lf 8117414157133615939724) (lf 8043681222930297585694) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17114325179) (lf 88521021685786) (lf 17114325179) (lf 17114325179)) (node (lf 1990887) (lf 9224470992137856385036) (lf 1990887) (lf 1990887)) (node (lf 3424585) (lf 9224263843047671382058) (lf 3424585) (lf 3424585))) (node (node (lf 101716168335525) (lf 8855401021365870575662) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027399305) (lf 108862456578118) (lf 14027399305) (lf 14027399305)) (node (lf 136905641320629) (lf 945840589646282774) (lf 136905641320629) (lf 136905641320629)) (node (lf 3473789) (lf 134148204118124) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 9597689991) (lf 7600761199080276983824) (lf 9597689991) (lf 9597689991)) (node (lf 96218878664843) (lf 9150512902146787754038) (lf 96218878664843) (lf 96218878664843)) (node (lf 61028197556239) (lf 115459526344786) (lf 61028197556239) (lf 61028197556239)) (node (lf 136905775308983) (lf 91266713174038) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 25840603766799) (lf 8043591147639215128600) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879702701) (lf 88520082333708) (lf 11879702701) (lf 11879702701)) (node (lf 122609976631495) (lf 9076536749378697986056) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153061709118619870) (lf 9224137733462011756570) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 3825410071) (lf 9298077833243826683932) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550600218) (lf 945844441963970574) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353237) (lf 6125057699778824273932) (lf 16980353237) (lf 16980353237)) (node (lf 3359007) (lf 1098968476817391652) (lf 3359007) (lf 3359007))) (node (node (lf 1318945) (lf 9371864816135868874792) (lf 1318945) (lf 1318945)) (node (lf 2105533) (lf 90167335747617) (lf 2105533) (lf 2105533)) (node (lf 131956832010408) (lf 9002749776382260445198) (lf 131956832010408) (lf 131956832010408)) (node (lf 3408225) (lf 108858899513414) (lf 3408225) (lf 3408225)))) (node (node (node (lf 40134926082057) (lf 7600833256674315042832) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941055082509) (lf 9371873833230728282170) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436448785) (lf 141304022384750) (lf 5436448785) (lf 5436448785)) (node (lf 16712130805) (lf 1107994367903711254) (lf 16712130805) (lf 16712130805))) (node (node (lf 113810124955783) (lf 9372080980121890029592) (lf 113810124955783) (lf 113810124955783)) (node (lf 102266796671122) (lf 891801246032773128) (lf 102266796671122) (lf 102266796671122)) (node (lf 8120901657) (lf 891787497976676360) (lf 8120901657) (lf 8120901657)) (node (lf 3219847) (lf 9076743924857162055706) (lf 3219847) (lf 3219847))) (node (node (lf 1270046982769180699) (lf 6862963501421172195358) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4094124061) (lf 141298653020182) (lf 4094124061) (lf 4094124061)) (node (lf 14967038159) (lf 7305676342096147333132) (lf 14967038159) (lf 14967038159)) (node (lf 3195179) (lf 891803992932794406) (lf 3195179) (lf 3195179))) (node (node (lf 99517413531813) (lf 8043708252224643252268) (lf 99517413531813) (lf 99517413531813)) (node (lf 1468220762757857351) (lf 141298385125414) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 69826572574767) (lf 7748524301755060109326) (lf 69826572574767) (lf 69826572574767)) (node (lf 3375473) (lf 1126008766681956422) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9597722763) (lf 9297996761853464100880) (lf 9597722763) (lf 9597722763)) (node (lf 846771849111306380) (lf 9298140910026889052236) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1522266157846528083) (lf 6124958618387998687240) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139105067163867) (lf 137447141638166) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 82209907429036952849072136) (lf 9371657643955939688476) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 65424633159703) (lf 725164211797442572) (lf 65424633159703) (lf 65424633159703)) (node (lf 67626072694859) (lf 9224317867551502254088) (lf 67626072694859) (lf 67626072694859)) (node (lf 3293449) (lf 747687705345048612) (lf 3293449) (lf 3293449))) (node (node (lf 8043618172539877081226) (lf 8043600158137004769310) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4228341807) (lf 137449758998550) (lf 4228341807) (lf 4228341807)) (node (lf 1826977) (lf 1107962482066538508) (lf 1826977) (lf 1826977)) (node (lf 3408193) (lf 1098969576329019430) (lf 3408193) (lf 3408193))) (node (node (lf 127005875364007) (lf 8855274920576303972398) (lf 127005875364007) (lf 127005875364007)) (node (lf 1477229061658451976) (lf 141298653577258) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 2007283) (lf 78072708431886) (lf 2007283) (lf 2007283)) (node (lf 3473785) (lf 1108019656671526986) (lf 3473785) (lf 3473785)))) (node (node (node (lf 9887797121270329483268) (lf 6715317487938654404632) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 105015105904783) (lf 9372081009808703979598) (lf 105015105904783) (lf 105015105904783)) (node (lf 14564368595) (lf 7305604282303086018568) (lf 14564368595) (lf 14564368595)) (node (lf 114852675792889672121417788) (lf 6272640667264605274138) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5704687641) (lf 7896026204447548293148) (lf 5704687641) (lf 5704687641)) (node (lf 8120639513) (lf 1107974028415385612) (lf 8120639513) (lf 8120639513)) (node (lf 1126021967399051418) (lf 765688905285681164) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3293461) (lf 891802893555384356) (lf 3293461) (lf 3293461))) (node (node (lf 34636696870935) (lf 8855364983772758523934) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819226783) (lf 1098966830100152346) (lf 12819226783) (lf 12819226783)) (node (lf 892965) (lf 1098956382188781582) (lf 892965) (lf 892965)) (node (lf 3195211) (lf 1098971775351996458) (lf 3195211) (lf 3195211))) (node (node (lf 11879653543) (lf 9298239972726016966702) (lf 11879653543) (lf 11879653543)) (node (lf 181425459003467) (lf 1107994370789785670) (lf 181425459003467) (lf 181425459003467)) (node (lf 136905641074869) (lf 1107970178647539734) (lf 136905641074869) (lf 136905641074869)) (node (lf 3383707) (lf 1126035154961088620) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 13355835527) (lf 9371648630159615164432) (lf 13355835527) (lf 13355835527)) (node (lf 129205167055019) (lf 9150548930943806783542) (lf 129205167055019) (lf 129205167055019)) (node (lf 122059751022790) (lf 1126015366369067090) (lf 122059751022790) (lf 122059751022790)) (node (lf 140204310192311) (lf 1125991174495322134) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1215997190170869775) (lf 8043618169236979400728) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 11879686313) (lf 137449759055994) (lf 11879686313) (lf 11879686313)) (node (lf 9076798002144061571270) (lf 7748380183268449107976) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153061708849987774) (lf 891797395997245466) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 3825410057) (lf 8855364982673246896156) (lf 3825410057) (lf 3825410057)) (node (lf 103916399583387) (lf 141296774529038) (lf 103916399583387) (lf 103916399583387)) (node (lf 6376087639) (lf 7748371178268217606156) (lf 6376087639) (lf 6376087639)) (node (lf 3178789) (lf 1107975676206366756) (lf 3178789) (lf 3178789))) (node (node (lf 270353) (lf 7527055302971760164908) (lf 270353) (lf 270353)) (node (lf 1450145) (lf 1107975679092113444) (lf 1450145) (lf 1450145)) (node (lf 16779141290) (lf 747675608435441678) (lf 16779141290) (lf 16779141290)) (node (lf 3514795) (lf 1126008766681661510) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205152083657170948) (lf 6715398548333900709904) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 90673421238059478307602444) (lf 9371909862027747311674) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027448525) (lf 1157562559697469558) (lf 14027448525) (lf 14027448525)) (node (lf 9445854497302812229816) (lf 7382581270) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7600770206283894702214) (lf 6641539521041959993372) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 133053390700690) (lf 88519813726216) (lf 133053390700690) (lf 133053390700690)) (node (lf 14564384921) (lf 9002902895471056437256) (lf 14564384921) (lf 14564384921)) (node (lf 3293443) (lf 1107970178648211482) (lf 3293443) (lf 3293443))) (node (node (lf 102814874558611) (lf 8855211861385427648542) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094009373) (lf 17247584278) (lf 4094009373) (lf 4094009373)) (node (lf 14966972575) (lf 765688909849247756) (lf 14966972575) (lf 14966972575)) (node (lf 3326251) (lf 9224263840848648126502) (lf 3326251) (lf 3326251))) (node (node (lf 12081004709) (lf 9371909854331165917228) (lf 12081004709) (lf 12081004709)) (node (lf 179226167328839) (lf 1157559255793827878) (lf 179226167328839) (lf 179226167328839)) (node (lf 1648386740367253550) (lf 9224263827654508593166) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3482023) (lf 115455969345610) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11476787339) (lf 9298077826646756917264) (lf 11476787339) (lf 11476787339)) (node (lf 34637770743847) (lf 8043744299713359953998) (lf 34637770743847) (lf 34637770743847)) (node (lf 185823505596499) (lf 9002650693891923230728) (lf 185823505596499) (lf 185823505596499)) (node (lf 138004481663163) (lf 1108019656671526934) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 114908697059465) (lf 7600833263271384809500) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802102669479) (lf 1157516373094875148) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357961242) (lf 1125974681821478920) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326221) (lf 9224119724561060380708) (lf 3326221) (lf 3326221))) (node (node (lf 6241361947) (lf 7600896314765679738910) (lf 6241361947) (lf 6241361947)) (node (lf 4228309023) (lf 765700457674129434) (lf 4228309023) (lf 4228309023)) (node (lf 1810593) (lf 9002956940865608237068) (lf 1810593) (lf 1810593)) (node (lf 3522881) (lf 9224471006431507546150) (lf 3522881) (lf 3522881))) (node (node (lf 1035927981128999046) (lf 9371864819434403758126) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 13490512009) (lf 1125993376136511530) (lf 13490512009) (lf 13490512009)) (node (lf 16846315731) (lf 1098956382189502478) (lf 16846315731) (lf 16846315731)) (node (lf 3219847) (lf 1098993765584830546) (lf 3219847) (lf 3219847)))) (node (node (node (lf 95118293049483) (lf 7895909108658213191704) (lf 95118293049483) (lf 95118293049483)) (node (lf 792729753094504590) (lf 8855419057754612645974) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 16443449557) (lf 693629116787933192) (lf 16443449557) (lf 16443449557)) (node (lf 1153060609606975676) (lf 747682207786909722) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1243039678521868292) (lf 7527109337371195686940) (lf 1243039678521868292) (lf 1243039678521868292)) (node (lf 16711622839) (lf 141296773808142) (lf 16711622839) (lf 16711622839)) (node (lf 6241869901) (lf 76973061881868) (lf 6241869901) (lf 6241869901)) (node (lf 3326231) (lf 945846087204814884) (lf 3326231) (lf 3326231))) (node (node (lf 34636696838159) (lf 8043744273325080887326) (lf 34636696838159) (lf 34636696838159)) (node (lf 516157) (lf 1125988427864424474) (lf 516157) (lf 516157)) (node (lf 1892519) (lf 693632412906897422) (lf 1892519) (lf 1892519)) (node (lf 3342667) (lf 945849387618811946) (lf 3342667) (lf 3342667))) (node (node (lf 11879653541) (lf 9371765743541136310324) (lf 11879653541) (lf 11879653541)) (node (lf 59929625469003) (lf 115459526115402) (lf 59929625469003) (lf 59929625469003)) (node (lf 1117027414004367540) (lf 891802890870751254) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 6346364587667236257808))))))
set_option maxRecDepth 524288 in
private def p35498 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5323eec7390f111b4e3ee86d2a25b1ab4355866109de0712895c3d5075941d63969075077944a61ee83cea24f03b4004512581d6448e02e8008a243135c22e41458a2605140b75111853e06dc10344ab89561a9c176835d0c16444288fc555084d050e1c88555032504fe0a1813f0011447602c808ea237068c0b65119887e0eb288bc5dd057d43b62a690ed0f3144560748156a227153434787f50f2944461c390ed0eb1443e3e98632a21b068c1a48369074943e61b881cd21f111a623484f2a217174c2b95109852e09520a9c765077905460a9800702a1441e2aa855707490f6e29883db220b143428783b08eaf1d5c1c3510384c2071a1edc44107b615aa234c46908d6177c27b5101840e43fe2bf81e0a1fb073c14150c78c4a431c31185db00120f1c25050fb8ba2188a1edc3db084118a61e280088c4b18942b78628a1f30ba487bc5dd057943d60748154a1e7016404550f18bb21882877c6cf0f4143b631990eb8d921f4a874c54d0e221fb43cb50e783461474044816e8f3b1b343ce854c8f0b0d043a1c5070b6208fc20287430f3e1e123fac7f70fe91be63ef86f8a1cb3c4c26c8f088e0f1f1c38350e3864a0b84870c5e1057d2e9614f834b036e093a5d1cba3174a0e9286fc1a52192158c1d250dd8bb215ca86dc5d321b316742b950d786960a7c1d24123834a048a796c5751e5943565d38ba90749434e2bf85729e373c942ba8f1aa1a31c243d8873aa19f0fec1fb50cd8aea3c0280ac3f5202a0842865c2e1074943260d28128831f06841b6818e8dc31b843ef8776a18f160c2c090c5804600224fbc9f70e49430e1fb90c18ef21e2285fc13d0c9a42f638590bb8f261f9285cc0a521661d9a85bd0090eed418e2479063077942d6052872721671f1c37150b184b642b2857c3bb0d6f1d9435b877707e942b62ce90ac8e971fdc3a550ad865608aa855c7ed0e2142a61c387bd0f7e1d6a853c5db08dd42963c487e18f8e1f82851c3dd0795428602d82470115427e2ee8572a13b177431347a38fba1e8a84dd01507ed42661309097a076083a84ac7290df71ec437d50938d621ab43558a770b6e29c2848c26304d22c32847c6b10d5a1aac4fe89f90b4e277a846c55d0aaa03b407484f4a117136c833506fa0de0eea844c7930ed5421e1308212a10b005c05f5083802241640009081a0721c1a362c6c50e7d41fe39e86bf80021b0435f507d87f241ee80a8212a0f31b1439650778e5a0efc83ac6c50ed941ce3ef86e0a0e31ac435785930b2a0f540f183bb038e41be3b587930e5541b623883b0a02340441dd506b8eca1adc3bb83f8a0d341841df5067891a41961df906388be41863b289f78fbe1e1a3bcc7c70ef1071635686ab038a27dc2f08660a0bf0f741e8505d8bc215ca4fbc55d0aaa27dc2794b87970e15dc5e9505b973615dc61146f38fba1bca82cc15b02751e363c9878ca0af1ec43c5505587ba164a829c263041d414613481caa09f30d42098bf893ef071435686ab0bbe198c19589f68207056c0088102a09b15f420f471f8fba1c7a36cc7dd0db141061fb903f80021de481cc7c70d7140be02180e493ef0c3426681c107420e5c1c8827d13ee2f5c603902f184640e48208250a07315741d183972072084439e86c10efa0fdc20089a515ea098458f805702da024281cc55d07460e5c11a823315ea2e6c0dd81e302da024402b8b1f04c240e481f502f980e0fec1fb877d0d821cf4611902f208340f4820504b8af630d24fbc573061a13344fb49fb8c1a27ea815c60b14e9302e2ba8bf497b715d460549f793ee40f42be8bdaa037015c4e54bdba0362f6c801902b0e7a410e2099022a07b1abc35682cf0bf927de4fb8bdb97b62f4a811d01307f127de81590030e7a1b043be8263072e0e8412881c1072209f41fb83f9082626942be8bec934b1ac435689f71349405639e90138f261df24e5c01f0011071635686ab0ae216748098665207a15742aa84f3099a07041c883a104fa15c42b686b10d5e40545e98c2304c6272c1fc87770d6e1c9407681c5057d272e0e086b10d560e741c8841317da410c6138b4905d20b5c4e585b5139d40562ae855509e615c48118bdba02a15d45ed50498826411e1fc9045877e40843bb50158d5e1ab480a5023a07a15742aa84f303820e441d0827d0ae21abc35690230aea405461850438d5e1aac24d8620a08315d46185023899a15b4131903f0d6e1c9435886af2046071a0e2c2d52046071281fc7370eee083c1fb89f78d621ab42d585b113ed40f62ae855509e615c4815cc030d5e1ab42ba8c0b202b11f42fd49a5934a169c4d150138b3a0c342b686af0d6240ac8099015204640f280ad015186140f6131900320771cdc81cc6b70e4a071a81bc5751691406e80d8bf4a027404c5ed502b8ae21abc35685fd059e40aa81ac015047610040ad8078a067015c818c017001140be801821104662e6a816c057001140ae0e090298ada1ac4813c6af07420e74812c5930b2a0fb4103502383c61652810c7df0ec91ce63e38738a03f2dd460384d9183140760e586bb0e4d406e2ba8beca03329bc2db8a68a02f128431050158aea308a809c57517a540461ea8592a01f400c806c1cb20171cdc804c7df0e49401e20983bea00b2d341318b36a007098c109500184c6072a7ffc41307f1) (ReplayFast.packedGroup 6 0x17ac8a749b5936a164a4efcbbf16a20e741c882e918760b5c04449b5808a16524d4c6cb0dd9265e36889938e2e061a48cc7b711f71fdc38b47c58fbe1f12453c05902851ee637487b90011218610281bc909b01ec004474197da30542468c268dd31ac435686ab0dd21d0454947d78c162a1a3b8c6af0d5a1aac54a860b15111d162a6863521d61e623a0c5ab13891ba635886ab0dd11cce1d0839d072e0e4400c90de8e5f1ac4357859a8dd3169c2d889c285271ac43558a590d5a29742d082930d9f0fb41d642c58d621abc2bf81fb0b290a4e56086ab07420e741cb83911692437c08a88a6808f011c35886ab14b21ab452e8397074209644da829310c21dc489e89188527011c35886ab14b21ab452e8397074209644da85a92282159c1d180e701c6017c00b80090d5644f448c86b114b21ab452e83970742011c12c89b50b522bc40ad80e916e108fe36786f0808f08fc0dd86ab008e1ab452e86b114b20e841c88247113209f44ef85a1226d08fe1d6804700ca06a435586ad14ba1ac452c8293004a0124430819f052a10f406c86e90d8e1d041628a03036e26d42d48341047d0b1635582930096229c3578a5b0d5a29742f582c485271aac3578a5b0d5a29743588a590ac60e8c1ce82930bd6280c0db87328527011c35585670ac60e8c1d0839d0e5e218407280570e8a246404881b7140603c414947458746011c35586ad14ba1ac452c8563073a0214399c9b50b522b0409588a7022a2d22397c0470aba0e8c1cb80c90e5e06dc049808f00b205b2397c6ab0ac60e8c1ce8a0305260b1635786ab14b60bc43568a5d067a06a425b872f0d8e1d14162472f8d5e1aac52d82f10d421f4431a426b8ace0e8c1d0804901cd011e355855d07460e5c023884d02e22462023c6ab0d5e296c3568a5d0bce1ac435786ab14b6265c17a859b113206a435586ad14ba0e5c2ae83a302e224641a1850b0336158c1ce804710c209ac0128031052704ac453426b8d621aac52c843d05261ab452e86a107420e440f5872f0e621b1c36487eb0dd61d643dd867901ae0e1c2e5809504d60a0c84740478d621aac52c82930d5e296c350856707460e840738025008e07ac4538733096e1b2c3eb8634909b1aac4268a030d5a29743588a590ace0e8c1d081b7040a26d4073877110c1226635886af0afe07cc2ca484d8d5e1aac52d86ad14ba17ac426903d1849213635586ad14ba1ac42d08a588f7b1b2c3de47bf873a0e5c2f282d28f730e841cb825900b609423b8c159045a16a4035809315e11dbe31a850787ae1f5c3df8770851f15ec31140898d621abc35686ab0d4228a45128a270112283c21c84b311f626a414785a90b9a1eec364876f07ae141c03286ab227e22640448a0f0ace0e8c1d080250066039c42645078d561ac45128089141e10e43578a270d5a28a447d89a90b521a8414785cd0f721b1c3a08507184a17ac4ff8341073a0e5c11f895983520b4a47dc6ab0a0e1abc51380890d5a28a41ce839711f617ac4ff82d30d621abc0db859a91f71aac3578a27227e226417b85070d6228940448a0f096610e43568a290d42309431a85a70fae284c365877107ae1aac89f88990112283c0128033228e21323c1c2050375141e35586b1144a1abc5138089141e12cc21c86ad14521a842b183a3073a179428389a9051e16a42e687bb0d921f4c31a82f7024e2262283c6af0d5a1ac404485930ade17f42bf859b0bca1aac1d0839d072e44440db802504b2141c89f88988a0f019435586b1144a1abc5138089141e12cc21c86a105ee18d43e986c90a0e067437588fb010a213414a80d88a0f019435586b1144a1abc5138089141e12cc3568a290d4245344ac85a7109a021c50944058b72308a044c6ab0d6228940448a13086a1ab451485a70a0e1abc51386a1073a0e5c50c8065080a1e043c186c70d961ee43f785cd070a0a3c14986791352264c2f285eb13fe06dc1694a198d5602245099149004a159c1d183a101ce455442640898112286461283a70d561abc35685630aaa17ec2e885d5184e30541ee8bed093e12345114a198d561abc51386ad145217a41d38a1892b31ab43558a290686142c3588a25087a0a540cf86af144e1a841d186350fa21f4c36386c90e221bac3cc816501aa1534096817b012a050c4ac40898d561ac451286ad145216a44d49149004a158c2ae83a3073a0e5c1d38a19025622640798088a2ab1aac3588a250d5a28a42d38af100da44f447d5149a29245648aa51498d561abc513856307460e7417b915b2291455635586af144e286425786ad145217a43588a2522ae169c50985a913521a841d083970c6a1f4c36486eb07da451c563884d052a180c2fd91550ade451412c515580ca021c426819f22a9456e17a82f71326012c44c51598d561ac451286ad14520e9c50985a722af0fb45605155887a03628a9c4dd1801454614a843d0b99453e19e8678811323ec0448170a29b0d0c28586350cf21f448a5c7ed0fd545260958898a28f159c1d183a1010e039a8a2c1b70b29450e0998647170145065e98af104622e5289fc56307460e74093513d8aba0e8c1cb8170a25b177c896513b8bc20cb489cc0e9057d44de5e98c2304c62eda89acbfd082630da81ec5d7207944ce02e8156a263117c3c5c0010f161ec435e512f865a)) (q (ReplayFast.packedGroup 6 0x21bc09f86c70f021c443568a930686142c0cd855d0aaa0e9c149806d086e059456f8403025a071457d84f7079104fe35686ab0d622a4c1a1819b008a1abc548856707460e8438087d1027e282489f88b5096e0bdc090802501e6039c53d886f006200cc4cd8a4b028206a40db89c300d60a341d38293086e1d0a0a0c6a1073a0e5c16985e50c6904fe35586b101e244fc45a40a98d4218d2022c6ab0d6244fc45a8545141207a405486ab0d6217a44c58045227e22d40ce855d07460e5c0b6812d00b204fc19e800914921fa40a083590da22a3438b852503090cf635686ab0d622a4c3578a910a8a28242f5833d008a1a8402c813f001229240a08a8d0a02191c33a40a98d621aac89f88b50bd2262c0838a870a8a282405480450ac615742aa83a3072e1b2c25180ed001201641a046cb8d5e1aac2c182e50d931774311454581520e741cb889905a602a42bf88990d561abc358913f116a1ab42eb85fb058a164c36083a70d9a0ab42a280890d961b22366c0450ace15741d183a1072e0024816805b00b203940b6825101251b2e35786ab21f51b2635586af0d622a442b1855516aa128c3eb46c18d5e1ab423e85d50bf51aee02c80088bd302dc0228009078f15541d1839101d206421aec759070d02de1d18057114d02a635586b1227e22d405480b7078e0114004855d07460e5c1ae85458d621aac2aa83a307220ab40748089032204144c54431977e2e740f38ac6878f1ab435586b1152615742aa83970722016c02b80591612071419884f7165229243238a8c816f02a402286ab0d6244fc45a855507460e4404a8195131604140ba8089078e002402d805916c202dc5ae43c78d621aac2ae83a3072e0ab41aec0e914120d060b681e981e224ba054c0a901a31ac4357857d20a902de35886ab07420e4404a826104f627e2054cb330d621aac1d0839101522bfc068827b016e2cda068c0450d561abc3588a91227e22d417b84b7033a1ab454986a10ac6157402d80d1004a048400487050d9a1f6431a85e50bd229ec069c0ed0905034602d839101520e8414181e881532ccc59d80d104b6034c0548341048e06ec5a681e3038e1c9c35d87ad0b7d034e04a80450d561abc3588a91227e22d417b84b7033a019401280db024221bc026804f0e06078c1ea86c9038e1bac39580d30d8210c43b583ba86830e44144c3a104f9034602b8b330d561ac44fc80d103d24012068c0950d561abc3588a91227e22d417b84b7033a019401280db024221bc38182890d921bac06841e9808a02a41238009037e0ac411140a995562ccc35886ab07420e741038b2f03ce266a022c6ab0d62011405c801f015a29cc0548b3b169a104c59f40a98d561ac4022913f116a02e4054898b015a29cc29580ab13f20d8c00f801d012a1abc54882f7096e0674350855d07460e5c52d81050c0a022431987cf0da21c5c0c3812d02da24bc0978a4901e20aac50440b98d5e1ac42b383a30742039402180410b3502de13089f8808b1aac35883a1072221bc0f480b7004a005c00d8019008a292c21d80b9050627e205cc6ab0d6215541c883a3032a262c3578a91227e22d417b84b7033a01943508289012e036457f86eb14b61b24302910e816f1aac358886f227e22d41e380b7149600cc05c8aa715721ac435585670aaa109c562841914e502e635886af003a2aac52d857b0b2502de0f486ab0d6221bc3578a91227e22d417b84b7033a1ab454986a10aba0e8c1ce8397144a025400e80b714e610c41ae89f9016a262c29580b907060a344e19111141217ac0788635125e1f3c0b686d1025a264a05cc6ab0d5e1ac4548913f116a0bdc25b819d00ca1a841ce839101aa1bac1a086c906be02e21aec6ab0d5e1ac4548913f116a0bdc25b819d00ca1a841ce83910512035437583410d920d7405cc7d3011218cc30282e8816f289400e809503d21aac358913f116a21bc3578a9105ee12dc0ce80650d5a2a4c35080b70172262c4fc836305120d0406a80d10a8a10dc08a829303120e9c38b8a7b0da217a43e7863486831aac35786b115220bdc25b819d0d5a2a4c350839d0dd61bb436486cb0fa61d6c31a83870bd60d0450491111385289635586b1227e22d443783c70ace447c0f486ab0d6221bc539862913f2026c58f8b1108262c52314c3a1072243f21e3c00500061ac435586af0aaa0e8c1c8801f032a262c2be83c70b262a1c314810714e6026457f41e98d561ac44378005000644fc45a819d00ca266c0188291144a1cbc0f486c90dd603640688431012a29cc3148a2683d30a4401886ab0d5e1ac454882f7096e067435087030e621f4c0908c1503d218cc0e0860514b5305600280030d621aac2aa83a3072218a400f8a73154e065404c898a944b1aac358886f13360a4489f88b500621abc54882f7096e067403286a1002e006c00c8a2501b21bac36487030fa630540904a258d561ac42b38a24982b296c302863296a31c0c3ea86ea94b71ac435585630aaa0e741c884a705d22a1c08480888793137454643c78d621aac2b383a307420f2400d83c714e60394525886f006602645534a59878e164a513c6ab0d62159c1d083a301ca21bc512c555086210845394a2384ce2eea3a3c7f70e8d28660cd81310a4a284e8748164941f0a2c2e64a03975a2f241318bf093ff) (ReplayFast.packedGroup 6 0xc4283899c88730f145538ab908722b121ebc4b7087a0a540cf803301b20f5c37887610ee5058e0b186ef874615741cb816d0c530164397460381d61aea283c0ad0d5a1aac1ce8397126203cc0788a7d14160e9c16981b7012512ce05686ad0d560e8c2ae839d072e05c4169893101e2282a1e2c3ed078910e635686ab0ace155420c842714ed07562b3855507420e440ea43c58d561ab489f88b7149a009435886af0b3608141e286ad0d561abc54a82f7015a010c350839d072e0b4c50582c30edd0f1635586ad227e22dc2aa8391074606544c68a4d004a2cbc35686ab0d5e2a54259804308721a842b1855505ee041c54484a70c0a141c31941638d5a1aac2aa839102c6006400d8567074202e443881d5884e0a0c0ea41638d5a1aac0b18a4d0746159c2b1855507420e741c880e510e20f140108129032a22dc4c68033154e025c14189fc878b1aac356856707420e8c072887102c61ac435785550722166c21390fd03ab1ab43558a77008627f42dc81d482c70f140b141d58d5a1aac53b89fd01362c7a0b1c6ad0d5629dc0b181d510e20e8c2aa8391032a263404c8b1e886b1e7c37741d58746159c1d0902e82c7001400186ad0d56010c35785630aaa0e841c885b913fa0a0c39981d50032008445b8a29218e1efa056c6ad0d561abc54a80430d42179421a913f116e067417b84b70c6a1f4c3ea86eb0f76058c03280ad017221c414a843d0b9603640198031149a26741e28a770c521c121e2c5670aaa0f1421340ad82c6019435686ab0d5e2a542f28435227e22dc17b86a1096e18d43e987d50f761bac0ce8043012a060443880ab015a27f453b828b085e16e42e54181852a10f406a41638d5a1aac3578a950bca10d489f88b705ee1a8425b86350fa61f54375819d00860e8c2ae839d072e05c4498870110e20a5421e87b902c6025400e80d501ae01ac03680330062271452e8a4d133a44441d3860282c71aac35684350e0221c489f88b70302058a382c5b913f906060c080cb022a2bfa0c0c11515a9058e35586ad086a1c0443887b9008610f41cb855d074605c449886af152a179489f88b705ee1a8425b86350fb21e7c38287d30faa1e640ce855507222a9c551812102c615340ca818113191ee602182950d421ab435586af152a179421a913f116e0bdc25b86350fa61f5421e86eb033a0e8c2b3855507420e44012801b0032005c06b8195084e0a0c4c68a77013a27f2380c3a30ace0e84073801701c510d621a83ed073a1ab435583a30ac61c0409388b68e0310d435786ad0d56293401285e5152a010c35082f70edd10d63e883dd0fa21ab435586af152a17941d1839d0ac604ac45b82f70d4212dc31a87d30faa1eec02186b10aaa0e4436084a1207a175c2fe85fb074e297421a87d70e0228a417482ad0afe16540e689fd0f72283a3ebc6af0d5615ec31047d18d5e0e7435883a10b36164c2bf903d040d1efe25387008edf10e4259876e8f03081c2ca47718c4a1c023adc5d10eb315ec2b947438ace15542124047808e0a4a397c0e900111c561ef83ac8e031ab435587710e022a22388c79f0e291c0e1ef80528e0304245aa46198c3224b4486813511ad186630c896d0262291a376c57d0ae51b4609a8b8081530a4c37480a88d9b0bd4363d0a90b9919e61ef80508c3304cc09789868bd315f48944545872e0e8412a41418d5605044774403862208420a0c6ad0d5627f44fa914313b504fe0998b8081531aac1d0839715e20954054881f00e220f2054c06d00de2392022c3dd075d010e35886ab0aba0e8c1cb8045008605c44974043808a1aac358856707460e841ce8397072204fc02180e721be21bc45a8545052601b408a8aa2808f1ba45784043808a159c2ae80470086066c35686ab0d622a4c2858343080629ec0a080a902ca01141d0839700e2270c81e82588087066c35686ab0d622a4c2858343080629ec0a080a902ca158c2ae848301da15141498043075915162ae80450ace102a054c0450ace157405480478816011a054c6ab0d62100c53d85630aba02a42f2848301da01141fd83ad0a8a010c57845458d561ac43568a93080629ec0a085630aba17941cb83fb075a120c0768045074219bc37484370086095457d859d065213bc33340a98e221b1c3e886ab0d6244fc45a86af152212dc17b80a8886f2da42008ad882831ac435585630aba15541d1839d072204b40c8898b025e04c45248a8d09ee197c0a044038d561ac489f80f3116905060a081271169050635586b10722155409f83a30322262c2b18107020a2a1c04484610282128a127c3970742093c14986e9228105062bd86190ae504fe0228ad5027e1aac3588045072e0e840a08259138608ec597413f8d561ac40a0813f0d8e1fac3568a930686142c3578a910d4227fc33c87bf14110f260388af083d3005c1a04043808a1ac4355856707460e841cb806d00e2010a0a0c14107da07a2021c86f1386038c02182550683017c004433d8dd20a4a0f4c141040a1cba0a0c6b10d5607a453d81410d561ac41d1839d0ac604ac45a80f11412159c1d0804501ce21bc525872f067a06dc03589c283d31ac4355856307460e7407981e8867b1aac358856707420e8c02280e710de158c1ce8aa3006607a609588b48283226435586b10ace0e841d1804501ce))) (q (q (ReplayFast.packedGroup 6 0x13dc20286d113a628cc13388b48da315742aa84f7074602540a18417116a259404e89d4880b15742aa84f7074602540a186ad0d56229c13384170fd627ac4f489e30c8a1b4210cc5670aaa161420f40b1816204fe2b38555209902c609f821900ba02c40e288648163301c02e8b690aba0e5c1d1805702de085c03e86ab0aaa0e841c8833109ee304c0a0827d016221120a0cb6918260c442ae855509ee1ab40a08689181e160c5d8826313aa190c4ec41418d56010c0a085b9146d093e3ef82bf0e4a0b540e54219962a04fe10b807d0ade15b435886ad0d56159c2ae892d0432015c02e840b027e07143318661061a1334127829307ee1df43c9873d0422084c1e485bb0b6e29421e4caf5046a308a127c55d072e0e8c0b7821700fa0e841c88437049e096c13e907d0b0a104c573840117d9093e3588437042e01f4202824f079241f44d285b515e201c447643c98d6216ec2db9093123e16c41e4424f8ace1574205821707460e8405486e9049e039c5db87e983e206ea202c6b104221cf43c9877d07f210142da85bb134510de57a84011845101635580430dd210144d3413f8aba0e5c1d1805700ba05bc2b3840b042e01f42aa83a107220cc427b8437103e22d43f488ef027d1fa635685670aba102c14987e91079207e14986b114aa28b452785b5114d10de2ae855509ee0e5c1d1816f0d621aac40f8437062213745198a41120a291c4d685b500e22bd221bc43716e121be4d686451381207e57d840118590866496821700fa0e841c88281163e207c02c886f042e01f449683a107220a0458f881f00b22c0c2ae8555072e086240fcb1b0ace157440f840b15a2098c11a8401133d24b62a2805700b224b4437c1c510dd24b62a2805700b22c0c10b807d0aba15541cb839104330cc427b8b2904320c4426e8a328a8b085c2a2491d872e0952486d09b042123be2bf827c91cb15742aa84f707ee0fd445a813f827e22de2dd85b9008504fe35881410b6a275c4768649027d22d65ba84dd186d229e5ba8311186d21be2bf8b0890cb15fc5d848419082216c04e8824842f1aac2b7856d0d5a085c424c32b0cc5207e2b3855d081615545688b1516122c6c2c28401084a2c7c5888413016d085e2ae80610aaa13dc1d1805f02860e5c02d816f0742159c07186ab0722109410b8b6918262c54603881f043a0a0c422c6190b061a24607481f8d621aac40f8845176209a442388430b6a2122422c6ab0b0a160c5f28c0f08321a24433481f8d621aac40f8099013625342da8950842f1574030855509ee0e8c02f814300b60e842b380e30722085c10c8417082a2dd461b8bf109ba161414187d78fae20ac04e88448faf026404d894a84331aac1d08391163e2c0c594841309ba2c442c2858105062c9434480430b7227d210bc55500be159c212855d00c213dc1d18143072e016c0b783a101c61ab4355821716ea2bd458f8c3709ba29b448e8a6f10c625d4322806b012e28cc4db821513c5085e2ae80610aaa13dc1d1805f02860e5c02d816f0742159c07187d716522e0441e821704321fac40f8851025e205a41ecafb0ace15742058c2d080202da40fc7eb012e23ac09889e28fd71ac4355897b12ee16dc4a447d780c21f5c26e84d716da1b045bc87eb015a19bc5b847eb8d5a19243219093146a08744f447e98c86294a3ebc6b10d5a1aac5348a6d14de16dc32289e3043a28ca03ec07d17a51f4e2b7856d0d5a1aac331814b0cc11f465b08bcd0d5615742aa8be109ee13743448a6e8787295c52a85a9136501f603e8bd707420e5c12a8ae30ace15742aa8bcd081610041d687d1016e0f0c20f40b785261ac435680b714a11f465eb841301a22f2205bc5b5135e16a4529407d87420e741cb839100ae0a042bf857b0fa101ee05b86b10d5a27944bb8a71012e219403e807b14a216c44dc47d1a1aa2f745eb86ab0ace155402b8059179a10945869091038a105c4f5868917c11efe0ba86e3814a000481c86e28be317c42b947bb8542038a3dcc5c107ea404c3d947738a661a7a38bc9cd13f627c21c2c1870e2e1fdc373870f01aa0e140b24771888e143c2b5476f8d52172a340c5f90a2e1a02399c6ad060a17d431f4171834605c2382c2a104a91bc62ee86ef81da11ba283c3430ced12ce47d87e882530bf4094428f8a9e154c20541638002420409b4129897e049a056c1630746159c2ae83a1072e02b402b805d00be05bc09480e70153159c2ae83a1072e095420580a882530fb4069c40b075902b605680090d561ab41d1839d02c6158c00b8129116e007406886b10d5e0e4406982d505d215ec2ee85950b261f5c0f183d5090a0a3c0958b33022a2aca147cb3b022a2ae2095d0750391034e35586ad07460e740b18563002e04a445b80d10d5e28a43b886af0d56158c2aa84a1094e178c14740ad800a1ab435583a30ac615741ce839709660fb409588b7015a29f407989310dde05c2056c0ad0ac6157406944b3815a158c2ae80d3075d075613a822a82c7058c1ee81d48873016c00443d78bb61f5a1e2c2f503d507560b186b10d5e15f42c941638d5a1aac1d18563073a0f140b1812b116e12cc35586ad0ace0e841d183c501ca21c444c81d482c71ab4355816300ca159c1d083a3078a039443886af152a010c2b1839d025622dc1eb8a4d0872) (ReplayFast.packedGroup 6 0x155424f807b0ade0e8c2b3839d0722107c4e88717002e0ba40c8892f0576172c06191110e0202148a3828b13322eec45b81489333070c16b8999116e2d324e8c6b10d5630d46078c1d0826135c4e849d793ae44d460949f589ae27c681f83f893af30fc6108b81182624c626c90668a8b15bc2ae855501da24c423789d70a89276e5f88bfd17f22fb434480ad0b42010a4ecc39d07220ba42ae8397074605bc5dd8c3516ea2d341b28af505ae056c47b45458ade03b42a249d7865213da21bc6890c9d0cf66078c030d120cf21e1c55d0aaa13dc35886ad1846301c45a84370785275626e83f8939b15ec4e649d1a032278a374c6ad0d561ba451d49cd96522c9458f8689015a010c2d08b1a93932ed45ae8689091a136c54149a58ece267634489918f8e1eb42e346cd839610be35f872a86cb30d42498b4c8517022435886af0d5a1a845108a151392287c50e895511ee28444c8842f06ca0a2c0cc83430b4e1b324c9c92f134a2fe2497c99d125d052635886ab0292278203ec07d132615fc355856f0ada1ab41d08391073a0e5c86a89c5838a270e1968662932715fc4c949c1942a182453149b78d621abc5428609143926965f489a389222cea4cec48d09262d0a4cdc00104261ce435c4997891e211a4c9c07d0afa15b4355856f0d5a198c33084cd13260c3419681c5175a2ec4209907d07f244dc3be87930e7a15d41088bbf046640f45c2499397760cb40e249318ac61554253492f983a123c5aa492d8c9e429422f491f9666123c5da491d8926211a39fc73f0c9e1d4c3f348ef8d12171c80e87ac91db072c472c2d5057d2196253846e908f0efc3b2c0010eca1f7c35a41538fbe054a03ec07d0afe15ec2be8bdd07420e441ce839721aa2f5c5e685670ac615545e4841f08262cdc25382e905ae124c50a407d80fa15fc2bd8c071762098c1d0839104fa303c2be85630aaa0e741c884a705d2172a03ec57b00f920f635686ab13d627a440fc6450c8641f203ec57f00f91ede34485c68e2f01ec00445cb8d5e1aac38b414994ce16dc530407d80fa1abc35585670ac615541d0839d072209f440f857d083e129c17485cb02921c5e38b87b70c12181c4e447b78d561abc38b80890c1627ca0a4c39d07220ba42aa8563094e1ab4355904f16aa271c4f589e913c2190c08580e90da2278c0a489488b970e741c882e90aaa158c25386ab107a280c07486d10b96098c45b868916661a2e2498a668b9704b435886ad0d422a745dd8b4d04ba097c16b8493011228745108a150d16190c2078a1b0b9605243db899712a921163bb85c70f571f7c3d5483d986a098c5e0481f8d5e1aac2b38555186e2f1461f82630afa107c5fe913513ce27ac30486070fd741dc0e547d398761b0460e46e99502191454146d18ade15161ce8391080b0ba415f43c98c92191c056407d8aba15541d0839707220cc427b807d00fe2f845e68b6109ba2f5c1e485850b0209f409f8bdc87932f5c5e686ad0d56159c2aa8bc9083e104c10bc0b114de1914536407f8aba155427b839707220cc403f8c13180e0e841c8857f0af609f409f8c0e80ff15f403f855d0aaa13dc1cb839106621aac2b383a1083e085c058857f0af609f482789d513b61a2445a42199846104c5f64217872e0e4419883a1114e0c442bf857b04fa2df409fc689079101fe2be86af0d56159c2b1855507420e4420f91350afe15ec13e8c3f13ce27ac30384a713c101f62ae855509ee0e5c1c8833100fa2f845e68b6109ba2f5c45b813f146622dc35590930c8a29ba03ec39707220cc403e855d0aaa13dc6098b69180e0c4413188b717620864058407d8aba155427b839707220cc42b3807d00fe085c20288b7209a02c2202c6b10d5a308c45a89ad148216a452240b18d5a1aac5198a370c8628d203ec25b0aba155427b839707220cc4116807f042e084439e87930efa02c447290e700f902c620283f9116a137405844058d621ab435583f1148e290452285bb0b4e308a10bc8a7062202c6131857f16b901fe61b82630afe2f1203ec6ad052628bc3218a2c80f701f43e981c500f6219203ec3a1016202541c88217050201ec03e86b10ace157403f805915d61d0c6038267080a102c601908f046a0202202c21700fe0e8402c891c87931aac05689f50c8e276a0a0c5b5108e02644a64081934616d44d0407f80fe0e5c10b839106620e840588095050201ec03e8b690e86301c60980631806099c0a08311134a02044e8407f816202543a18397042e0e4419883a101620254140807b00fa301c031807f028102a656f8235176d01ee0588095042e01f435686ab07420e4409f828100f601643e980a9080a15140a283c904ce20f44f589e90c86278a0a2c6ab0da226ea054c0b1012a0e841d1856700f6016407187d30722085c140813f00fa1ab41cb81450296101405485450da20f2441e86e904ce274a374c20b0c8a27a2368c5670aba102c35889af137226842db84368a8b01ec02c85670aba102c1d080b1012a0e4410b828100fa105c3688437079209844cf440580f601642a2407b874202c404a8391042e0a0409f807d0ade15b435686ab00c610140e286630cc20c3426686d107f21df43c9873d0422084c1338c230b4a01ea368c417082a2eec2c28bf0880b0e8404a8391050215742aa83970662)) (q (ReplayFast.packedGroup 6 0x178c2b1855d0aaa0ca427b88648da31064832433d8aba155432084f10ac6127c3688bb108260cf235ec6bd000117b613a801d03c1085e2b18555093e159c20f8993015715742aa864109e21aac19e80ab08260ca460785ed0d122a0a058c0b107921ab435582168e930e741c8832901d2101205ac0e9226602d4004472d8196028a372c04720e11ae626d845c8d430b5424287ea8cc3178c2b9462fa16a072a303c7930dc90d8624983be85eb177480b41478d5a1aac2f0884880ff136c22f407b8e5a0fe43a9877e808f15fc2be804705da01ec03f862f0ade15b435686ab138501fe023807b139215542b38095084e1ab41c883a1050627a435589eb072e0bd419889d300fe19144d089d7185901fe0a380ed0ade0e5c03d8391008e272417a8331057a01fc0db892085eb051c2b7856d0d5a1aac17a407b808e0bb403d8047012a0e441d082830aaa159c213814708a61abc35689e713d20d842bd85e70fa50d8603d8047012a0e441d0828306c101ee023807b0af62f041348c34886325ec04b886680f701ec023809507220e84141856d0aaa10c42ae822b0652181427b814701da15bc056c5630aaa2192044c6af0d5602b48158088815b181c3068a1680ff15fc2be80ad028e15bc2b686ad0d5601fc31784ef0cc118be2aa8567008e025421383a1072209ec4e482ed0af60d846078c3f107a2f721b0c5550ace011c04a8427073a0e4430282e90f9101fe02380ad1392051c2b7856d0d5a1aac176807f05eb198c330912d061a13345d4907d176101fe02382ed015a27242aa8567012a109c03f857b17ae1f445ee40ad8afe02b20a1c6b9000102b6023809507420e44141857d0f5a26642b680470fc61eb403d822b012a1ac435786ad0d561a841d185670aaa0ca40a184270af6166c8258bf916fa0f5420c89eb13ce27a44c78949015a0d8417a817505b21d243b085e70fb618ba3f1c7ad0fc626662bd8bc08fc71eb4023826920951f264e386af0d5627ac30489e68f5b01ec2b6822b065215f42aa86050ac6129c0a380ed086215542b7855d09ee11ba3a0c7b10f911c963d887e2828f15f42bf81468dd3270453344f58aaa157427a8563093e1ac435786ab04b6052438b85ed14d629a453786070b6e30d20a4c1490dd230da38bcbfd0e2e30fa368c9a31781051e2bd81468c170e5c1c881c506610bb63d6860a828f011c04a856f0ada1ab435585670ac615541d08391093e1b445fc8bc1183a1d0413d8427186a10640a48487138a1ab40238bdd04c227a435789e70d5627ac35889e50d420e5c1c88c3f0c8a190c4e9908713c60cc40a3873711d61f7c39290510bce0bb42d0914c8e831b445fc8047012a01ec2b685670aba15541d08391086230fc213828304560ca427a89d08dd31ab4355855d0aaa299c532833d0c8a13d41948a308da3158c2aa849f008e02542b383a107221b4413d84271392172c16a89cd0dd226644d190510e4a1f7c39b820f0e82269481e89d70832302a4ebc6b10d5a27942d489e8939b15542b38047012a109c35886ab13c227bc4f985b50c17182c5f849c9939209841348bd69393288c5d449a593321d041078233172612345c549a3975a12345da499997a212345e4492f877e408439b492187420e5c12847ad882e10645f2476b975a0b5c59d46d1808e02541d0839105061b4238bc48d18411b461ce839105d21b42380c5550ace02542138c3717e2301c374841506791ba65f8848d18311b462aa855d00f642b42b6822b065213d42b1849f008e172c3688269175a1c5c5e246d180f642b42b6822b0652011c61b8bf10e02182e20a8c06808f15fc2be80468bdb17b48a98b6c8bdb136c26b8b6882db306461a8bbb0ac615541ce839105d2128c0b68b4c8a8b03ac278407d8d621ab40218a8b0c8a2902023c07d008e10c6355856f0ada1ab4424404780fa27342bd804687870efc2e0828b0ecd0cf635686ab14ca299c3218a5e815b41bc0e540ab8d5a1aac37483c9147e190c51e40478d56158c2aa8545093e011c074908d015a02aa149c9a5077d0a2e3e387ac815b011c2a2892f211a03a42b18555093e159c20f80ad186a303c5be8c1d082605be26c8a5e815b01ec0238005078e159c2aa841f017e151449780e913ae42342b1849f0d5602b4374901f07921a2451f40ad8a8a158c2aa849f008e03a484689d70e2e24bc0b7825b0ade1ac435786ad07420e7410a82b10bfa06fc05680db040e166c1ea83bd0ed61e4c39581c7039610c416b903682df011c1e380050aaa01ec2b3841f018d02b62b1855d0ade1ab435785fd0906155424f86ab13ae27644978689015a277c53c85ed140d05b616b84911435011e02383290da1011e2b185550a8a127c355855d09ea011c055cbf117fa2fe45f48b650d12136c4d18a82808f151414589d70aaa157427a8563093e01ec1d18567072e107c30586d1042a011c81680ab02da022a023c6ab0746159c2ae839702de102c1e1833d0d12104c4dd8921008e01c4149460b986a303c60e841309ae24bc52f428b8ac615542a2849f00f615bc2b686af0d5a1aac2ae822b065213d41458bf117fa2fe45f48b650d12136c0568a83151e182c04482ab0bfa179c5fa428b8a8a01ec2b6822b065215542ae84f5044e0a2c4eb47178d5627245dd47019832422c5ba428b8ac6) (q (ReplayFast.packedGroup 6 0x102624284910afa0f7452583cb003610341d68c6307f60fd4135c9c10efd00ae2bb8a3d1dee123451689f91b2a00ac00b8a5a805715dc51e8ef70aea123478e8a2d14a21f7c737802b13f2365402e8b9b173228dc11a8d23075a0ebc204840708e211fc2b5818d08b61e1c3c790210d6a0efc006840d04d6324a528c48d00561cf43c689cc946f017477b848d041e096c70382d7075e11c422d878720421be451b83be805712341ea83ed077a324c3b4876d20421bec83c8e0705ae04440e4802b033128f62bb8a3d0afa294400d8a5b9c0e324c529c2d713b129461ee8b9b1732294251ec5770922381a513ca530aee3b6451e8a271da2295e20990070ece1de451683f4944f007c6c4841707ba1e4e3c98a2694ab099c1074a538aee3b645298ed113e7104c2468a2d13e5294e2bb8b83170a15f41ee8a5194960f3c29b9119143d293620d8a1e949715f482f43b788260eda524c00f0d7d291e00f8d70947f0b5c0e54a3d892237ea0b7c16f07ed1c7638e8386946f044c2068a3582e6031a507c78d141e0ef2518c7410ea928be26c875f0f0e1e248108779077a1e541fb4a2d87f627823cdc79b0f951d4638e875094531e4c1fa4a2787ea1dec82b89cd939a0eba512c2610395288e806820e943f0ebc1d684b90a2a15aa50ec5970b2628661848a17897a18fa50ad0570ebd28462bb8ed0941f116c505c3d508e20eba472c30d11c9282600886be940f098410747bb8f761a42501c3fb13ff0fc41d8847108ad27f63c69013050b136414249fb83c606ea4fcc41513e741141fa49ef86e20e924f0c3ad0762277e1ea8471077a276e830845a93b3045400689d182221bec35e49cd88e2116a4e2c6b513871dfc1fa49c1801a1ad24dbc31d05790b4616881ef0379269622580e493470c3410849a188120ec24ccc3730329264e00686be9243032c03b486788b61afc07a811090cb12342488dfe90930b5489d47f787f2121420683d28fdb13641e783d1081a12143f1c3f921821d7a3efc4d921861d7a3eac40d079d1f4e0a186dd00ed1f4611681be8f8f0d1c12a47bb8f3a1fe23d8c30d04251eb66d387a5859e1e862f0832d0f3f03a415e479b8f1a116a3ccc3b70f2f0fd43cac3d50f270fec1d64791801a054e0a981988ee70f7c00d804e8ec310041fa475f89b2117a3aec415077d1d56308845f0d0e1334335438583360e120a0c5bb02811d4e2818a18808726dc02145078d4a141a3a6c0ab14051d2618090d68c6b1a9c31a46338d4e18ca0b2c19b02c91a3e351868e8d231a8c34846318d4e18c206cc19f01b103560cf80d48b9b1aa42e64121833a048233ac6a50ce919de35286768e3b1e7c38e46b58ea61ad2386c7530e191bfe3a986fe8dbf1d4c36f470b8f261c2a37ec7930df91bde3c986f68daf1e4c36b47318fda1d3238bc7f70f211c263d887088deb1ec437a47018f8e1e9236ec7c70db91b563ef86d48a9b1e842a646cb8f361532361c7990a991b063cb854c8d671e542a643878eba0e1a000c6b300011ad6361800083331ad400041838332060a0c2c1990309061e0cc818681af067c06b41898332062234fc6ab0ee51a0635686808d3b069c3dd4181833e060234dc6a922a11a6618091108d2f22dc84940e7834e039a070c1a701c103960d380e481c7069c071416b834605aa0cac1a1032906460d081908b9f1ac42e74125834a0492093c1a5024d1a1635686848d071aac34f463f8d5e18fa0c9c1a1032519fe355869c8cfb1aac34d46618d561a6227ac6ab0d2d127e356868288531ab433f44278d5a19f2094c1a50251108e0558bc8880b1f5439843d7870e1534877875e878f15dc7df43a38eaa0e1a19ec3870ec21d7a17ac05701b6023a142c3f708ba09fe1fd906c84d7036c05f421787f205be860845e82db123426b9064829309a41338f28816310a42a98422815b09fc1c68284815702b436580ab01622fb42ba814917e902ae05686cb0d5e02b402386ab0156176c31182d507ae121435880b10b2616541ea81e302562edc2ba8bbf029340f481440ad8156011c37480ac828f15542b38427186a2c7c1768088815b02b444c80ab073a0e5c07685e30f5a1b0416982bc816b022445b85ca815b02c405580ed0ae215742aa839d072202b427b8329080902b62b880ad015502c633080ab815616740a340ab85ea276c17a80b50aaa02c402386af0ae21aac2b1901700be159c2aa841f008e1abc35885950b2602ac13a801d0f92030413583c7205902ae2b18555093e02c42b3841f0ae21d240b6816f01560cf43e9841309e902c617a80b1016b15541d1855d072213c405a821702de018419480e9032a055a05ac55d0aaa13c42b1849f186a1c0458f40b18ace155420f80b103aa1f241d1855507221f42058c55d0aaa13c42b3841f00be158c24f816d01621c5c609816f226a0ca405a8148816315742aa84f10ace107c2b1849f067a02ac3e9841301620ca427a47d3981e123460044f58ace155420f804709ea41c20b6c55d0aaa13c461b8c19180e135c0b647d1865206423e4c05f04ea007406341d580be075217ac0470d5e1aac2b1855505e91ba62ce86e882df159c2aa841f182644d42aa855d09e6158c24f8c1318421c5c0b78b808dd3177c2b9408981121abc35586e88cc3011c330477d8c9e42ec3be47ad81da) (ReplayFast.packedGroup 6 0x305c60c8f4d04c2373c2f48a4b07ba106c20e8a1e958b14542054aa388860f3a4f0c1f303b927362be8a4b139a27824d1c1bf057a08b44d14a7b8922294a538c2cf05751f561ef87d48d3b112c34e4a6d840a0f942cb44d187aa12141e84457976615aa015c02b14f615dc22b8b290aea001430284d114ba104c20b8a6d14e23be2536c5df000a007c5518d970e560f7423e9013158913462ef800504c6099c53684d1003a365c538c47d14e1134676d84d108fa2b52594cb2914ba104c20b8ef3003e3642594c26304ce3b5400e8d90954729b451f8a4694db008400f8d88949b40fc3b28b0288af15d45368a4d0aee29ec22b8a5d0826105c77c847d01da2e2c5c48b29167e2a8a52dca5b0efd115e52680ed14f615dc5268a6d04b6098c5aa85750bbe134422b8413116e2e2477c8b5d08fa1f2c8098aa288af0fd43bb877920421f145ae857f03ba07ec5b2847d08ae32525b2c5df08d612148034b5d8bbe3be42bf847d03c215cc236846b05aa195c242860f0c5a17ea268ced11db6104c23e83f508d61ddc24284d096ab15d41fd8b550d9e15fc0f082d5076211f45558ef9192a124c4ec4b5590ce3b6a5a1c3f50b561702594cd8d205a346a592c0ed057d29b653d8b251652161412d81dd03c20b5459783dd149617a40fb8485081a0fd43bb87c514d92cbe1fd89be965315d4526857714f62ca45974b3f8efe08d452d4b2f95263b6a526c57714f600ac5268ef30826297412d82631daa15fc0ee81fb191e2cbc1fa877720420d847014b2f87f60eb41ea83bb162b27043b64a5d94ba168c2d785c1041e1b143da4a4d8aee29ec0158b2f1daa16141ee83cf081a293458a820f0b5e2972526c4090b0a0f741e7853717222e4c1338a4d1b212cbe53d8b2984c62c9658a820f0b5e297458dc57d07ba1f5258ac73d202615f44f04b038826401c54483f895ff104c1b049bd8bbe11b43c986690cd611e423e86850a7226f257dc25b04252bc62ef846d08d612545144a718bbe11b42358a71075d2a8e2ef8aa315892bae334866306ea1a7a573c34f0d092b7e17f863e94e313a45384a9581da0af24f0c3dd13c20f3a3cbc4150f2d2a3e39c821094f715dc54a8575151e177c77b8f1d08fa2b442668a7b15b30fdc56ac3fb076129ee3bb902101da29ec2354ad181da11b2563c46714f7121453d4a8f8aee2a3a3cbc79707752b1623683a9099a433a555c5751c112a9e09a80a495470ec423683e909d21dc254ac577151e15d454a4a9d88fa0eba54acf1d152711f40224a918bbe0f841f18a290f2611b424b847b0ad52a3e0158f0c951715d47874a89899a12143c94a87861218fa538c4bb094d28a627184e90ad527862068a28937f0f741d649bd87121a0a433c47d07611e4e2ef846e895f07e40ee418d801a1af2015c577005612bc3c9886714e2063400e89bd136236324dec41704ce29720c6c86714e212bc0c689b188260fd43bb84d1a042401a0c6c86714e200ac2bb84af0f2615d477c85d30f261f7c4f0823500ca399c2bf84530412181426883f5081a105c6c6818d04b609e4138820f04a61cf43c6845b08e226c414784a90d0626fc2da89bd14e711242e749b193620ea41f484a4831b01742bf81dd0182031c0fd81f701ce0634129844b095226c24f0ce6701d229ca433c02b0aee12bc3c983fb14e2219c00e83b10b5e11c422d87870f12408439c9007041e099c6c6486794e20fec367802b0aee1e4c2bf88670e7a16bc107825b03c20b544f08c8b13b237fa433c78d10cd29ce68d86bb1ccd29c601585770f262192536c60f0c5a164c3bac4430b9d13463bb87750ef61dfc3e287a320ae1b1422d820f08e2096c0f082d50c1e184431685b709a217ea380c3f90c53430422e44af8aee00ac3c98a6d14e629b42bb84af046a1c043ef8d230c5239ba3c9c57f00420f7420483cf090a1e4a4e6c77b20ae0f7424289cc895f00ac2bb8a6d14e212bc539c01d14e60fec77b89f91b292a162ba8d9694e729c4536857714e52a0635a878f08b611c453ec6b50eda29ee1de8a7987aa0eba380ca7114da15dc5168ef6895f29c4536802b0afe15dc53983fb095e1e1c3c490210f8a1ce43bc8701041e08441fb825b061a13340f082d51dee183c30883bd0c5a1a1c1ea85930cca1724268c66d0b6512be2bf864108b6117c23884d1099e0ebc1ea8ef7077a1d9c3b487390ef21d04107821107ea096c1ab840f03c20b5430786110d4e12bc34887f9172e1e72539c867075a1e1c1ea9021077a3bda538ca6d005615fc01083dd079e1e4e206879294df11c44ff4a6d805615dc242848d08123bda535c5751df129a60fb81dc94cb053c0d181690ad5298e23a845a8fc713643f14a61a1820fe2513c6070e7927fe3c5845a90cf41b422d44098042292a015ca270aee00ac131840914c227fc43387370e7a402480983f50826298a433c263041e16943dc84131bfe0b5c0e5872b0dfa1e344334a63947e37fa4ffc26307f616bc2d1820f0e6e1cf43d5878d13fe1702530c40910c929461f683ae88af00340a1440984c6102422b8a5114bb0fd43dc877f0b4a296e362820e94a30f742be840d082e0f3c00f801b148e294c62a4a3d87be0eba51bc3d9079d115e1fd85af0b46083c39b873d0f561e342e083f108ae11c4333c3dd0751199633385710cc9))))) (q (q (q (ReplayFast.packedGroup 6 0x1abc35586c8a06f091c0dd502f93922c7a616c3a1073a0e5c1c88c2d174608cc5f0502b80ae0952509c19b067e01c45094679803619e2814d07b07e9407e4d4871aa03b002c83f4b7183c62dc252dca5b07e940660ba80a48e7f1cfc109501784d2071a807c01b07a1403602c8e09803600226cbd14b0d81348e3de869a987f408c39e4c3b80c20cbc1154c31865208aa617c021040d309626b816e97fb10bc0e449bb81560bb44dd4b11882e104c58849bb93921b924d3c26704c62c2241ec4230e9a20f45fe40818d621aac4dc8081134d26e645b86b10d5626e42db89ba984300640ee4c1d8a1a13da1a8c35104a930662b683e307a212f42c9429d853a173a60ac02103c1304e056828100420a640ef404b80960c1c8644c0f898212e41e54c0b8bbe13bc075846c980f1d941dd4c0187aa165a5f8c2bd05760c3416a900e962b0a6c07349cd88260fd222bc085005627343cc8457162a06fc0de822d03c608145f88bf584c6425a5f8cf35193e104c70a8be989262fa258ac575162a098c52e8413059e3e9258ac2cf1e9d2a3e5478766942b098c2098a5c8f5b264c65c4457939a03442f48a4b07ba103429b83af075a297425c8515087e098c22b4799805602144e687ad0f312736104857f03e622644f081df037606f412d829705f20dc41a58a5d05020e9412a840d0342069c02b80be8f3300ac0428575139a2c540f182050f32098c52e84132076083c11685af037e0b3c71a8ea109221f7a3ccc085142a123420987e30f31285673c8c9b17e2124450a818c962b15d40dd81bd045a2c541318a5d041e104c39e89fd059e3a8258acb15091a104c3f182cf1d052c561678f3a8f331e6458a8c728f5b00ac04289cd16d226f42ba8bf50826297412d826313c21eb25fac7a51b792fc67088c65091a104c5f4c00d108d2f262098846976314f420f4b818922276236fc6df0efd27be2e98a70937b105c4d1c26714b91e6673c848d200d195633a914b0ead118e5a1820e810b00ac04286050f3215b42ba89a30bbe118c18680ed057e2a544de8aeb059e195457349a38aea1e642bf80850bbe00ac7ae847d075e0b3c5e44799805602144d1857513de118e2ef820908c603b43cc8b81059e377c8168d6b046a2de25d4d07f04212e0607689b70bbe06fc0de8a950f420a7c5c082030c160c9458e83a48f33421c13087370e7a4084804901303961e5c16a8799057527be2ef857308c627bc32f80ed08da11f47ae81f3037a0aac0ef49a3810a177c015830d0aea118c4d189ef17522ec40768a95059e00246ef80571ad608d45f2c01102b601e45dfc6dd02852ec61fd840110ce35ac6ef80ed20592ea62ef857504c22ea40768a95057e1e6416a8415039642dc1fa4ba98aea0fec2d786cf10ce2f9410749ef8bbe27bc5d883fb177e03b454a82c7057e0b3c7ae8ddf186230bc4f0827117512efe20a89f907ea124c3bb902107760f541d7847d1cb12ec62ef83b1075a219c23b847907ce3d746188c2f0ad603b44db8a95058e0afc17081f313c22ec488349a384122efc5f485df17ea118c5f889a297eb2a541678ec3224a377a4d1c26103961cac393908920261ce44d187971f652fc62ef82d516492fa674087a51eb92efe0f9889913c2077c0dd8bbf0379268e2ef89a297cb33845e8c9930e792f3611a801115a92f260de85910bfd2efe1b8834b052e0be414083a5224a2dca231c5e914960f7429b83af075a118c23c843f081640b42124bb595d60dd4342854f0d052ec614b81ba975303b44db90ca973b13bc075879293f708b44fd47d18fa208424d1c0ed13452df614f825496f30844008907e945b1af4384813885a306440634085805628b404282d11e9a15d47f28b7503c6081466881c716db40245ce42d19832305c2bf81f313c2077c1b885751fca0b440de81bb15df0d2c14b83a495cf19ac331851115cd2bb65778aed0749283e5b68b6b074902165168085005627342ba8a0f03c6071c395872720261ce4107822d0b5e06fc1fa8799082a2df2507c02b010a27342ba81bb037a08b4107873720421e64246875d16f91e661678fb2810b15d401589cd13de123404281f31eba1e64107822d14070b3c0df47998e6e1cf48108a0e810b27344f7848d041206ec0de822d0696083c39b873d20421f14809878d13fa1e643ae840d14062de41fb829722121334042857f1132077c16a837105f2183c1d2862d0ad2173c2ca4085852e3694740827d00ba0dac1bb80bf010a05424f7cbef17e23ce42bf81f313c206ec0de81df052e0d2c17c89ee973b00340cc4b9987f61c5256ad07f041d26de2f082cb136d28b65168ad50056096c4f08f4d1f4615d47f282cf037a08146688e4914a7124c5294b9786062e4e2628126972311245c2c2a30b9d2dc616081bc945b00ac12d89e115aa2dc42468a2d16fa2de25c1c7410e512df6246802b16fa15d45178ec3059e06f41028c7f14a637ca5c0d02d057a0c7412a4b7d805615d407487a5001201746ef4b7993c2369424689e116d228bc7404b719e7209840158e3305ae2dc474f89fd0e5607242ba81e31f662dd616781bc96e336ec5b4c05d0e5d27862bf89e0945b28b44fc49a3859e268a5b2c18b05d12d7616a81c896ab19cc28083d6967f124416b8112965312341de4ad584b600ac2be89e1139a) (ReplayFast.packedGroup 6 0x6840d1832902991d360f8804c8e93069c0d0874384ea02f2389c48f20c91bfe1ca839f04a11b960d381a1034a22a44038099110d1b6e2f1846a8d9316141e746b182260efc03bc6ff0ed900f603b803d0daa1b6a357c5e105791ab616782b88d57178415d465589721184251454b8a8e15242a5864506b61952178c2f10bd618c2265c4cb024d1a5e02d822706d608a2312c1f905be077a021c04315dd182e0218a908b97010c50f45a5808629922b5c04315e1159e0218a288ac7010c3b843db80860f6a2aec0430e911556021910c8847010c2b543a580860e921e4c34d01d2446a1d0c60d0b8d0e765ed8984872f04c44854391a28a0942044c40d01110d9611a820e85db14b41b39112858b16d42db8a5a850f063437d810c84332334082887e838b23040838876828f176486c413f81d613bc0a740d1917624f40998936816f026404b8a5a8157036c02740a98b3a0cbc114408182ca06044d487128087034402140478fc21ce410885b10c99010e02181c101560e841c8827d008d01f61888212808f15740548555016e020427b80430156182c2b386b1008e1abc2c983d503822e3c03e841f0b3e15cc2ee813f028e20f413186e4827f22dc89a813f209d01f62ae80a90aaa02dc04084f7008602ac3058b8f0d5a22d46118c3717ae229c52285a100f9051e055842317c22d841dd814589ba41aa054c0a9016f010c0e080ab171e159c2aa8421016e051421189bb1619051605581c107420e4413d86b10d5a169437289e513d22fb42d48144816f2e3c58882ed163d02a602181c501030174040872e8087159c2aa841f0085022612d8a5a808702ac0408b8f008e1ac435783a1073a0e5c1c885950b26078c1ea808921aa02dc10281470152086481680ed175a158c2aa84a1123e010a10ccbad176e02ac1d0839104f62c2420a89c913ad051e04486af0d62011c2ca8391073a0e5c1d080ab21aa02dc1028ab3028e2f44107414781120e441ce8397074202ac86a825b028d02e620990ae816f1ac40239026811322645c78089043202dc2bb8c2e816f02245c78ae30431022644c905b171e1ac402386af0b260f541628899011202dc5ca8ac117da003c60340b7913202ac05b876706ca15dc5c540b7872e0e8412886ad0d561ce43bc83f507f210041fe84cd016e0c341e48665185a26e410740b784260844143869704661e12044c0ab170d02065c780470d621abc1d0839d072e0e4400180810b960224055842317a6435400e859511321d0c05c8b0d039e094420a80b717ae2e6c0474089808e1ac4357808914b240f2044c0470d621abc52c85cb00422f041ce839105d2007c5848b8f0e86022420b8bba8b97034435880470d5e164c1ea859503c602040558423166e02d45ee903d0d92121416a812a816b124c16b812a8103034405a820907420e4413e80b5010208b40a34365808e1ac4357901085130f541dd414785122e3c0a380470d621abc35686ab0ace155420f83650e9a16542c981e307aa172c1dd87670e721de410883f9061a13341e486651789172e104900504c630d21b2c6b10d5a05144f44289971e011c35886af0b2a164c0f183d505122eb43a690968513104c5a6414797da08645db8209226e1b920a2ca5b0b4e279205ac209072e0e84040889904a102061448899051200840a28081008e1ac435786ab0ac615542ca81d1039e02d425384a10bb6188a05ac5670aaa108435786ab0c4a2e8405a814685130d9402386b10d5e26d414445a58412269c817436581a206ec1028023028b020402386b10d5e1aac2b18555003a007c00b82890376078c0a2859307aa010c25384a10bb6188c16a8ab880870e741c8903d05d20d94021876b0b9616945db476b873a0e4481e82e900861ab45f6876b0b5228822e5c12b05ae16945a4436595961e445fc4289808e1ac435783a1073a1e020a2c39d07220074242903d05d2007c5c785670aaa0514144841f0e9a0d9413180b517810a262e58bc117f2413c3724145803a0e441048288810308241d08391028a007413e8145003e1ac402386af15ea06ec2c983d5003a078c0408c2695732ccc0958b3b13b22ae2599cb3313b22aca040c5670aaa107c3a68081169b2eec5a68c35a0f604ac16a82d70d9230d283dc485207a0d92613c5670aaa083c39b9009083e02040e38bba828b03440a24af5808e1ac435783a1073a2bd400e80170f012bd602386b10d5e05146138594828b08242b385550842000c5c783a1072241ec1408b1f18460bb405c814515ea023a61dc59d187540f602386af0d5617743104c038bae15ca5edca45025e24aa5c7cc0317b6300c81e8577171d422e0309114a1031374188907ca0f7159c2aa83a1072210941408080985f2e3c2098b8a984f0e841ce801b185d2e866138233174141d60b9825b018d24b6344892ca0e30064004506f944e0292836c64312d94136128808a9737159c1fd83a107220a042aa8425008e1ac43578b9b13ae099c06885930846412e1ea90449737159c1fd83a107220a042aa8425073a0e5c04082511736296c0688899084626ec86a4b9b9132272257ac3fb17ae2c7c52d89c915c722642bb8b9a816f159c2ae83a1072e0954205814513ae02dc57a826715c502de2008235016e2f5a822c415215d40ee2d8820ea07300841e846c9808e)) (q (ReplayFast.packedGroup 6 0xe7c3e189850a0e19d42f585a912a603440db825104120c4a353c03308760e460ad80d8866b068435486a7130216344c142d9873a068c1ca855f05b224ac34283350bea17cc47980f712450cd60d182d912560e7449482f7096e068c49486a70abe0e5424f86850ba617940d088cf06b2069c40d81970ad20e7c31a85cf0fb6249c14a833d066a0ccc47188f30cfa19ac2b6859d072119f62ab838f0ca619c63ad868285b306840d188cf06b2069c40d839d0ad20ce416c892905ee12dc33886f10cda199425b82f70d4a155c0cb838f067a1f6c31986050d0519c60d181a101ae155c1c78c2911b619f430c81a10346233c29686a5034e206c0cb890f124e0a5421e833d07ae1f6c3388634921f15a41cf85ce91b71a940d181a71036065c2b486050c661f6c19e86f1851a0a544718b85124d187e2ee80ed057e187c37842d98cda0e7416c866501ae068c0d3881b0342233c3a38acd006600c4487859111b51d1e3a388f987da069c0d2804e8e8f005c593817516ad0b662ab838f0d060ce435281a10346233c1ac81a710360e740cb8569073e181430a88f9020a0bac2e78927052a0e8c3a382d881af155c1c786410cfe035a4b4c1a70342208c14a8966921306840d18969026224221cbc1a103460e5a441c1a10346069443c8131110528ce0cb811a90df056c0c047c3825e142c4c2439d8342068c0d28889025e220208dc6a705ee12dc87640d78abe0e54320849f034e06840d185690c320e74867885501ae046c146829510de2e14520411b834624142af83950c82127c522850b068606844b2852d06ce069444f81a710aa1a8c0cb811b067a1f6c3e18a411466290c2c58a2b087612d41eb4a338abe0e54320849f148a069444f84b70bce18d23e1c197067a1f0c0d384a910a9046e0d089650a5a069444f81a710aa1a8c0cb82f305ee2654521858d148210f42c8876f14561f0425a879c81af157c1ca8641093e06840d18619073a433c4828a450a160d0c4b2852d06ce069444f81a710aa1a8c2ab81970ad20e7c2e78a41052a10f42da8a33083e109404a8a3b0d961acc1eb89a911f6035c08d8188947712b425a8a3b078228aa38ec10505d61c740c4439d8342068c32486450739433e0d081a30c860e5e1cb896aa197155c2b4805f084943260d381a3072a0e7c128825900b60232863cb6715ae10045b74a6385f20ba235bc48d14c50ede20983af07620f541fd86b7076d430e1bc82830b061a0a85dc29704b142a6289911aa14b03a418d82bca1370c6415e80070451066e29784a080e7066c0cf8072a12f09d40ee509384ce1702848c2a101cd120623f848108451b8620b82690dc1423e1e8844107a504360ba810ca0df41bc109508d8a1e102a807c3df201d421620b89f0a0f7150433e4ac18a1e0ebc2238ac0a0d70b3c2eb8600a0b709dc13783a4a09f03a4826c2bd05f20afa45ac369037e22d40de414588260514803503d88ee0eba326c4d708ba4294326502f8a2e146c1d8475185ba0b2415c431786b20c5c3a88186a04f15f41ee8596a02303a4897500583e6165a6cbc27d017930de89583ba986b069c0d1808c985f07cc0ef4c2d892224b2613c1a703420e7c1c780c3017e007413e4c23834e068c1ca839f20993086246848f16a530565a78bf98aea2d1a5f6c1a7034242125f0d08905111dae074876a97bb18dc2fe4bd7803a02f25e9c1a10346053c5954bd1868619d25e2c5650aae160c2c284a6978318dc2cc4bbb8bae0aea5dbc40d017d2eb636a819897430bf40ef40c586020be40ef40c38186000c0624b9b829a144c0b84b9587ca006c1e745ef8b2a165c26383050bde177431f4b8f905204144034257975e0b5c59e425384a60e4c12b4b8b882a211a5c3c2f903792d46029804d0976113c21144a9852a10f43b7412185ee12dc0908b5101ad12962548551094918c604b83630311064e17b8630831f03b42f18193031e0afa0c9c5e301da0dcc45381930a6a11ba5b0c5710ada07840ef82bb057e0dac14c8301059a0e925a6c4c109720f425a4c54f0ab61092125c24b049a0e9259dc3750a72187c3414681869e1a0259bc57f0b2d2cce247845a8fd315fc0ef41f183e200642bf89e1037a1fa458fc1df06e20be40214b1180b6091c1144b0d88521a142a785110d0619aa584c37b0a82064a57ac511093d2bbe1208aee95e307cc18281bc95df09142bf81f3042a076c1b481bd05f20e9234bc2470d2d2a462bd81468d2f089c114869715212b8e26384c3075d2b2e332866b0ba61a12560c52f084612ec25c83ae8ac714bc2b14a91848e40dc5108a91037d1c0626b87009573365c33a4ab3800608a411381bb037e28a41a28ab295230d145484ab386d62a4614c83a494cb14740b84a598a3205c2514c1bf060206ea100c201037928861239037060206fa50fc70d0efd1b2601086c893cb06ec1a581bc93af07cc0dd49c980420f4a4ddc4d708bd26e621f8424936b14f433f49a78a7a1a0a49ec585182924de08a803e842f135c10b491f83f630822b1c4bb0ac522de20b83f88f5f1d043d748b585f620f2454c22b107a089a453c3730a76065244cc4170dc30fe437080a490ef0db40ca483d853e0d1c1d247e189ba193a3c2c1f30afe16623c0c28f09e11d0e00e87428ee32cb4554874d834e069400c874c8ed7) (q (ReplayFast.packedGroup 6 0x12dc0cb81a103460484461850302f6046c30c85230f3a1f043ec82f7034e208c4b386350aea1a6a08dc15d1106057c48481a10346048446185030aae065c1c781790d06181408d417d8d06155c2b4841f09362ffa0bcc12103420574290895f121e25a428f89631106057c48484b705ee069c41181a31186155c2b4838f0d06181431987d90722256c1e08bb082ef1d6c342866882bf05ec0d0812102ba068c0bb817902be147c2918963070218620bdc1a10242035c0d183950abe1a8c3528a9f0c32236c4b54179834204840d1815d110612c425684b512c2258c4ad83810c3205e42c589690342259c0bb81a71046155c2b48591126600c406c84350f821dbc2da895f0782107a0bcc1a1034e208c0d188c300da0e9c4ae41778342069c411843d0876259c2c5895a82bf05740d081a30242230c28181a71046220c0cb879d0a9a1fc411f815f12ce16342c5893312b60a44353415f82ba06840d181211186140c0d388231106035c1ca855f052a057c2f28685072e141c2d3895d02ee258435383a712b505de0d081a301e6230a0afc1a10346230c1ca855f17a225ac34285f301e62582090c15d1106068c1ca855f02620484342815f121217cc2fa890101ee23c20afc1a302ba04c448785250342057c30c86a30abe0e5409086850bca127c565888305ee12dc2b6862d034e068c4098907087a065c2c986350fb21e7427f84fd11fe0e9c4804121834e068c0ae81311026243c483843d052a06840af86190d460484292888301ae065c1cb86650a0230a40bb890905ee12dc1eb879d0ce61f6431a4177834e068c4098747159a00cc01888fd0b2223620afc1a302ba04c42b4839f02be173c483415f82ba04c40d1817b11ce04840d388130a4a220c2ab83950abe0e3c341867f02ee181448484b702f2140448586850ca617940af81930c3618743e7890311ea23ec085863082f704840ae85250262220c2ab81a3072a157c1cf838f0d0619fc3028177121212dc0bc850112161a1432985e502be064c30d90c30c3a1f3c481809511ea23ec085818882f3057444181a7034604c4409843d0a4a28ca0bbc557071e1a0c0d381a30262204c21e82950d5214944418197072a157c1ab838111ea240c08282eb168e12b431b8685169e2d541cb415f83460e542af850109fa242c48085f10d0904860d381a302ba04c4409888303420e0c1b3817902ee0d8c1af861911ce23d44878357120e242421e812100621f6c46c415d85b215a41cf8259034a0b6444f81eb148612dc17b8313034624140d38855034225940cb83950abe05f45ed849f0d0a05ec0ae815e85db15fc86c417b834225940d183670cfa18620afc17b087a0a540af83d682f70a540bd417d852a0bdc1a182ed02f705f40bd8387086a21ba176c3430a1610f414a84b705ee0f5c2a68179047e21ba0f5c31305b2069444f81a3120a069c42a81a112ca035c2b2839b032e0e542af833b03d60bcc17582ef132a2834500858d06ae290430c843d0a5a0cd4342863f0b222f6c3028a2b0a1612d41764335834a227c0d18905034225940cb85e50bee17d451c8bdb0a0a12c455c431385b215a41cf86a904b3173c52041eb85b20e8c19d8313034a227c0d18905034e21540d0896501ae065c1ca855f073e0e1c3ab835d086a0e448a5840514560e744ca803101e628e419a868517b6162c285850703d629040d4843d0b5203644d6806504b10e7616c83a306760c4c1ce43a3834225940d1836706be18641ab8a0c8677068c16c8905034225941ca855f06760d0c500861517b50e760d2889f034624140d38855032e0e1c1c8859114550e4621a86a6866b17942f98bdb0a1619d2189c1a710aa0a4414a89950b1a290216cc0d7034e06840cb81a3073a0b64097833710560c4c2a185490a8e12c425684b5096e25f44bf896f13060cd41c0861907220e8c19e8291052a24d42c7898087470684179859112690e462b2839b03421fec3f9868f0c0a18fc2f285f307450e062ab838f0c261a0a19ac1a103460d541ad895706ae1862189c1a105b204bc0d3882b066e0e741cd819703460e54189893500620a4417983350c32243c4c086a9087a0e041aa895706ae260c0ad80d901e21bac4a990eb080a18d41e285e512b10e06179829100620e1c21a8390866b0e7417981a7034204bc415829100620cdc0cb8569073e1a8c1ad838702b610d406c843d0bd50c4e0d082d9025e069c415839d01ae065c0d183950abe0cd4189838105d60bdc17789571306254c2c68981087a0d5c30c84a90c0a185c4bf85270d1e1fe43ce87c30c2b17d434244a98342068c09783570c32069c415843d066e15940cb873315be1f0c4c286650bca30f433a87ef0fe21ef43ce868d09510d5e2ab838f0c2a1a0a189c2d9025e06840d1831306ae0d541ad894b12ae18643edc1cd11c61f6a479c5a118511f6e2ab839f071e1f6a471c3950abe127c46dc67d0d091f6e341867f04fa1764378c59d0cd10c4e16c812f034e06844158569073e0c4c14a85eb8b9e2602189c2d9025e0cd40d381a110560cdc1ce8197070e10d4353896f062616444c143a38cea2612189c2d9025e06841ce81a71056065c19a8337070e10d4353896f0b1e26041d1874b067a1fcc3ed83950abe0c4c34285e50c690c4e16c8337025e035c0d081a3072a) (ReplayFast.packedGroup 6 0x2f4c5808b63020e27e20bbc6370b25057631b8594823706840d1815101a22dbc0d385690abe046c205412b8342068c0a880d10bae2ddc0d081a302a203442ba8b6e8243276c1df40d9834e068c1fd90c70126428486440b3824204ac06c80b2823742842bb8b5881b3157c1ca88da816703640ae83370256048405981a1034605440688b6f0aae069c2b4838f16e61a0c2ec86690b3a2d9c5af817702f2169c0bd8b0102fa015c613840d1762046c52d417d83420e542b4855f073e102c12a893882f7105c1338a5a82f3155c0d381a1072a15a41cf8985105a2504281825500ca020404a8417084a25e20bbc337034e06841cf838f0b52082c11a8985105a253c2818081012a0a020aec0d90342259428181a7104604ac09080b3034605440688b6f0aae15a42af838f16e61a0c0ae859d0ca62d9c5af896b0686169c2d4895d202a102c20b8065010105762ec83950abe05da095c1210166036406881a1034605441ca855f159619945b9859d025625b42db8179128d04ae0d081a302a20344059812116e60e542af8acb0b3a03640d3839f071e0cdc0ae8503025620bc0bd8281012a0204032806b04aa250a0bdcb5f03420e541cf895104ce098c1058b0116b6250c00e89e104a104ae5af8b6716de04ac5b9417996e616d45af8b67034e06841cf838f050205ec4138c2700ae2b5c863817882f70e7c1c7827d0abe0e5434285710ada17242ab8569083e0f748138593039a17d415c417980d60b120aecb6f16e62d7c5b381a1130e04ae2db85b514b9048606881a1034605442ab838f16fe048433f812b0c8e19144c3412ba0da2592090c1a1034605440688b7f0abe0e5424f8557071e26144b586490cfe263206bc25b034e068420680d6816703440d081a302a20e542b4855f073e02cc24f8b7f0b9e259c4c08647131102ce0d081a302a203445b7838f024202cc343812b04b6243c4bb89a716e605742ec866d0b8619a43d987b50b3a404c3628b6716be40ec1fa412b834204ac487894c825702cc09080d10342068c0a88557034e0e542b4839f071e173c341896712ee17640ae866d0cd216745d8842516be007c09540b3824203440d081a302a2155c0d383950ad2157c1cf8acb0b9e2dcc2ce896712ee2d7c20f8425003e02cc4a6812b817a082c02b8255127d02ce5b381a70346096c05987b907f60234863412181a206840d18151072a15a42af839f071e1034095815d1596173c5b9859d1302262c2dd8b67129a0fc4140812112e505762b4839f0b9e06841ca855f11b6262206bc0c301ad04ae20680d10342068c0a885570ad2157c1cf838f0cda19942e78b730d0626042ec86690b3a2d9c1f8841712e62c04090c40b00ae309a06cc1a1034615a41cf80d90b9e234206cc1a10346233c461815101a22dbc2ab85690abe0e3c5b980d911aa191c2d385a916fe231c45d86650d061764334859d16ce102c5af80830242103420b8c27160104862ab81a70342068c2b488c914b62ec4212811b84b6007c05e40d98342068c0a880d116de2dcc1ca855f093e1a1433e88d7159616dc2da859d16ce29745af40d781362c02068c557071e05e42b680d10ce203442f281790ada04840d1815d023604d40d381a10266202c48788d1087a0a5435481a510e6035c0cb83950abe1864565835b093e235428083390cea1fc43f9857f0afa1e7419e8bc317f612b425a82f305d604aa068c1790242068c0ae811b026a069c0d081331016243c468843d052a1aa40d2887301ae15941cd83950abe1a1406888d50c32140419c835b01b212dc2bd863f11a505e609081a302ba046c09a81a7034204cc405890f11a210f414a86a9034a21cc06b83950abe05e434288d50a020ce406886190cca0d6c61485a7118e036425884b511960e9c46240d9834206940d188730aca065c35983d70fea0bac17b868f1182234c3028ade81a3068c0ae811b026a0684099817b117e157c1ca868511aa0ce42808121034e202c48788d1087a0a5435481a510e6035c2ab81970ad20e7c1c786830cfe05f42ec86690d821b2c2ce914b135219dc2d385a9118e0344205825100ca06dc06c8031117105ee08d81a102ba04d409981a30abe0e5434288d50672140409081a71016243c468843d052a1aa40d288730aae065c1c782ef02f61a0c302817d0d860f5c875835505e223041ab88d282fb068c0d081a510e612b425b88cd0702234a0bdc15d023604d40d081a30266157c1ca868511aa243c46880d70cca23ca0bcc1210346057408d8135034e0684099880b121e234421e82950d52069443980d7032e17940bc88d50a020ce433a87f10f3a12c425684b71196233446985f7070222fc30c82ef0a9505e62f281210346057408d8135034e0684099880b121e234421e86a9034a21cc0cb81790bea17e446988cb05ee12dc27e874482f3157c1ca849f0242068c0ae811b026a069c0d081331016243c46882950d52069443980d7032e15a41cf838f117e0ccc17781790c322b2c1ad859d070e0cf421a87fb0d2216dc45e8281012a0604032840b04aa231c03780d082f3157c1ca849f0ba6057e32985728243057408d8135034606840998557071e147c29184d509a61484466861902fa232208dc1a7034215a41cf81211046046c21e85cf12cd046e2b4839f0b9e0574441815f1212)))) (q (q (ReplayFast.packedGroup 6 0x15ec0bb415d8af6057219dc01d212d0ce62f186ee866f0fa481e43358bae1d42199c52f0ca90c5e2bd86248627017c3a4430b80be1d0a17bc5d70d590bce194908a85e3018461842ef8afa29b2068c36f01a10bae2c289c885b315f45ca42c586f641ea148c585207107c63a681f084b301843b540a980c202a2128c0ed0db508fe18584ca80971324025423d8bc62c92105c5e3152907ae266848508dd064e2eb82cf0d5a0c343e8418985960ae20c1c04f03030c1c093417d86a6145c24f4179857e0d14169416188820eb2095c41904d21faa08fc31920b504761b882e8823713ec2a784f881b3124c1de40d78bae17fa068c65d019f14cc33f40cd852a10f436340b782061bcc00040b3891e1f8a044c1a7034225d4431809713c5020e1cf838f050102063de85cc807b1a2430840358ad2068c04481a7010208b404580570aae020c21281a3010208b404481a703420544068803d16be022c5b3809307f60fd43bb907300ae2c0401a88510416028a041c1a1034605440688089010208b40d3808b00ae2c045b3841716e502060448065006a02cc0d081a302a203445b78a99034e065c0d2808107f630d402b8b6716020ff41ff80831036202442a833706b202dc0b288630e1e42ac295841511f61b045b181850e2a0474556408381a206840d18151011202045b383f116de0ffc1fe8065006a02cc54c81a7034a02dc40b88050106214205bc08101120fec61a80570aae15a4212408386b2149419b81650ea61c3c47d81190309020601a80d10342068c0a881a70102213c42e8193102a03345bf4081807a0e541cf808104a200d406881a1034605440d3855f0106127c5bf80b7019e035c323864310b1035e42b864910e1033e2ab838f0cfd02de06881a1034605445bf855f072a127c01a8b6f034e215443586450cde21b45bb85d7059e1ab41ab85fc810702dc0408089010600f40d081a302a203445af8b6707ee1dfc362820f16e6096c0d381a102f6098c5808bd716b502de3208081011200f41ca839f04a2019401a81a1034605440688b6f16be02cc0d380b71026084406780d70e6a0d0c42c87a30b662dcc1628b6681af069c0d188130c820e542af80cf0686236c42b40cf834e068c4098503034a200429285650abe0594387871709be114c07880f31096214c1678482816f03440d081a302a22d9c01e8395073e02041288035019a02dc0d381a3072a157c19c8333103a20441678684816f02cc29280b306b2190406880b70e321cc418a40b781a206840d18151007a2d7c05980b7030d033605983590c82022403280d10a060cdc0b2870f0e960c52040c08900ca00d406881a10346054401e8b5f0166069c0498833107220341fd83590a4a0204281833702ca190438788fb0e2e061c27080b782f62dca044c03501a206840d18151007a2d7c5b781a7072a15a42af839f15ae095411a840b218e20d2040c1a7072a157c24f8b7f0c8e20ea01ac0d10342068c0a8803d016600d45b383fb16be069c0d190c7012608b40468057075a2c0404b820f0e6e1cf4810901300ae2c041ee879716c500d60d081a302a203445b7803d16be02cc0d38035045a08cc11a8b5915ae022c02b8b0116ce025c04c81bb07ea1ddc80481f303c605f201ac0d10342068c0a8803d16be02cc5b781a70ad2157c0668b67081602dc0328b0100ae00d4556801717da022405e403596be02dc58081a7034202041fb87770efe408480486c5041e096c06b80bd003e00745958b6316b60eec1df803502160722040cb5f019e02dc292857516ee02042d9850101b20d6419c8647030e12cc33a40d996be02dc5809015081a309a040c52515320e6c0d18395073e0e3c0c080810dce140c27e84cf11f6283c0c3847d06b22402067c7a70f52404c36283f501ae083a040c1970346069421e81810dce26a447d86cb0306061c08e837f06b2020443c40cd8342068c0a880d1075a0f741ea8b63019a2b5c61a8b6700ae411458040cd81a206840d1815116de15d45bb83b1071e0e541cd839f08fa283c3678aad001a0eb41ee8b6308e200f40598a99032e069403280cf019a09544ff88dd111626cc4d5851f090e0584281811f06b20f5a01ec0b30342068c0a880d116de069c06c811b025615dc5ac83ad0d9e0f74850817907aa2ab45b18ad7001600f435f86b50e561db40c483ba8257046c0d081a302a2034406c81a7072a157c116809315ae04ac035891511fe07ac3208647093e245a0f5c0b3023606840d1815101a203640d3822d01262b5c095806b122a149447f8b6f047a08245bf83170b3a026411490cb122104ae0d081a302a203445b7811b034e08b40498ad7047a036410480b30aae15a4427885d0a4a064c18b812b012a10920c9c1a7072a157c3208647093e217a095c0b30342068c0a880d101b2046c0d3885d0a4a213c5b7822d01262b5c11e812b0412155c1ca855f073e2dfc18b859d15961bc404a884103261a120c4c40d0342026406b8b010f9205f60e38b5a82f303440d081a302a22d9c0d390a115ae046c09580d9041202cc2ab83950abe0e7c0d2818902f2226c451887b0a4a05f419b8b7f062e167456586f1012a025c34288930327430c885418980221f4a0bec3950abe06943208647093e22920bcc1e3034e06940188aad009a000c00280170036) (ReplayFast.packedGroup 6 0x1422495c34d02e124a60a88927869a296223dc47b1199248e00881989243098c0e344b585f2152425a90ac922f175c15e491581da178c4ec818d05aa1bd415d890f85820402485c3e70b2d24264838e751cd6135c7344907a1ca137426d8efe8f831f047a98e7d09ba3d023e0c7c109b6135c73d47c18f823a1a482c5e315a10a76221829c83730b3c0dc49038bba0b942c1862a920308f4531820a91ff1ddc47ec7ab0f6d23ee00390ac91eb082c357811a91e703a40a688f186e60afa473c559094d238e12288db859606fa46ac1ed11a917ae05e85eb01810f5e2f183d691b3146488d48d786520184111472f80c21cba154c2a901c5235612081ba91a700142eb82cf0576234645a82bc919f1754002856308d523362ea846c8203045400681009197175423e846a918b143425c852f0845158e2b183ae91870be417f85fc8ac70ec42b1846c918314dc21243e187c22a8c2c9472d89b619b21bbc4850c550a5e14b83768d5342cc39641d7889e42420cec35f033904760eb811c819b1aa4066483d80be20f2398c05b0e6113562be84d4917f15fc3a548bd801a24da1f8c01907e122e656083b08627017c18945438b06150a1fec5db07f915262ce8548915315f4807437782ae0ddc14148a5814a133418688a382e6055a44fc4cd02ad215e1318dde868300741a045a58dea03fa189c583003a09d418985a510ad226e2268b84895b15fc0fd84ac907b16742bf883c8d2f016c34b4857867609d442b88a88ff31fe440a47318b3a1cc2449c413126120568109009077620540e3483d862609d40ea833b044e0c9c0fc883c910703a4751487981d23a72439c0e91d3121c616b8a2490df160c0a3486d8af64372435c60f07aa18b42cc47e983e61fa242bc2e704f20782352c44910ad1a8e35186a50c95217e26b84130e2521761ea850890b3166442bc2a70b9d21563c5862490a717445ee47358afe1cd2428c5d10c6e17ea427c20516e9212e26d8f9e90771cac80b481d8922207241cc4db10671244898482f89b20fe2416c6b50d1920ae15280e4904714e427a481d85ae1fca40dc6890e7d20560f18c00902709846e7481187f60ffa406c49113fd20061bd86828ff7099c03e47f98b9217023fbc42f20a11fd62178a248fe7135c01e865d08bd18a608a8110827b05d409e43ff89b218a41ff47f184ce084a3f7c6b522621dfc3fb47db819208b488e47d9a07e27523e9c4d913e11f46131907c8f9f27043c747c389ae42123e0c4d91e911efe29c867e8cab19543ad47b98f721af2336c1750cda1af232ac5710ada1efc31b83c10caa18823dfc63702ee166415387748f771a8c3dd47bd81d237da3dcc6fb02251ea63a0803c8f4f099c4cd45ff8ba217fa3b7c2630d7e1cac39e876e8bff18dc2ff47a381d237a23cfc2d503251e76131876f841e27ec0e3476b848e06fa3abc6370c411d0e188870e89ab08141f2874309a91d4626e83f68e9700140f981df055a06f23a4c6370e8f06fc0bec5ff02fa17f23a2c5e121b11d0e11f85988e6b27840f981bd163e06ea399c2d703911cc634b824709a51c760038247144206fc15882cb20b6088a38cc59d1ee91c5e20b86a68e1f41fc801470381d237aa378c0e91be11bae0748df28dcf03a46f646db81d23792365c0ed1c911b1e0768e3a8d8709a405246c181da03a46c046b384b60b5449e46ad8466083a353c2670f7d1a462179016883b107420d84228d1f0fdc50f813c8307060c028468d89b21e3c3bf87f70ebd19f620b87be8cef03240ac808c8b8b1a1c2e2467581d23a22339c72b039116a635f85a88ce308cc337c26715a919b6384813c8cbb1e343e546558c4e0dd44da464781da380a321c47508b9190636f83f68c6b10544f845ef81da17ba319c415208d18c607680e91d4d0bd61fd82f48c4b123c3af461b882a1efa30cce4701d637c230ac6b5082a270a309c77f139917d611a80788be708d410845c382ea170a2f7c0e91bdd17ae29f819085870b0c05b44c188ea2cca050d073014102ae26084c50155173620c82690f7d170e24981128b6f096c8568f128b671064133817520dd027e04f81e3019201422d4c73d140d169e13384190785169616f81e08b170b54089454d83c601322a5c48f02a5060606d80050301152619582288a8f13641ae41818156060402844c9899201322a1c2e50bd914ae17286268a4f123c1df452384c62b5228fc48f20d22cca28ec3770321116626c86b50f1e1162284c48f07791326091812709920142283c54f0ab21282282c08b011e147488d4503874a441c2b284a08a0314c460e44fb890a0baa27cc62907ed138615182a9011d137e04589a501211356002870289a7068c0d3808a899f0d1411e44cb85ca076a25bc2d306560be411e44b586e2010a259c49d084912c61bc8622895b00640ef44a985fa049a243c3770329110624a83e305210d1e1a38092886b144421343fd81da0ff2202c2c302010ffe26c83f687fb0b9415d43f183f6014a1ebc0ed05750f16188900287470c34105439d8656082a1cbc4cd06710e4626c904087071dfc1fb438186521e7a1bfc15906c708b4048435d8f1611720cfc26317e106760ce871c823b0bec08e40cd833e03321adc56f0bdd0d5e2848a1286ab01642d24161887e05821a1c2fb170d0cf6005892082ef)) (q (ReplayFast.packedGroup 6 0x202a35bc1a1034601bc04c806d11751886079806d0c4103ce0d381a3106e01c440b404d8d6e013407986ff0aae15a41cf838f083e1d2c14081f309951d2e02681a703420e541cf801d205602fa35bc04d004203cc2c186ff05ca30ba079c04d01e61bfc3a685850e961ada3a6c0f3009a0e541cf902b12f91ade00e8395073e40b412a41d18aae06840d1855f028213c4074819380ba053a079c04d01e61614010839f071e064c14081dc832701340f986fe8243105c13387b681e7013437f81a903a203cc3b88afd167a2ce45a08415001a308442340f38dfe01340e885650aae129c2b484210e9a068c41f89ab03262aec5528abd082a1b9448d80f30241064e4d581151326063439e90570dca27645858b23162e0b5435b8193164126ae2478493183520fe55b8b0f17ee2f9c08a84910dc907462b2804d0aae129c37f874d067213340e88ab717c600344d541d18dfe15940268557094e0ce40e884cd0e9a20fc60a8493181a2b245918415136700344f8483f8aca155c2538339099a20fc57e8633167920fe37f8565009a155c2538251067215a421084cd08e21d3441f86e50c6625be08a8aba907f245455241d392de2cf20e8c5e301da013437f8b75059e245c0e983d70ae6074441f8008935b2bf44ec8aa493572c3c8428bee83b707cc2bf81da8f8b40843e2860f0c5a26a61de83d50f09269e0068bac912b1054583484389822cf20bdc3fb1219052619684ef006901360bd804d045a05220dbc26117a905260d381a10aae15a420f839f071e09f40618003036e26944b58149108609841338bb89087000c0d381a1034a083c44a884312921cdc81083bb077e0f540198107009e2aa20a4c39f071e09f40d181a517de0524475889501de19ba4d2c9a517c626545f749a5882a1064602496b873e0e3c13e85570ad2107c0d081a3034a2f2c5ea8bc7166a10544c788eb112a25240778969820e211a4b3ca07128b402c51241b7834e06842ab8569083e0e7c1c7827d018606dc583483f8296197c0a041b7963a06dc585419f963a2c2c0cf8b068faf03a40a746218342068c4758097119105ee1ca839f04aa069c0d1808d07f6155c2b4804d083e309c1c7827d045a05ec4b58bca82f705ec5f78c0512ce2c720bdc5570ad2107c310817b12d22c3a310c1a3034a2f8c5d78b13083209a42d4854d91d603bc44a404d834e06841ca839f071e0954026801f00ae365a026c04d045a069c0d2877317aa2c74561800d0b522ee20a0c557072a157c1c78140841b271c41f8099128901361ca839f0a9a40ac0264141866213dc01a404d845a01340a0820c8a9b08b40268141073e0e3c13e81a7034202f4106cb0b160e06de131820f0e6e402439e81a7034a264c490854d1549050600d801f154a2c2c583800d0a4501361cf838f04fa1bfc11685650aae15a42af8095084a05042c085dd0c421f5c026803501120c34196820d05aa0f741e783af000a29c4241404d8aae06840d1855f036e13cc07487a122760534001804c8faf160424d90a28c4305042ee85810aae15a404a84250dfe06840d1855f071e19fc3eb80ed09360f2c1e9862b0c420ce400184f7029a0aac2c881bc8faf0e3c2ab81a103460e542af84f1006a0cc4074814f0006155c2b48095084a05042c09128828315a45c28140841b263c12b81cb0e4e1ce41068bcb179e13645af4257975e2ecc26c8b5a836f155c2af84f3065a13c2026c2d5131e1bfc11681a7034a06dc0268257041e1cdc39e900920260aac8288035175e182626688b682830e3c2ab8683131e15a404a8425073e09f437f822d0aca0e6c0d381a1034606941748141112a210c475894913d6271c0828b3d12de2d4c1fd806d0c121a2456989e716ae1f5c4f7863e931f0e6c1ca839f071e263a12bc5570ad20254212839f071e09f41cd839517962ad486a841704d200c20a0c39b071e0ba40d381a1082e05046068257139d263e133826921a900c60d381a5112a210c018898e8faf069c0d18007011902260d381a10fae02224cac413082e2c3a4c6cc3f041d262e20c83be9313123c8984987840a01524c0c0350aca155c0d083950ad20e3c4c04985a0fe100a4c1cbb3179e1c3c60b4981866203a41aa497d8aae069c0d08569003a25de20f80be92e71334186803492df2d2c59a817b15f925b605e80c3003e107a4b5c96b17de2c3c0bd8bc692d70e6c0d08395073e0e3c0d2896917aa43545858b35082e09a44fc8895020e25224b4c967163a2c1c131841314b5259e20a817b14b609845dc49658bba0aea4b1c36f066125862eb8a7092bf1454241495d83de0b1c0de495b8a6e128a0e9c56f03a60aea4acc58321390db62f180ed06da23c2150c1ff0541049e4a88126899f0b9426783fc92af14cc19c44cb8b06132a28bc339120a12e429b84a6885310a434284e30a2e24124a9c1df0532078234fc6830d3e14e419c430386060f5a4a8c4bf098a11aa4a7c2a501cd253602c84f692970dc41b5838b07120b4c2eb82be928f0c74357484b92863a644258f949287250c7d484dd1d35250e26c84d71d4925060b88a650a320ec2228c127098a0eba1b4c36905d10eae23883aa85531144154493f80b6091c11141fd83fa06ea468c5d7059e23421a8c29f06a124de2388a5085430a840dd49358922116a499cb331416) (q (ReplayFast.packedGroup 6 0x1d9c3b4877920ae0fd45ff8843181123763a5804d09a6015c40583fb178e2f8c5f78b0f04ce40a2463c1a3034e1d2c850804d09a6015c509855f0aca0b3c24183af07ba00c44d28b0f162e2c4c58e848f076d1d2e008874b002a2b6a3a5c74b034e06941f68986852315f42b2855707360e7c31f84a30b3222a41488206917704540c686f501f9222e40187fd10f701b443ac0710ffd1ff60d381a3034a200c43a806f0ff904de01886bd0e1204da405c1a70346024c046805b0099093e387826303320c3412746a990161aa2401c1a3034a21ec0d381a5111601ac401482580622c4c0ad813782ea04dc4b9821c9017069c0d081a31016231c03588249017069c0d081a300e201bc405487d96261374593486389ae410241ac03110c62ffc41a8c1e90c700c4336872d09b2304242dc4dd208120d626e866c904315ec31546b7834e068435a899b0efe096c1fc840d01851aa60d381a1034624e445d806d1041195604e899a8c2b069c0d1885b135e01ac4884545845a2a3a10ec1751459074e5af826316e5052e01a85570abe13c2097c5570342068c2af80350a8a053207ac40d13e1026e2ab855f08a6135c278808881071aa40a14067802a44c2018cb3d00620fec0d381a30106019c5a390c90802218a033c03107f6069c0d1806681072cf401883fb034e068c026806781262b4c2008b4680632cf40338031166a01340d381a30106134c879805716562bf452183f50efe1b1457e85570342068c2b48b4b084a099c4a488eb025e084a041c04d010601a602b84d280cf01a40188b35009a069c0d081a3013603d409f893911ba019c061825b041e1cf480983f7099a04c401a832d1655019e04d8031009a069c09f883515a6068c46e8067081a271209fc5690abe102a07ac09b0062074a04dcad300622902034c031009a2cd45fc8b4f00d22604569809b006201a401a830d16ae2cd45fc8b4f121a135c5a0847d120901a601881410aae06840d1855f099a13c41fb80eb0efe1b14034814d129a1adc56940698282013459a830d029601a4108409b8462280c5964069834e068c51d808b15a500c62ab81a70342068c2b4855f0caa2bf40188b39084210540348b57136a03d427b84f100c203ac0a6813f15a6102c42d8911013601ac4ee8215135d04fe0d18b47034e42842bb8b2c81eb15a42af821d006901a632a8afd00622ce420a83f50ef6415c3bf85570ad210840d081a3034a01a401a84cd0c2a2cac030813f1682117435a80f501f621f230ac069006a155c2af812d148a13ca034c65515fa00c459c84150aae15a4210855f065e2cac30a8069148a13cc10ec089149e087410a84d30815291632a8afd00622ce45fc8b4f208a0f5454e4863a1422b4a034c1a703461334431806915a6428400a8b2c806300c44da8b5717f210c45a740318caa2fe45a783f70eee40243d58031086315f486d403195fa155c2b4839f071e10c4010801b16622aa45a584250506105c80b826903c600c2218cb5715fa2fe45a785570ad20e3c5a584250cfe291420b843116a529162ab855f0ba216042b983d3093613c401a821f011110c60d381a10d1210c43db465597f22d3c0d381a1004e017c5ab89b5148a007c05f80bd1696103412d83f30eee1eac3db865516a529160138b57136a017c5158017155209ac1fb4a43882e2d2a4dac4cd09ba135c5958b4101d626d203ac15b177e01d2520cb35147708d45a3406980ca068c2b4855f00ce01a42058910908306840d18840943f01348794a138346069c0df90a10099210602e814c804f017c013407b8afa1d12013c027002e23e2013c027003e15f42ce85650aae292c43686e90945009e548807b1426069c0d0830b0aca155c0d284a714761cac5208a43143e2e3c0d381a106160e6c1c782e90bc20cac8568a33006a0afc12d84cd000a02fc2068841108e009c0e34a439482069c0d0830b07360e3c1748a3313562762520c1a703420c2c1cd838f05d2287c2f0832b146600d415f8b41099a00145db90649477264c03d4a398bc20cac15f4a1f87360e3c1748a1f14670cac11e4a1f984226ac5a04a1380f62ce40d381a106162eac856825b13261cac51f8a9117ed01ee0d381a106162ac4509832b215a03b401a8a1f099a2aec03d8ab7034e06841858ab104b6072c56190430e5528ae2ab81a7034215a44bb407b834e068400f80bf017a103412d807b0395284e50982590aae157c2794a1f95520b5416b9117159119ce36b867294270cac01a4a0f85aa2ff2506c47104a1280621781c693df105c4174863834e06840d18817104e04c4431494585aa0c344a249e7802a2c120c9c1a10346064a4f1c01304622ea24f0cb6302b62b924edcb0716162a9458e898f801a1dba0dbc98f036d273e83f807c933f002c35a420d834e068410648e98af6427a420cbb320ca2eaa310c1a70342068c31088410136267c03588e88137025c04d897093931ddc3bf90090d8a289484389c785aa0c3411e4945928a421a44ac895175d270e2ef82ec936b06840d18061029d246e6048579171920fe0d381a30ad2157c1d690a1081520de0f381c69063003c407c1e717f91dc624180448e9b078c02a474b801a004455046ff8936417a35bc0110d6918860d381a10c421adc37f80711042027441846ff834e06840d1880f013a) (ReplayFast.packedGroup 6 0x224018810316f62d8c5b38493108e104c5b9410380d20224018814b033240840818027026e036409783d5107d04de0448af71646056c09b412f820609ec097847d07360e54169839c8207026c13d80890062052c35e86f5033240841cd856500d204bc23e863f0bbe11c42ab84a7072a01340e2810301b20b0c1ea897d000e11bc3c282d30416197c869410395ee040c61c42c3a04200c404481a1034606942498291074e2b3c0ad82c304321f1458243a78062124c3ae89a912350a46018849318121d7459041c5811209ec018814b0332408435f872b025e11f403483a7052230e45ec8bbd038a21c459043a780d200c45708add15ee21c40e28ace852301a40a5804d011200c435e86f5033240840a187070d7e1cac0978471034e0694081849301b20d840e283d5112a209416b87330eba1d344d6410381120b0c0818b9f058206fa0e2c031034e06841cf838f06c2103413e80c282970e6c2b28069025e09ec23e863f08e2026c01881a103460e3c0d28bf715ca052c4f08bf3004e01345e38291074e0ba45d582d703890e9e04d808913ae0b0c5c44291813601a42b28557094e00c41cd81a70342068c1c781a511c2086440c806f046223dc4898b8905d20e9c3c2427b825e11c404d8069011200c413d8bf717ce2d8c5f1849108b109ee03480311356155c2af84f3006a0c3404486bf03321af439e902120ae09ec22d8089034e0684423840d0eba2c5c01380c315f62f3a13dc45b17fd04be03485650aae026c253812f036e00c40d381a304f62fdc5f38b6317c62b9424884d90fbe21a4036892484f700c40348089135629f20e9c089006226ac0a941b78bbe119a0a5c09b01122d8c4f08137161d04be03485650aae026c253855f08d213cc2b4840b025d026e034809b006a0e6c1c781b705d2102419980448137026c2be827b0ae601a42b2839b0ad20e7c0e981bf059e18fc0a5427b8aca157c2eb85e30ee1074e10d804c836f155c2af8035047a13ca04dc069013606dc2ab8565094606940d3877307360e7c1c782e9040e15f41ee8a4b0522166400285d7008a17dc15d41b78aae1594034809b0946102209fc0210bd1026e04d856d027e01a42b28557073615a42af839f0b9e13dc482847d0c7e415209fc06907360e541c7813f120a0ce423e82d307ae0ba45e2839b0aca01a431f8569073e052e2e79054827f03b41cd83950136197c47a8a9305a5026e2f186ec80d3052c034849b0b02155c2b483dd0dfe0f2c00f842480d3026c0a580890aae0e6c1ca856911d21674026841f027e067c16980690376197c0f1823d05aa0b945fe81d2833f03b42ee88cb08fa11b432f8657108608f209fc5570136052c2b488e9083e167407685dd0112069c0d0839f071e0f5c1fe82d504fa074c35f80c30e56067c0db81ca80d323a404d80350cb60c342ab8569083e1674026856d0bba02240df81bb0556188c2c883ad13ae1e0c09f81d300d21afc4ed873d210e25aa0e9c1a703420e7c1c7827d01861534583414b82962dac018808916ce2dcc0e98b63043f123c5e441d38296026c2ab855f09e600d41958b5f061a02244cd825b03a62d6c172893c8297026c04485650aae157c0a584f3006a0c341958bcf043e260a0a5c09b0aae157c279803506560c3404485650aae052c5e58c050e1e2ebc10fc2e5043e128449e825b1335052e26c814b0443103404489f0829700d419585650aae069c0d0839f071e052c61380c3000609f410f85e90941087e2ee89030cb6434a0a5c031006a0c3404484d90cda0e6c1ca839f071e0a045858b1d0e1e2c1c172893d0a062654587848f14bd026e0448557072a15a41c7827b02960c34198857b213e087c11088dd084a026c41a8b17162609fe1c8827f0a8d026e5bf8b6b16ce026c58044658826275213dc395071e09ec01a83310af600d4482847d08ca0ce424d80ed0ad20e7c84f821b043e088446e85cf0e960aac30b81bf07360e7c812474b8bba0e6c1ca82bb05a61e0c862446587360e542c182e507fa427c169821f03b509ee2ab855f09ed08361fb8be2825f11941d84089811209ec00c88f881131d2c2ab855f073e0e3c09780951222016c12c8089006a13dc14190ac8113244412c81a70e9604bc04a85570ad2069413d87730842016c269855f042a0cac27b8089041a0e6c1ca839f071e00545c68b5909ba2e8a488c20d0e96308c00188f904f708340068015155d04be106874b0aae157c13d805709a6308c01388dd042a00d409784f691bb155c0d381a10ad225b213dc9e7041b1d2c0d181a710160fec0d290a1009a134c0018057041a2c4c0068aa50ee6013c58783d5215e104c58e420d8e96068c0d390a1009a134c02b90f30aae15a41cf838f041a237413d84250a9923763a581a3034e428402689d69087185c2fd454d80620e6c0d08395073e0e3c5d78b5b21aa2ee420b817504ce2522106c8430e96069c0d190a1009a134c02b80030aae15a41cf838f034a070413d820d084a06dc37f89a50a991bfe2c086fe841b0e7c1c7874b0346069c850804d09a6015c0e0827b0376078c40583fb0062155c1cd856905d210940db81c7041a1cac16b9013181a30cc463c41707e9210e0d181a70e96428402690f31426155c2af84f3006a15941678483075e0f741ea830d10160fec46388dd0776)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28fa026c4ad07e20bf45c94035810e4242018cf5b0aea3d7a013c0270346069c01880590116096402640318abe00c42b4840a8067160c84f403180d201bc0188acf01261b3c5524031806601bc03680bd15ca2b8454b8027011200c42ab81a70342068c2b481a508422ba420a80350d7e1ad4266873d0efe05441fa830d1336084404b8805102e01c408c833f08661d4a05ec03300da2b945708a9700de009c09680890062155c0d381a1032e068c2b481a5009a1084574841512e224ec01a88271192050c146833f09fe42cc0b280a5110a1c441328117070d01b6019806f00d901c60448031020e1ad43b683b880db155c2b4804d084226940364033804e02240d081a3076600cc2668151061a02f406980f300e2266c26681a10346009c078815080e30ecc01984cd009a1aa404480310d6a1dfc35f873d0342068c013815104b6025c04e862101fe041c03880f19796135c1968bde80e306840d18027076600cc2668151061a06940d38773006208444b781a703460fd403880f1103103ce0d081a3004e0ecc01984cd02a22ba426b832d15f1034e05e83b3006613340d081a3004e0544186808901a62b844cd826715e5034e05e83b3006613340d081a3004e054418681a5034e1dcc037808901a6040c0798ab48207013405e80310196045407f40f381e6266a07fc1a7034a200c43a87fc81e70ecc01984cd017a013412d8621067203c61e083ac81a70ecc01984cd009a1aa40d081a3004e054418680890aae15a45e78655084a01b205ec1a5034e1dcc0378acf154a024e01881a7034a013408a888a80df009c02e81a103461f5c2668033012602f400b830d0112069c0d0806f081a030c12d80d315d21adc57040d38066024c186804d034e0694354888b006200cc04486bf0e56009c02e83b312fa25bc08281cb0d6e2e9a037c04d034e069401a86a9111602240198969006101b60d1861501e601bc03688de817b009c266803300ba0ecc51540938766009c02e8557034e06840d18569029a00144bb4033804e096401980bd17c600c4078848b0912022435a877f01a62a6c013812d034e068c0d2820d009a0fe41fd809308562b943fe835700da1ffa078c089006602f435e86f50d6a1dfc0698485004e069c0d181a517ce2f8c1fb83fb04b209440268471012603fc43d8ae481a7009c12c8027034e068c50f80bd15ca00c40198107017a02240268be30d521ad41fd8382806b022481f8034817b01a40268027034e068c2b4855f07ba43cc069409b890a02662be90a280d7007c525403587f22ba2019c0310066009c04481a70342068c0d29011029244ec00182d513b200d43b99131157900d647c8ab6806702240d381a3006a00cc5f186b50efe0fdc1fd8069009a024c572840117d500ce019806984b2009a019c04d034a069c3b98027006603ac01885570abe01a4589896f00d60264574894d09a502660d281a70ee62aec018896f0112032c403819909360ccc36a8a79007501ae01385650aae069c0d081a30ad206941aa88811012223c0358ae880d300c40d281a70ee6009c01980eb011215942ab81a10ad21ad43bf809906aa24142388915154201a41fb40998062022435a877f009a026408a8033009a02240d386b50efe068c1fb83f907f61034049809b034e068c0d2887f100e2234372806b159d026e24d83330ccd02660d281a70ee6068c1fb83fb01262a84034c401157d00d6013803301d621041868089006a2f8c35b8259178d00d6019801f1496009c02e81a70342007c05f80eb0326126c19983c1075d00ce013812d0aca155c1cd81a70342068c1ca855f073e0e3c0d284f1006a0c3401984a100d2222444088090132025400f805d03a202fc05e83c1042a19fc45090f3111e22cc21d83af00d60d9c296838508e22ba457c8aed0a16193204cc0690aae157c278809b034e069440481a11112155c2b48099084a22aa04dc08922622c5a034c5570abe13c40d281a70aca00cc25087730342009c07481a3029e000c018896f044217a2019c5570abe13c40d288b1006206844bf81051436068c49280f10069009e04480310aca155c2af80690136129c01384f7067200cc5fb884b10662f9a019c0310aae157c01384f700d2159404d84a7067202244d5803316fe2d9c5b584d7226100ce2ab855f004e13dc03485650136129c19c80311356040c04d85570abe009c27b80690aca129c1c7803506720c340448835006226ac0a0839b034e06840d181a510fa0c2c1748033043223da019c09b0aae157c01384f700d21594253838f006a0ce41868089106a21f40a0805f1456005c0d381a10616095c1cd82e9006226ac0d2813103a62554443882900660b5c5644103804e155c2af84f7006a01a42b2809b094e00c40d081a3034a22c44bf8925020a286c078c2ab01e22812013c06901360224018810310160fec013812f026e2c3c5898b231632124c35a815307221db41ea8b17153a15d41484137813601a404486b50efe04dc6068bf7082a0fd209bc089013604bc0cc86f90d6a1dfc3b685570ad210840348565094e04dc5f1839107ee0e5c5f34137806202240d381a1034a170c24980d906c20b5c5c78b8b0dca0f5444a803315760064027412f813601a40188b7b16c62d9c580849313f1009e02b8027009a134a081c09b00d2) (ReplayFast.packedGroup 6 0xaea024c04903ad1a7617d90f8810f021c34e435386a642ea431c2fb06020f5a103c2fb040d12ee2b8856d03f218ec31385390b32128625d84a082f70e34431408d84c22802045c08b011a08b40bd46cd882e099c83e409d8f721ad43b683bf013a1b32355c41906c117d6200815b002217d2289c9470d560d2616d806e858b0b140a681570a260d2243ac419180d21c61888734860f0c1c09148699cd639943cc8e6890c70a942f5485d8d5a289c80c485988ea151a183c3071741213620b87e2908b004435e484381de04e2420c1e7117920fe2008011072120f65308642906b13643214829831a1bd408046a58b321a942c9482790b2164a067c637098a189c1ba80ce8a1f031415f44f78a1e0a3c27b4207853207341034111822242540e542eb8a1a2d341754825857a04144b248218042161412bd00f07be095a40cc161146d205e28886848143002c05043038bc60c0a279c41709e50bae01082ea8a57160c2954811864623ca405c57f200913162e884c48523016c14848098afe12ba161c0e90585201e00e883c900315fc48f45418a822002402c6370ba217ec1a785fe8a73189c29c86228b87001428dc57d0a3505de1d6857b0b8605dc31b855310b1064e3538192806f408401b83bc900709dc115453b8c56188c28386a70a7612f40384037a0121be4088803703911ffe2ba8f048ffb100443147df8aee36c23ebc5771bad038620c84151f91013e070804e823308ec1188f8681c715e46ef40e180e212fc07180e1054a04621f7c3ef00e11f460f3823117e90e6e1cd87d11e7a123c7a847d18922124c79a47c58aee385a3dfc5791fad1e862bb8f588cd3025c3c9436b86f20dac33145338cd214cc331477386d6010a236c46d09d601c232ac3fd05ca160c32a47718bc620823abc52f094e156427b47539466065c1ce446980c20ca4178846904511d3626c908485bf0b9c16f806e8e970b24166806e8c3f13bc60587a1065a44ec2fc866506ea187c34f473f882e2a9c45b47358fe2099c47e873686f7100c188837a8e3b1b3c52883ed0f0621841028087089f2e5c02a4035806a253c22783ac8e23003445d41dd804216140ee470f8bc20cac8568007057914fe2be83dd0b26130c022451d89260b5c095451b87ba14fa060c8510bfe0ec41a7851a817f02fc28e80c08dff001c10c46e58476100419e46d186e601ba28dc51b093d1ade07480268d5312ec223849910a2146c03846a78aa6158425046978c6e15b40bb8599054f0a9c10346678832147a32fc3d70cab031411e465188fa2332210c6270c460dbc3df40c592a6078406284208c9b0e6450b856d07e20a9c2cc446d88de11b4310c4970c2b11e4038460b8aea32ca2e5c2e5227501b6248806c8b870ebc0bb8449026d14fe1e8825784ae0f3a243c3d112b60f3a05dc53f0176121a2b5c44901a515a6238804488b7123422d45678576251415e4565899a18ca2b1cc910aea32522afc4151345157665d8575197d155e17289588a9b03b4013453580de04bc0ff81ba8a1701640ab450388321a9a280cf7d0aea3e0227fc2c7008513ce42288b6830f4224065d0130f2d028606580a10331035606a901f030d134e1898b08898f131c31f449b9152294438a82d90972145429b816100e1024e1ee857d0936176c1e883cb000a0114049846e898b15ec3ab44b588e2204205bc011016d12a6810885c809b0fb40268a508607049c26284a9060511460df81bb0582078c0808a0b11790abe15582af15d5014e22880528917392c2ba8e4689130f5401f4481829e21dc0aa446981d20af4827804288cf1784030913b032e0e02222c2fb00dd09f61bc830b04f910fe1c48393050110ee2bb8e9c886715dc75e4359897601c21a4c53309e1009e013896086130c24037415f8ca2057a0c3c359030d00d62258034868f0d241a3442b846608c46a444238bb612642374421868a0dac037441d88ee01c21f8c56d14390f6e50c85968783104c3e843b985ae124c08841a188fa06821d3c445129d0e9624686d0873f0e4c1c4828304450e6e7088e1d091a38521cac485034d0e3e2bc8f90870f15dc72a438583ce003c50043838462004c56a437b8e7a1c2c09d43579d5a3ad426b8eca86ab15d46aa433f8af2359a175c58505d6423c2988070828305d485a40938a62143423b814100e2024c88c421d8022056c10e43338a6a14ec19c4113839642540894313861615041bd83130d050c2e2a0837b05fb167433f42c386520afa148c24304da088a146c41711fe0fe213dc6890622098c39f426586221cfa12cc3e70759095e29b83ad087e034a125c46b0a0211ba110c2c1036908662ea847d0345085600d8783040a13544268678841b0eb420380d283a73aa42bb8e688347068c23541d187620ebc1fd904a838b001c00280c0834f41dc0e34027804e23420d2c02711a5068e01385628343009c4674197804e12d20c9c0271189059601387348297009c34b4149804e1c720a0c027083904de0138480823f009c08f412f804e092a08cc02716a1045e013905a820f009c45c4105804e22d2081c02716c103fe0138aee81e7009c5594043804e010a078c0270c15034e01385ca817b009c2b54097804e159a049c02707b50226013855c80e3009c211406f804e0e92036ca3f13ee116a034cb3f20ea)) (q (ReplayFast.packedGroup 6 0x25dc2bb82a71d82135c63e862194a218843674981891a2a02153c977020e074c4b8898103ce0a9c0e4872b0f1a3b044dd848d1d390a9e4bb897103ce041c0e989810552009416a8ec10de20a9c1ea8e9d091a2ca483089ba854f2eec16482a70bee0eba4c0c577093631f40f382a91be125de4b88977086525fe2bc8ea092ef138c4ac49738aee31f24b8c1d312e625c229fd02720aa14fc54349739cea041c737897d1cce25cc4bb497d882605b24bbc4d7093631c400687f3210a12142488a47149525ce16b8de492e325ac735496f8aea39c24b6c49309f525ae27189699ce215d473642578036095a0e9c95103a624ca4b1c5791d9124ce2bb8ebe83a7254408381d30866258c86d89690d9e0fec2bb8ebb1d3a104c49949698aee31f475d8e8f1d3a079c2098263091a069a4b1c49b12c610ce2bc843292c7436c2bb8c7d1d763a3c00a81e708f5074e0e989598aee3ac2268c5791d69074e08381d309a1255623e8e891d22254e48282510c331334242904889a31ba41cac5790aee3a7475e8ebb1d1e005423e841304c62474528861918fa232c0f38394817b237c05e41d3893615e42bb8ebd03a637c463e81a109a125467398107129b1d1424e40e78d12039a268c1e709a12316482875704a11b9e13186e68f9715dc73f47719d6215d475a46e78396104c4ce87268a57133429546a79cee00ac73f46279afa31dc8198d0a87470b041d141978656065c15e449d893a3992295c485067112760158e6c8457017c11543f19d7600ac74841d39cfe0b5c6f840f181da03c2083c3f103a6041c1f0c1f316e90c5e24884fa81a718dc2e8858305ca034c29542df8b06189c069c5390d4e1284069429d8c6e17442c1802108120a741f08317093a07dc16f8137100918c63d4876889f71f2c01e429d804217a40ee829d204d12c6871888e85bf160c16f806f096224f21e8c5dd05ca075a17ec40d09f50bee3a58916820f0fc408381d3040a0bf2083cc7907a218c475482fb020e074c33fc5d1059e1d22318c10715223a2c0068e7b1d5611ee217892087a3078c75482fb05fb2dd40e942fb8aea3ab2177c58107be006c1e88819093a034a0afc57b0ba218dc3ad86970b320e2c17d83010a72188c429815f0cfd085646687590af60bbc31b821485df14e417e410788f60bbc083845310c21b3c528871d059e14544af85938ac2102a23dce6905de041c7578a51093611c474c844b88b61e3c20ec0150d690bbe75781d318f20bbc756841d1d3221fc083441d9cf6041c022851b08e2007c6f6806d1afe09a475542ef98f239ec083802716ea1b9c0f182a989220b5c31490950e650a9e2cc82a70b25085631d82d2814f081416c821505de19e405382a886df21845288b97040a1b3c1f6871d051e10742258054820f041c1f8407780ee18a2083c36f020d0d2619c823d01a21dc2083ce69020e3a9c128847d08f5041e1a4810705ca18c21a4c1d3129a041c2bf81f313ae06f44f288c50b2a0a8c083863105c20d224a6c1d3020e3a9c3b9c1a102c918c60838ea707ae08f431886a992ba196e0ed877313ad18c675381071cd211ec07685e30342040c86944e383421bfc89341079cf6041c1f8cead0aea3aa2083cea7020e3abc23e83b10d520eba083cea70baa0fc474c847d14a2041c63c8ac70ed237b437d811507710dbe2a68ea685fb188c1b7865b05fa258a1f8cea70afa18c42f1809307ba1bb402283ad08fa11dc125844902c20fc41e5447b8af23ab2082c3d7020a082a1f7c4e308f50fae1f583ee928f11f443383af128b0fec1ea80b89277017c6bd44d183921cac36b86fd117a1344314452f8aee3e1a1acc52f06b124e65cd8156926700544e2453d8a7a13d2497cf7904c63f4a099d077039101e603c813307ed24a600a8ee4924f1244002800720421be480483bf081a01a2492c0450c430fec23883f72182448221ac4090bd212142068216824b25440924427884e10d423c89048907120c13482671e55120e6cf82631b590bae2f180ed05d511b62a785510905092e23c86210cd211b412583ca883b145420e491f86720944275841c92370d2c12a491382b60dea488cae305a1185625c86148f8f0a7c3e348ff8bba0b0a47ecfe10d123f8a47cd02f093d0cf6116833c8a2314442fd48f791e601c247ac407075923ce23c89a08f971f2c37e862891c3156c2b0848311bf0f641d748c5860a285a168c57d07ba209a073c263118902fe05f80e7162a0e3416848438afa442a09ec31100fa434409e410d82ea210c086446f896e28cc235c34f055d0bae2c2846b05d611ba1f1c57d211e0f8c1e848dd891e18ca469d0790d8a2222468c5771d1d1cb6188872c919f15dc6ad48cd857e0d1415d48c585ae28fc5c1861087c70f8c03841ed83da07bc03745fd8ba619ec2fe48bb875e257c1d64309853e0c2245cc32100dd1e263b387891265089618c834b044909b6136831900dd22d624981449163130c12842eb80420baa455c2bd057e240417c838905a522862428a0c912b05d4358488f8e96144a446c5e1057e2cec332488b81da10a41a789469113421c4728a24910f2414075820b124e0552440c419125e1fc243fc00d10fb123423a89fe90f710540b6456591961944242856490ef0afc15e88a71251143e18682bc818b007406241d78a1e) (q (ReplayFast.packedGroup 6 0x39cc7358e671cde07dc24690070ed21db482b874120f20cac24e86db05ae1d5224eca3905aa065c828893a86b325ac06080ed06b10fc646586190ca10e563a9839d0dfe11ba0d3c0c10afa15ec2bf8107072a0fc40fb81a71d0a3a0473c8e7d12fa3a1a0d3c57d0af6069c74a8ecd1d8a3a8c75b84d70826098c1fc898d133a1dda0d3c49d0976069c7638eb309ae019e2468066834f15bc2098263034e12342498eb90dce1edc16a87b50bde1b143d882be89773a44746897d1d2d12762be85ab1d110fc608380c10af615fc1f886a71d090fc608380c10af612744998107018215ec1ca849d097623441f881070aee069c2468eb08977041c060857d1d1200ac2be8e9c872b03042be857b0afe041c1ca887b09763b144328ea28977041c060857f0af615f41ca887b09763a0473c8413002a24746f344bb820e03042bf857b0afa0e5425d887a86b30d6421944bb820e15f44a680ed0c9a12ec1ac85791d850d662b7847d153a194446583e70b0e14441ac44bb8826098c4a9847d0af23b2c25d86e6929b138c4bf487b9cc6399473a8e731cce39bc373841304c612ee16a87b70f6a08f436287b0872b15f42bd857f093a12ec1ca8ec510cb254c23e8962872b15fc2bd849d0f9615ec2be8395093919364aa89aa897739e4751839588a60e5224ec49d1ce507de73a8e731cd6399c4be8e6e81e30eb456283ae818303040fb80f1118a0b7e2ee82e5006612ec16f819f0c720d5c002817912c90d5e17281df0b2222ea078c0c103ee0d5c13680f0833f17440cf43c38aee3b0475d8eb112fa3a720fbc0c10bf607dc1ab810707862194326486f882621bc8034865887615dc432486f86c212346f74865935e3ac2326ce751ce6399c6bd887b1cd50f0e1ab894d0785118e31f8adf060a0aea0fbc0c101e2013419d85ed03f207dc02f8275003a0b8403785eb0632088c12480348883017c00e912686af03c4060886f0c9a0d5c07880c10882041c2ce910b009a201c2bc8ec91d6a3a846c28c81091a003c5c544418dd203c21b5c36b0cc614cc341435781e203044378950833f18dc16f40f18c9a067c23180f1018221944d4804d05ca1774229810705be18dc1ab8c7712d232121abc453001e1ad43bf8579020e0d5c220486588c603c4060886512b1067e23180f10182041c0cf8995009a25cc00785771d3a37c410f8eba932b0a74219419f81e2118c0cf895888c703c406081071bca39942318e7510ca39ac4628e6710be39ba231c2e51cde39b44328e6b118a399c247841313b6401c002876703c21ce43bc828b04b6118a462c0210b860f42432c2e50bba085232bc48d22610eae1fd83aa85d7007481640f181e20bac32681070cae39cc7518ecd132a37da32bc107135a114c0838e671cea24244328de509a330943ca906285d7193407882eb1ce63adc4a6896285d7193407880c10cae0bac26888c508e201342bc8ea1190237d44b8c49312290bae32680f1018239ac73388c51bca11c4249891505d5195e32680f10cae253623e88c490d315e4739465792b239aa326c0c10bf7008428d4457892226ea175c04d18e103c608380f105d6115c7398ea31bee3b1400a821e88af115c1f8849d002a234401585fb1d390bae083864d01e225c406084532216095c010810708ae0bac32b82d50b86040a32bc8d10f322e0463e42eb90d239b2078c0c1020e03c4175464d8c9a10cc24e42eb85d627722fdc41312390bae07685e121a60bac2fd864d886639ca2fdc4331299115e6f8802b1bd10bae23e88cb0ca213a432b84a7097a17ea078c1070182008422b80f105d5115e7468eb708ae3ac2078c5e100420f7437685e901e214fc326877493bb3a3475b802b1d61276e2ec82e507a20afc6f28e6f003a0c3424788811af509c600e827114d1132e4f882fd226109b607682e5099e08f421083210c7601bc13681f7099526d624284cd214d223e4238a8913e1110e1728a3888833a847ff8ec287df1674445839d055e28ca078c44101da438c17580f107de125c364807108862cdc0fb888e8efb1df41fc4977832e28e2060c0c112ed194e2e8857321e21a4c32981370bf525be295875c818303041e1496990be31fa1e1c43312d1074e00f851a8183041c0e980c10786260c4d6896e935f3b0475d885f1be126b621d89a90aee265476049a98aee37c24cac01509ae26220d3c2630826268c0d881a68b5716ac74f496f820e265473343c38786051c4b745238466148a4b7c5771d1e3aec2d5c01513450f0e0a38e6f1cca39b44b782631bca260c7338413130e123c39b89b1078616ac10740c183a626a406089589307126c1ee815e818326a44c180c1086526ae2bc8e928843177421082be9353260c7358969018311f40604983820e051c4d489ab1306067e0cf8432842b03b41eb82150479067e0cf886c93073a347598eb113063a6a4d5c49b012631ec7468eb31d62079c1198bf49353051c7358e651cde39b404982631cce261c20987370eee0fd482983fb16860eb45f087b2934b12144dd49a38332148c4ced009035a24823c5c78b224123b618688ec932b39d4737885f1bc9184e35a8612930f098c20987f89307098c20986ad0e6e1fe63d587f883a7074c4bbc7cb1cc5074e0e98971926639ca0e9c97103a610ca153c3fb0d9d074e08381d312e2) (ReplayFast.packedGroup 6 0x127430f842f0fae104c4cb85771ae9187e25a8a0b096a187c0e086231346260c6dd4623896a187c4d18dd70056378230fc09f032e119c3ef44b5813e065c89d82d50fea119c89d82d50969186e2bb86138af23fba2e2c5770af23e2225ac5770fee3e1a24ecb9d09de187c196888b1119120e2bd8622813b123c04e4215940a280c04f819722760b543fb4141882e09a40a09016819b12d438a409f819a03b404f41198826184c3ca8c06813f033404f8015042a046440a842e8743104c41742158232005400381c11ae6371410a836b1b9215ec3a28dc30a4636b210ac25b215a120a0a3cfe715223dfa08cc015023227e420a86e30bc2001c0a38f7f0d9642b412d861a828f06642e685c50742393208cc6b50f1e1db435f873d0bc2046441d82151fa615ec0a386e8842b17342e28e42823338ec2e68fc0813f033404f8119093a170c0078214893b170c13f8db6842b36dc40b8c588233033404f8015042a079c24e85c3004a066436a86b50f1e070408c8e33055220d445e8fb51f66092e1ea815e842b170c35a877f0f1e04644f784d9197a38cc41983ed106a3ed40bb8fb282333e8c71782690cf9027e002809f0a3636d204fc09f004a170c12540e38b3a21b47ce409f802a001435f81430e5642cc28d8cb71c5a3e641f6817504d2027c80b40cd802a04640668215140a293427180e28eab371c2ba8dc2842b04640668755017a079c00786bf0e5636ec49082151b551d5606681190eaa02f462c4755819a046405e8a5108fa2772066c01501991ba63aa8fc8842b079c4ed40cd82320854447811913560854066857b0dd228b2066c1430e7203347e48a410eab1d547ba40cd819a12745208caa849732dc24e8f98842b046410a80bd8afa177c04983dd017a11f423b853f049611244df4215823226ac52185df025a050c39c8a45042a15ec16a86e90fee25da522ccc1093a3ed2521c605135604642ef86bf148222247b4849d195129062ce83949477121446549ab823226ac237c39d0b3a177c271875908dd28c624982d70d6126ae00a89ab0232223c516c6bf0bbe222471185cd1ee9223e20a888e9357005408c85df135616743ac839493571b3c1fd849b13561ad40a1877f0e72231c4bb499b933604d44f849ab8d7e26aa33cc4130cf22542515d01312a112d625a8a3c8d4315dc66746238c6e131435086228233005408c4a27830e1caa512c00f135d06ce0d981b12131287e8118888902f1b3c25a8a508cc7205c33147d580361f5233cd013105d046633c8119085d1b8e13089f10dc604d44cd4119823219e450e83c6874309a420a902120121eac3ae83a120a1287635a8a1b8eda1dfc3cb4a198af62f0233cc1190cf2281440ac6b50efe20bc20987d68cf319e408c45c58af61afc3d98199083209a43fb8847102a0b5424285c90b8a18aa509c5791eed19e633c8a3905aa1fdc2bb8fc913f3136431a47f9883209a43fc46798bc21afc44486b50efe19e438cc5771ee519e620a882e8233046438c842e82331c6433c81188d2315dc348467993f212ec33c83c693c315dc72346918af23f7a33cc5e10d7e22247bf819920e609a420b849d0d22028c65681e3019219e238cc71913c1282e2bb85791bb127e602d87d08e33282c2a3857d0e32436c50647198d6a1dfc35f849b0afa1cf42f0905d13f23f243aa8718941b15dc2bc8fca94171afc13f89aa92ef3eac3aa8f688fa317844bb4119823212ec24d857d0e8a15dc6ad8ccf1fba1f447be4119823227864f08510940b15dc6e149e18aee151c6e1411982322782501c5771f9126be2bb8cc4823315f424d86b50efe1afc39e85e10e8a27e408c8d650eaa34fa08cc1190b523e1c4d78f7493f327bc24e88891955279e57382bc93c31ad43bf86bf135627bc7d589af1a9527762bc8dbc8a8f15a42a349db96ba28e24d5c5e11f321fdc44482d5135526be2008390935b0cac35749ab94723d8a1afc419108d079678785751e1503362d484190466098c2d486e30d6a02340cc87f7045e0d7c3da81e520e6424c06680a2935315dc718499d8aee3d9a4cac2d70fed1b8e13086e2931b2a146c9497f801a325a4b9c0030a3525ae008800d188523b613188ed133525a60088d1892c7004468d48898e561cf4444475b9c961d6c72649598aee3f824aac5771fb9254639e872b04c623b4801494d8aee376a49dc5771fe524ce2bb8f7c922315dc7c548d1802a17ba43dc4e31ef921be009857719dd21963c7876d10772ca4505845a8f97003c2bb8c4c8f631584488475584c21ab2373c5790aee3eb2353c0130c9b15dc6a446198c3a0ae22f7c5a9035a02322d5c49106b1161e2bb8faa8a2315dc6dc442f8aee37321b5c42f147d0d4e1958549215a0d4c1b544bb8aee3e8224ec1e7149220ea21dc5791fc90f0e134828c86b30b5c51f87290ade15b482b8a3083ef016c83841a7863a01ba0cbc0c10ade15b4083857f0af615f40d3835903ee1f2c060857b06b2069c083856d0ade15fc2be81f7032e0f0c060857b020e15fc2b6856f0afa069c1ac893303ed0f0e2bf857b0afa15b42b783c303ed065e2be857b087615e42bb8ebb1d7e041c0cb8007215a21bc12d876d20f228fc6f84197865615bc2b68a390d5e0b540cb8aeb00be127475a8d85091a04aa24ec1070bf207446c141f79cc6)))) (q (q (ReplayFast.packedGroup 6 0x3b42f181248137103404d48599fae15d47e648438bf63b4a27ac82312ae13d2263c4c70b2921060068011189d20d615f88a702a10f661ec88f4904b03b42f188aa902b23d4038438b802a3832198c2bb119a0b4c1c583308f9705d426e86e08f7b25ac00887ca8d0b1a1433247af801a005462a47a3801a004462047499f1a15d47c947039d261bc62ba8e8e8c17182c65746ed801a004462946eb801a318a374c00d190d1b0e2ba8d768d271cac39e879c8b5333bc2ba8cf08aa3389c2ba8e2a892f20a4657408d8b5227ec0464351837a0d440df4495a16e41421e5c4170d850dae549857d01260f741b587b1093a26fc1e584490a3d0f8e2ac8551092a0f8a235c2db05c2125c235806e8ca7235403782cb0632082a312c32900c20bcc4718b9a8ba7099c44c456b88e21166160882886870d0c174439788b2099c24283970519135623884851229029e26a801b014e0022067c57b019d153e2e88748876f153c1db453f8b0a2312136c57f04d905ee14c817a8a271774412429d853a260a213c88b084d12762be853e892f438c289430381da0c0a230c0e909390f462c183d0832711840c94075835201d21b5c0930afa0dac29f84970a450dae0d0836a8a470f742b589be8a3f15f429f82d10eea0e6431f439f85a60d2c1cf4469858611a41b882f08a3315dc7ad450b965e1d42272c2d50585116620b8459138e1cd21dbc0ed09ca0edc48244818b3e300a22cc03d0f5e0482229c1730a15106e2bb8e50876f1464240436b949617a423e849711be10921accf1f00563c521a9c5e113cd060620d8a3682a70edc238851e828f03240e2409f800a027a01cc11500710446007827e81c7124439989f70ebd02f6844901302a5027e055818080eb02f41a9859d10da082404f8075000e178407690ad0dda096c07180150332050c81090090ef2054c3658a3f028d038e08880e31f4d0d4e1ac80bd00ea027c00a80ed0332050c810877912aa054e20989cd026f1e541dd411181da38ba04fc075017a04dc1b58137022202f404f80750362167443684d90b86005435a88330f1e20d47dc4137822202f403a81b106a604da088c0bd00ea054c088836b86d606c2225c9270f0e1892088c153017a027c2ce884321b621b403a8183032e220c19781111875054e05e809f0b3a210c03a844b02a615dc378415389b2005432b815288971c0c0c1c01504fd027e03a80bd0306027c31181b0813f060c04f8075017a06c41a9c4d9002a15e44f884131cb1060e04f8075017a06c42e18183002a1ad43c7883513463eca0c1cf6b002a2162034c4910ebe1f8c3c3840d0df2402403441378b8615e471a409f826e02f403a809f03060d4c1b5c01510a90d4e0d880bc8307060c00a819902a61ef4375857b130d054e35a877f07220e841fd8e5b075a15ec31b83d507ce054c242865283071e8c00a86b50efe0e8471440b38166065a09bc09f017a060c00a8075017a066436a8137036303a40cb41378b860e441fd83ad0d9e0ec41ea83e708e204dc22c84850362210466041b18d26131204fc0bd013e0d4c1ac89270f0e20ec22d876d08e241e41d7873307aa06c42a54359817a170c00a8815017a170c4ce435386a6123400a8a8086a702f40c1c5c31c4200544d18e3281c700541b54075817a01d407181830af203b47e141838b3a21b43df85c3030612342bc80070e8a0cac856844b1c81060e0038e2d0e8a0cac85681118922112a071c0bd01c602f403a809f02222894509857913463f42088c453000a1b3c528851512be1584055840a80eb02f403a80e30b3a21b442183530306001c07690ad19863f14363825b09260b5c08a8110830702f403a80e30b3a21b42e9809f14a20fb423f818286a703b47ca40e3802a03b47b88fc10a463efa03ac0bd01c6289403a83530b3a436c2bb889f000e123419590ad04b60d6471e444b84b60d621a9c5770dd23dca071ca5108fe11c41f68075017a174c04f87d701c6060e2ce800703020d4a071c44b1ef224bc1c181811aad01d605e809f00ea170c7168cb71f32079c007847b0552038a03ac0050b861b3c52883ed10e60fec23f818103063514064801500e914be02e903082bb286444d815c817b02f4233852e8c27123c540452f802a184c297480f849e3f723f6c24f19a1184e05e809f22760b5440785e100ba40c42bb824f19b114be05e809f00ba40c42bb8caf03ce1afc3958849039103d620982630fd502f600a809f042a02f407a85df0fda14bc447857709c6184a297c7ed149a14ba3f6c5df0fda1c62417c5771f2d02f607a80bd12ee20bc2c349778af2138c7b548ed9456273207ac0f512aa1afc2f089511265227e4368fcc911f104c4a890892026401c0f583f8905f177c12747f58aee3eba110c22d044103d600a80f48c47123c51740f58bc2065c31187f501ea19e42bb88551ca103d631187f5032e13642f0809f105e007c07a85e8905f093c2c348159346161a3fac6230bc21fb635f85770e5623b47e446e993463f22311c0150c46065c04f82150dd21ad43bf83a10a5d1f5e1f681768dd3027c0cb8215133a1b8e00f867d8afa0f743f64623813e1c6410ac05f0fa1027e04f819701d2085230fc57719b9038e0718f62896b05cc44f4215802a085214bc061065e30ec14b80a8842b085404f8197096a) (ReplayFast.packedGroup 6 0xe961d288769147228c7938f071b32104c0e8c70108e20742451c48d10ee27cc78489671da5223e7018e0b1c1a25f470048779426363a424c41313e91f8e20987e28efb234c50f876d12dd1d9634484dd0ef91cfe0ba841904ce42e41df4655803a195239ac34d0299197e45180a48c5300641e846238e962eea30acc8f13ee32622d9c1211e21157e6cc85dd049d02ce1338082805302cc07680b30052086445444d18cbe241221fc3e70c2902ce0148f031e1a02cc074843e8427003413f40b380523c347748f0304263c3426880b31e1913462978d95082a381c24782171e4244ec16a804d1db209843f5421380523c0c109843f9cde188c703435989b22372109c02919263ba47818e0704263b6400683588783123c26b84d086b3123c0cc86b5006e1e3c16a89bb22763c82109ce07001a123c35a878f13763c842e583588167205c737406d803a448a014c0291dc6104c03680ed1bfa03a40598ee482cf40cc4b4406d805201b477284e3135501b60148ee3082601b40cb83a10eee40842938dfc80db059c0148ee30a5e362c0368ecf1bfa217c2478eef109204aa0b3c0291912059c7728ee3136a37f20fdc49303f5059e0148c891dc6104c6fe885f091e149c77787670ed21de437d83a11cca44ec09bc2d50c5101b62098dfd10be149c77787670ef20e8473285cb13e63bb2014c06d01da01b4014813702ce178c44782131b1240cc4a88d168427157c76b4167809a00a209bc06d01eb138c527402980da04dc0cb85e301ea104c4478029190e00344f88a4d09ba3b7a014c1970826059c2428339099a0fe43bb877f204241cc1dd86b50f7a0bac3d78267014640640148c6282cf401c3b390b30ef21d943de82eb0f5e099c39f888081eb32340b381971c0200340cc902101ea3c1c497865505ca438400e830d0b66363a07ac4930d5627646c782d5003a03d20b3c5e3148504de03681370bc610fc4a983f10782133419c848502ce084c02e8059061a21da1e0c41307f21dfc1e089c1190d0f0620983f90eee40241e089c72001059e4a985e3076612140c98213061a082c827888702aa059c169421392a611c480387670e72084c1318c87122a37ea32fc68113d114ae1fd8258899f245429589f0887f01b423085e30b3e434a149c5db13e207ac423413780da178c23081371da60a4c78383058b3e1d62149c4611e1225ac700413780da118409b865507fa133c2c182e50342108418282d2826f01b42308f090bc60ecc78384f50d1204dc6c780b10832099c39a829313d60c34242843f0416413c46582d2826f11847848c8d003a380424984fb05aa03d62bf865e80db01b409b88ed01d2065c5018647009a3b5407a87d71e21280e20983a112621ddc81085270fae382a476c41301d2065c33c8a03191d19e62098a5e82a700343e9413780da23b40a98679032e013409b8ed48cf314bc6c886791daa380c07a8f110bba28b64698a1a8cf3104c00c86bb07a2347c7888e03002224720a9c413009a054c0cb83a10eee40842938a2d0bba19e46fd4a2d882624c426c8edd0cf20f042f088c482a714bc0a948238e721de44114a1392fa366a4a8c413145923b60368a1314c103d624982d701e904de131841321023c4c2f0895111da422409b4a61946e323a52ec1971e262424344877d86221df2509c06d1426297403641538826054c6b8855f1c0929762098a5d032e297e26c87d3209200342478c6294bb104c4f989ff001a318c64b885f0b963262036ceff14ba38040268ed304c62944238806d0fae3c1a52ecc8d1c02296e0068612949f43347824a498f9e1302522c41904ce0a4a521ced3148300341274a37801a04624dac413001a24744f88847136a3bb2516c01113fd28ae00e91248107002c0414a13942a284a50cc00d193128562478a56942737ec50a8e048f2f42cc83987670eee1e5a501c00d13ff301c3ca89c482a7123c0a949f7991a25f464b45f3a03a17ca4f3c419132d27762e8841904d20eec241876713231a1c4c849cd939a3c624d5c9ab1dcd276e5558e04939b15d479149ab8aea3baa3c8c48f0f21261e7358c8f001a273a4c1c57507aa057c78e47d78af60fb436787d70d4a25de31c88ba92d7124c0734967883209a41494871883221c2455c0ed0bc622aa4afce730ff636624abc41921251e2639c878882070b54081492f81da178c32a82e503420cc6198823c925b11c403648f589b6420a32bc4db0cad237e0088d24918b3c9c1888e728a3f0b7428f48ab94122542454cf150aea3c72452c4d708e22b621fac04508e226fc1fd86b513fe1dfc24283f5081a02621d5ca4b0bd21214206831f87ba1ad44ff877f07560fd217ec4d70d1224b417e877c82e30c7c0b8814e913f15dc7a54823916e105c13388a50fe1200605084b513e112fe511896704c6373a027c3df0036024c80783cf0a6e121c2b0804e895b135c26543e589ae0a32027c4bf0ab2013a16cc5771e85015645483e505b20154256436b8aee3b4a049c09306d51f9e0ad87108fc3137418890828ca7257417086528a7b137418890588a3f0b2415d41fb85ae13ea094c9d91c8901560fd8801025201521f1c57719bd060618886b50fce06021b5ca9306d6007c1f1857d015e147c2f443d3904614f41e941818d121f82057c01f030101560578054824b)) (q (ReplayFast.packedGroup 6 0x4ae0068c8a821b08542ce8389072608941a7828308860aba084c029006e3c542ba84e31e3900be08a89d1114220a2014c12b005e00dc076802907e204242ce8a33073a09641ca84b705c60e4c14182248213062c01b812b01da0fc41d9802f0162254c2f18029060605b4106818f032e042423284dd028a1ddc3bd84850df24024384872505260d2416a829f021a1f2c4c6410d821a362214fcd7120a237ea149c4dd104a0c3421b8d991c161f2c76e41d98f5e1ba43e586ea8213104c6cd838b1dbe05d413483cb110a18bc85981090ece401a0b6c18b006e04ac07683b3005e02c4014826d09ea05b402685e301da254c23b83f108c6104c4bf86eb084e1a242498a7714ea26c42f385ad1e2d05b650c801103ee34a2099c4f70d9d04ae07a8036805f062c01b802902da04cc0cb841301da0d040f4821507e21ba43758a19025611940a28777090a25fc810900906920eec16a81c9005e158a099c0ed068207a409981d882db00a401b80ed03d205b2135d03f08c9022613a846905860e0446b856d05c2022419d4259805200dc519839d05f203b43e886ff0b3a110c235839305a5062e01b802908de062a106c06106520e04827839e83170464106818b04b215ec769892f1b1d09667848ed311da3c1c0958e00841b00dc014826d031623b4783891d1c01076619484e31049062e0c581d9006e00a402f80ed2062254c23884130526382c2678c968317181401b802901da062c0ec83f1082624744128e0d06521f646f241d9806e03b40ec8f071e0215d478281fb88fa19444028af510a107660c58e01006e00a402f80ed20623c240fd8c8c831700a402f803701da40c42a181d905aa08340c5841307e224744e6420d9e123234783896d1c01076600e827500be178c16181d910c605ec88041eb801a324a0f2c4dd0c69062e1f889da826704cc3de416d801a3232099c5db01d6068c23b8133214e13ac47b8137880e0962099c499087e0832089cb8b03d627c2067c1cb090626443934037819e3c3401b80e91c0e39bc0898d9506b23c0a089c037019e381c0748e6f000e3c3478181331db2112c42a8f1f001a044a099cf03005209d485683c11e41044e3eb8c92806f033c78680291e06381c24780371b2a105410b8f211472119c16a88951cdd00de2478029042a017c8188f21192626ec3c39021006e3c7c2a183bd13063c5201bc48f13761e1c37c802902da10340898ed905ae00da089c01d04ea1f2487f81730b15033e067800700520ecc0748133032e044c05888ed026e3bfc6c8879702ea40641e5825b1daa42b4483811b0c6625d4242849309a6240c788413791da123c29387e30ece1da46c790b320ae406403f825b215a3c22089c0e9032e04cc0038029026e3bfc20980bd0e56062c76a81e51e22044c548890682270fe44f88777002200348108d1f191e0eec1ea811283cb04ac2db8a3e83173bfc13a8543215a3c444838493209104de0748197026600a424787e3026e17743ac859d1e121f5c03f87cf191904de0748197091e1f8c003813703160cac856874504b63b4c2d58f068317123c48388dd20ce117c2098787124e3b4a09bc48f032e0ecc13a8543215a23742528907023627b483385bb081a2a0c26987c88267191c36d8e0111521f5c33c4113813e0eba067c029019e167408985e1042a28e423388ed1b220b540cb8e0302ea1ac424987591e21044e0678029042a28e423388ed05aa065c089848f0fc61ac40ba8d8e8227119c0cb8a3905aa08540898e011ae237ec24a83a08227119c0cb84431151033e01481131e263bfc70180cf1b2204cc76a851d0f963c440cb85dd05860b5451390508267380c77f8f13005204cc001806107a2065c45a8f1082670ecc06780b1005204cc172819f03c904ce7018eff08263c4c1d98f11094a124c344814514ce065c19482c4819f380c77f8f130052017c8188c8f019e065c1358464819f3c4c209802906823b540958f1100be104c0998485005217747858137019e2a2a09bc5dd0652413c1c0846905e60554185834d098a0b4a099c0290bba3c2c16182d50fd604cc12d81e30aea235c0ae8f0e8257124c16b863106c1044e014845d091e15041d285dd022623b429387670ef204dc42f83a11dbe366c0cb84e5025504de6c78951126e199a089c45d074a1774247802900be40c4089885f200e32643b387690ef21bec1d08197026e0b0a089c02900be40c422e83a50a82123c7698f010226418c1ea815f0ffd044e014805f0bba133448482f306520b0c1c081730316055482782d502260d3412d806f11ae0a7c0ae8a4e874b150422e802911ba228c1d290310c2a1c4c209885f1262419c76f8197099a28c40b982f28e273c240fdc1fb1da5150622e80290a82150c2ee82e511da0b0c48487128a8311740148341074b0ecc25288dd091e00a450a80b111da0e9478484cd12121a24179854114cd1176014845d111e38347008dfb09ae25bc6b8805f1c1a3804818891492a32544769496f916e1ddc2bd87f89147017c451445d8766223c172819f13b50a2620984d907421ddc3bd902120ae11742388289075d054e209815292cf018483849519b1e3c042ba8f0504962772497c7f90331245663184d7082626ca476c4130832363a46ecf2710be3c1a454ce0b1126380243bc4130fa5) (q (ReplayFast.packedGroup 6 0x1a2085c10b00aa01a40cb86e3032e3c24700813d1e0e3c042ba818a827b0b5c01ec491007a01fa085c05500d2065c00f80e70cfa3b4a073c01f0b0a14fc050c0af00d60b442f484bd12b50156027813d00aa01a40738257028a028426b827b0f5e1bac20b86e1116e085c085849484f704f412b81450137135c4f8809b226102860348055009e039c09e8257038205146468e0101423c1c2ee829d041905166cd8a191e121afc20b82690e561ecc2e081c70b92078c813413d8ada15bc23440a185ae0c5a044c5850fdd015603480551dbe039c6c48ed309ae105c3808471147a0f9202ac04f00c20ca40748069004241c404486bb0f7a0154256804f01d201a4010808900c241c435d8d8f0142323202ac06120e2008435d87bd1b3632646948f09082e2002027c0551dca3c4c034804f1cd60c4409e8d9104ce1fec39b873b20e61eac39281451e22160470189870faa40620a2c2670d12192c2df85a11e1504f602a804f1cd63b947898069027a3b5413183c50e7a404c4c38eff17321d4209ec01f1dca14fc7888eff16362972027c0551dca3c4c03480e9044a36440278ed51dfe04f409fc011001a347c8068c8e827b093c35a85dd0f6a16ca027c0551dca08946c8826701d201a42c2802107a21aec0278d1f191e04fc041405580aa0bf40a2813d1dde362c7678e651dc61f2c6fe413d828a015417e8069027a09ec0cb890906060c44366828c8607126c141427b9e1201a402a82fd028a04f4181800d04f60bbc646427b921209ea181c263139e065a146cd7b09b6101a09ecedf1cc6362426d8267027a37ea0a2c2fd00aa01a418181451dde362c76784d7082e0f0c4f88eed05de05b20a2c069028a0a3426b80e9073e004421a84170786287c41e85dd0bae3c8a21ac7af201a33a21cfc069028a135c8428069028a0a34074855f00d2051414684d701d22074523839f049d0a3626b8d8904ce0a3476e82ef07cb1ba4842414581d205140088a19201a34a20a2cd9b082e05145cc89c486073b8c074805500d23c247698e0101663c1c2ee824f14820044646900d1a390bf6034822506060bf21cfc56f0fdd0c0e371819685fb089402a8ee300d2380478482fd0b023b4c0cb8743001a095c64642fd85fa02cc78342fd9dba398c26d83a484f7065c13d8f06844b01a4073c01f16d102ce24880e680ab01a4059805505fa242411280210b0a0e7c29f81970d1a1b14181895f1e4d0c0e1d28491109a366a17ec02101d20f4417e8eef1b163bb46fe84170922085a17ec0e900420f442c282fd1b323c9c20b84d7042e132c242900f12fd0bf6074802107a21614181849107ca0bf43f9830d05aa0adc49e894b18250f9635d804f0f7a0512181cd711c1a099c1f24055816601a41818055044b0894777405580d20e7c2e18197121200842c283d10d1a1c3402a88c520b2406c693405589221d7c82b83a5031a015464c43a5862230b21cfc1971c1a14fc705831105f90c0e0ea806881670c0c0598d8f1e123b8c0cb890904ce04f470040b3860601a401080e907a200842c286bb009e02cc09fc40d027d0c0e03481d51e123b8c0cb89091c020c4429f8c2d1e0d00f632e803c83ab00845b4406982123bcc1cf8ef103aa3b4418184671cce136421a84671cce16742f08ef3042a017c0028dff0ae601a42bd8efa860704240ea8ed11de20e7c7798ee10606399c26c83a5086b363437083cb82ea37fa1d2c1091de63bc41cf81d51da23b841818e6704c60e9400380051bfe01a477d857b1dea1f5c2ba8bcd02563be468d839108f6057c31b83fb03c60f9c2ca84e10b9d0e960848ef31de20e7c0ea8ed11dc20c0c73384d9074a322c0848e67102e3bca181cef104c61784074913b065a0b541818d8d082e1fdc50f862f12c61334229430381d2178417cc52f072907560848ef1073e3bcc17c8ee10b3a0cac23381d51cce37fc6c684d9043a05d468d889900b642c217cc1091de20e7c77982f91b1a105c13383031cce27bc3bb9073203237fa181c1090b960c0a17cc39f02120f2c0748e6702123bcc778839f05f23bec3eb843485f3042417c43cb803a3bc41e88302873f04247798efd06b20e7c1e58e67102e10d61098c8a880f0c441e2873d0e161e3409d86b901f61d0a1e5c4d702123b441e58d8d082e1b8445b82170eee40246ff810b20a10f2e0848ed107963b8419480e90a5e04ac20385dd21ee0b0c82782e31dea1ff468d85751df20b343a581170486235a203c1091da23bec40e8dfe879703a426b83a5191614bc6c684170786287c2ee8efa874b29044e085d70f1e190c77c439f82123bc21caca4119150d660848ef31dfa3bc426b83591b1a01341c5c12b2109048645b877f0d8a1ddc3d586cd02421fec1868efb1cce0b9489c43599de63bf41ac8ef0811309d4044857105e10d6602684d702560d6413f8e6686b3007407483d11bfe20cc77d434f8aa60642185c8e107ba011445d84c305a102ce6c78c8d1dc602cc68e43039df60be60158ef4855f03ac838429f83420a4e5358ef4850728646cd874d1e11096682c90bd086d0896010843482e326844288805093d028668e813f081a2d24050817302e214c4278417180c205c40ab418b853a3c120b6c00d191105166cd8c99082e099c35f81990106271439e90731a520fec52a87db0145) (ReplayFast.packedGroup 6 0x264c3888feb0e7a0b042eb850f042102260b38fc680db0454143403d80ce05140cb801d0b0a04ac036803d003a136400a8088807b0f447ba8f791ef615e47bb85d703ae0b5401e8e2280db00540cb801d0b0a20b400a801d07a204a426d813100da20cc0ec4129803a0f447ed8e4509220bac4108128828b075403341299ab233341c186b3025104ae03380191e42161400e849b1e06324c26b800d0fdd019e00e83d100ce04ac7798fa91eca05140cb884b02620bac6a3412b80ce04ac7b78ee11ec63db400a84d7106638820a9c5771f6104ae033812102a605140cb884b002a04c4095816d074a0bac67c416d85d6353a0a9c06702423ef400a8145109620cc71c4067803a0f44033406d85d633ea033c06700da24cc772406d80da019c0cb815302da08940c584dd206609640fa81311ac109660988d5c844b062c26e82251fce3354209800f13e1089626e81f503ef04c41758d5c83eb104c3b2418b9fd23fb42098015123a393a0b6cfc7002a059e35f873d05d6100c1188d5082a701b473589091e260c4400e800900ae420c68f4067809a01b40a9819702ce05b40338cb51f1e003c43b416d9ef23dec0838a250cad059e0a9806d1cca3b8c6fe885502ce05b20a9c06d006e01340c5819700ce054c0fa8ce310be31ba0fac00f0fa621542098e5a82a73ff40a98ce680cf1364033418b803a041c512818b1fb6136c09881d985d6355a0c5c657199a062c43f82d51fb2175c2bf81d6831712340948ccc830315dc63441798aee354a0b5c5771c79051600e8b68827f036c26441358aee3f8a098c231122504ae7198fb71f6a20e474f4127862217ca090c3591ded0436249886b01b1042e2bf827081cf131c2cb40cd88fe0ea202ac5790aee394a027c5610c7200a61f48826803f055c2aa814e803300a400f809301da013c2308e67003228cc1ce8753042a3bc4086805b1b1a063c058816b1a36105c0ad83cb11910066014801f0126013c2308e670bc603b477080191da2098c77880551b1a063c05680b11112272420b89490c0e1afc05188b7118e04c409a8963019213341fd88eb13a60d1c034c8d91209015600f8093005200647688ee100aa178c0768068803300a400f80931dc2013c2308e6701da438c0668d8d031e099c77880b1082e37fc38b81750256252400c828105360e640fa84c8819b013400f80930052013c07684611cce322c6ff818d0e120334266810b05d6346a066c0ed0f261354482404f8052007c0498efd009e36340738ed1019a399c09087cb1bfd048604980291de1033600f80930052013c6c680e71da209a406685e305863bc416a841720a218bc39581732026182417940e7819a007c0498029009e363477e80ed01ce399c77884dd071622dc0fb877f12c61ad2073c0cd003e024c014804f1b1a3bf42f180ed065201841618ef10162413c17082e5082e049c6ff86611df61a2415788af022a322a066c01f012600a40278d8d0bc603b477080cd1da202b4469856713921ed404980291b1a099c77e8ef10162105c45b85c7099a207c26840cd819a007c0498029009e36347708efd01da18a477d83971de1033600f80930052013c7708efd019a015476840cd812600a46c68c8b1dc23bc42f1809300520e5c0908efb099a0ff4482856b1bfd013e00f80ed009e017c818804f003e024c0148efd01da322c09580cd1cce37fc07384dd02861c1c0858d1b01260a7c816410b82b641641d1871081cf024c77840cd803e024c0148c8b0256178c161838105aa0b040178dfe809f007c04980290bc603b4770804f1da20154034d03312c6093a02ac01f0bc603b404980290729013e00f809300523bf4770804f1cce0c4407686551df601548198d1b04b213747784055803e024c0148efd0caa3bec770804f1cce04ac0c08ef0809f00a400f80931dc2013c7688029003e024c2f180ed05f1013e515801f80d2007c03d804f00aa3b547898eff019a39ac0738d910f96380a073c01f00be013c77f80cd1cd63c4c03480e720620f7c1d783ad013e0fec68f8751002240fa073cc8f13821dfc28540cd809e3bfc78980551daa007c03480e9027e08946c8841704d21afc3fb87b305aa1edc47f8f1080ab007c03485850e8a013c03480e71b223c4c77f8055121202844108c8e81430034842405581ce364420b802101d204fc1e88f110d7e1ad434487b30efe16f446385a31e15013e034801f00f6013c02a819702f2042c03480cd038205140ec80a0809f01540cb8179021601a4784818b191a013c783813d1c01062e4e0878f0ad21ae20bcc18b00aa065c03480cd031601540cb810b00d20a0c13f86e90f5e1bac29f8417042e12444bf40a1a07e142a00fc0690936007a027c3df00361604807881909660f3a00fc069003e0a341ee815f11c225dc168401f803e0a34050804f1daa36447018f11191e00344ca40a19d9e362c776816d132a37f2027c28d003e013c2f080690142098c1ee85c3049e25fc375892d075d02860508d891dba1ba46fd841709220c7a050ced31c023c1c53d8c8c803f01a400f82ef00d2007c027828d0bc2160405783dd00d6057c2e182d10c76185c0bc82ba803f01a42be8069003e0282146c04f0bc201a413dc53f004216141ee90d3149617a424385370a46306212bc4910f7212d4419418b9086))))) (q (q (q (ReplayFast.packedGroup 6 0x9c2124c1e1005609242f180ed002a044a0efc5e30586077c3194249849215dc0f0802b0bc6095c24980e11f923f3c7b9836105861da416a87a884af00ac12484f5012615dc05881e1031e065c0ba80e11f923f3c344897a849315dc01589c31ee5078601580931352005401585770126178c076804d197604540c686f50432068c7d684710809077e2668339114e0bca0cfc34d00de054e148892a81a7099c20b899b082e099c2e9906f099a0c34482820b0cca17e4445402b802a00aa065ccb1196a27cc655402b81a6077c124802b1b9e04646e0402b80560ecc0a982e504ae032c0cf843a81970b942ee841904ce09ec0f08e3b1c9e0f4415f908100060c340cb829f0fe21d9c065873c84f7140c0cb80e9057e0c343d3425785ca0ecc2bc819f1f01054e015825702a63f9c7248fc104cb105448e415384ca393413282671c76393c0a981870f65099620c829b13fe3f1212bcf7f1f06106448e8e24805710bc4f0802b0b96065c35a877f055e3dfc7b888750f2a231a015c25704ca3f047ee802b1fcd099620c891d12b1095e7bf829b1f05092606981df085e0ecc058824904ca095c4f080e900c20ca416283b3094a15dc7ee8fe111fa038434542658b060b7a12bc1970492278435a876d0efe095c7e086ab1f89095e20a827506c23fb2069c1df04ae0ecc069861300a9096613385a7014602942e3869b0a5a0d9c48c818484af077c12b894d0aee0e1c4f38ff084af26040efc01503be17ec28842498bc20bb2112c5dd0609077e11284bb044a077c2bb8fab1f621f0c7cb42258a7e033601085e907ba102412485371372033425141f985aa095a0efc5e121a601342ce827b04ca12ec1128e2d03f20ad40ef422584b2161c133866f0ce21e9c38b842b061a065c43c8059044909967b28e2119523d8c7b38f690e9a105c0cb867504ca172c196913b1a6e3db416a805904ad09ee2f0827a856b172c0cb42af92aa19c438b8fbe83a310540e8407f891e01fa14fd0b31045044e20a81128537124c1af428d882a27d2143c5790aee336a141cfc104ea3fa213cc219141509d620a89d484e31ad43b6875d04e1020e20c808284e30d7c7e940eb81d6259a132c7610dbe1b9212ccf990ce23e5a124c021012610242f488e1118107ae00c81ea844b050c8599085082e133432f421f8aea32ea0fcc74d1c6507d600a8a4c839b137409841a7846208cc67f415388261eda094c5790aee3fd206ec5d521a502be19b88f680d7037428240338252170c094853f006604a42c280af003a042c1ee806b0bd20b443ba84b107b5051600c8f02825300cc403814502a612ec0944153834e051409480330bc2007400a86b50eda07342bb81531fc1078636381190d9507360e685771f7e2bfc7ee41cd8d8e04ac36541a7828a04a4019810b09621a420a2c145028e26740a28147006600740d385e102a61fd20d3c605028a07340a3803303be12440d386e683bf38b471b802b1c6107360a28033028e042c25886e682a7034c0ef4145828a051c0a981cc83bf0b942bf804f06ae22ec2ab8539094107362bc8577039a034c30d8055142a3f2a0e6c01503c1054e019848d02a6069e085857f0bc2007410f82790e96069c0ef82d505b607d20d3c5e1039a07e40d382b8843f178487f880905aa0b8415681f580de19ec2fe86010c5a11c43cd860e828b00741e88147028a054c0bd41e19fe23f3410f8e5482f715e449d41538aee12342bc861b14ae3f2a0a2c1450065051e084803c828b042c25840f184b6051a01bc0370079037e209876080932674770403d80323bda019c033007a15fc0748275000e00742f6833b095e0ad4170817b044617ac0378249028a012406f80f0806700f42e1803280fb00647864033807a03a403e819700663e147b28f7f1ee224a4135403380fa04a401e80e9032e054c25d85770b3e3efc7ee803303ea3f820ecc4dd0ea20fec0ec41539f523f1c7f4812b802a046203ec07d0b8600f2044c0191e4101f601e80e9023601f42a18089094a09c4425819702a626a4417811104b208942488689042e2a0c20683130f9101f601e80e904e2065c141884b003a0224143828d02220a6c2c182e503c2096c095807d04ca1cf4343878d134a240a14dc11104b204ac08883a504490a364d48088850f00f404480e904e2212c71c801510663ef41728579033e3eea141c271007a03a44258f9f032e3d8c7168f99074a3e742cf803284e309c40448281007909c6138803d01d2041c26d8089002a26240b5808884e3022401e8271050303a40c1819684e33c2472280150c2509660268cbc844b013466041f785ea0fda023c04707ed077600a898883b3001c188840306fe04ea0ebc6b90fba100a0eac5771cad062e246848f1a0905b62bb8d6482cf15dc6b4414580be09d400e85eb074e253c1a787c8825701346544129806e3bca090c05f139500f61a0803c811300dc09040678aee3f3a01ec067003a16141e883d3007a02247c28f7f1f063dc434481d5032e046c26e88211c4a32b4183811511650226033803d01123fa47868fc103aa065c26e81f68113019c01e801903aa065c08d8015003a16141e883d3011204a426e813102560bac6b0412b89ba0c443448765103610342dc825b0d922a342c781dc8253393c17588211ac6335c118815b0af2) (ReplayFast.packedGroup 6 0x41416382cb0a6a04dc1bf80ae80d3016419488e314420b0c49f829906e201ba023c0ed020a0b2c1638069008e091c02d90370872428402082a500de137c1908277127d011e38e80ed020a0b042f181a308e2011c2a683878aa2125c2ba882919650d9e08282c70a6901a68548068808f011c08282c70596178c07681a308ee153429a8137064a10a404b888d0cd1011e1b7804686c739144148ccc8047024c0118602808f0d9c08282c705960b042f180ed034611c42a68093038214d41b18137015e011c301837f0045011e023800d0aea332405e8ce0808f15d402386bf10521cf435a8cc919ca3204201877f0b5e1d42023ce4118da39846fa89c109ba0c440a1877f008d0dfe1b680ed064613ac899436386c60d9c0068cc5017a33621b1c5e301da068c0828367058211c41b183691052023462e43699aea00dc71e436381da178c0d18209020a08941b382c108e20da41b1837f105233721bfc96b105233621b1c5e301da068c23881050582015c1b482cb058e14d41b684771c7a1ad43bf8363064644cc26684eb07ee14ac47b436391b237c43a8831107f60d8c5d443699cae20a466f41fd80de04bc0fe436786de15340498367001a15721b3c09301da041416085e3034611c42a686bd06ce1bd465d81011c610d9e0498575197e20a471a4361802234ea1acc3590022354405e8d5c86b300446a34087840a1e0c43083ed0d9e2944043844e86af00446a24353802235146758d49137a352a028c2050f060fb44f2870500a10d3e18888f4869315d4626434798ba15d462f417382e601b21a0c4d70c850cee2ba8d64864f15d46b4431f87ba05da14cc24103760a64111431786221374486431584c2215a189c6932112404c5814307825e06ea181c5d90b3a0c9c34a82fd8cc619aa17cd0790d8a1e7217ac26310250bce7d285751f4109961328dd684af095c7b342ef9996390c1388d5685db35042ba8d3c85d73f742ba8fe485bf15d475d422f943641e4362822f22050b167e185751f7d0ad60e481c705aa096c1be42af9eee15d47b9425984b23e5a14fcea1053715d474e42959b0a15d46c142919f8235746688fe90016373c7d181e51d650a2e667857519a509ee15d8369057902f605e869284eb39146ac8ccd04e3002c309426d84b624fa029c20507da005c02942679eca3a6c425837a84cb15d46ef42598aea3e6a12bc5751ed5020e7e88f9b19923554134808284a315d472042498aea3eea117c9fb140d034607480d081471674051413f802e04fa027c57b009d07d604988e083d7024c24341e1850e158a0efca0b1319067e0948f1a82f705ec4e6418f81d2189201cc00d0071061600a896882ff1a9c4b141538126145a081c5d10a3d02ae00b80aa81d7042477b40dd9daa00ce019802a807b020401e807c81a7006476c403d821200f40a2849b03d60fd2068c32d06a503364e0878f0c8502c626b8620814b135c49289be81470cac1a9407782ea42fa01bc41501da178c3be402b8056028c03b853f006d028e01580818126051a03bc02b0212033401e402b8056138c50580a50056020403b81e1025a03b4068841904ce02c42428251067213342bc857701a60fe444c84f30eee14a41b3818520e61eac38d80a31a46255a069c47d1c8102c6133841913161d9c859873905161ab412c40a58056078403b8081014a38a471f80b1090a077a058c33909d6094428685e301da0ca4161838100c202c417089990e96054c0a640a580ee07840158081014a12142bc833909d603b44658e2b0163178c076832905860e04030904f13321cd416940a581da15e42bb80a51c460fc471540a583be38f2040c07703c200ac05282e5016208f4242830d0102220420d40a5805601dc0f080ed0102065c05280d101da024c2bc80d30ca21d5c46540d39cc221c472f40a583c2065c040802b00ee029407680d19c7e15e42b28e58814b03b4871869f0af2005407680d306be28ec7204081805601dc0f080ed032e02040528e5d1c7e137431984850af2232c72c40a58056078403b80ed002a0d7c24288cb00a9020604089c31c51020607689c303ea388a03bc01500560784040807701621214172823d061a2204068408183c200ac0768081090a124c19c84cd033e12144658015092642143df408180ee00ac075812d03c20204052804d19c6003c5c58fd2814b00540768265014a15e47e881a101ba040c4ec40a5809a331a040c0ed0832099c4c585a711021d9c8598739051602940518a550d5a171c0bf822f01020c545228649209215e410c8fd6810310f414a80810e9d03ae03b81e10056065c075848509260ce4266818f033f3f4c00a8634831f05d420c82670ba621747e640eb83c201dc0cb873f002a03462bb8b8b1f9102c6172823d067203444814077805601dc076862905ca07842f18349090a02c40758f751962003c08940eb802a0d7a058c0ed088609b203bc1e10056092405880ed00ee3de42b2838e80ef178c076832905860e04030904f05c20edc03b8485067213ac4cc819f029901de0ef85e305860b547e9841901d60efc03b8cca816300ac04980b1049207840c7819704ae3e3c0958f7884af270c12b848504a20ce4266801509ea05d435a866d0efe0c34105868104e209d47e9841912f619144bc42719fb642147fe4257802a)) (q (ReplayFast.packedGroup 6 0x1dfc45240d598d215d4636403f807e01b65ba82cf0bae06fc0be8589090100fe0238023007e0b12025c2c10a2500fe01f802300961c74145404b891600340c681990dea1b54228822d0ee226140fe403f8046122c117812d00ca012c0068993022a06344ff81990e7a1bd437d8411081e1b54228822d1752083c12e803f0386276403683b501aa00ea01fc115001a00fc01c83b501aa043a025c0e9009640cc043404b80460a2a023c023008e009c0d28b750d6e078c025813903263dec69c81071c46136c00889888327008c0238027034a1adc5ba81e3009604e40c980110046011c01381a50d6e2dd40f1804b027209fc3098de88327350c1e08cf68273001c69d8f8506c23dc47468e2502b6211450084dd043a1f64384825b1b5e103451a81388097011c16781bf045a012c35b810716ea078c0c982351ab233ec3c484028327008c11a8d508097011c35b80230236012c16781bf045a2dd40f186b7046a064c6798d07080627f439e404b859e06fc1168b7503c61adc01182351ac6343426e8317130a0dec1fd80ef01f20eb40258896846b004449186bf20121cf43cf81c8808f08d402382ed002209563098550846b008c0238500844b00441934047808e049e0288017010d03362ba8fcf198a136c06640b989ae0332023c023008e02e41128107024e0d3c13a412799863f1c0938fbe844b089411a87a30d6a1e3c13f8df5068237e211ac48f145e0f041388c84844b1dc43f081fd9fd615d47f141958fce335a05cc2350172064c67987a304fd064e24783c1145e345205ccd5f0aea356a05acc4b14a63582023c29b004604cc10f80e90172011c0fe815502a201744cc8195056e0e241c682c104aa06ec0f182b305be08940c98471075e0f5405a82ef1f890b7e11782df0d8635d216fc2b504e20f0463042b59ba6294c62d42b3846a08bc2d4429b86a20d344a041fd85660c6c0df8b7d0379011e05c80e9004604cc10f81c1015e250402382bf02a20dcc1a14047808e02bc05c80e903820c34191834305760b1c0fe42258f46390c71d887d1c81011e0578941017203a40118133043e070411a8a2d0b5201740aa8811061a0d0c15d82c1058e011c037847107620fec0ff81bb045a089211ac3551aa5089605e890d1aba135c6b640b9804604cc10f85dd017202bc4a0814e843f441427840b98bba02e40748513058e02bc186832303fb01bc0ff81bb045a2de20c9c8290022184c661414f8bba03a415f815502a20b8c02e8194826711b414783b0817303a428982c10046011c05c8471220a1e041d840b9804603a428982c1008e11c41d883af07aa0fec099805d0b52222482290890172142467d41338af611c41d783d5015e0ec453280e90a260b1c1d9802302aa20440a7830d055601bc29d81ff0d0e06ec11682110e6e1cf439d90210e4a0ef405c848f08aa193c68340b99326312a023c1fd017220a41a440238bc6008c02380af0266064c1948061031e413c1b6829900dd04ce07685e3065a302c2778b9d110e2964099419386de15340c9809304ae03b42f181a30a9a0414160802308e2064c049821f1a9a00441278fb2843f087c2ba8e30843f20a410f41938326041416085e301da068c238854d06de0e1a0c9c5e3044a0dbc27a80ed034611dc2a68463020a0b1c1608047015e008c52c847908e20a6c0fe81930672247c26683e7046a0eb4224859b03c62e940ff806f06da0c8c40882b500ba1cac39383150dae1bdc39c845106ca0da214dc4f501da178c0d184770a9a118c08282c70582011c057802314b211e423881930672247c26683e7075a0fec224859b03c607fc037836d0646204415a805d0e56404c2ba83f71f9a0da47e4896b06c5064e08282c70bc6011c057802301da068c52c8477012612140c984a7061a0c8c147806f075a07fc1ea81bb0a8a0ef211ac0111992336c200904083fb340c4148c50832703b42f180930326221c099c05d106902e62ba8cfe815f0b2c8524047808e041416085e301da068c238854d0046024c0578ea1016e3532057c04701260a6c0238023020a0b042f180ed034611c404980b70aea3522023c54d03fa02bc02381070a9a008c0998d111d7a100405c8ec2826704cc08382df082602e41fd83ad07aa004460341fd808e153401181fd1d2634444558ec283fb011c011813305be22ac37841338aea343a023c54d026602bc023802306de178c2a680ed034611c408282c1071602dc0fe81191ad5011e023813280f3100411a899f0be6050c3bf86dd00f1011e2f180ed034611c408282c1016e008c1b7833b062634e40fe80468627008c07685e30626093c193c00d189104ce08282c10bc603b40d184710a9a008c099837f0bc603b40d1847107160e3c0d18471016e35aa099c1050582008c0998326817302e44d883d5090a0eb427b8338864f178c07681a308e204141608326871f1374209904908ca12143bb8339204213dc61b41338bc603b40d18471016e04cc2ba8d528267178c07681a308e202dc26e85751aca0464824800d090a31340998338871702dc6aa437f816e35ba193c0b7064d07f60068841017a311a0dcc24103fe06e20abc57518f902be54883ee808f293469f402381da178c0e0804700b2068c479810508ee0b2c163802303fa0db4191815709d60fac40a40238046) (q (ReplayFast.packedGroup 6 0xc340dd822d038900a605a807115c600a2028c1ff03760a8c07340178012178401181c10af601e40538861040a1e0c0558017071a0b8c34a81e5123614ec09f80ad0401005e03c87830156008c09780e50f0608b4028801705ea2b5203cc02302e601e4661898f1f8101e60dc8047001215ec2f08023041e021c03c898f1c9200344e0818d03321db437a86d50b86013c45d84511f460f5409783bd05c61a541bb407982721dbc03c420f99a2170c05e8cb88373011c00485e1004626dc0f2806f03fe06ec0dc812f1f82089412741e5864a0b8c87041b9808e00242f08023037606e40f290e1010e0b8c0978139049e01e67ee80791ab9079611680470012008c1868325038b084409787390272050a0dcc1bb0046334405a80bd170a409c65c4173808e00242f0802301d202bc89d832d05aa0b8c03781ff037608b409781390fda288c25f826300ba39240b98938832b2db40e440e3996a31d40718c6681a3178489d832d176a03420c9cb7d0f8e0e2417482b88283003465e814118d505562f0832505c60ae200dc3d90035052e7f380bd1f4d039601180e506b105062608ce081bf1dbc1754087931e3aca01fc2cf0bae2dd40df858902f9002600482cf10c200fc0dc85d70ed6238c5ba8047037e153c0f1806f02fa0c8431682f7010e0b540e487290e822ff437687a30922183a043c009059e218401f81b90ed60694011851b037e06f4023824503c601bc19082f705aa07243958bfd20261eb400680de80a7014c04340f3829615c403440098012035606a808681cb0f7c38a8a3d117614542c940d58156014a01ac05b11c6091c0a5876b144240dc2b880690a0a0a940378321127e09dc1b884df01ca0afc2ad83c8801300d4004408386520b0c82786d0806b00fc0118035048e016c0a590371442238c2b88069016a14d40ff850501ca0c8408b893e806b00fc0118133043e00d40dd81bf1452078c165894101e604b40ff806f01060c84111805f02a903360b0841e806b008c099821f007e0914120894101e6011c05a812d00de424401a81bd03c6107c066808384b609dc0e3872b01aa404c3c68141050a020a066c32101aa03340e280c306e60ada01ac03f04820914023806f004604b4099821f128203cc01a827702a900d602381c10d3200fc120824500de0c8401180b5212204b4099821f128203cc5c2841f06b600d40aac0d5019b05041098083819a020c3aa4141820e0a5414f89c1143503562ae80d5091e184c4208a57020e03346644035838a23c40614009807e008c0048047016a00d4011812d05e504362b8821b057103ce19480e900c20552004c03f0046011c05a8009006b1dac0a59037048e016c16585710a6a01a41908505127e09dc4154009804602d402383b3007e04cc20f8009037a06fc0ff8035048a01bc0c981950642078c1d982b7057a1a741b9857105e2030c162848b0ee20a440a082b48013008c05a8195001102d62b083e71175002608682cb0326008c01f828b001a0b0405a80f30e5e079400440b5821a0b2c0c98023007e0a2c00682c1008e0704120869900de02d41ad8a7311360eb205ac32108d20afc05a8371045504362b882cb0326008c01f828b001a0b04023810d037607fc0378321057e0dcc1b8818f0446079602f80b4821b15c42b682cb0326008c01f828b001a070434c821b057e0b54162848b0d6a1db43e68119021a3f9a0c9c023007e013c45d83e703260656003800501d204cc1d9841f0516003405f829102320b120c9c57b11d2011c0c981bb03fe164403782e30841064e2ee82410436064c03740b5816a0b142458771056a07940ca40df9986312c66880df199d02d605a8cfc8407095412b420185620ab41be408d8ede023413241fd85f221020f5c57d0a9e16440f541d78ab2130c24f906a827300340088c4a81f3136c08340ab858e0802023c2c7040606f201fc023007e02ac023802716ea0b3c0f180b91eca3d8c33a8e2101c6153c7b640b98b86009a023c0ab055e02e40238023015615f41ee8045137e22ec23883fb181e10343a484d7224243041f940b9808e02ac01f80b9195203be38e812681733dbc05c8f6a815700fc01180ef01f2009c35b82cf037e08b405585c3020e3e7c425898501f7075c07d837a8157009c2e182cf16ea1adc2eb8023128606fc0be8591075e0eb423883fb09f1006e00d83df147a22ec23680ab097210941e640f981f2008c185412d808a26fc0fa8ac481f303bc01f812d04b21c7407c412d807e03bc0968f9f1f360d5c71684750d6a1e3c49a86b9024e3e744398cb708b2144a096c127007e03bc07cc55d021e09247d840ef807e008c02380270bae1adc16781bf045a05f411f85c31f2a046c7d48e9b1286099c4c280ef01f2225a023c023007e0c2c179403f807e04b40238b750d6e04e47bd81071c4601fc3e78205195504e65ba82cf0bae06fc0be86b7109e078c2a78591075e0eb423883fb07fe31d46f482a91d29011e023871d025a00fc3058a5b0aa104b601f8047004604b4712867f1f06294c38e8cac825b00fc036c0230a0100fe036803f008e04b409c419385c60afa09cc71d0272003430982511c7904e66648575198904b60968193001a1c7409c41938c2639842ba8e56827333942ba8cde825b0f0408780b101a9043e00689c10f16) (ReplayFast.packedGroup 6 0x174036804f03063e7c00a898504663e5a027c0e9009d01b6074807510963e5474d8fa9002a04c435a86bf0286351c3bf873d0e0e076202ec05d00da005430989a31c7d01b6004828080bb15dc00a89a31fb9014e045815902760dec384822d0ef607da027c009032d0096014804f00b201d4012805300ba15dc7d78fab1f6202cc718405d80da079c007857700e6018c728805d124101ce4d18ff080db40cc30f886520f2060416b90010aee3362031c73300bb41e44324053a066018a012c075012a01b4029852f00ba212c03a8009004a065c09888171f3d00960128d45102e189a02ec0750012005435a886500ba08c40cb898504fe3f6a02ecd5704fe344a029c05300121ef432685770af201742eb8fac80bb021c0f38cba80a701b400487bd00ba175c4d1805280bb00243de806d00021b6435a87cd0f1e1db403a81c1049e01e404682310706278c043807304be070c18681e7057e0af416482cd00ba02ac2468b2908b644c44238611085a13f4239852101461eea055cce719961f84641405d80ba2d9449c40a389ae03e2046c0090f7a062c54040798aee002419f808703ce0782036c0630a5e00244678231032e0a9c5f2406389761a842bb8fe114a6391a027c029009e0164031903300da01d4046857700f1023603a80150aee184c6348e57021e38f2036c01500d9018e03a85dd0012018c0bf84bb011a14bc1278d4b1f323edc0e68e9e811b15dc03a80799f2e32ec0878fb080c701d42ee80630a5e01e400a86b50f1e093c04681071c7e01fc7ea408d8c2637cc72e81cd1a0101e62ee80150aee203a031c0790206048c00487bd00c605ac0d380090412094c03a85770d6a1afc5d48cff18d2395c5a2878f0e420c3c1c181e70f1626ec31b825d17fa06d407b84ab1121018e00487bd0382018a043c9e311ca2ff203cc0090f7a01b64f08009038215dc0cc8ccf0daa079c08a848902bd018e125854a809f00a4027805880a701d42bc8e591ff60f047e8404f8dce01d4004869100aa067c1e08a0c805303b401440438602166a014c21900a6002401480432066013c00481970bc6082403182d500da178c00a8579034611c40a18bfd0e7206b40d7840306fd01b60048197010e01b40048078810f002446f80090aea004469040438012014c021804f80ea051a021c0090052178c104806305aa010c02740799e4a3c143f08d2480db15d400481970d7a1c240cf8d210a7a3c02021c831008500a6014852f050e015403686e6805314bc0148043808600244ed806d8012294c0bd406381da0cc2029c05300ea0166004814680a7176c1048304809f00240f0404380120a4a014c0090ac5008e04983af07620a3c223908d0816239c0db4017809e0f7445d40098012178400b859d065600a401182cf122e0bdc387800706e20a642228b74804700242f080170b3a00a419582fd0086008c3418b0d0a65008e004801700461d12028c59d0656178401482fd00862c44099874500461a0a021c37506f223ec51c40298596091484d4023865616742f08023000e238c2a490ad05fa0c0c27f86188047028c30e8a38803f000c00287d0802f0704004801f002e008c01682cf10c21e940d285e10a3606fc0de804703c6064c097832505ee0b540e4872b21121e3401480431ef220ec7b140439326038a014cf711efe3e0c7b28aff1c49007e02181c10012005c0148023008e0144029801f0e060abc13f8059001a32a202cc00d019500a60218029002e008c02788bb07ba080a021c01700d900a601187d7002e00343054017801200a416787a5005a005c2f081c116ea011c0df81e303fe064c126806f064a0bdc16a81bf045a21840e48a230e56098c809878d00b20a14031402981aa00a400b8043008e014403182f904b2219442c40639fa6331c53d8e3e8053010c00480170046070400f804700a200a435e86b50ede415c3bf828500b101462be89bf093a014453940298052018c03c89fd0d2501e6006807880c7016413180bd03963a8c16b8dea80b337cc63f8a7b1d8900a639589fd0e561e340a080bd053d007e02385e1015e44ec19680d105d20dcc2b6801f053604cc0438150803f0e3489d837301d2011c2f080591022007c0b484ed0051010e0218017008e0024011804f11760f541ee80ab0ede018c04682e30a6a04bc46d40ab998e3f4471f8a491f31018e1ab87a303fa123c3b683bc808702ac0218005000e011c0048023016a170c0278063011a0ab4171812f037d02362f0808d063a0622046c57b0bc214d419286950c56141c0cd868480c7008c09980cd017e023442080bd06a5010e05580470012008c0e089b70a26079403781ff054206ec021812f025a04cc0c880cd0186018c86240ab8012008c89d82dd01d207942f080af00de07fc0dd812f065a15ec4a08133029e021e273802880f333642ba8ce0802f00242f080230382005c1678861005a2dd402381bf03c608b40c9812f064a0bdc16a8a23032a098c668402d859e214c2ff857b02aa19ec2f88659066a01bc0ff81bc802f03540118017058a083c4c782ea802f005c01182c5008e00242f0802300f20e3419286af21c20b541ba8ae70ada037c05a85cf093a052c07381e303921cac24590890dfa1eb405e80d9077200b46684079801226dc023802303820ba403790e103fe)))) (q (q (ReplayFast.packedGroup 6 0x38a09dc09101da03dc7a5857701ba04ec008800d1a5a1c7464f413b812203dc0768f4d0b863cd408c80be8273227c06e40f781da03da099c165006504c617287e881ef22fc019409181da009407b8933012103de00480e9032e001428d8131004a070413f8e230c2603da098c0150123009400480191dd1023e04780910192056401c8b710e2104be2718088825b02ec2ba8f36803b0074015412580120b4a091c4e301a101c619b85db0eb215ec07682cb034601bc23c81ff03760a8c120890b00e2108c274859e821f00340088c44820715d47aa40f995e2165207bc0bf004a3d8a072ce1501bf039464f87e717ca0b0411680df037e0372072c0e501ba037c5f240e58f0608b45f240e3822a16940c640df84763d2a06dc5751e9503662bc80b881a315d405d40c5818a00aa066ca111e6d032e0498f4b019a34bc00980cb1eb203441d540cd802a032c7ac80cd01a31ad43c780931e96000c0028e171066115c26c8f5b1cfe44ec19681f8819b15f435a80931e961fbc34680cd01d239fa066c0931e96136435d8e7e819702240d4829c81773d74041c0cb00363cc40418f3b017e3d5c0e980ba8107020c06a8ca4817726f40104083946e02fa00dc01b1d06119c7af80831e76024c7a780a5017d020e00d8e8308ce3d7c074832900c2014405f80830bc6082c234904f041a0b4c2138f5d20620e4c1a5834d0826386c0928ca511ae053408a827d017622b445786451139020e7a78e1b00363a0c2338f5f019a02fa00dc01b01a23cea00dc0511db6006c652800f01b2020c7a740d180a23b6c00d8ca5001e03647a78547017d006e06c8f4f01a234cc0288edb002a020c00d8f3a81b30344699805b017e014476d809301da1d4c79d8f5f01b232948198021082a00543ec40d9817e0344699805b0ea63d7c0498f3b00a23b6c007826b1eb903460288edb002602fc0a186dd206a3d5a041c0bf10aa386a028c0511e76024c041801b0069020e028812d1e75014602885e301da04140d182c1059611c40208d3300d202dc741406980c20ca40c782990105010608282cb01da178c02d824700d240dc01a843900821412028cf4f017e386c0288f5f019b217c7ae40cb9eae15dc76d40bf81963d0c05f802706d502fe05f85c31e6502fe0688e13017e3d0464e87cf0f220f5405f8f41075e05dc23880cc81a30b6406a8ed2819b116c7a340bf817e3d0a065cf450aea3d0a05fc0ed06d6009c05f4017863e005a05fc5751e8902e60848ed0816300247048c9e8117158431f8784810b257445f82e50bba259432d82be804302c4010808b016200846ce80851b45022e6d18577017200f2042c08b1b4215dc042803d18ae00b400689811b5102162bb884f007900b6016867e80e7003423a880c8047008c076808500e607ec0104073810a01cc05ac0b5005501ce039808a817b01bc4618622810b02140458009007a15e42bb80210126375c6dc89471b850216015895d010a15fc0f980e701661e142268b85037502ce50b88b10c7d021601580ed010a194c4b04085810a022c01280090fbe00f2010c1df0012369c0f88c5f001a077c0048da702ca00846de80051aee066430990211ba20cdc05a8de301b20f543c285e308c5022e6d180ed0432022a011c023012602cc01585df01da438c4ae89b708c204140d181ed1afa0b042388307016e33aa011c0b3005602d401140858ee600aa011c0b3005602f405f8de10196377c0d0847d1bae008c04280cc819702fc06540cd8e6236ca065c5751bad02fe059802b017a104c05f857501960f541dd87630de6251443383b108e207c40f98347037a243c6bb40cb80560eb44eb8b91101502fe05980bd1bb6104c01581f118ba2fa46ba40bd816600ac3b98754816b257417283fd0cb608f2059c0af0166369c6d280931b3a251c6cf40b3815e02c62ba8da2815f002403a803c815b00cc220802a814700a42bb8029015a079c05180931fc60aa472b40ad89360f8c01440a380520024051829d0aee3fda055c49d05a2173c1cc87b10c7d028e004819e813f15d473f408d9f6201d477a408b8aea369a044c5790aee3d5a043c5771e6d01e681f88c680db005450e40598b8a15dc43d405380ae40c452883ed013d00de06d805709ba0c440294025804a00dc02c849b03a601b403a85ef0aee37740528dc280db00240d987ae80b3009424d8037004a074c02c809305ea0e1202cc093002a17bc62d4037801200f2014c009011100960048025007a01d401480ed006e01b402780591b6a3e7c1308015139d01660048183007900de07480ed001200f403a803711a2372c6e08d730146077201bc009007a00dc0c384150e561cf44ff91030356281a01bc0e901da002401e807500b2005435f81430e7a1c1c3bc8079006e361c42a8d7880f337540ec86c080b3002401e886f02861de4076807500b200dc6ee80090aee00f202ccdd519da07343604029804a00a402c80790012234401e40799b6a36dc004803d00ea36fc08780b118b10166004803d00b2178c44481b30d7d01ce0048579007901660048511007900a60128029001200f402c88d100bb002401e80750aee377202cc009007a2344004803d002a15dc6e686b50efe370c01bc8a50f1500a6004803d005200dc10c8a0c8053002413c803c804b0164012802900ea) (ReplayFast.packedGroup 6 0x41d980410aee02e2020c26b1ea9001e010805f01ca0044013802d0026175c0038001017e0ca41c0804b059a045c46b8699076602e42bb8f5502ba25f47ac4021804202fc003802d00260744000402d8022001c00083b3017e03b4088846700420b3c0cb89f9002a02e2003c0070272009c008c0070022007e06d80ba802302ec008809f000202fc14481028023007c03280890176004423a803d00c202fc1ae84cd09ae004c054832f048a033200fc0bb005a022400083b301e602e2000c0410002016c05f801f00f1000602d80010e5e065c05f867d0081016e000800701ba001c44f4001808202fc02d80010e6201e60528012800302fc02d810d0042126c03c810f0286000404786dd0da61bcc0538d3101421f0c26680e90025029e05f80a71eaa3864200833d08a1029e03080bf082e1f0c06c80f680f3043424d8021017e02c4053801100f2328a053c0a7188902c605f83fb0e2a32842008c44811f02fc00686b50efe023c05884011a621d3468440b19eaa1d3473f408f918e0e44740405b800e016c6968011017e3d3408680210d6a105c3bf87611e95016e0038f4d017e016c12380b101e2003401080011c2a1b4c03c83fb011d03661978012819b250487a40b7804e04b2020c12d004e0332003c041000d01a620989f10226211a020c09301b2178c2ba80b508e2010408282c1059601a408a80b71cfd04560208d2e8227121426686ee800b001413d40b1800a02c205ec0050179044600289ac821b00140904101800a044a07dc00505f503e6002862281ef001440040f1800a272a076c005042903a6002829681cb001481840e3800a118a06fc0050841034e00288cc819f00145dd40b5800a068a03ec00503d101ee00282be80ef001415d403b83de15fc07c40318af215dc05d84e31e95004e01885191dbe004c01d8f3e80e7195405a405189c6109a027c009017d012e002904c807f1744067402f801a00ba009cf531c3e01440098d350e3a296c6534013807e004c76f403f84e20354653401384e2329c247801314de294201dc973000a024c7a98e09004e329c05d8e1f031a01cc23a86f51ec2012c0804027800a009a018c4e3006100de0198ed0806b15d47ac402d8aea34ba014cef300123cd200dc00900ea0422003c4e30175001601680290b86006c0038005030638b2016c0070aee00a400d80051c7a0a247284029800e06a40d8401b800e03b400289e0800f01dc00480f7017e01dc004800501ee00dc70b801b11c603b42ba80bb0bae0b3c5ba80070e8e06fc3b58e1f007e0c2467a85c30ae610040868c2505c60e6a00dc00501ee03b470a80090c8d001600d800501ee00dc0768029001202fc7a5802d029234b420080de805b03dc0028029001203b47a680371e9602fc00d80e9004205d40168d2d0e621dac3e082b104da2262016c00908020392014c0f7005200140768f4d0b8603dc01480bf000a03b406e801502323cd2014c00501da01f42e183c700ea006c00280ed0052005435a877f005a3fa4668875107f6079c895803a805b04ac00280ed005200540cc86d50d7e1cac03a80e91f46212c65c908513e2079c01c8db7081a03c40e34029803603b40028075005a00a47d4402d80ea006c2bb802d006a00541354035800a03b47f1402d803601d400280ed1fd200a600a82a710b5006e07680e9000a3ac407b8e7d001215dc735400581d200b40cb8037000a1674436801b005203dc05f802d01a61e840888035102e224c651401b800a006c2188036800b00a407b802d01d2001403d80bf009e19f40cb407b805203dc01680518a32034a027c02901ee00b406980e9006a217c0c18e80806b00a407b80cd005b00a400d85d701ee00dc07480ed000a238c1678b75037e1dac003803f0ae61f0408d810d005a05f405f81d706120b8c1ba886103d6163408784a50736262453f8217150616d479c402d803600dc07b8007059e1dac01480e91d0e34d47ad883f017d001e5ba8037000e1d14856832b05ee00b408e4029806e002401a804f028e01ec014404f8aee01d401a804f002a09fc7e74035801200f402784db003600d400a827f000a146c0bb83d520c620ba01ac015009e09fc2bb8fc9027a3f3200dc05101ee00dc00d8035000a146c2ba861301ee3cda01ac05101ee0054069805101ee00dc06a8035021d01460048051002a01da028c05104fe02460048a0d028901de2e1814680a301dc02880e9000a146c048888309821f3c64180d510d10246002851b01d203b40cb87d7001204c46398a491cf101de028803701d2001476485dd0a3615ec86c8ec31d42041c42f8eca80a303a403b8051086639c2028c037001222fc028407780ee03a406a819680ef03a40398156806f03b40028133006d00ee4d388bc806f04ec04880e90b8600dc7078e771e52123c05f87e31e5d00de04880bf01d2170c04880371cf2379c09d8a151d0100de2e1813b012203b400281151c2202fc01b8f3f1e6e038c3cc8d2b1e7a00ec3eb8c9a806f3cdc18884d901c634ac01d8c9b006e00840ba872d00ee1a3c2d880fa822b04ec04880ed022a02fc70c83a111261dfc70e87d71382319208ac13b091e024405f84d902de1d7c1fd878709520eb2071c4d90bea1004320403b800e003408a819907221b541fd83ad07620f54238803b0cee)) (q (ReplayFast.packedGroup 6 0x8420c82690b9a41443fc835f0b8e15b4306875a8043001c141401b800e0004004803d015e006c09a80070bae0b0c16a80010aee3f740708269007e23bc7f0401b800e0004004842f007900660008009007a00645028001001200f400c80030002002401e801b0aee375c42f8d748037017400040198002005400180af00321054146899703a9006600a80030032041c16182d5000202740b54019802a000c35a878f003201fc0b54019802a000405780211c89003e008800f01220002007c0110016000c000800903be01b401e400b8006004400080090032002c0848a0d000e00040048109015e186c094869110be0152005c001000602bc0048109001600ac007802300cd003e01780030002002408481e7001e006c02f80af006209bc1138243005a065a018ca0f01f1008e015802f0002002408481e7001e006c0058023006603ec18c80308067090c0bc40318002175c015802f015e23e405e402f80be0c8440140238002041c0f3805f0452089c18c832104b609bc08f883701f21d2c17f872b01ae1b5c3c684710d72008a015c0010012175c08481e7001e006c005805f015e15b4060802b01a6033c03d82c90642086c037806b02f200b60048109001e00b4135816c805b059c084402b8002002408481e7001e283a011c0071aa238ec28280c90071006e2eb802b0001002e00080090bae04240f3805f012a02bc005801b0ada008c060802b86520e04161804b05820b3416a81170392235c391822d0e3e06d2011c5d7141221140ad8bfd0e421f9437a857705aa033c03d82c1061a06d407e908302c608dc11c8525033a1a8c615401b80020024084800b0002079c5048bfd070a1c8416a825b019e08841134019803201f4008401980320044001801b000e00040578009021215dc6678cdf1092336200dc01b0001006600880010012005401e4011802600ac0118011003100ae0088ee90047002401380bb00123cb2009c007002600ca008c0590056008c0038059000606a4019801d005e004401640238b8a15dc00387d71c4e32bc00381a9006600740f380750c6e057c2bd83d50046037a017c0070aee06a4019801d00ea17147be8f8d002a00bc001803100a632bc71381e7091e018c7c5815f13be05c2018c0071efa36c41468f72805f06a42e2829d000e15dc7be8007035200cc00e857700ea00bc0018f8d014a3dca017c015005b2604488402b8e32001c0d48033003a005403a809b0145007600a801d000600c430987c4803b15dc06580be8007000c003802b003a00cc043402b8012004c05b4029804e0342009c027002600ea00ec007006d000e012800300120122001c0010012051c00080290aee000c00e8faf1f2e3eac40e8e308007001c2bb8001015e00240e088e9000615ec71886e70fae1a5c31b8cbb07aa037c0f380228053001c00081c1097600a2011c2d50ce622f200ec0090119006e00489af1919004e0038085006500460048184800f004411e83d7000e15fc0304007802600b4003801b017e004411e83250bc6034c011801d06ce049c0878118803b00b4003801b0085004e01680070036004a003c4e300220f5c0168023000e0b1c084801d005a00441eb8007058e02240844007800e00442f180d307ae00b402d80bf017615d47aa8ca1001a01a2003c0230b3e178c00880d307ae138c3ac86cf07da0cdc00380ef05a5001e1cc8a73000d004e0918f54802300b400981090046138c008801d804a1712008c02d0026042427180110111004e0088047020a0aac00980711201004e00880130012008c09385e3016a11c427180bb005a0b8c2ba8e171eb225c465040138012004408282cb0556011c27180bb066e014416a802d0a6a04dc38e82e306ea007400985751c2e3d64650849309f63d5200ec0970cc90046271807305b602cc008802b0216007417085e30afe024c026802e805b0104016857f00c901060168073005a0134271802d05b60044015810b003a0b842f1857f012602cc017d0d30082081c03b8079005e015c0a98531083d01e601184610b3d01de1f386a50759015e06180c700ae253a020c0e700821662008c1f307c200440dd4065847a0f5c030c6a9018900b604980611e72002401680ea80c3138c0308009012600b40a3406181263cdc2ba808280b7138c0924043825e042201dc01113ad00be19981908047008c02184e300a9008e01780230bb6016c021803b09c601a430d402f805a010a011c5e300c2016c021803b012615e427180231ff201a47dc40238002138c021805b0af2024c16b802f00ca3ecc65f899500450196271804300b615e42f1803b00d204040118ce080c30b0402d8001008606bc5fe82d507ad008e03e802280b70054021c0010012020201dc03b09c6283201dc001001203d2016c09309c61b9a010cf9f0b9a3f52003c07701c6010a001c57b05ba18ec06f40018002008402d8003000e008402d8003048a000446a802d00de09cc01d405b8042000407f8001004223540df8a29068a22e2016c021034a00b2001c02d0006008400081bb039e088a016c02d0041010622685ce8077275c0ed82e7002100b60b28000804302b40004011800e07cc2bf80e71136022c5c2400780762bc444d878480030044013802100be039400080150dd1000605f802d002600440138007032e) (q (ReplayFast.packedGroup 3 0x13c00480070006003470b848f14ae3d52003c007002e002a002c007007a004c0048004801b00f40048013005100060128000801700f4013800b000626fc0058003093a1124055400b807a03540058109000200940098027017615d4000802500260034650400b800200940098109004e02ec00589810069002e003801301b50016013801e8003002c0088005000e15842a98001001207d414e816109460262002c011001600040e0800705a2005c02280ab0bee175c31e80048017004400080af0012000c005803d001e17942eb80150032006c0cb841d0efe1ed401080071b82373c1358dd48043001c35f872b0332) (ReplayFast.packedGroup 0 0x100260074002803d0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35498 : (runProg 6 (evenMask 217) (s35498,get4 s35498 0) p35498).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6273 := (m.poolC false [10, 53] [15] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6687 := (m.poolC false [53, 60] [63] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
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
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h10 h50 h66 h74 h75 h89 h98 h101 h116 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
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
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s35498 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z4740,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1029,Z5603,Z1029,Z1029⟩,⟨Z1934,(R Z6604 u101 101),Z1934,Z1934⟩,⟨(R Z2997 u114 114),(R (R Z7312 u75 75) u101 101),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z282,Z4916,Z282,Z282⟩,⟨(R Z1198 u119 119),Z5855,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R u98 Z2179 98),Z6790,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3207,(R Z7419 u119 119),Z3207,Z3207⟩⟩,⟨⟨(R u10 (R Z483 u9 9) 10),Z5141,(R u10 (R Z483 u9 9) 10),(R u10 (R Z483 u9 9) 10)⟩,⟨(R u96 Z1450 96),Z6110,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2351 48),(R (R Z6928 u75 75) u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3433,(R (R Z7541 u101 101) u118 118),Z3433,Z3433⟩⟩,⟨⟨Z742,Z5303,Z742,Z742⟩,⟨(R u32 Z1628 32),Z6348,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2615 113),Z7075,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3672,Z7670,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4769,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1088,Z5696,Z1088,Z1088⟩,⟨(R Z2025 u101 101),Z6652,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z3046,(R Z7334 u75 75),Z3046,Z3046⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z5016,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1241 96),Z5954,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2237 u75 75),(R Z6813 u118 118),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3264,Z7458,Z3264,Z3264⟩⟩,⟨⟨Z590,Z5171,Z590,Z590⟩,⟨(R u89 Z1503 89),Z6158,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u48 Z2403 48),(R Z6954 u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3495,(R Z7563 u119 119),Z3495,Z3495⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5423,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1656 96),Z6396,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u50 Z2745 50),Z7100,(R u50 Z2745 50),(R u50 Z2745 50)⟩,⟨Z3764,(R Z7777 u118 118),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z173,Z4817,Z173,Z173⟩,⟨Z1122,Z5743,Z1122,Z1122⟩,⟨(R u112 Z2061 112),(R Z6715 u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3105,(R (R Z7374 u75 75) u101 101),Z3105,Z3105⟩⟩,⟨⟨Z349,Z5061,Z349,Z349⟩,⟨Z1307,(R Z6012 u118 118),Z1307,Z1307⟩,⟨(R u112 Z2279 112),Z6854,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3326,(R Z7482 u118 118),Z3326,Z3326⟩⟩,⟨⟨Z651,Z5220,Z651,Z651⟩,⟨(R u32 Z1534 32),(R Z6266 u75 75),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2437 112),Z6979,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3528,(R Z7605 u101 101),Z3528,Z3528⟩⟩,⟨⟨Z936,Z5501,Z936,Z936⟩,⟨Z1796,Z6444,Z1796,Z1796⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7145 u101 101),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3831,(R (R Z7799 u101 101) u119 119),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4875,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1160,Z5824,Z1160,Z1160⟩,⟨Z2110,Z6747,Z2110,Z2110⟩,⟨Z3152,(R Z7396 u75 75),Z3152,Z3152⟩⟩,⟨⟨Z401,Z5096,Z401,Z401⟩,⟨(R u89 Z1397 89),Z6054,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2319,(R Z6878 u119 119),Z2319,Z2319⟩,⟨Z3384,Z7503,Z3384,Z3384⟩⟩,⟨⟨(R u10 Z688 10),Z5261,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u32 Z1579 32),Z6304,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2481 112),Z7020,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3620,Z7632,Z3620,Z3620⟩⟩,⟨⟨(R Z988 u81 81),Z5560,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u116 Z1850 116),Z6492,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u113 (R u89 Z2937 89) 113),(R Z7168 u119 119),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩,⟨Z3869,(R Z7825 u118 118),Z3869,Z3869⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4746,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z1042,Z5649,Z1042,Z1042⟩,⟨(R u98 Z1968 98),(R Z6618 u101 101),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z3006,(R Z7317 u75 75),Z3006,Z3006⟩⟩,⟨⟨Z293,Z4932,Z293,Z293⟩,⟨(R u32 Z1209 32),Z5862,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2193,Z6794,Z2193,Z2193⟩,⟨Z3222,Z7425,Z3222,Z3222⟩⟩,⟨⟨Z522,Z5145,Z522,Z522⟩,⟨(R u96 Z1457 96),Z6120,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2363 48),Z6933,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3446,(R Z7545 u101 101),Z3446,Z3446⟩⟩,⟨⟨Z749,Z5308,Z749,Z749⟩,⟨(R u96 Z1643 96),Z6366,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u116 Z2663 116),Z7082,(R u116 Z2663 116),(R u116 Z2663 116)⟩,⟨Z3701,(R Z7679 u118 118),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z154,Z4778,Z154,Z154⟩,⟨(R Z1093 u81 81),Z5707,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R (R Z2029 u101 101) u119 119),(R Z6686 u118 118),(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,⟨Z3050,(R (R Z7339 u75 75) u119 119),Z3050,Z3050⟩⟩,⟨⟨Z331,Z5030,Z331,Z331⟩,⟨(R u96 Z1247 96),(R Z5966 u75 75),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2241 u75 75),Z6820,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7463 u101 101) u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z616 u75 75),Z5184,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u89 Z1509 89),Z6168,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u48 Z2408 48),Z6958,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3503,Z7569,Z3503,Z3503⟩⟩,⟨⟨Z883,Z5453,Z883,Z883⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z6404,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨Z2749,Z7105,Z2749,Z2749⟩,⟨Z3817,Z7781,Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z186,Z4825,Z186,Z186⟩,⟨Z1129,Z5749,Z1129,Z1129⟩,⟨(R u112 Z2070 112),(R Z6723 u101 101),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3121,(R (R Z7379 u75 75) u119 119),Z3121,Z3121⟩⟩,⟨⟨Z353,Z5065,Z353,Z353⟩,⟨(R u89 Z1337 89),Z6022,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u112 Z2286 112),(R Z6860 u101 101),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3333,Z7486,Z3333,Z3333⟩⟩,⟨⟨Z660,Z5227,Z660,Z660⟩,⟨(R u96 Z1548 96),(R (R Z6276 u75 75) u118 118),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2466 48),(R Z7004 u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3579,(R Z7611 u101 101),Z3579,Z3579⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5526,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1809,Z6460,Z1809,Z1809⟩,⟨Z2840,(R Z7150 u101 101),Z2840,Z2840⟩,⟨Z3855,(R (R (R Z7808 u101 101) u118 118) u119 119),Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z260,Z4889,Z260,Z260⟩,⟨Z1167,Z5828,Z1167,Z1167⟩,⟨(R Z2131 u97 97),(R (R Z6774 u75 75) u118 118),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3156,(R Z7403 u101 101),Z3156,Z3156⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z5106,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R Z1411 u75 75),(R Z6070 u101 101),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2333,Z6887,Z2333,Z2333⟩,⟨Z3393,(R Z7508 u119 119),Z3393,Z3393⟩⟩,⟨⟨Z706,Z5265,Z706,Z706⟩,⟨(R u96 Z1599 96),(R Z6320 u101 101),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2485 112),(R Z7030 u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3647,(R Z7656 u119 119),Z3647,Z3647⟩⟩,⟨⟨(R Z1014 u52 52),Z5564,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 (R u98 Z1858 98) 116),Z6576,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨Z2958,(R Z7295 u75 75),Z2958,Z2958⟩,⟨Z3873,(R Z7829 u119 119),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4755,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5674,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1988,(R Z6626 u101 101),Z1988,Z1988⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7323 u75 75),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z298 u66 66),Z4963,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1218 32),Z5870,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2205,(R Z6801 u118 118),Z2205,Z2205⟩,⟨Z3235,(R Z7430 u119 119),Z3235,Z3235⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5157,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1486,Z6136,Z1486,Z1486⟩,⟨(R u112 Z2377 112),Z6943,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3452,Z7550,Z3452,Z3452⟩⟩,⟨⟨(R Z773 u75 75),Z5357,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1647 96),Z6374,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u116 Z2674 116),Z7088,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3733,Z7685,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z158,Z4799,Z158,Z158⟩,⟨Z1101,Z5726,Z1101,Z1101⟩,⟨(R u48 Z2039 48),(R Z6692 u119 119),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3075,(R (R Z7365 u75 75) u118 118),Z3075,Z3075⟩⟩,⟨⟨Z340,Z5042,Z340,Z340⟩,⟨(R u89 Z1286 89),Z5978,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R u48 Z2255 48),(R Z6825 u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7469 u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z622,Z5192,Z622,Z622⟩,⟨Z1516,(R Z6242 u75 75),Z1516,Z1516⟩,⟨(R u112 Z2429 112),(R Z6967 u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3510,Z7575,Z3510,Z3510⟩⟩,⟨⟨(R u50 Z899 50),Z5475,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R Z6420 u101 101),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨Z2754,(R Z7113 u118 118),Z2754,Z2754⟩,⟨Z3823,(R Z7790 u118 118),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4851,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R Z1143 u118 118),Z5792,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R u112 Z2076 112),Z6728,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3132,(R (R (R Z7388 u75 75) u118 118) u119 119),Z3132,Z3132⟩⟩,⟨⟨Z374,Z5069,Z374,Z374⟩,⟨Z1348,Z6032,Z1348,Z1348⟩,⟨Z2306,(R Z6865 u119 119),Z2306,Z2306⟩,⟨Z3341,Z7492,Z3341,Z3341⟩⟩,⟨⟨Z667,Z5234,Z667,Z667⟩,⟨(R u96 Z1559 96),(R Z6284 u75 75),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2473 112),(R Z7009 u101 101),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3595,Z7616,Z3595,Z3595⟩⟩,⟨⟨Z970,Z5533,Z970,Z970⟩,⟨(R Z1815 u97 97),Z6468,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2921 113),Z7155,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3859,(R (R Z7812 u101 101) u119 119),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z267,Z4903,Z267,Z267⟩,⟨Z1180,Z5833,Z1180,Z1180⟩,⟨Z2136,Z6779,Z2136,Z2136⟩,⟨Z3175,Z7408,Z3175,Z3175⟩⟩,⟨⟨(R u10 Z471 10),Z5116,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u32 Z1426 32),(R Z6084 u118 118),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2342 u101 101),Z6898,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3399,(R Z7531 u101 101),Z3399,Z3399⟩⟩,⟨⟨(R Z723 u74 74),Z5277,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1603 96),(R Z6332 u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2515 113),(R Z7054 u75 75),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3656,(R Z7660 u101 101),Z3656,Z3656⟩⟩,⟨⟨Z1018,Z5574,Z1018,Z1018⟩,⟨Z1873,(R Z6588 u119 119),Z1873,Z1873⟩,⟨Z2978,(R (R Z7302 u75 75) u118 118),Z2978,Z2978⟩,⟨Z3878,(R (R Z7844 u118 118) u119 119),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4762,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1076,Z5692,Z1076,Z1076⟩,⟨Z1996,(R Z6640 u119 119),Z1996,Z1996⟩,⟨Z3041,(R (R Z7328 u75 75) u119 119),Z3041,Z3041⟩⟩,⟨⟨Z309,Z5001,Z309,Z309⟩,⟨(R u96 Z1232 96),Z5895,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2227,Z6805,Z2227,Z2227⟩,⟨(R Z3259 u119 119),(R Z7453 u101 101),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u10 Z569 10),Z5164,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨(R u89 Z1497 89),(R Z6150 u118 118),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2387 112),Z6947,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3462,(R Z7559 u118 118),Z3462,Z3462⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5391,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1652 96),(R Z6386 u119 119),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u116 (R Z2678 u114 114) 116),Z7093,(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,⟨Z3760,(R (R Z7772 u101 101) u119 119),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4808,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1112,Z5733,Z1112,Z1112⟩,⟨(R u48 Z2047 48),Z6702,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u116 Z3086 116),(R Z7369 u75 75),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z345,Z5057,Z345,Z345⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5996,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u112 Z2269 112),Z6849,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3321,Z7473,Z3321,Z3321⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5213,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1523 32),(R Z6258 u75 75),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2433 112),(R Z6974 u101 101),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3521,(R Z7601 u119 119),Z3521,Z3521⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5484,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6434 u119 119),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2797,(R Z7140 u118 118),Z2797,Z2797⟩,⟨Z3827,Z7794,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4858,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1147 u118 118),Z5813,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6739,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3140,(R (R Z7392 u75 75) u119 119),Z3140,Z3140⟩⟩,⟨⟨Z379,Z5077,Z379,Z379⟩,⟨(R Z1383 u25 25),Z6044,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2313,(R (R Z6874 u118 118) u119 119),Z2313,Z2313⟩,⟨Z3372,(R Z7497 u119 119),Z3372,Z3372⟩⟩,⟨⟨Z671,Z5257,Z671,Z671⟩,⟨(R u32 Z1575 32),Z6294,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2477 112),(R Z7015 u101 101),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3616,(R Z7625 u118 118),Z3616,Z3616⟩⟩,⟨⟨(R Z983 u81 81),Z5540,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u98 Z1845 98),Z6482,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2930 113),(R Z7164 u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3863,(R Z7816 u101 101),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4910,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1191,Z5842,Z1191,Z1191⟩,⟨(R u98 Z2167 98),(R Z6785 u101 101),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3184,Z7414,Z3184,Z3184⟩⟩,⟨⟨(R u10 Z476 10),Z5133,(R u10 Z476 10),(R u10 Z476 10)⟩,⟨(R u96 Z1440 96),Z6098,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2346 u101 101),(R Z6923 u75 75),(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3424,Z7536,Z3424,Z3424⟩⟩,⟨⟨Z738,Z5290,Z738,Z738⟩,⟨(R u96 Z1607 96),Z6340,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7067 u75 75),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3665,(R Z7665 u101 101),Z3665,Z3665⟩⟩,⟨⟨(R u116 Z1024 116),Z5583,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6596,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2991,(R Z7306 u75 75),Z2991,Z2991⟩,⟨Z3885,(R Z7849 u119 119),Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4742,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u116 Z1030 116),Z5624,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1946 u34 34),(R (R Z6612 u101 101) u118 118),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R Z2998 u114 114),(R Z7313 u75 75),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z283,Z4926,Z283,Z283⟩,⟨(R Z1199 u119 119),Z5856,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z2185 u74 74),Z6791,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3208 u118 118),Z7420,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u10 (R Z484 u9 9) 10),Z5142,(R u10 (R Z484 u9 9) 10),(R u10 (R Z484 u9 9) 10)⟩,⟨(R u96 Z1451 96),Z6112,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2352 48),(R Z6929 u75 75),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3434,(R (R Z7542 u101 101) u119 119),Z3434,Z3434⟩⟩,⟨⟨Z746,Z5304,Z746,Z746⟩,⟨(R u32 Z1629 32),Z6350,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2616 113),(R Z7077 u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3675,Z7671,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4773,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R Z1089 u81 81),Z5697,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R (R Z2026 u101 101) u119 119),(R (R Z6676 u118 118) u119 119),(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨Z3047,(R (R Z7335 u75 75) u101 101),Z3047,Z3047⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5024,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1242 96),Z5956,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2238 u75 75),(R Z6814 u119 119),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7459,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5173,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u89 Z1504 89),Z6162,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2404 48),(R Z6955 u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3498,Z7564,Z3498,Z3498⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5427,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1657 96),Z6398,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u50 Z2746 50),(R Z7102 u118 118),(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3810,(R Z7778 u119 119),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z174,Z4818,Z174,Z174⟩,⟨Z1124,Z5744,Z1124,Z1124⟩,⟨(R u112 Z2064 112),Z6717,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3108,(R (R Z7375 u75 75) u101 101),Z3108,Z3108⟩⟩,⟨⟨Z350,Z5062,Z350,Z350⟩,⟨(R u10 Z1327 10),(R Z6014 u119 119),(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u112 Z2280 112),(R Z6856 u101 101),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3327,(R Z7483 u119 119),Z3327,Z3327⟩⟩,⟨⟨Z652,Z5221,Z652,Z652⟩,⟨(R u32 Z1535 32),(R Z6268 u75 75),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2457 48),Z6981,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3533,(R (R Z7607 u101 101) u118 118),Z3533,Z3533⟩⟩,⟨⟨Z941,Z5505,Z941,Z941⟩,⟨Z1797,Z6446,Z1797,Z1797⟩,⟨(R Z2811 u53 53),(R (R Z7147 u101 101) u118 118),(R Z2811 u53 53),(R Z2811 u53 53)⟩,⟨Z3832,(R Z7800 u101 101),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R Z244 u101 101),Z4878,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1161,Z5825,Z1161,Z1161⟩,⟨Z2113,(R Z6765 u75 75),Z2113,Z2113⟩,⟨Z3153,Z7398,Z3153,Z3153⟩⟩,⟨⟨Z403,Z5097,Z403,Z403⟩,⟨(R u89 Z1399 89),Z6056,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2327,(R Z6879 u119 119),Z2327,Z2327⟩,⟨Z3385,(R Z7504 u101 101),Z3385,Z3385⟩⟩,⟨⟨(R u10 Z689 10),Z5262,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u32 Z1580 32),Z6314,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2482 112),Z7021,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3642,(R Z7652 u101 101),Z3642,Z3642⟩⟩,⟨⟨Z989,Z5561,Z989,Z989⟩,⟨(R u116 Z1852 116),(R Z6570 u101 101),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 (R u89 Z2939 89) 113),Z7170,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩,⟨Z3870,(R Z7826 u118 118),Z3870,Z3870⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4751,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1044,Z5652,Z1044,Z1044⟩,⟨(R (R Z1974 u101 101) u118 118),(R Z6620 u101 101),(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨Z3009,(R Z7318 u75 75),Z3009,Z3009⟩⟩,⟨⟨(R Z294 u66 66),Z4957,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1210 32),Z5864,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2202,Z6797,Z2202,Z2202⟩,⟨Z3223,(R Z7426 u101 101),Z3223,Z3223⟩⟩,⟨⟨Z531,Z5146,Z531,Z531⟩,⟨(R u96 Z1458 96),Z6122,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2364 48),Z6937,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3447,(R Z7547 u118 118),Z3447,Z3447⟩⟩,⟨⟨Z764,Z5309,Z764,Z764⟩,⟨(R u96 Z1644 96),Z6368,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u116 Z2671 116),Z7083,(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3703,(R Z7680 u118 118),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z155,Z4779,Z155,Z155⟩,⟨(R Z1094 u81 81),Z5712,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u48 Z2032 48),(R Z6687 u118 118),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3051,(R Z7340 u75 75),Z3051,Z3051⟩⟩,⟨⟨Z332,Z5031,Z332,Z332⟩,⟨(R u89 Z1281 89),(R Z5968 u75 75),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2248 48),(R Z6821 u101 101),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7464 u101 101) u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z617 u74 74),Z5185,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u89 Z1510 89),(R Z6234 u75 75),(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u48 Z2410 48),Z6962,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3505,(R Z7570 u101 101),Z3505,Z3505⟩⟩,⟨⟨Z895,Z5455,Z895,Z895⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z6414,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨Z2750,Z7109,Z2750,Z2750⟩,⟨Z3820,(R (R Z7787 u118 118) u119 119),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z187,Z4827,Z187,Z187⟩,⟨Z1133,Z5785,Z1133,Z1133⟩,⟨(R u112 Z2071 112),Z6724,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7380 u75 75),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z354,Z5066,Z354,Z354⟩,⟨(R u89 Z1338 89),Z6024,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2287 112),(R Z6861 u101 101),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3335,Z7487,Z3335,Z3335⟩⟩,⟨⟨Z664,Z5230,Z664,Z664⟩,⟨(R u96 Z1556 96),(R (R Z6278 u75 75) u119 119),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2467 48),(R Z7005 u119 119),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3589,(R Z7613 u118 118),Z3589,Z3589⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5528,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1812 u97 97),(R Z6462 u101 101),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R Z2865 u52 52),(R Z7151 u101 101),(R Z2865 u52 52),(R Z2865 u52 52)⟩,⟨Z3856,(R (R Z7809 u101 101) u118 118),Z3856,Z3856⟩⟩⟩,⟨⟨⟨Z261,Z4896,Z261,Z261⟩,⟨Z1168,Z5829,Z1168,Z1168⟩,⟨(R Z2133 u97 97),(R (R Z6775 u75 75) u119 119),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3157,Z7404,Z3157,Z3157⟩⟩,⟨⟨(R u65 Z450 65),Z5107,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1419 32),(R Z6072 u101 101),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2334,Z6892,Z2334,Z2334⟩,⟨Z3394,Z7509,Z3394,Z3394⟩⟩,⟨⟨(R Z718 u74 74),Z5266,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1600 96),Z6322,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2487 112),(R Z7031 u119 119),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3649,Z7657,Z3649,Z3649⟩⟩,⟨⟨(R Z1015 u52 52),Z5565,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u98 Z1859 98),(R Z6582 u118 118),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2959,(R Z7298 u75 75),Z2959,Z2959⟩,⟨Z3874,Z7831,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4757,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5679,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1989,(R Z6628 u101 101),Z1989,Z1989⟩,⟨Z3031,(R (R Z7324 u75 75) u101 101),Z3031,Z3031⟩⟩,⟨⟨(R Z299 u66 66),Z4970,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1219 32),Z5871,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2209,(R Z6802 u119 119),Z2209,Z2209⟩,⟨Z3249,Z7431,Z3249,Z3249⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5159,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1488 u25 25),(R Z6138 u101 101),(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u112 Z2378 112),Z6944,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3455,Z7551,Z3455,Z3455⟩⟩,⟨⟨Z774,Z5362,Z774,Z774⟩,⟨(R u96 Z1649 96),Z6376,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u116 (R Z2675 u114 114) 116),(R Z7090 u118 118),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,⟨Z3756,Z7686,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z159,Z4802,Z159,Z159⟩,⟨Z1102,Z5727,Z1102,Z1102⟩,⟨(R u48 Z2041 48),(R Z6694 u119 119),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3077 u52 52),(R (R Z7366 u75 75) u119 119),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z342,Z5050,Z342,Z342⟩,⟨(R u89 Z1287 89),Z5980,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u48 Z2259 48),Z6826,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3317,(R Z7470 u119 119),Z3317,Z3317⟩⟩,⟨⟨Z628,Z5197,Z628,Z628⟩,⟨(R u32 Z1520 32),(R Z6244 u75 75),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2430 112),Z6968,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3512,(R Z7597 u101 101),Z3512,Z3512⟩⟩,⟨⟨(R u50 Z902 50),Z5476,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨Z1765,Z6422,Z1765,Z1765⟩,⟨(R Z2758 u53 53),(R Z7114 u119 119),(R Z2758 u53 53),(R Z2758 u53 53)⟩,⟨Z3824,(R Z7791 u119 119),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4852,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R Z1144 u118 118),Z5794,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z2083,Z6729,Z2083,Z2083⟩,⟨Z3133,(R (R Z7389 u75 75) u118 118),Z3133,Z3133⟩⟩,⟨⟨Z375,Z5070,Z375,Z375⟩,⟨(R Z1359 u74 74),(R Z6038 u75 75),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2308,Z6866,Z2308,Z2308⟩,⟨Z3351,(R Z7493 u101 101),Z3351,Z3351⟩⟩,⟨⟨Z668,Z5242,Z668,Z668⟩,⟨(R u96 Z1560 96),(R Z6286 u75 75),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2474 112),(R (R Z7011 u101 101) u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3613,Z7617,Z3613,Z3613⟩⟩,⟨⟨Z971,Z5534,Z971,Z971⟩,⟨(R Z1817 u97 97),(R Z6476 u118 118),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2924 113),Z7156,(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3860,(R (R Z7813 u101 101) u119 119),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4904,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1185,Z5834,Z1185,Z1185⟩,⟨(R u10 Z2140 10),Z6780,(R u10 Z2140 10),(R u10 Z2140 10)⟩,⟨Z3176,Z7409,Z3176,Z3176⟩⟩,⟨⟨(R u10 Z472 10),Z5122,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u32 Z1430 32),(R Z6086 u119 119),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2343 u101 101),(R Z6917 u75 75),(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3412,Z7532,Z3412,Z3412⟩⟩,⟨⟨Z724,Z5281,Z724,Z724⟩,⟨(R u96 Z1604 96),(R Z6334 u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R Z7060 u75 75) u101 101),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,⟨Z3660,(R (R Z7662 u101 101) u118 118),Z3660,Z3660⟩⟩,⟨⟨(R u116 Z1019 116),Z5576,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6590,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2984,(R (R Z7303 u75 75) u119 119),Z2984,Z2984⟩,⟨Z3879,(R Z7846 u118 118),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4763,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1077,Z5693,Z1077,Z1077⟩,⟨Z2010,Z6646,Z2010,Z2010⟩,⟨Z3042,(R Z7329 u75 75),Z3042,Z3042⟩⟩,⟨⟨Z310,Z5003,Z310,Z310⟩,⟨(R u96 Z1235 96),Z5919,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2229,Z6809,Z2229,Z2229⟩,⟨Z3260,Z7454,Z3260,Z3260⟩⟩,⟨⟨Z573,Z5166,Z573,Z573⟩,⟨(R u89 Z1498 89),(R Z6152 u118 118),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2388 112),Z6950,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3464,(R Z7560 u118 118),Z3464,Z3464⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5414,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1653 96),(R Z6388 u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u116 (R Z2680 u114 114) 116),Z7094,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,⟨Z3761,(R Z7773 u101 101),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4811,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1114,Z5738,Z1114,Z1114⟩,⟨(R u48 Z2048 48),Z6704,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u116 Z3087 116),(R (R Z7370 u75 75) u101 101),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z346,Z5058,Z346,Z346⟩,⟨(R u89 (R Z1304 u81 81) 89),(R Z5998 u101 101),(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨(R u112 Z2273 112),(R Z6851 u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3322,(R (R Z7479 u118 118) u119 119),Z3322,Z3322⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5214,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1531 32),(R Z6260 u75 75),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2434 112),Z6975,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3522,Z7602,Z3522,Z3522⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5487,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6436 u119 119),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2807,(R Z7141 u119 119),Z2807,Z2807⟩,⟨Z3828,Z7795,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4868,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1148,Z5815,Z1148,Z1148⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6741,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3146,(R (R Z7393 u75 75) u119 119),Z3146,Z3146⟩⟩,⟨⟨Z380,Z5083,Z380,Z380⟩,⟨(R u89 Z1388 89),Z6046,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2314,(R Z6875 u118 118),Z2314,Z2314⟩,⟨Z3373,Z7498,Z3373,Z3373⟩⟩,⟨⟨(R u10 Z676 10),Z5258,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u32 Z1576 32),Z6298,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2478 112),(R Z7017 u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3617,(R Z7626 u118 118),Z3617,Z3617⟩⟩,⟨⟨(R Z984 u81 81),Z5541,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u98 Z1846 98),Z6484,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2933 113),(R Z7165 u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3864,(R Z7817 u101 101),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z276,Z4912,Z276,Z276⟩,⟨Z1195,Z5849,Z1195,Z1195⟩,⟨Z2168,Z6786,Z2168,Z2168⟩,⟨Z3191,(R Z7415 u101 101),Z3191,Z3191⟩⟩,⟨⟨(R u10 Z477 10),Z5137,(R u10 Z477 10),(R u10 Z477 10)⟩,⟨(R u96 Z1444 96),Z6100,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2347 u101 101),(R (R Z6924 u75 75) u101 101),(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3427,Z7537,Z3427,Z3427⟩⟩,⟨⟨Z739,Z5291,Z739,Z739⟩,⟨(R u96 Z1608 96),Z6342,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u116 (R u113 Z2603 113) 116),Z7068,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,⟨Z3666,(R Z7666 u101 101),Z3666,Z3666⟩⟩,⟨⟨(R u116 Z1025 116),Z5585,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1924,Z6598,Z1924,Z1924⟩,⟨(R Z2993 u114 114),(R Z7307 u75 75),(R Z2993 u114 114),(R Z2993 u114 114)⟩,⟨Z3886,(R Z7850 u119 119),Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4743,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 Z1031 116),Z5638,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1950 u34 34),(R (R Z6614 u101 101) u119 119),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2999,(R (R Z7315 u75 75) u118 118),Z2999,Z2999⟩⟩,⟨⟨Z287,Z4929,Z287,Z287⟩,⟨(R Z1200 u119 119),Z5857,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z2189,Z6792,Z2189,Z2189⟩,⟨(R Z3210 u118 118),Z7421,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z518,Z5143,Z518,Z518⟩,⟨(R u96 Z1452 96),Z6114,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2361 48),(R Z6930 u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3437,(R Z7543 u101 101),Z3437,Z3437⟩⟩,⟨⟨Z747,Z5305,Z747,Z747⟩,⟨(R u32 Z1633 32),Z6352,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u113 Z2617 113),Z7079,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3677,Z7672,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z141,Z4775,Z141,Z141⟩,⟨(R Z1090 u81 81),Z5704,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R (R Z2027 u101 101) u119 119),(R Z6680 u118 118),(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨Z3048,(R Z7336 u75 75),Z3048,Z3048⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5027,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1244 96),Z5958,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2239 u75 75),Z6815,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7460,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z5178,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u89 Z1505 89),Z6164,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2405 48),Z6956,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3500,Z7565,Z3500,Z3500⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5429,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1658 96),Z6400,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u50 Z2747 50),(R Z7103 u119 119),(R u50 Z2747 50),(R u50 Z2747 50)⟩,⟨Z3813,Z7779,Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z177,Z4821,Z177,Z177⟩,⟨Z1126,Z5745,Z1126,Z1126⟩,⟨(R u112 Z2065 112),Z6718,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3109,(R (R Z7376 u75 75) u101 101),Z3109,Z3109⟩⟩,⟨⟨Z351,Z5063,Z351,Z351⟩,⟨(R Z1329 u25 25),(R Z6016 u119 119),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 Z2281 112),(R (R Z6858 u101 101) u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3328,(R Z7484 u119 119),Z3328,Z3328⟩⟩,⟨⟨Z653,Z5223,Z653,Z653⟩,⟨(R u96 Z1546 96),(R (R Z6273 u75 75) u118 118),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2458 48),(R Z7001 u101 101),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3564,(R Z7609 u101 101),Z3564,Z3564⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5508,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1798,Z6448,Z1798,Z1798⟩,⟨(R Z2812 u51 51),(R (R Z7148 u101 101) u119 119),(R Z2812 u51 51),(R Z2812 u51 51)⟩,⟨Z3852,(R Z7801 u101 101),Z3852,Z3852⟩⟩⟩,⟨⟨⟨Z247,Z4879,Z247,Z247⟩,⟨Z1162,Z5826,Z1162,Z1162⟩,⟨Z2116,(R Z6766 u75 75),Z2116,Z2116⟩,⟨Z3154,Z7399,Z3154,Z3154⟩⟩,⟨⟨Z404,Z5101,Z404,Z404⟩,⟨(R u89 Z1401 89),Z6066,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2328,Z6882,Z2328,Z2328⟩,⟨Z3388,Z7505,Z3388,Z3388⟩⟩,⟨⟨Z695,Z5263,Z695,Z695⟩,⟨(R u32 Z1581 32),Z6316,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2483 112),(R (R Z7027 u118 118) u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3644,Z7653,Z3644,Z3644⟩⟩,⟨⟨Z991,Z5562,Z991,Z991⟩,⟨(R u116 Z1854 116),(R Z6572 u101 101),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2946,(R Z7293 u75 75),Z2946,Z2946⟩,⟨Z3871,(R Z7827 u119 119),Z3871,Z3871⟩⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4753,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R (R Z1063 u5 5) u17 17),Z5658,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1977,(R Z6622 u101 101),Z1977,Z1977⟩,⟨Z3018,(R Z7319 u75 75),Z3018,Z3018⟩⟩,⟨⟨(R Z295 u66 66),Z4960,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1215 32),Z5865,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2203,(R Z6798 u101 101),Z2203,Z2203⟩,⟨Z3228,Z7427,Z3228,Z3228⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5147,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1466,Z6124,Z1466,Z1466⟩,⟨(R u112 Z2375 112),Z6939,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3449,(R Z7548 u119 119),Z3449,Z3449⟩⟩,⟨⟨Z765,Z5312,Z765,Z765⟩,⟨(R u96 Z1645 96),(R Z6370 u101 101),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u116 Z2672 116),Z7086,(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3704,(R Z7681 u118 118),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z156,Z4782,Z156,Z156⟩,⟨Z1095,Z5720,Z1095,Z1095⟩,⟨(R u48 Z2035 48),(R Z6688 u118 118),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3052,(R (R Z7362 u75 75) u101 101),Z3052,Z3052⟩⟩,⟨⟨Z333,Z5034,Z333,Z333⟩,⟨(R u89 Z1283 89),Z5970,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R u48 Z2249 48),Z6822,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7465 u101 101),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z618,Z5186,Z618,Z618⟩,⟨(R u89 Z1511 89),(R Z6238 u75 75),(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u48 Z2411 48),Z6964,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3506,(R Z7573 u118 118),Z3506,Z3506⟩⟩,⟨⟨(R u50 Z896 50),Z5459,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z6416,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u50 Z2751 50),(R Z7110 u101 101),(R u50 Z2751 50),(R u50 Z2751 50)⟩,⟨Z3821,(R Z7788 u118 118),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4848,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1138,Z5788,Z1138,Z1138⟩,⟨(R u112 Z2073 112),(R Z6726 u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7381 u75 75),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z365,Z5067,Z365,Z365⟩,⟨(R u89 Z1340 89),Z6026,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2295,(R Z6862 u101 101),Z2295,Z2295⟩,⟨Z3337,Z7488,Z3337,Z3337⟩⟩,⟨⟨Z665,Z5231,Z665,Z665⟩,⟨(R u96 Z1557 96),(R (R Z6280 u75 75) u119 119),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2471 48),Z7006,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3591,(R Z7614 u119 119),Z3591,Z3591⟩⟩,⟨⟨Z967,Z5529,Z967,Z967⟩,⟨(R Z1813 u97 97),(R Z6464 u101 101),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R Z2866 u52 52),(R Z7153 u118 118),(R Z2866 u52 52),(R Z2866 u52 52)⟩,⟨Z3857,(R (R Z7810 u101 101) u118 118),Z3857,Z3857⟩⟩⟩,⟨⟨⟨Z262,Z4897,Z262,Z262⟩,⟨Z1175,Z5830,Z1175,Z1175⟩,⟨(R Z2134 u97 97),(R Z6776 u75 75),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3158,(R Z7406 u118 118),Z3158,Z3158⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z5111,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u32 Z1420 32),Z6074,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2337,Z6894,Z2337,Z2337⟩,⟨Z3395,Z7510,Z3395,Z3395⟩⟩,⟨⟨(R Z720 u74 74),Z5267,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1601 96),Z6324,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2511 113),(R Z7033 u119 119),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3651,Z7658,Z3651,Z3651⟩⟩,⟨⟨Z1016,Z5572,Z1016,Z1016⟩,⟨(R u116 (R u98 Z1860 98) 116),(R Z6584 u118 118),(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨Z2965,(R (R Z7299 u75 75) u101 101),Z2965,Z2965⟩,⟨Z3875,Z7832,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4759,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1070,Z5681,Z1070,Z1070⟩,⟨Z1990,(R Z6636 u118 118),Z1990,Z1990⟩,⟨Z3032,(R Z7325 u75 75),Z3032,Z3032⟩⟩,⟨⟨Z300,Z4971,Z300,Z300⟩,⟨(R u32 Z1221 32),Z5872,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2217,Z6803,Z2217,Z2217⟩,⟨Z3250,Z7432,Z3250,Z3250⟩⟩,⟨⟨(R u10 Z567 10),Z5160,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R Z1489 u25 25),(R Z6140 u101 101),(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2385 112),Z6945,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3456,(R (R Z7557 u118 118) u119 119),Z3456,Z3456⟩⟩,⟨⟨(R Z775 u75 75),Z5368,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1650 96),(R Z6384 u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u116 (R Z2676 u114 114) 116),(R Z7091 u119 119),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,⟨Z3758,(R Z7769 u101 101),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z160,Z4804,Z160,Z160⟩,⟨Z1105,Z5730,Z1105,Z1105⟩,⟨(R u48 Z2044 48),(R Z6696 u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3078 u52 52),(R Z7367 u75 75),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z343,Z5053,Z343,Z343⟩,⟨(R u89 Z1292 89),Z5982,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R u48 Z2260 48),Z6827,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3319,Z7471,Z3319,Z3319⟩⟩,⟨⟨Z634,Z5203,Z634,Z634⟩,⟨(R u32 Z1521 32),(R Z6246 u75 75),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2431 112),Z6970,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3517,Z7598,Z3517,Z3517⟩⟩,⟨⟨(R Z904 u17 17),Z5480,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1770,Z6424,Z1770,Z1770⟩,⟨Z2795,(R Z7137 u101 101),Z2795,Z2795⟩,⟨Z3825,(R Z7792 u119 119),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4854,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R Z1145 u118 118),Z5807,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z2084,Z6734,Z2084,Z2084⟩,⟨Z3134,(R (R Z7390 u75 75) u118 118),Z3134,Z3134⟩⟩,⟨⟨Z377,Z5071,Z377,Z377⟩,⟨Z1360,(R Z6040 u75 75),Z1360,Z1360⟩,⟨Z2310,Z6867,Z2310,Z2310⟩,⟨Z3352,Z7494,Z3352,Z3352⟩⟩,⟨⟨Z669,Z5252,Z669,Z669⟩,⟨(R u32 Z1573 32),(R Z6288 u75 75),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2475 112),(R Z7013 u101 101),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3614,(R (R Z7623 u118 118) u119 119),Z3614,Z3614⟩⟩,⟨⟨Z979,Z5537,Z979,Z979⟩,⟨Z1818,(R Z6478 u119 119),Z1818,Z1818⟩,⟨(R u113 Z2927 113),Z7157,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3861,(R (R Z7814 u101 101) u119 119),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4906,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1186,Z5836,Z1186,Z1186⟩,⟨(R u10 Z2146 10),Z6781,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨Z3181,Z7410,Z3181,Z3181⟩⟩,⟨⟨(R u10 Z474 10),Z5127,(R u10 Z474 10),(R u10 Z474 10)⟩,⟨(R u32 Z1431 32),(R Z6088 u119 119),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2344,(R Z6919 u75 75),Z2344,Z2344⟩,⟨Z3417,(R Z7534 u118 118),Z3417,Z3417⟩⟩,⟨⟨Z735,Z5287,Z735,Z735⟩,⟨(R u96 Z1605 96),(R Z6336 u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R (R Z7063 u75 75) u118 118),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3661,(R (R Z7663 u101 101) u119 119),Z3661,Z3661⟩⟩,⟨⟨Z1021,Z5580,Z1021,Z1021⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6592,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2985,(R Z7304 u75 75),Z2985,Z2985⟩,⟨Z3880,(R Z7847 u118 118),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4766,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1082,Z5694,Z1082,Z1082⟩,⟨Z2021,Z6648,Z2021,Z2021⟩,⟨Z3043,(R Z7330 u75 75),Z3043,Z3043⟩⟩,⟨⟨Z320,Z5004,Z320,Z320⟩,⟨(R u96 Z1236 96),(R Z5938 u119 119),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2232,(R Z6810 u101 101),Z2232,Z2232⟩,⟨(R Z3261 u119 119),(R Z7456 u118 118),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z574,Z5167,Z574,Z574⟩,⟨(R u89 Z1499 89),(R Z6154 u119 119),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2389 112),(R Z6951 u101 101),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3465,(R Z7561 u119 119),Z3465,Z3465⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5417,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1654 96),Z6392,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2725 113),Z7098,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3762,(R Z7774 u101 101),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4812,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1115,Z5741,Z1115,Z1115⟩,⟨(R u48 Z2050 48),Z6710,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u116 Z3093 116),(R (R (R Z7372 u75 75) u101 101) u118 118),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z347,Z5059,Z347,Z347⟩,⟨(R u89 (R Z1305 u81 81) 89),Z6002,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨(R u112 Z2274 112),(R Z6852 u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3323,(R Z7480 u118 118),Z3323,Z3323⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5217,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1532 32),(R (R Z6262 u75 75) u101 101),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2435 112),(R Z6977 u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3524,Z7603,Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5495,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6438,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2808 u51 51) u53 53),Z7142,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,⟨Z3829,Z7796,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4871,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1149,Z5816,Z1149,Z1149⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6743 u118 118),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3147,(R (R Z7394 u75 75) u119 119),Z3147,Z3147⟩⟩,⟨⟨Z382,Z5093,Z382,Z382⟩,⟨(R u89 Z1390 89),Z6050,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2315,(R Z6876 u118 118),Z2315,Z2315⟩,⟨Z3375,Z7499,Z3375,Z3375⟩⟩,⟨⟨(R u10 Z677 10),Z5259,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u32 Z1577 32),Z6300,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2479 112),(R Z7018 u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3618,(R Z7627 u119 119),Z3618,Z3618⟩⟩,⟨⟨(R Z985 u81 81),Z5551,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u116 (R u98 Z1847 98) 116),Z6488,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u113 (R u89 Z2934 89) 113),(R Z7166 u118 118),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩,⟨Z3866,(R (R Z7823 u118 118) u119 119),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z277,Z4913,Z277,Z277⟩,⟨(R Z1196 u119 119),Z5852,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R u98 Z2170 98),(R Z6788 u118 118),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R Z3205 u118 118),Z7416,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u10 (R Z480 u9 9) 10),Z5138,(R u10 (R Z480 u9 9) 10),(R u10 (R Z480 u9 9) 10)⟩,⟨(R u96 Z1445 96),(R Z6106 u75 75),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2349 48),(R Z6925 u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3428,Z7538,Z3428,Z3428⟩⟩,⟨⟨Z740,Z5293,Z740,Z740⟩,⟨Z1624,Z6344,Z1624,Z1624⟩,⟨(R u116 (R u113 Z2604 113) 116),Z7073,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z3668,(R Z7668 u118 118),Z3668,Z3668⟩⟩,⟨⟨Z1027,Z5586,Z1027,Z1027⟩,⟨Z1927,Z6600,Z1927,Z1927⟩,⟨(R Z2994 u114 114),(R Z7308 u75 75),(R Z2994 u114 114),(R Z2994 u114 114)⟩,⟨Z4733,(R Z7851 u119 119),Z4733,Z4733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4745,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1036,Z5642,Z1036,Z1036⟩,⟨(R u98 Z1963 98),(R (R Z6616 u101 101) u119 119),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z3005,(R (R Z7316 u75 75) u119 119),Z3005,Z3005⟩⟩,⟨⟨Z289,Z4931,Z289,Z289⟩,⟨(R u32 Z1203 32),Z5859,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2191,Z6793,Z2191,Z2191⟩,⟨Z3211,Z7422,Z3211,Z3211⟩⟩,⟨⟨Z519,Z5144,Z519,Z519⟩,⟨(R u96 Z1456 96),Z6118,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2362 48),(R Z6931 u75 75),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3445,(R Z7544 u101 101),Z3445,Z3445⟩⟩,⟨⟨Z748,Z5306,Z748,Z748⟩,⟨(R u32 Z1642 32),Z6356,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u116 Z2662 116),Z7081,(R u116 Z2662 116),(R u116 Z2662 116)⟩,⟨Z3699,(R (R Z7678 u118 118) u119 119),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z153,Z4776,Z153,Z153⟩,⟨(R Z1091 u81 81),Z5706,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z2028 u119 119),(R Z6684 u118 118),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3049,(R (R Z7338 u75 75) u118 118),Z3049,Z3049⟩⟩,⟨⟨Z330,Z5028,Z330,Z330⟩,⟨(R u96 Z1245 96),Z5960,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2240 u75 75),Z6817,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7461 u101 101),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5183,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨Z1507,Z6166,Z1507,Z1507⟩,⟨(R u48 Z2407 48),Z6957,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3501,Z7566,Z3501,Z3501⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5430,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u98 Z1749 98),Z6402,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2748,Z7104,Z2748,Z2748⟩,⟨Z3816,Z7780,Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z185,Z4822,Z185,Z185⟩,⟨Z1127,Z5746,Z1127,Z1127⟩,⟨(R u112 Z2067 112),Z6719,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3115,(R (R Z7378 u75 75) u118 118),Z3115,Z3115⟩⟩,⟨⟨Z352,Z5064,Z352,Z352⟩,⟨(R u89 Z1335 89),Z6020,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2285 112),(R (R Z6859 u101 101) u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3331,(R Z7485 u119 119),Z3331,Z3331⟩⟩,⟨⟨Z654,Z5224,Z654,Z654⟩,⟨(R u96 Z1547 96),(R (R Z6274 u75 75) u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2461 48),Z7002,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3572,(R Z7610 u101 101),Z3572,Z3572⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5524,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1800,Z6458,Z1800,Z1800⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7149 u101 101),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3854,(R Z7802 u101 101),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z258,Z4882,Z258,Z258⟩,⟨Z1164,Z5827,Z1164,Z1164⟩,⟨(R Z2130 u97 97),(R Z6767 u75 75),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3155,Z7402,Z3155,Z3155⟩⟩,⟨⟨Z405,Z5104,Z405,Z405⟩,⟨Z1404,Z6068,Z1404,Z1404⟩,⟨Z2331,Z6883,Z2331,Z2331⟩,⟨Z3392,(R Z7507 u118 118),Z3392,Z3392⟩⟩,⟨⟨Z705,Z5264,Z705,Z705⟩,⟨(R u32 Z1582 32),(R Z6318 u101 101),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2484 112),(R Z7028 u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3645,(R Z7655 u118 118),Z3645,Z3645⟩⟩,⟨⟨Z992,Z5563,Z992,Z992⟩,⟨(R u116 (R u98 Z1856 98) 116),Z6574,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u50 Z2957 50),(R Z7294 u75 75),(R u50 Z2957 50),(R u50 Z2957 50)⟩,⟨Z3872,(R Z7828 u119 119),Z3872,Z3872⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4754,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5671,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1978,(R Z6624 u101 101),Z1978,Z1978⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7320 u75 75),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z296 u66 66),Z4961,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1216 32),Z5867,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2204,Z6799,Z2204,Z2204⟩,⟨Z3234,(R Z7429 u118 118),Z3234,Z3234⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5152,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1475,Z6134,Z1475,Z1475⟩,⟨(R u112 Z2376 112),(R Z6941 u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3451,Z7549,Z3451,Z3451⟩⟩,⟨⟨(R Z771 u75 75),Z5332,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1646 96),(R Z6372 u101 101),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u116 Z2673 116),(R Z7087 u101 101),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3706,(R Z7683 u119 119),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z157,Z4783,Z157,Z157⟩,⟨Z1100,Z5723,Z1100,Z1100⟩,⟨(R u48 Z2038 48),(R Z6690 u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3074 u52 52),(R Z7363 u75 75),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z336,Z5035,Z336,Z336⟩,⟨(R u89 Z1284 89),Z5974,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u48 Z2254 48),(R Z6824 u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7466 u101 101),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z621,Z5189,Z621,Z621⟩,⟨Z1512,(R Z6240 u75 75),Z1512,Z1512⟩,⟨(R u112 Z2428 112),(R Z6966 u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3509,(R Z7574 u119 119),Z3509,Z3509⟩⟩,⟨⟨(R u50 Z898 50),Z5473,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R Z6418 u101 101),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u50 Z2753 50),Z7111,(R u50 Z2753 50),(R u50 Z2753 50)⟩,⟨Z3822,(R Z7789 u118 118),Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4850,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1142,Z5791,Z1142,Z1142⟩,⟨(R u112 Z2074 112),(R Z6727 u119 119),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7382 u75 75),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z366,Z5068,Z366,Z366⟩,⟨(R u89 Z1342 89),Z6030,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2300,(R Z6864 u118 118),Z2300,Z2300⟩,⟨Z3339,Z7489,Z3339,Z3339⟩⟩,⟨⟨Z666,Z5233,Z666,Z666⟩,⟨(R u96 Z1558 96),(R Z6282 u75 75),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2472 112),Z7007,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3594,Z7615,Z3594,Z3594⟩⟩,⟨⟨Z968,Z5531,Z968,Z968⟩,⟨(R Z1814 u97 97),Z6466,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R (R Z2890 u118 118) u119 119),(R Z7154 u119 119),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,⟨Z3858,(R (R Z7811 u101 101) u118 118),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z263,Z4900,Z263,Z263⟩,⟨Z1177,Z5831,Z1177,Z1177⟩,⟨(R Z2135 u97 97),(R Z6777 u75 75),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3163,(R Z7407 u119 119),Z3163,Z3163⟩⟩,⟨⟨(R u10 Z470 10),Z5114,(R u10 Z470 10),(R u10 Z470 10)⟩,⟨(R u32 Z1425 32),Z6076,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2340,(R Z6896 u118 118),Z2340,Z2340⟩,⟨Z3397,Z7511,Z3397,Z3397⟩⟩,⟨⟨Z721,Z5272,Z721,Z721⟩,⟨(R u96 Z1602 96),(R Z6330 u118 118),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2512 113),Z7035,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3654,Z7659,Z3654,Z3654⟩⟩,⟨⟨Z1017,Z5573,Z1017,Z1017⟩,⟨(R u116 Z1863 116),(R Z6586 u119 119),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2976,(R Z7300 u75 75),Z2976,Z2976⟩,⟨Z3877,(R (R Z7843 u118 118) u119 119),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4760,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1071,Z5684,Z1071,Z1071⟩,⟨Z1993,(R Z6638 u119 119),Z1993,Z1993⟩,⟨Z3035,(R (R Z7327 u75 75) u118 118),Z3035,Z3035⟩⟩,⟨⟨Z308,Z4986,Z308,Z308⟩,⟨(R u96 Z1229 96),Z5879,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2226,Z6804,Z2226,Z2226⟩,⟨(R Z3258 u119 119),Z7433,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u10 Z568 10),Z5163,(R u10 Z568 10),(R u10 Z568 10)⟩,⟨Z1490,Z6142,Z1490,Z1490⟩,⟨(R u112 Z2386 112),Z6946,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3460,(R Z7558 u118 118),Z3460,Z3460⟩⟩,⟨⟨Z777,Z5389,Z777,Z777⟩,⟨(R u96 Z1651 96),(R Z6385 u119 119),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u116 (R Z2677 u114 114) 116),Z7092,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,⟨Z3759,(R (R Z7771 u101 101) u118 118),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z161,Z4805,Z161,Z161⟩,⟨Z1107,Z5731,Z1107,Z1107⟩,⟨(R u48 Z2045 48),(R Z6700 u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u116 Z3080 116),(R Z7368 u75 75),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z344,Z5056,Z344,Z344⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5994,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R u48 Z2261 48),(R Z6848 u101 101),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3320,Z7472,Z3320,Z3320⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5211,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1522 32),(R Z6248 u75 75),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2432 112),Z6973,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3519,(R Z7600 u118 118),Z3519,Z3519⟩⟩,⟨⟨Z920,Z5483,Z920,Z920⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6432 u118 118),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2796,Z7138,Z2796,Z2796⟩,⟨Z3826,(R Z7793 u119 119),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4857,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1146 u118 118),Z5809,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R (R Z2104 u33 33) u57 57),Z6735,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3139,(R (R Z7391 u75 75) u118 118),Z3139,Z3139⟩⟩,⟨⟨Z378,Z5072,Z378,Z378⟩,⟨Z1380,Z6042,Z1380,Z1380⟩,⟨Z2312,Z6868,Z2312,Z2312⟩,⟨Z3357,(R Z7496 u118 118),Z3357,Z3357⟩⟩,⟨⟨Z670,Z5253,Z670,Z670⟩,⟨(R u32 Z1574 32),(R Z6290 u75 75),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2476 112),(R Z7014 u101 101),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3615,(R Z7624 u118 118),Z3615,Z3615⟩⟩,⟨⟨Z980,Z5538,Z980,Z980⟩,⟨(R (R Z1844 u34 34) u52 52),(R Z6480 u119 119),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u113 (R u89 Z2928 89) 113),(R (R Z7163 u118 118) u119 119),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩,⟨Z3862,(R Z7815 u101 101),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4909,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1188,Z5837,Z1188,Z1188⟩,⟨(R u98 Z2164 98),Z6784,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3182,Z7411,Z3182,Z3182⟩⟩,⟨⟨(R u10 Z475 10),Z5132,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u32 Z1432 32),Z6094,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2345 u101 101),(R Z6920 u75 75),(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3418,(R Z7535 u119 119),Z3418,Z3418⟩⟩,⟨⟨Z736,Z5288,Z736,Z736⟩,⟨(R u96 Z1606 96),Z6338,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z7065 u75 75),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3663,(R Z7664 u101 101),Z3663,Z3663⟩⟩,⟨⟨(R u116 Z1022 116),Z5582,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6594,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2988,(R Z7305 u75 75),Z2988,Z2988⟩,⟨Z3881,(R Z7848 u118 118),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4767,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1083,Z5695,Z1083,Z1083⟩,⟨(R (R Z2024 u101 101) u119 119),Z6650,(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨Z3044,(R Z7331 u75 75),Z3044,Z3044⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z5007,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1238 96),Z5951,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2236,Z6811,Z2236,Z2236⟩,⟨(R Z3262 u119 119),(R Z7457 u119 119),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u10 Z579 10),Z5168,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1500,(R Z6156 u119 119),Z1500,Z1500⟩,⟨(R u48 Z2402 48),Z6952,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3488,(R Z7562 u119 119),Z3488,Z3488⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5422,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1655 96),Z6394,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R (R Z2731 u101 101) u118 118) u119 119),(R Z7099 u101 101),(R (R (R Z2731 u101 101) u118 118) u119 119),(R (R (R Z2731 u101 101) u118 118) u119 119)⟩,⟨Z3763,(R Z7775 u101 101),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4814,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1121,Z5742,Z1121,Z1121⟩,⟨(R u112 Z2058 112),Z6712,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3101,(R (R (R Z7373 u75 75) u101 101) u119 119),Z3101,Z3101⟩⟩,⟨⟨Z348,Z5060,Z348,Z348⟩,⟨(R u89 (R Z1306 u81 81) 89),(R Z6010 u118 118),(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨(R u112 Z2275 112),Z6853,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3325,(R Z7481 u118 118),Z3325,Z3325⟩⟩,⟨⟨Z650,Z5218,Z650,Z650⟩,⟨(R u32 Z1533 32),(R (R Z6264 u75 75) u101 101),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2436 112),(R Z6978 u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3525,Z7604,Z3525,Z3525⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5498,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6440,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2809 u51 51) u53 53),Z7144,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z3830,(R (R Z7798 u101 101) u118 118),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4874,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1159,Z5823,Z1159,Z1159⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6745,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3151,(R Z7395 u75 75),Z3151,Z3151⟩⟩,⟨⟨Z386,Z5094,Z386,Z386⟩,⟨Z1395,Z6052,Z1395,Z1395⟩,⟨Z2318,(R Z6877 u118 118),Z2318,Z2318⟩,⟨Z3380,Z7500,Z3380,Z3380⟩⟩,⟨⟨(R u10 Z678 10),Z5260,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u32 Z1578 32),Z6302,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2480 112),Z7019,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3619,Z7631,Z3619,Z3619⟩⟩,⟨⟨(R Z986 u81 81),Z5558,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u98 Z1848 98),Z6490,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2936 113),(R Z7167 u119 119),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3868,(R Z7824 u118 118),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z281,Z4915,Z281,Z281⟩,⟨(R Z1197 u119 119),Z5853,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨(R u98 Z2176 98),(R Z6789 u119 119),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R Z3206 u118 118),(R Z7418 u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u10 (R Z481 u9 9) 10),Z5139,(R u10 (R Z481 u9 9) 10),(R u10 (R Z481 u9 9) 10)⟩,⟨(R u96 Z1446 96),(R Z6108 u75 75),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2350 48),(R (R Z6927 u75 75) u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3430,(R Z7539 u101 101),Z3430,Z3430⟩⟩,⟨⟨Z741,Z5298,Z741,Z741⟩,⟨(R u32 Z1627 32),Z6346,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z7074 u101 101),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,⟨Z3670,(R Z7669 u119 119),Z3670,Z3670⟩⟩,⟨⟨(R u116 Z1028 116),Z5597,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1932,(R Z6602 u101 101),Z1932,Z1932⟩,⟨(R Z2996 u114 114),(R Z7311 u75 75),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4736⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35498 ok35498)
