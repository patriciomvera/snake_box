import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s11388 : Store4 := (node (node (node (node (node (lf 141841429446666) (lf 131405532717255) (lf 1135014318682636312) (lf 141841429446666)) (node (lf 963870386017198226) (lf 8389369885) (lf 135249460641806) (lf 963870386017198226)) (node (lf 1071961176731410574) (lf 111225898279995991998988336) (lf 129757942218856) (lf 1071961176731410574)) (node (lf 9445588753034933305504) (lf 3350935) (lf 9445588753034933305504) (lf 9445588753034933305504))) (node (node (lf 900803498022609028) (lf 14027448465) (lf 639585918440816648) (lf 900803498022609028)) (node (lf 85837127663781805736280076) (lf 1810649) (lf 84666959151130) (lf 85837127663781805736280076)) (node (lf 1499191) (lf 1135043461982748852) (lf 135247849619506) (lf 1499191)) (node (lf 117661570228418) (lf 3195187) (lf 117661570228418) (lf 117661570228418))) (node (node (lf 918820095555379332) (lf 65426780905495) (lf 1062924286098292744) (lf 918820095555379332)) (node (lf 1319069) (lf 128108474212521) (lf 13556596786) (lf 1319069)) (node (lf 1531963) (lf 140204578660539) (lf 1126034055449444402) (lf 1531963)) (node (lf 58829174300683) (lf 3162443) (lf 58829174300683) (lf 58829174300683))) (node (node (lf 7674638256168252850312) (lf 14564270233) (lf 9395912716) (lf 7674638256168252850312)) (node (lf 15637881001) (lf 139104396091621) (lf 16778215492) (lf 15637881001)) (node (lf 17114325179) (lf 1056893) (lf 17114325179) (lf 17114325179)) (node (lf 130305886871693) (lf 3342691) (lf 130305886871693) (lf 130305886871693)))) (node (node (node (lf 13020315780) (lf 131405532717199) (lf 1135014318951071772) (lf 13020315780)) (node (lf 119307280507017) (lf 14967070935) (lf 10066886678) (lf 119307280507017)) (node (lf 11879702673) (lf 132507057856689) (lf 130857722298476) (lf 11879702673)) (node (lf 680003) (lf 3178773) (lf 680003) (lf 680003))) (node (node (lf 1812045835) (lf 16174948553) (lf 9127215112) (lf 1812045835)) (node (lf 990895282853224588) (lf 1712289) (lf 671780) (lf 990895282853224588)) (node (lf 12819292311) (lf 140204444672183) (lf 111056177938482) (lf 12819292311)) (node (lf 57729259986953) (lf 3350935) (lf 57729259986953) (lf 57729259986953))) (node (node (lf 43431850270731) (lf 135804653068487) (lf 909801896486141960) (lf 43431850270731)) (node (lf 417827) (lf 1117024664621449384) (lf 15972810802) (lf 417827)) (node (lf 104466222637210) (lf 114852675792889672658419804) (lf 129749620506692) (lf 104466222637210)) (node (lf 99740291179273090748661770) (lf 3195219) (lf 99740291179273090748661770) (lf 99740291179273090748661770))) (node (node (lf 3557007385) (lf 67626072694859) (lf 134149814779916) (lf 3557007385)) (node (lf 59926403915789) (lf 1957999) (lf 13556662346) (lf 59926403915789)) (node (lf 12819226783) (lf 2105593) (lf 12819226783) (lf 12819226783)) (node (lf 1062963875027697804) (lf 3244399) (lf 1062963875027697804) (lf 1062963875027697804)))) (node (node (node (lf 92918464454789) (lf 131406606491791) (lf 409633) (lf 92918464454789)) (node (lf 120407194837147) (lf 17114587351) (lf 130851950936086) (lf 120407194837147)) (node (lf 16174686353) (lf 16577896691) (lf 135255903092846) (lf 16174686353)) (node (lf 1459208065542299714) (lf 3490077) (lf 1459208065542299714) (lf 1459208065542299714))) (node (node (lf 5033385995) (lf 7852417093) (lf 127552476479496) (lf 5033385995)) (node (lf 105014032031887) (lf 16242213058) (lf 129749620391972) (lf 105014032031887)) (node (lf 12416639157) (lf 1144050111280234678) (lf 129749620506674) (lf 12416639157)) (node (lf 128106595147913) (lf 3293509) (lf 128106595147913) (lf 128106595147913))) (node (node (lf 95668115996815) (lf 999917878962077846) (lf 1044909887320637448) (lf 95668115996815)) (node (lf 1425576) (lf 8255283307) (lf 13288128580) (lf 1425576)) (node (lf 12685107357) (lf 139105067180253) (lf 1062977062656868420) (lf 12685107357)) (node (lf 119860459299010) (lf 3318163) (lf 119860459299010) (lf 119860459299010))) (node (node (lf 1237015) (lf 138003542139035) (lf 1062926485121810444) (lf 1237015)) (node (lf 129754989985965) (lf 132507191861423) (lf 135253487173706) (lf 129754989985965)) (node (lf 1564849) (lf 3195139) (lf 1564849) (lf 1564849)) (node (lf 61028197556295) (lf 3252619) (lf 61028197556295) (lf 61028197556295)))) (node (node (node (lf 92919001391241) (lf 7583965201) (lf 2105426) (lf 92919001391241)) (node (lf 837756402579759250) (lf 106390194915959185433296928) (lf 909809593067536406) (lf 837756402579759250)) (node (lf 33538661834789) (lf 1135043461982863588) (lf 5503483954) (lf 33538661834789)) (node (lf 1468220762757849154) (lf 3309861) (lf 1468220762757849154) (lf 1468220762757849154))) (node (node (lf 112710479126669) (lf 1761367) (lf 137448081276936) (lf 112710479126669)) (node (lf 8191210140627843072142) (lf 134156258181349) (lf 129749620506660) (lf 8191210140627843072142)) (node (lf 12416622761) (lf 136905641238713) (lf 1071984262045827122) (lf 12416622761)) (node (lf 1663051) (lf 3227975) (lf 1663051) (lf 1663051))) (node (node (lf 1187857) (lf 1777753) (lf 639588118403596300) (lf 1187857)) (node (lf 57727112224777) (lf 8255266891) (lf 15838576708) (lf 57727112224777)) (node (lf 12684992669) (lf 140204578824415) (lf 12684992669) (lf 12684992669)) (node (lf 42336231399437) (lf 3195235) (lf 42336231399437) (lf 42336231399437))) (node (node (lf 100615985504407) (lf 138003407790235) (lf 111060204470286) (lf 100615985504407)) (node (lf 11879702671) (lf 131957436039342) (lf 15972810834) (lf 11879702671)) (node (lf 2105533) (lf 3260675) (lf 2105533) (lf 2105533)) (node (lf 114912858300615) (lf 3219847) (lf 114912858300615) (lf 114912858300615))))) (node (node (node (node (lf 1204357) (lf 113813078204559) (lf 900827138327379996) (lf 1204357)) (node (lf 963870386419859607) (lf 14832853197) (lf 137448483930126) (lf 963870386419859607)) (node (lf 3288702993) (lf 132507192107241) (lf 134155988795496) (lf 3288702993)) (node (lf 565315) (lf 3178761) (lf 565315) (lf 565315))) (node (node (lf 900812294115631236) (lf 14027432137) (lf 639585919380340744) (lf 900812294115631236)) (node (lf 103914386186381) (lf 1810641) (lf 1098962979258925082) (lf 103914386186381)) (node (lf 65424633258007) (lf 1684412239320891446) (lf 137447141310514) (lf 65424633258007)) (node (lf 1646665) (lf 3277107) (lf 1646665) (lf 1646665))) (node (node (lf 918828891648401540) (lf 135804250415303) (lf 1098953083654127624) (lf 918828891648401540)) (node (lf 1319065) (lf 136905372803273) (lf 671794) (lf 1319065)) (node (lf 67623924949019) (lf 1144052860663513306) (lf 1107996566926999620) (lf 67623924949019)) (node (lf 58829979607051) (lf 3244363) (lf 58829979607051) (lf 58829979607051))) (node (node (lf 7674638256168252833928) (lf 16711884953) (lf 127552744914956) (lf 7674638256168252833928)) (node (lf 15637749897) (lf 1135039063399366828) (lf 111063962566726) (lf 15637749897)) (node (lf 12819292335) (lf 1056881) (lf 12819292335) (lf 12819292335)) (node (lf 130306155323533) (lf 3178857) (lf 130306155323533) (lf 130306155323533)))) (node (node (node (lf 9463472261) (lf 131406606491847) (lf 7527046284777389129752) (lf 9463472261)) (node (lf 972878685320454294) (lf 14967070927) (lf 111060741341206) (lf 972878685320454294)) (node (lf 16174686383) (lf 9445818464107209818288) (lf 134156257230956) (lf 16174686383)) (node (lf 1630403) (lf 3211543) (lf 1630403) (lf 1630403))) (node (node (lf 5033271307) (lf 16174948497) (lf 9127362568) (lf 5033271307)) (node (lf 1302559) (lf 9445732885817342951584) (lf 111055641018404) (lf 1302559)) (node (lf 16577454263) (lf 136905775308983) (lf 1071967769371164722) (lf 16577454263)) (node (lf 57729259970569) (lf 3178821) (lf 57729259970569) (lf 57729259970569))) (node (node (lf 96217938927759) (lf 135804653068439) (lf 74772294172680) (lf 96217938927759)) (node (lf 1315075283132653602) (lf 1080992018976014504) (lf 16375513138) (lf 1315075283132653602)) (node (lf 137451705696443) (lf 114852675792889672658288700) (lf 130849266352196) (lf 137451705696443)) (node (lf 99740291233317385788735498) (lf 3277139) (lf 99740291233317385788735498) (lf 99740291233317385788735498))) (node (node (lf 237593) (lf 50033349713947) (lf 135249326424076) (lf 237593)) (node (lf 11068532865974057410572) (lf 13503521126143666798638) (lf 129755928952906) (lf 11068532865974057410572)) (node (lf 17114325167) (lf 2105585) (lf 17114325167) (lf 17114325167)) (node (lf 1062970472097464460) (lf 3285391) (lf 1062970472097464460) (lf 1062970472097464460)))) (node (node (node (lf 110510650499205) (lf 8781650092566125297862) (lf 1318980) (lf 110510650499205)) (node (lf 120407060603027) (lf 17114587343) (lf 135249997512726) (lf 120407060603027)) (node (lf 1378131176279400482) (lf 16846332147) (lf 137454926381166) (lf 1378131176279400482)) (node (lf 1630279) (lf 3178789) (lf 1630279) (lf 1630279))) (node (node (lf 1155085) (lf 680005) (lf 129751499767816) (lf 1155085)) (node (lf 122606218076303) (lf 15906709733) (lf 130849266237476) (lf 122606218076303)) (node (lf 12416639145) (lf 66528440393833) (lf 130849266352178) (lf 12416639145)) (node (lf 128107668906121) (lf 3342661) (lf 128107668906121) (lf 128107668906121))) (node (node (lf 113260302041231) (lf 1108007568621101206) (lf 1062924286098554888) (lf 113260302041231)) (node (lf 1491112) (lf 7315742795) (lf 13556596804) (lf 1491112)) (node (lf 12685058221) (lf 69827243729007) (lf 1062977062656868434) (lf 12685058221)) (node (lf 119860593516738) (lf 3408225) (lf 119860593516738) (lf 119860593516738))) (node (node (lf 1252047979033067543) (lf 138003676356811) (lf 9529868302) (lf 1252047979033067543)) (node (lf 129754184654988) (lf 140203773255855) (lf 137452510462026) (lf 129754184654988)) (node (lf 1548473) (lf 3219847) (lf 1548473) (lf 1548473)) (node (lf 43435743043599) (lf 3277175) (lf 43435743043599) (lf 43435743043599)))) (node (node (node (lf 110512261177481) (lf 14027448525) (lf 17248977012) (lf 110512261177481)) (node (lf 981871590655615122) (lf 1827037) (lf 10335174682) (lf 981871590655615122)) (node (lf 3557187621) (lf 1135043461982863540) (lf 129749620391986) (lf 3557187621)) (node (lf 118211393167559) (lf 3326245) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 112710479093893) (lf 65426781003847) (lf 74771354501128) (lf 112710479093893)) (node (lf 270365) (lf 1908841) (lf 130849266352164) (lf 270365)) (node (lf 16711622837) (lf 9445854497302812229816) (lf 1126027458379579442) (lf 16711622837)) (node (lf 43435877294091) (lf 3260743) (lf 43435877294091) (lf 43435877294091))) (node (node (lf 9346855575561) (lf 14564384969) (lf 76971317166092) (lf 9346855575561)) (node (lf 11879653513) (lf 1941613) (lf 15972810820) (lf 11879653513)) (node (lf 12819325111) (lf 140204578693311) (lf 12819325111) (lf 12819325111)) (node (lf 59928551710733) (lf 3228003) (lf 59928551710733) (lf 59928551710733))) (node (node (lf 100615985488019) (lf 1126021967399051466) (lf 9530130446) (lf 100615985488019)) (node (lf 12819226767) (lf 139654017433774) (lf 16375513170) (lf 12819226767)) (node (lf 1515697) (lf 3293443) (lf 1515697) (lf 1515697)) (node (lf 131405666967751) (lf 3391869) (lf 131405666967751) (lf 131405666967751))))) (node (node (node (node (lf 1597573) (lf 131406606491851) (lf 927848736091652124) (lf 1597573)) (node (lf 963870386419851410) (lf 14832853149) (lf 1062927584633438222) (lf 963870386419851410)) (node (lf 7583703057) (lf 132507192107185) (lf 135255500439656) (lf 7583703057)) (node (lf 581699) (lf 3293449) (lf 581699) (lf 581699))) (node (node (lf 900812294652502148) (lf 16174948557) (lf 74771354386440) (lf 900812294652502148)) (node (lf 121508719730843) (lf 1810593) (lf 409636) (lf 121508719730843)) (node (lf 12416639127) (lf 1684415537855774774) (lf 909835981346619442) (lf 12416639127)) (node (lf 57729259987013) (lf 3309875) (lf 57729259987013) (lf 57729259987013))) (node (node (lf 918828892453707908) (lf 119311441649815) (lf 1107960283043086344) (lf 918828892453707908)) (node (lf 1319057) (lf 132506789159081) (lf 15570108466) (lf 1319057)) (node (lf 138001394393243) (lf 1144052860663513274) (lf 1126010965704917060) (lf 138001394393243)) (node (lf 99740291233317385855918146) (lf 3293515) (lf 99740291233317385855918146) (lf 99740291233317385855918146))) (node (node (lf 10403111059) (lf 1117012018962432152) (lf 129751768203276) (lf 10403111059)) (node (lf 1044936280432255112) (lf 1080994217999302828) (lf 13288226886) (lf 1044936280432255112)) (node (lf 12819292319) (lf 2105599) (lf 12819292319) (lf 12819292319)) (node (lf 130306960629901) (lf 3211625) (lf 130306960629901) (lf 130306960629901)))) (node (node (node (lf 9396355205) (lf 122609439662223) (lf 7527046286976412385308) (lf 9396355205)) (node (lf 972878685320454280) (lf 17114587355) (lf 10067001366) (lf 972878685320454280)) (node (lf 11879653521) (lf 9445818464106941382832) (lf 135255768875116) (lf 11879653521)) (node (lf 1663171) (lf 3293463) (lf 1663171) (lf 1663171))) (node (node (lf 1812062219) (lf 6107619411) (lf 111059801817096) (lf 1812062219)) (node (lf 87421577519247) (lf 194620672196642) (lf 5503483940) (lf 87421577519247)) (node (lf 16577388695) (lf 1117028513516011702) (lf 1098989367538040882) (lf 16577388695)) (node (lf 114912455614601) (lf 3195205) (lf 114912455614601) (lf 114912455614601))) (node (node (lf 113811198713999) (lf 135804116066455) (lf 1062924286098440200) (lf 113811198713999)) (node (lf 1315079681179164706) (lf 1117024664621220008) (lf 16509747250) (lf 1315079681179164706)) (node (lf 8389107741) (lf 139105067245805) (lf 134148203888708) (lf 8389107741)) (node (lf 120410416455883) (lf 3293523) (lf 120410416455883) (lf 120410416455883))) (node (node (lf 434201) (lf 67626072694811) (lf 137448349712396) (lf 434201)) (node (lf 130304007577741) (lf 140203907735759) (lf 130855440597066) (lf 130304007577741)) (node (lf 17114325151) (lf 3162371) (lf 17114325151) (lf 17114325151)) (node (lf 1062970472298815628) (lf 3408241) (lf 1062970472298815628) (lf 1062970472298815628)))) (node (node (node (lf 92919001325701) (lf 8781650092566125265038) (lf 2105412) (lf 92919001325701)) (node (lf 120407194820755) (lf 14966972575) (lf 137449020801046) (lf 120407194820755)) (node (lf 1378133375302656034) (lf 16846348531) (lf 137455463252086) (lf 1378133375302656034)) (node (lf 1468216364308684866) (lf 3195173) (lf 1468216364308684866) (lf 1468216364308684866))) (node (node (lf 42334217707533) (lf 958547) (lf 130851011411976) (lf 42334217707533)) (node (lf 8191210140627843104918) (lf 16443580645) (lf 134148203773988) (lf 8191210140627843104918)) (node (lf 12416639129) (lf 136905775554793) (lf 134148203888690) (lf 12416639129)) (node (lf 1044953874766045382) (lf 3162439) (lf 1044953874766045382) (lf 1044953874766045382))) (node (node (lf 113261375783055) (lf 1108004270018969750) (lf 1071931485487513608) (lf 113261375783055)) (node (lf 1491118) (lf 8255299691) (lf 671812) (lf 1491118)) (node (lf 12685058205) (lf 140204578889967) (lf 1071984262045827154) (lf 12685058205)) (node (lf 1679437) (lf 3514795) (lf 1679437) (lf 1679437))) (node (node (lf 1252047979033116695) (lf 122610245001371) (lf 9530015758) (lf 1252047979033116695)) (node (lf 129754989961356) (lf 139654084813006) (lf 15570108498) (lf 129754989961356)) (node (lf 1548465) (lf 3227907) (lf 1548465) (lf 1548465)) (node (lf 61028197556239) (lf 3309943) (lf 61028197556239) (lf 61028197556239)))) (node (node (node (lf 110512261243017) (lf 14027448521) (lf 76974940848136) (lf 110512261243017)) (node (lf 981886983818403986) (lf 1827033) (lf 10335322138) (lf 981886983818403986)) (node (lf 64324987412517) (lf 1117027414004498612) (lf 130849266237490) (lf 64324987412517)) (node (lf 113263121064130) (lf 3391789) (lf 113263121064130) (lf 113263121064130))) (node (node (lf 112711552966797) (lf 47834326425623) (lf 74772294025224) (lf 112711552966797)) (node (lf 270361) (lf 1621357445551554600) (lf 557106) (lf 270361)) (node (lf 12416524441) (lf 9445854497302006923448) (lf 1099009158747635762) (lf 12416524441)) (node (lf 58829979639883) (lf 3293511) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 79724190736521) (lf 16711885015) (lf 9395650572) (lf 79724190736521)) (node (lf 15637815465) (lf 62129722712109) (lf 16375513156) (lf 15637815465)) (node (lf 12819325103) (lf 9445881521099197104318) (lf 12819325103) (lf 12819325103)) (node (lf 114912724082829) (lf 3260771) (lf 114912724082829) (lf 114912724082829))) (node (node (lf 819742003801809042) (lf 999920078253801626) (lf 129751902421006) (lf 819742003801809042)) (node (lf 16040583343) (lf 1974385) (lf 16509747282) (lf 16040583343)) (node (lf 2105529) (lf 3318163) (lf 2105529) (lf 2105529)) (node (lf 114912858267791) (lf 3416479) (lf 114912858267791) (lf 114912858267791))))) (node (node (node (node (lf 1597587) (lf 122609439694991) (lf 963877533110681628) (lf 1597587)) (node (lf 1677910025) (lf 6376054863) (lf 10066739222) (lf 1677910025)) (node (lf 11879702697) (lf 132507057856721) (lf 137454523727976) (lf 11879702697)) (node (lf 614467) (lf 3326217) (lf 614467) (lf 614467))) (node (node (lf 1006739467) (lf 14027432081) (lf 74772293910536) (lf 1006739467)) (node (lf 990895282853224602) (lf 1777873) (lf 557092) (lf 990895282853224602)) (node (lf 16577405111) (lf 140204444672215) (lf 1071965570347876402) (lf 16577405111)) (node (lf 40136939708425) (lf 3326259) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 1171471) (lf 135804250415255) (lf 1125974681821003784) (lf 1171471)) (node (lf 303139) (lf 136904835670185) (lf 15838576690) (lf 303139)) (node (lf 138001528610971) (lf 1135045111048782010) (lf 127550328815684) (lf 138001528610971)) (node (lf 99739700883462732043010058) (lf 3342667) (lf 99739700883462732043010058) (lf 99739700883462732043010058))) (node (node (lf 10335994003) (lf 1794139) (lf 130851279847436) (lf 10335994003)) (node (lf 1417261) (lf 1135037413527748780) (lf 130855172161606) (lf 1417261)) (node (lf 17114325175) (lf 2105597) (lf 17114325175) (lf 17114325175)) (node (lf 990906280989769868) (lf 3309929) (lf 990906280989769868) (lf 990906280989769868)))) (node (node (node (lf 1188989886728896521) (lf 131405532684431) (lf 294945) (lf 1188989886728896521)) (node (lf 1269787) (lf 14967070879) (lf 129752439291926) (lf 1269787)) (node (lf 16174686377) (lf 9445818463007429755056) (lf 137454792163436) (lf 16174686377)) (node (lf 5167980613) (lf 3326231) (lf 5167980613) (lf 5167980613))) (node (node (lf 5033287691) (lf 1522266157846519874) (lf 9127477256) (lf 5033287691)) (node (lf 105014032031895) (lf 1990885) (lf 127550328700964) (lf 105014032031895)) (node (lf 1107989974287310998) (lf 1144050661371592886) (lf 1126010965704917042) (lf 1107989974287310998)) (node (lf 119310502125705) (lf 3227973) (lf 119310502125705) (lf 119310502125705))) (node (node (lf 113811198828687) (lf 1108007568621101254) (lf 891787498513547272) (lf 113811198828687)) (node (lf 1315079681447600162) (lf 7449976939) (lf 16778215474) (lf 1315079681447600162)) (node (lf 12685107381) (lf 139105067245789) (lf 137447141425220) (lf 12685107381)) (node (lf 113263389532354) (lf 3342675) (lf 113263389532354) (lf 113263389532354))) (node (node (lf 151736094523416) (lf 138003542139083) (lf 76971317428236) (lf 151736094523416)) (node (lf 130304812884109) (lf 140203907735727) (lf 134153975529546) (lf 130304812884109)) (node (lf 1564861) (lf 3187075) (lf 1564861) (lf 1564861)) (node (lf 1695823) (lf 3211639) (lf 1695823) (lf 1695823)))) (node (node (node (lf 110512261111941) (lf 5436465225) (lf 1318994) (lf 110512261111941)) (node (lf 120409073901723) (lf 17114587295) (lf 82467935895574) (lf 120409073901723)) (node (lf 1378133375436873762) (lf 2007157) (lf 111055641018418) (lf 1378133375436873762)) (node (lf 1468220762355195970) (lf 3260709) (lf 1468220762355195970) (lf 1468220762355195970))) (node (node (lf 112709673787525) (lf 958533) (lf 135249057988616) (lf 112709673787525)) (node (lf 8191210140627843104910) (lf 16443613413) (lf 127550328815652) (lf 8191210140627843104910)) (node (lf 16711622839) (lf 136905641238745) (lf 137447141425202) (lf 16711622839)) (node (lf 1044953874766045320) (lf 3211591) (lf 1044953874766045320) (lf 1044953874766045320))) (node (node (lf 113261375897743) (lf 1108007568553853078) (lf 78074720927756) (lf 113261375897743)) (node (lf 1384489) (lf 7449960523) (lf 15570108484) (lf 1384489)) (node (lf 16980091061) (lf 140204578889951) (lf 16980091061) (lf 16980091061)) (node (lf 59928551710789) (lf 3162467) (lf 59928551710789) (lf 59928551710789))) (node (node (lf 87421443301523) (lf 138003676356763) (lf 108861181181966) (lf 87421443301523)) (node (lf 1433647) (lf 139654084812974) (lf 15838576722) (lf 1433647)) (node (lf 1548449) (lf 3252619) (lf 1548449) (lf 1548449)) (node (lf 61028197523471) (lf 3187075) (lf 61028197523471) (lf 61028197523471)))) (node (node (node (lf 756688309946753156) (lf 16174948559) (lf 78074452492296) (lf 756688309946753156)) (node (lf 981886983952621714) (lf 1827025) (lf 10335436826) (lf 981886983952621714)) (node (lf 12617973941) (lf 1135041812513980596) (lf 134148203774002) (lf 12617973941)) (node (lf 117661167575234) (lf 3162419) (lf 117661167575234) (lf 117661167575234))) (node (node (lf 774704907479523460) (lf 65426781003799) (lf 1044909887320375304) (lf 774704907479523460)) (node (lf 1319071) (lf 1621361843598065704) (lf 13288128562) (lf 1319071)) (node (lf 16711622809) (lf 2056315) (lf 1108016358136594482) (lf 16711622809)) (node (lf 50033081278475) (lf 3342663) (lf 50033081278475) (lf 50033081278475))) (node (node (lf 7674638256168252850316) (lf 16711885001) (lf 9395798028) (lf 7674638256168252850316)) (node (lf 12416524425) (lf 62129722466349) (lf 16509747268) (lf 12416524425)) (node (lf 12819325087) (lf 9445881518900173848766) (lf 12819325087) (lf 12819325087)) (node (lf 121509793849485) (lf 3309923) (lf 121509793849485) (lf 121509793849485))) (node (node (lf 963857191877664914) (lf 1024093) (lf 134149948997646) (lf 963857191877664914)) (node (lf 16040452239) (lf 62129856946281) (lf 16778215506) (lf 16040452239)) (node (lf 1450145) (lf 3326211) (lf 1450145) (lf 1450145)) (node (lf 122609439695047) (lf 3506557) (lf 122609439695047) (lf 122609439695047))))))
set_option maxRecDepth 524288 in
private def p11388 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x163201ac10300690fae063837a843306141f54105843204121a5c28106950a4e18a857084af0a4c12b435382da168a195c25d06550cce08d80cc864b04b406a40eb82f605d408f4047808e085201ac03501d50c06126819e857f0ccc15f417f83de0dda0bbc20903a50416082830081e30d4c19240c583c20742060c17f02ee030406280f0869f0a0c1a744b5846a12d20dbc5d3036d094614482508b3306140d285988baf00b400045d5825a17022e9c19f043a06822e8c153023d105618884148b9b0c4c1a6834682fb0b3c0be4413882e08cc209444f86aa0bd205fc0c5017e080c029434b829a0d2a176c44b08a2069422741398272173207ac1b1033903ce079817501e9095e0c5818d05da087c109425584ae0a7412a45a3852e02e22bec203039d0c3e18785a30af9173e10481ce8b9b04c406945cb82520352293c13501a506de0db819e8a4b149c0fa81f70a49149e29581f30a4d167e0d3859e8b930bd417dc2fb021615f22e3c19d0342088e14482228b8b07640c845c38356064202dc05b001d170607f80d483d70ed41b5859c83d307ac15181e8894b031c06484a48b7f0a4c1ae45bd834e0642130c13d00f90076130801c8797038c068422384b6088a1d7c3d103ae0ebc1e183ca8b770a5414b82fa8b7308f42b64577834a0e3e15e8195077a0f9a03ac07503320e3c1df42f785ee0bec2bb80d08b0b057c147809701690dde0c3837686770174005858500820564053432b86560cea09fc263027e02322dbc24d034116d618182e482f3038409380d2828b05e40a2422382f2088a2c0c1790b010aae0bc82aa830305e40c045b383aa164e0f781ce86ff060c1be432383160ac215fc37f073a0afc2c983228b0b002c2c2441b872603320e5c03103950b061ee80cf8746044a010c393019d007e00f82c1004103c6078803e88330b4c0e44415856e0ac20bcc41502f2106a20ac41908290fee016837a80f701ec05a429987f60a622d8c269045d106611884188b5f07840e745ad834a167e0ca859f0769160e0d28582826f04dc19e45ab8202041c06945a982d202da00ec01d027a02322d3c23b0331169609080d2822f048c08b4375830e0dd20cbc23b032d168e10f819c8abb15741d443df822201521bac37506de0f0c1ef433b826e0cea2d0c1a503210f7e0d183de8b3f157c0c8436f86de06421edc0a3013107260e483c307b5167617f82bc8b37037406843d586260f521b3c36703e206622ccc367032d165e133822e8b2b06a40cb45938242164606b80d28b1f02b4028414781aa03440588133025d05160a2814680db01b40894147828e06022c6c1f306e5162e0d381968aef087c2bb43df87be067225ac233096915de087857c8ac30364065455d847207bc0d043f981ae03421fbc0ff01a10f9608d83e4869f0c4c1a7834687cb044c2b080ce87c703dc06843df83de07221e9c1db03910f460eb8190875309ac117436383e60662050c0bb014106460c181908197031c0654197830a065a066c0c701990d2e1b0834a86930d841a441c9830e07220e3c187038d07160c381c48397061c0e5430186c60c02000c3a900010e9e1d483a6871f0ea41c7438787520e1a1c6c3d107190e161e8838486ff0fe41f2436b87ee0f8a156c3df05590a661e9829880030dfc000422f831208ba08ac0c9022906660c2819886d30b542ae436586d215da031c0c500c50186062806080bf031402f41cf831a073a05cc0bf017102d605f80b4861b0dac186430b86d60c2a0cfc18b033d06760c5819c83a706340e9408d81860232045c0c3011507460c681d086bf0d941af433d86d20cf219dc369067502de05f80b686bb0d941ae4589815a014a2c2c05d0085159603280ad013d1576167850e876f061411d83b6872b15641ca455b819215921dbc269076d0fce005858487e315641d043eb848206621f4c3eb07e5033e06380ce822f032408b4195830a06521ecc3f107d10e6e1ec839a87ff0194056808486e706141b943e187c20ab21edc3db0ab90fbe156855b03290fb6148824e8447088c14182aa8153030405443d786220f5615a82b087230ffc1ea839086370c44158417982f20c6a1cec3f907dd0d9e2ad82ac86370da41b3831a86430fb41ce417d87ae0ab20bcc17d02f2047a18dc321055e0c6a2c3c00b00111616032800887fb157c1da43fb87fa0fea1d8c3d10761160e0c883ab855a0eac1fb83d68797061c01781c886f308bc00083cb07d60de21c1c3f7070506860c581a0814f03040534581818205440ad81808aff0c4c158430f86d608a4187457d86d60c3a2bdc2ff05d5158e0c580088717158c1c54579839a09f22bbc25f067915d618a82b08ae7056c0a445698ad20e2a2b8c35506610fb61fe83ec8adf0f6415643bd87a20ef22b6c189076d15ae0c4823b076f066411783b70ad30fe41e443c387e20f0a1b7c3ab06de0db61b6800087370b3c156438187020e6a1c4c3f707110f361e883cc8acf0fac1e54565831208bc08b83cd07a20e922b1c3f907410f761ee82ac8ac30e7c1c9c3f707250e8e1f583a286ef0ddc0e543c587a20f121bac37500010dde1bb83c28abf0fdc1d5455d830e0ab21bec2ad07be0dee1be837b00010dce0cc83b706e60dc61b880008ab70f642acc3f9076d0dde1bb855787b60ab2089c0c90225) (ReplayFast.packedGroup 6 0x9ce06c8332841b104c2ee40c7818e0dec0ee41fd841a07f415541d3817e13a2060c23301820ad427d40c184660a94060827303a608cc26182330306046c154848500ba09bc11042a98236060c1f741d3818e08cc0c1802f06f6074c0ee83fb0a69074e06382d303ae074a139c23304e503061198273054a030426142a5856e13ea060c2330306046c06082a507560882152c23309f1030606084e884e7007c272426f85ae1422124c0c706fd000625280008487092410581a084070b5c15641f984f207420f6c2af06aa0b341a1820b03f60d44155415382a609cc13781f88363165c0e840ef81de06c202ec20f01fe0fdc00d805d00a9006e10780ff07ee015400d819c83a700bc1ba415383a6054c0e841af848606ba05fc0bf0405030600182010bba073c15282a9018207b2111c12301e1080e2be8203033a088c0d043fb856e14c21fcc2310a2d0f8e24b80650941007e1f1801f09790f8e119801f098506fe11e81be807b131415a84ca803f00f400f84a6837f061415683bd079a0e1411781bf06f9007e1f18235003e00f41b543ef85a608821b5c36b09b10f8e01e84d487730b3c276401f803e0b4c0c2811b04430324110401f807a007c269403d807a0adc1198206807b08cc01e84f687370acc15b8502872f140415a850a871306142c1403d807a08dc1c4403d8192007c01e823309d10e261c482b5046613ea1c4c23309e900f60c282d303ae160a00fc01f007a12a20e6c549056e153201ec01f09aa08dc0e6803d03ba007c26141cd839a007c27d41cd803e0732072c2b708d1007e119801f097900a61c4839e803f08cc25380e503ba032400f818506f600a41c1c23308bd0dae15b84dc86cf0f340ee40e58676019407282ed84661222072c0e503b9010e1d28114803f010c00f84d4807b06941de83b1007901d6120812300e9010e00f8043040f08dc27d41e584f2074a021c043003e12a2021c01f0085073615a84f480870ad427a84d5008e0e041d380430985019e0ea85930329011e0d283bf076600f60ca85b30b41007e1198193008e073400f803d0961007e0e682ed03ca129403282330326019c00f8206839b0bb416d82b9057608cc0e6433b84661272176c233094e08cc25e82b7008e1294119818502360564110c3e105820e0409085910199081e11a851e803f081c00f81e109b1081e0ee81eb830a0fea033c2350945011e11984a7046612f411981e500ca12740f284a5046606140ee83bd079a0dec2ec802d047601042ea84de807b07842d780c500ce00f4110828b008d05660ac84d883cb08cc2448233094e03940ee84bc839b08d40e641dd8236178a0e6c4d7056a13720d9c0d502660342072c23d077a0f342e9838480bb04340494059830a175a026c3bf079e176200fc041039e07bc1048067003e0ad415b804d095a017422585470a9607742a4404d856e0ad402c805d0099024e06880d502660392026c1cf041207bc2528003009a069c0ca83b50ab20e0c1c981b301b2024a0d9c1850aaa0e6c2a9404d839e08240f7845308aa0bb422882cf032a01340f24059856a0adc0e7820903de017425d8427096e12e40d382cf05fe06542bb804d8772035c1ec83e30af5007e0338041003e13540e781ef085e069c0ca83b50706073c01e8059009a0fe400740678082073c10481ef039a0ad415b823300ba12940f582070366154428d844d01b2019a0d9c1850365081e21581a909ad07ae0c28425096612c425782cf07dd017602e803c83bb06a406c81eb0329019e0ca811b00cd073611980c2836706542ac856f02b30b3c26d40c3846a1372053c2310a79024e007836b0ac102261c083a7008501de09680d280cf106c1da404382361692020c47b046611d201ec00300ee010c02081590079007e0018067014e017403b8367003e030c04481d3040e07740d980e3004502260e6809500a501de00181d101260102033c0a700ce017419d8367003e030c03b808900a6081c0ee401f8006007a19dc05d000607441cb833a8bc308f40c285e08b3b0b7415e447f834e06521f7c1a907dd0a8e14d82a304250eae16784f6872f0a1402042fb86aa0bec2274385847a06621b5c0e700b2010a1b3c1e10571079617f81a50b3a15dc1f381ef076207940e7432b834a0e4c2af836b0196168416f82bc83cb07542d040a788fe11d201ec0a7007a0a140e840f583ca0aaa077c0f501c60344069832b01dd07e60ee82ab03f2073a0aac2d30755054e0ff81dc80c30b5c1b3404582aa054c022817502aa054c030803e86170e141cc42f5872a0652022c045044e00fa0efc15b030107760ee81de85e3056c17841af835e067a130c12504c2034a178c15d01a90b8606f80d2859b0abc17a82e10685066e0208159008503be0cd80ef03360b3410f82f10615033e06680cf072d0d760b5835c81df042c16640ed81de03b40c045e787020e9c2d245e5823a16922f1c399074a169606680d70b4a044a0d6c1ad033907160eb81c48bc3177c1e783a88bbf00c400045dd8402171e0e985c7039d176e2d780c503de099c2b645d98332174e0f7859703a511fe11b847e836306c40cf448385b2120a2d1c11b0225156e0a1826d0ab5077e0ef82aa8447088c0e9458d89060b4423e42c181920b021b7c18306dd0de606483788ae3056c0974103805e)) (q (ReplayFast.packedGroup 6 0x1fc0b280dd0689009618982b7069a0c640de82e3044a0de40c58039000e0c7c09d8045004a01fc1a2816701bb0ca4097407f829e056c0b1813301a10116112834d0626021403f8263008a0d141a1814f02620a0c184830502920aaa022c13b02ce0ca40af813701ba0c0c1af403984ba00e41a1832707d900e614182890555009618f8313056e0d3418c813b037a0b8c1bc8039008a009201cc18b031a08941a6831301d600e41a280f5051609341098305028903d602b80530212057201cc225031a0a0c0f3800704ae0a341a0805304fa00e404c40eb8686173412b814f02c2015c0298109030101160c5825504ba09441938342804b06f415b834d05c608941898319023e009420d8303066e0a5414182aa804b06f415b834d05c60894189831f004a043c186813901aa0bbc1a2402586260adc1a68319037a0b8c11283790316017c00280250089017e12f81b4804b008c012805f04c603d2022c379000a06340de82b7069a0b8c112831306320c7c09d80eb050601140f340eb856e0d34189831901d60c7a08fc1bd056e0d34171822506260c6418f813b023e0a740bd83310679047e15b834d05c60c4c18c831f02760c2408f83430b9a0d6c209417b853a05ea126c283051615e20a4c2770291047e146811f068903ae09d83430b9a05840a780eb030105260a4830c81bb0d3418980dd04ee0a341a2814f0ae5037615b829d068617341ab8131026e0c2406e82ca8257060c22a41278256049c0c041a58016158a033c183034a0e2403382ac839300ac0ec81c8816f062c0f180088107020c0408065016d05ee1ab8359067a05ec18640a1849a028218fc313056e0c7a09fc13f01010d0e1898342852706241c2420b830a0ab209cc14f05e202ec09c81808153054405441fb841607ea07dc0fb0b950a060968292848f075c140408d80fa091c04643db830205141ed43a185aa0ab2098c14f0261045e10c83f1022d0bd60d482f50ac10c2e185800e82d30c4c19141298b9604a40b4807c8723162c1fe85bc8173026c05c809c86cb0b4c0eb8388858707540fc4195877a0ec40ca82a78b660642140c1f307c1053610c824107760fa411140b582da02d2099c10f02660602050c281029a02820cfc2a704ba067c10a416f82de05d4080415f85860d9205cc15f017102d614b80b482bb053c0ae818083f707ec155435d830e0df2163c2f3058e13ea1a5c2310a6d0cbe11b84ca862b12f4270814309390bce11b823509a90b1e11984dc849b0e441a541b7815a01fa0b5c01f0561037e096824d031606840cf80d501a6002400b80df036e0b1c18a816b065d037e14e825f062a0cbc179835c80db0e8403640db81b6037c0c04229843a08a42274413829e06020b1c41302c504c62098130817b104c05e40f5882603d2252c4130b8d07f620981fc83db104c0f641538826054a076c41301d9051620981448557104c155418188260602250c0c1094d0dde05683ff026b01fc09a808c854b0b5c1bb426f854a09ba1c2c4a107090cb616782ac837b0adc0de4315862a0cb2067c11d019d128e0eb837487a700ac16983d2890b062424244a18ab208aa242c22f08d300041e74455832a00041df43d1894a0f420aac4a502a90186252806082ff12940bf42cd894a0b32101c4a5040506fe25281be871312941c441eb894a07aa02cc4a500b1114e2528454883312942294411894a1782207c4a50b310df6252837c82071294081417d894a05f21bbc4a506ed0f86252841886eb12941ba41c9894a07221b8c4a506e10db6252836c87bb12941f0437b894a0f721b7c4a50aad0ab625282ac845712942b741df834e12941b74107894a0dea05ec0bb01aa05a40c040bb81a6041c06a406f81b603e4068405f8456017a014c0290822046c20740298242104405e80bb005201ba098c13103bd0f460c4837a81fb03f42e5425384aa094c12d819c80bf044402f416382c6042c0c0411f829e047a0aac15507a10b360c382cc8407061c1014455830a0dea229c1870bbd106e15a841a88a3046c067444d84ce027a187c10f061d112e18982b70645109e11884ee86870d341a14379856e15fa02dc1ab01b2016a1b9c3bf079e08f42ec42e7831a0f520e1c3a70b4507060c6800880c3060c03041bd869a0b9a033c3bd00cd06c60ea81b0829305c40a440c9847a03240e081c30b7103260648373037a0de2212c12b01f6035220dc311066a0c6220bc23d04d207c42b643b783e20eda0e5c26b03950fee13583cf078e15740e541e3818208cc0f1811b0bce03240c1841707c208dc27d838b06fe17741a843ef85ae13e21dcc16d06bd0e6e0f082e4872f0174181804e8717001c2bf4295869a0a542e6431f869a0c7a043c08700e505fe15683cd075209ac018817e82270e2c08940298052044a1bfc4ff05aa13e21a8c4e905b213fa18ec4f305aa13b20bfc23902fe068200ec06500390c0611984c2808b011408f42f986220be217dc2d10a250be619a831c852b0d0c0b0835e809f083c07f82f8803b0074192804f0b6e0a542d4404f8b6e0074027832482d705ac17985be85c30494170401d825a093418080d3003a020a148c5c905f60a4412940c18182078e11984a881eb078c07a42cd85ae0f82060c23701810abe01884c085530e6c1cb426f84de13aa152c2d30771) (ReplayFast.packedGroup 6 0xd44077844b040d004e00980170036007416b80218466136a00ec233003e06941078134802f004c00b8233094e0b4c0c5801f0b0e0394015811d06d5005e0c5801f02e9004e04280130166017424f818b003e00240d281af003601bc212801d024e05cc0458021002e12a4069812108c2042c07483e48043006c00f81a5033a07f405284a9033a07bc230810b05b6076c07483d303d203cc205840d078201a4010410b8056055c0ec818e816704dc1f78243035e0d441f780ef021604fa02ec18b003e161c0b7846102f61352009c1110026006c1f74013803e04440428137034a004c22d802b02c1004e0c5801f001206940d1801300ba16240d080530166094a0d1c01f034a067402ec1ef00ba00ac2304111822212a20b0c4ad02f6116a088c11106a203bc22582c68223062c00f858702de05840f7819d0346044416d80e502b60ec410b411182de044426a41618316007c2c3805d80ba088416d80e502c207241c083a70bca0732110c2b9062e056c08883c508de0f4c0e642178b8a055e0ab81cc82df00bc0158458810b05bc119808509a505be04284e8822305bc0bd847081df0b4c27b408581de021411984a9022213fa042c0ef010a079c0704085810a153a077c21704660b1c0c5831706260ac407780e0842f13541638031089605bc27b4127824e036c069420f8056117a058c12f0162027a100c145099907ee25381f5828a12f2031c11b00c507b616a814483cf0b6427041e385ae0b6428941758b0e078c09a408588320212060c1750181078e015802f08ad072e0178474838f0b64267406b853a01aa0e2c01f0715010e08d8042837f0b5c26d41bd88a60e920dbc0c9037d063e1f78374821300bc27440eb800a11f2055c0ab089900060f9802f0002042408183c7031e03aa0dac26b006206b60f882a4833f134411984e503c6130a09ec4e9027a13da0c4c4cb046212f20c3c191034609920c2c381008d02462d980908307082c0bfc3cd077a08ec2ec417d834e06520b8c307042905ae22283d7088503e607c859a826f05c424e411d823a013e0b585e2806700cc027813707ed05ee0ec837482e308cc24f416f85a6128a0abc1610702057c1d185e4828b046c0a241078ab2055a021c1070085050e0f88292823f046c0a14085810a047a0b6c0850741032604280c882d702141f54167810a0dc20b1c08506d9058604283dc82bf02141bd415d810a0dba0adc0850559055e042822a80030214000415584761212041c1a70105041e0428106829f062c1ea40f1847e021e04380f0829308ec2c54145810a08820a1c085058104fe15581fb035904d61be80858312060c26a40638286045201bc135010900460868227006e0044031408787ea0e340434113810e046c089413d85a60d7209dc44705a2110209cc22f0ad2021a09bc2c5061d03a60748460826313dc16884fe825708ec1b1411f85b20f7208bc097072a1652088c03105b20922072c0e508bd03760c380dc81cb08dc0728464821300bc0f98090809b08ec02640f5834e04aa075c22d038d002e00581c081bf006403e40d5856616d2039c141022d01b611183f5073a0e340368072819b04f429340c781aa06cc0498171025d03060b7809280e3061c01780c6803f037c07a801f022203ac03880c1019a080426a811f031200bc06384a681ef0b4c0e540718576042403880f6821709c40f64071819a007c08880eb094a047c01781a1033a01c40c4846904b608e4060822f04d2138405a8291053e08a412940cd819a042a07bc10901d606740d084a5034608e408f80eb031203042448065003a127426f83a9079205fc15f80ef85a60daa066c10901ea08d406f80eb0312007c08880c101de0b3c17f817d07ba0dbc1c983a707b203dc17581ef03ea129406685a5095503de06080f701a2035c19984a681df03041b5401f803e128202ec2b3056a03ba00fc0f50182007c26881310182037c15d805d09b604ce04482cc826303ac05f811f8182134a088c0c108e9043e018835c8217030426d41098182135207ac0c1097903ae060801f09a1037e06084d501be030415a80c281c310641fd40df8182135a06ec02f020d033608d84aa816b0014163407b82ca01ea01ac2df006902860968084812f03640664091830a1152041c18702a901fe017824680d7097c0cf405f80ca0dda025c2d30389007600e80de808b06141964025856a009201fc065036d00e6003816a8067083c0ce4029866a0c4415a831902ae0be2012c0e106720b22011c23d081d00161a682b706260c6418f813b0ba20c4c15b834d06320b6c18b833f037a0b8c1128379031a062c0038039004a00fc0228257052e05b40028347069e079c155827d00660964131825f011e06dc04880830052008c050806b0801008e2048407080610141b0827f06920a1c10b8298800b00940de8379031a01140b68297056e0d34171803f06260c64112818b0072001c002831f0276053c0c08309060a043c088805f0772008c194813e808b0d34189834506860a0c147809704f900fe012834d062600fc1a28585068500fe0128379056e0d34171831306320c7c09d8257016a0d4c01f814502160f7a01fc31f004a0c4c15b834d06320d4c0de82e3044a0de40c6834f03ce001405a83470122011401f804b01a9011609d834d0626))) (q (q (ReplayFast.packedGroup 6 0x27405c809b028202041228115017a0e7c03c8393030e0052011c42b046610ba00cc51505aa1442009c36901e5001e0118007002600642258099005200ac01a832e8057112c05f842680530264003802b005206fc0fa4029800e02fc26940198032008e0118006803302640038019006a041200cc099000e02fc015826f00d1004610c848c800f001c00884e50026006427d823709a900661898038800f00440098007038a0622003c011000e004c0e280530969001e11984bd01320044003801909ce04cc27140198466004c26d80b50466134c16b81f109b2012c0ae8065078603dc09b400784661344008801f000e004c2ba823309be02d411981590305004600c84c30052006400884e509d212a41fb80d70b82048407f84d5009e00dc022404f89ee03bc0eb836502b613d41d883cb0b7a10ba022c0cf09f500a600c84c30032026400884f9026613a200cc0290032062401bc005002500660148011002600dc25f84c10312131c1fb8019097a13340eb823b06ca0e4426280e30851006607f835500320bda01bc0290022130401b8137055e12fc13581ad099100de01484bf0052004c00884c104de132426381f1008a0a4c1de83c5090e0f4c22e8051006e12f2014c04f013200a4029c3f70b82035c09084508097056c1e2814303e21224247804b045a0182028c06f015a0b8407d83da8053004413781450131004601484c300520264008804f816a004a021c1850ac100460e0801109f20eac0a240298052041201bc47f085100a604c81c10022004c0a280b5005100c60d3809103bd00a61198158802b025c26b40138026130c0098029002a0d440a2401580520054009803701a100a62548013846600c40158013009e04dc01480e109a5004e0188015009e026411980650056004c00f80070636030a009c0130466010c25e803500a2136a021c545006a148a018c04f0466026426880150466134c25e84e100a604dc18a80310085014e1198065091208f420b85b109b60f3c2e083a70242168a027c099002a00dc11984db097a00fe0f684e0806f03fc2e081770412015c04a85bb00f5005e261801709d100a60f1831c8033109407c81790052060200ac0150032008e261801703a5006600a80cd013204140158035063a051200ac01509ca039400ac0cd002a04dc00c84a909d213fc2618031037a018a00cc015019a006409b8099004617041fb85d50242035c03a823d006e09b42ad82af090900de20884f28047008c036805d074a018c10184c8804713cc0da851280330054066801906a204dc08784e8803300540668099026e007400c851505b2080200cc26b0062055200ac0cd013200541a880b2802b033400c8015006e026401f80ff0b820fdc1e5812101ae01d402781b7097a13140e38022809f1144260403f8032033403940158baa005200cc0370132033400c8053007e13a427e84f909fe130c058848c807f015411e805f0176105c01f804f02461442029c05301160ffc090804f06fe047c261404f809e007200cc0ff07960062027c0bb007e168c1d283cd0b6208cc11d84de807f13241db84cc806f026406680370b820fdc09080d7007e175402784510985013e03a823d00ee08f404282690b62013c1e781c30851021622884ce80ef10b408984c080eb1144243403f807e00de04c80d1019a00dc039c01501320bb411e806d0176105c2d88367099101b618e8069828a130201bc0cd006e01a427e84f909fe130c2178075091901a602a823d00be01a41348417086a14442648123009d01a62898515099e07c4039405f89da13c4279806d098101562458493092a0edc248403f81fe06cc2e080cd006e00fa029c0ad0156159200ac425015a02140968077002a028406d80df0496014c10982a3043609ec0cd808c806f02b4066803700be1594046809b014602a2028c4990a8601a4224404f847a04e200cc0ff03660fdc2e0809300de006401fc055025e15c41088165009d0066056809f00a2022c00c803e81270fdc07f8093018e04342c7410b831a1052082c2330979033604c80cd0382004406840cd8382004401080cd046607ea080c23d02be0a4c2b385d281e70bec28440f186fe051200ac0150109004610480ff0022173a074c4e501cb08cc26840d389aa11fc21740d186fe02ca066c2d5017708cc27040b3828a130a02ac14700ad004602a801101a102ae04d815101530bc40a5409f813e160404d405f811609ec14e805e811b02b42b280a9013500de14d82a1049e00da042c0ad025a0284130808c8103033412281250101013e0278084810f06540b640758482021a039c07300e901b6091806c80eb16e40558074816307c40a6408b851209ec150824e80fb069c0454015825a0c9403b807d0176005409480ad020101f60968077002a01f204cc099095102961618190810f048c04340998466129a045c19502b501a609180f0806b005c119818b006a07ec16981e709b201a41cb81cb023902162b280b080d313741bc84d880bb00c41e8403589b60b5c0fd400f81b206ac2b085c3001e0af401a83210209013e13d82850131005e0dc80168067046c027402b872e00ca00dc3010979004e00d8233002612f200dc4c30027004c00d801d8466134a00dc4e90027005c119801303f60c8c0f38313058d005e25484d5028a) (ReplayFast.packedGroup 5 0x6600c807c8047130400181e503f207bc0ea859f0979008629582d50a5d006626782d1098d003e0f781e50a4900060078001058e000c00c80210906056c1d883bd026a11d40d3847f03760642010c4230466108200cc41f08ea020c075400f80020b1c00b8003001e11ec20f847908ea069c03e858d0216120411d8049032d003e20f847908ea003c17381e503f201f423e81ef03aa012a007c2b700410006001800f0372037400c8023005e04d400081e6803300bc0b3855903e6034c0178135005e059c2ac812b0192040c0008239037e137c1408488801f011402782c70006003c0a2401389fa0f5c27a400f8066003c21784d5011200aa007c027031a004c00c800f07ae013402885af018a07bc133856b0466137a028c0bb05a208cc26c404d88d608ec22f81a7029201261da83bb0abe159c0d88190801f0ba40c6800f082a0124168850109b2011c0be838107ce0142024c04d09c205f41f3400f804e003c02985150a0a0b4406c80490a1a039c15b85af03c20b9426f81ef05fa15da029c17f04760e641f385db00a3013416882730a010136287850701b206a42ce8048801f11b4231846b05a206a40bf804d0476065c1cc83e7070e045c1da811908be157c0074019831a10e4028841d05a208ec2ed84328027063400982b70636014c2d780c503de099c2b5801880a711b416a846680a310e421b82d1082a10ca022c003058e005c0a28045009f0074274404985ea158406c81a900920c2a022c31705ce07940fc81ef03aa0084022804b055216b41b5404b8b3e135c17a80d903520b741c74045885616b4218402186260082020c107003d00c60138030807f147429981490a7d00f60f981a7075d00ee29683f90a5100d615982e501aa05c200bc0170936005c2398017000600d401684c103e612f401bc0f5085100d60018017085200d426184bd062e0634016805902c60efc0a484cd02160c6c263803d01b20caa01ac017065e12f2015c1a7077e0ecc153847e8053021c29d4017802e0102011c3510415005e0018017026d00860c682b0803f07dc23f400980120cea00bc1eb03b9002601680328007026400184e501ca000e00184c3020a000e00f8017003e000c11984e10012134a00fc20d000603c41068003004208cc01f400985b20512001c01b0012067c00180b7003e05a417984dc80130264004802308ee01c42714023802e08cc23a801580e2134a004c0e9008200240a782c6801300240058015004e00ca00ac38308c1003601384608013046c2f383b3041a06340608023006600b4004800d026e0834252815300d607fc0c68009023609e40fc81d50076)) (q (ReplayFast.packedGroup 4 0x135400982068017005c00684d5001608dc0a2803909f60c4c0984019805a127a00bc45303b900260008003001200cc0138233001f063422f811b07e6179c1b98488800b00b419d4001800211cc0078003000a07cc0178001006d003e00084bc800b00040028429001e12f426080010986000c0008019056e064c0be83e7002e13141818025003e16bc06281e103de081401a826701da16e407e8486803f00c422e401780560e1c0d380d90086016c15e80e708ba0bf41cd400f800212f4000832e800b00640008017000610a4002800f0042007c0858022803f056c1de801e804708cc29440218082008a007c0050006145c28c851d03ee023c080815b092e0f8c1de81990b4e08e429080a1025a0c9405785aa800b000c25e81a7001e0adc0028021031a05f418d8399005207540c883ad0ab2007e00f803e8053069c0c981cf03a209d410a821d043e0b9407380430196035c16580290a71003e007802305aa0d2c2a04023814e14ca007c1a70326003c23f83b50abe029401d40198006000400c81f3005e008c01e80f50a3500f6169803d0979008e21d807f0881006600084c100460c5c0008003002e011425e8019031a10f409d8067087e060c0b54045831a0f540f281f903de075425e85ad0989008e0018017000210a4011803b097a) (ReplayFast.packedGroup 2 0xe0264000847b046611d4000c01b0002000c00a801704660422000c00b000200240c68003002e001408d82330bce00341df80470b5e0fcc00981ef0021002e0008003002e009c002800f09a9001600280188013006c004800b021204f2005c033005e0072004c001000600240054013831a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11388 : (runProg 5 (evenMask 217) (s11388,get4 s11388 0) p11388).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h21 h42 h50 h51 h57 h67 h69 h74 h82 h83 h85 h89 h98 h105 h115 h117
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u106 := (R u42 Z2136 42)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s11388 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z2015,Z4116,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R Z562 u67 67),(R u48 Z2364 48),(R (R Z7116 u21 21) u85 85),(R Z562 u67 67)⟩,⟨(R Z1198 u85 85),Z2864,(R (R Z7673 u21 21) u85 85),(R Z1198 u85 85)⟩,⟨(R u96 Z1658 96),Z3328,(R u96 Z1658 96),(R u96 Z1658 96)⟩⟩,⟨⟨(R Z189 u67 67),(R u112 Z2065 112),(R Z6738 u98 98),(R Z189 u67 67)⟩,⟨Z695,(R u112 Z2477 112),(R (R Z7434 u89 89) u98 98),Z695⟩,⟨Z1360,(R Z2998 u106 106),(R (R Z7695 u89 89) u98 98),Z1360⟩,⟨(R (R Z1817 u67 67) u115 115),Z3555,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩⟩,⟨⟨(R Z295 u69 69),Z2209,(R Z6834 u89 89),(R Z295 u69 69)⟩,⟨(R u112 (R u96 Z819 96) 112),Z2670,(R (R (R Z7635 u21 21) u85 85) u89 89),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1466,Z3147,(R Z7731 u89 89),Z1466⟩,⟨Z1887,Z3661,Z1887,Z1887⟩⟩,⟨⟨Z404,(R u112 Z2286 112),(R (R (R Z6975 u21 21) u85 85) u105 105),Z404⟩,⟨(R u83 Z1024 83),Z2771,(R (R (R Z7651 u21 21) u85 85) u98 98),(R u83 Z1024 83)⟩,⟨(R u96 Z1602 96),(R u48 (R u32 Z3280 32) 48),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z1960,Z3774,Z1960,Z1960⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z2019,Z4184,(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨Z600,(R u112 Z2428 112),(R (R (R Z7333 u21 21) u85 85) u98 98),Z600⟩,⟨(R u96 Z1235 96),Z2879,(R (R Z7678 u21 21) u85 85),(R u96 Z1235 96)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3412,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩⟩,⟨⟨(R u1 Z199 1),(R u112 Z2073 112),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u1 Z199 1)⟩,⟨(R Z723 u74 74),(R u112 Z2485 112),(R (R (R (R Z7505 u21 21) u82 82) u85 85) u105 105),(R Z723 u74 74)⟩,⟨(R u83 Z1403 83),Z3032,(R (R Z7705 u89 89) u105 105),(R u83 Z1403 83)⟩,⟨Z1828,Z3613,Z1828,Z1828⟩⟩,⟨⟨Z304,Z2232,(R Z6840 u98 98),Z304⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z2676 u115 115),(R (R (R Z7639 u21 21) u85 85) u89 89),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1513 u85 85) u89 89),Z3179,(R (R Z7749 u98 98) u105 105),(R (R Z1513 u85 85) u89 89)⟩,⟨Z1894,Z3699,Z1894,Z1894⟩⟩,⟨⟨(R u10 Z471 10),Z2312,(R (R Z6979 u21 21) u85 85),(R u10 Z471 10)⟩,⟨Z1114,Z2787,(R (R (R Z7660 u21 21) u85 85) u105 105),Z1114⟩,⟨(R u96 Z1606 96),(R u112 (R u96 Z3309 96) 112),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z1973 u98 98),Z3821,(R Z1973 u98 98),(R Z1973 u98 98)⟩⟩⟩,⟨⟨⟨Z179,Z2023,(R (R (R Z6449 u21 21) u85 85) u89 89),Z179⟩,⟨Z648,(R u112 Z2433 112),(R (R Z7339 u21 21) u85 85),Z648⟩,⟨(R u96 Z1247 96),(R u113 Z2921 113),(R (R Z7683 u21 21) u85 85),(R u96 Z1247 96)⟩,⟨(R (R Z1735 u2 2) u50 50),Z3456,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩⟩,⟨⟨(R u1 Z212 1),(R u42 Z2144 42),(R (R Z6823 u21 21) u85 85),(R u1 Z212 1)⟩,⟨Z764,(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R Z7526 u82 82) u98 98),Z764⟩,⟨(R u96 Z1440 96),(R Z3051 u115 115),(R (R Z7713 u89 89) u105 105),(R u96 Z1440 96)⟩,⟨Z1854,Z3639,Z1854,Z1854⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R Z2237 u105 105),(R Z6863 u105 105),(R (R Z347 u67 67) u69 69)⟩,⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R u49 Z2686 49),(R (R (R Z7643 u21 21) u85 85) u98 98),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R u96 Z1548 96),Z3192,(R Z7754 u98 98),(R u96 Z1548 96)⟩,⟨(R (R Z1922 u69 69) u117 117),Z3756,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩⟩,⟨⟨Z512,Z2331,(R Z7017 u105 105),Z512⟩,⟨(R (R Z1143 u82 82) u85 85),Z2823,(R (R Z7665 u21 21) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u96 Z1645 96),Z3319,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z1989,Z3854,Z1989,Z1989⟩⟩⟩,⟨⟨⟨Z184,(R u48 Z2050 48),(R (R (R Z6468 u21 21) u85 85) u105 105),Z184⟩,⟨(R Z665 u69 69),(R u48 Z2471 48),(R Z7354 u98 98),(R Z665 u69 69)⟩,⟨Z1312,(R Z2993 u106 106),(R (R (R Z7690 u89 89) u98 98) u105 105),Z1312⟩,⟨(R (R Z1791 u3 3) u51 51),Z3495,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩⟩,⟨⟨Z288,Z2189,(R (R Z6828 u21 21) u85 85),Z288⟩,⟨Z775,(R (R Z2574 u82 82) u98 98),(R (R Z7547 u82 82) u105 105),Z775⟩,⟨(R u96 Z1450 96),Z3093,(R Z7719 u89 89),(R u96 Z1450 96)⟩,⟨Z1871,Z3645,Z1871,Z1871⟩⟩,⟨⟨Z353,Z2242,(R Z6894 u105 105),Z353⟩,⟨Z1005,(R u49 Z2698 49),(R (R (R Z7647 u21 21) u85 85) u98 98),Z1005⟩,⟨(R u96 Z1559 96),Z3251,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z1931,Z3767,Z1931,Z1931⟩⟩,⟨⟨Z544,Z2341,(R (R Z7110 u21 21) u85 85),Z544⟩,⟨(R u83 Z1180 83),(R (R Z2836 u115 115) u117 117),(R (R (R Z7669 u21 21) u85 85) u105 105),(R u83 Z1180 83)⟩,⟨(R u96 Z1651 96),Z3323,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2004,Z3868,Z2004,Z2004⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2016,Z4152,(R u65 Z21 65)⟩,⟨(R Z563 u67 67),(R u112 Z2376 112),(R (R Z7117 u21 21) u85 85),(R Z563 u67 67)⟩,⟨(R u32 Z1215 32),Z2867,(R (R Z7675 u21 21) u85 85),(R u32 Z1215 32)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3351,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩⟩,⟨⟨(R Z190 u67 67),(R u112 Z2067 112),(R Z6741 u105 105),(R Z190 u67 67)⟩,⟨Z705,(R u112 Z2478 112),(R Z7450 u98 98),Z705⟩,⟨Z1376,(R (R Z3023 u51 51) u57 57),(R (R Z7696 u89 89) u98 98),Z1376⟩,⟨Z1818,Z3559,Z1818,Z1818⟩⟩,⟨⟨(R Z296 u69 69),Z2223,(R Z6836 u89 89),(R Z296 u69 69)⟩,⟨(R u112 (R u96 Z822 96) 112),Z2671,(R (R (R (R Z7636 u21 21) u85 85) u89 89) u105 105),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1485,(R Z3152 u117 117),(R Z7746 u98 98),Z1485⟩,⟨Z1891,Z3665,Z1891,Z1891⟩⟩,⟨⟨Z405,(R u112 Z2287 112),(R (R Z6976 u21 21) u85 85),Z405⟩,⟨(R u83 Z1025 83),(R Z2782 u117 117),(R (R Z7652 u21 21) u85 85),(R u83 Z1025 83)⟩,⟨(R u96 Z1603 96),(R u48 (R u32 Z3284 32) 48),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z1966,Z3793,Z1966,Z1966⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2020,Z4957,(R u65 Z62 65)⟩,⟨(R Z614 u74 74),(R u112 Z2429 112),(R (R Z7335 u21 21) u85 85),(R Z614 u74 74)⟩,⟨(R u96 Z1236 96),Z2890,(R (R Z7679 u21 21) u85 85),(R u96 Z1236 96)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3424,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩⟩,⟨⟨(R u1 Z201 1),(R u112 Z2076 112),(R (R (R Z6819 u21 21) u85 85) u98 98),(R u1 Z201 1)⟩,⟨Z724,(R u112 Z2487 112),(R (R Z7523 u82 82) u98 98),Z724⟩,⟨(R u83 Z1404 83),Z3035,(R Z7708 u89 89),(R u83 Z1404 83)⟩,⟨Z1834,Z3632,Z1834,Z1834⟩⟩,⟨⟨Z334,Z2234,(R (R Z6841 u98 98) u105 105),Z334⟩,⟨(R (R Z906 u2 2) u50 50),(R Z2677 u115 115),(R (R (R Z7640 u21 21) u85 85) u89 89),(R (R Z906 u2 2) u50 50)⟩,⟨(R (R Z1514 u85 85) u89 89),Z3181,(R (R Z7750 u98 98) u105 105),(R (R Z1514 u85 85) u89 89)⟩,⟨Z1897,Z3703,Z1897,Z1897⟩⟩,⟨⟨(R u42 (R u10 Z472 10) 42),Z2313,(R (R Z6980 u21 21) u85 85),(R u42 (R u10 Z472 10) 42)⟩,⟨(R Z1119 u21 21),(R Z2810 u51 51),(R (R Z7662 u21 21) u85 85),(R Z1119 u21 21)⟩,⟨(R u96 Z1607 96),(R u112 (R u96 Z3310 96) 112),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z1975 u98 98),Z3823,(R Z1975 u98 98),(R Z1975 u98 98)⟩⟩⟩,⟨⟨⟨Z180,Z2024,(R (R (R Z6454 u21 21) u85 85) u98 98),Z180⟩,⟨Z651,(R u112 Z2435 112),(R (R Z7341 u21 21) u85 85),Z651⟩,⟨(R (R Z1278 u9 9) u57 57),(R u113 Z2924 113),(R (R Z7684 u21 21) u85 85),(R (R Z1278 u9 9) u57 57)⟩,⟨Z1765,Z3488,Z1765,Z1765⟩⟩,⟨⟨Z247,(R u42 (R u10 Z2145 10) 42),(R (R Z6824 u21 21) u85 85),Z247⟩,⟨Z765,(R u113 Z2549 113),(R (R Z7527 u82 82) u98 98),Z765⟩,⟨(R u96 Z1444 96),Z3054,(R (R Z7714 u89 89) u105 105),(R u96 Z1444 96)⟩,⟨Z1864,Z3641,Z1864,Z1864⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R Z2238 u105 105),(R Z6864 u105 105),(R (R Z348 u67 67) u69 69)⟩,⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R u49 Z2687 49),(R (R (R Z7644 u21 21) u85 85) u98 98),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R u96 Z1556 96),Z3222,(R Z7818 u105 105),(R u96 Z1556 96)⟩,⟨(R (R Z1923 u69 69) u117 117),Z3759,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z2335,(R (R (R Z7107 u21 21) u85 85) u89 89),(R (R Z536 u3 3) u9 9)⟩,⟨(R (R Z1144 u82 82) u85 85),Z2833,(R (R Z7666 u21 21) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u96 Z1648 96),Z3320,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z1990,Z3855,Z1990,Z1990⟩⟩⟩,⟨⟨⟨Z186,(R u112 Z2058 112),(R (R Z6484 u21 21) u85 85),Z186⟩,⟨(R Z666 u69 69),(R u112 Z2472 112),(R (R (R Z7423 u21 21) u85 85) u89 89),(R Z666 u69 69)⟩,⟨(R u10 Z1315 10),(R Z2995 u106 106),(R (R Z7692 u89 89) u98 98),(R u10 Z1315 10)⟩,⟨Z1796,Z3496,Z1796,Z1796⟩⟩,⟨⟨Z291,Z2203,(R (R Z6829 u89 89) u98 98),Z291⟩,⟨(R u48 (R u32 Z793 32) 48),Z2628,(R (R Z7548 u82 82) u105 105),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1452 96),Z3101,(R Z7722 u89 89),(R u96 Z1452 96)⟩,⟨Z1875,Z3647,Z1875,Z1875⟩⟩,⟨⟨Z354,(R u112 Z2273 112),(R (R Z6952 u82 82) u105 105),Z354⟩,⟨(R u83 Z1021 83),Z2734,(R (R (R Z7648 u21 21) u85 85) u98 98),(R u83 Z1021 83)⟩,⟨(R u96 Z1599 96),Z3253,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z1934,Z3769,Z1934,Z1934⟩⟩,⟨⟨Z550,(R Z2342 u105 105),(R (R (R Z7111 u21 21) u85 85) u105 105),Z550⟩,⟨(R u83 Z1191 83),(R (R Z2839 u115 115) u117 117),(R (R (R Z7670 u21 21) u85 85) u105 105),(R u83 Z1191 83)⟩,⟨(R u96 Z1652 96),Z3325,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2009,Z3874,Z2009,Z2009⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2017,Z4160,(R u65 Z23 65)⟩,⟨(R Z564 u67 67),(R u112 Z2378 112),(R Z7153 u105 105),(R Z564 u67 67)⟩,⟨(R u32 Z1221 32),Z2870,(R (R Z7676 u21 21) u85 85),(R u32 Z1221 32)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3357,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩⟩,⟨⟨(R Z191 u67 67),(R u112 Z2070 112),(R (R Z6796 u82 82) u98 98),(R Z191 u67 67)⟩,⟨Z707,(R u112 Z2480 112),(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),Z707⟩,⟨(R u83 Z1394 83),(R (R Z3025 u51 51) u57 57),(R Z7697 u89 89),(R u83 Z1394 83)⟩,⟨Z1821,Z3560,Z1821,Z1821⟩⟩,⟨⟨(R Z298 u69 69),Z2224,(R Z6837 u89 89),(R Z298 u69 69)⟩,⟨(R u112 (R u96 Z823 96) 112),Z2673,(R (R (R Z7637 u21 21) u85 85) u89 89),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1502,(R Z3153 u117 117),(R Z7747 u98 98),Z1502⟩,⟨Z1892,Z3668,Z1892,Z1892⟩⟩,⟨⟨(R u65 Z443 65),(R Z2292 u106 106),(R (R Z6977 u21 21) u85 85),(R u65 Z443 65)⟩,⟨(R Z1041 u82 82),(R Z2783 u117 117),(R (R (R Z7653 u21 21) u85 85) u105 105),(R Z1041 u82 82)⟩,⟨(R u96 Z1604 96),(R u112 (R u96 Z3300 96) 112),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z1970,Z3794,Z1970,Z1970⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),Z2021,Z5093,(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨(R Z617 u74 74),(R u112 Z2430 112),(R (R (R Z7336 u21 21) u85 85) u105 105),(R Z617 u74 74)⟩,⟨(R u96 Z1244 96),Z2891,(R (R Z7680 u21 21) u85 85),(R u96 Z1244 96)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3428,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩⟩,⟨⟨(R u1 Z205 1),(R u42 Z2084 42),(R (R Z6821 u21 21) u85 85),(R u1 Z205 1)⟩,⟨Z761,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R Z7524 u82 82) u98 98) u105 105),Z761⟩,⟨(R u83 Z1406 83),(R Z3049 u115 115),(R Z7709 u89 89),(R u83 Z1406 83)⟩,⟨Z1851,Z3633,Z1851,Z1851⟩⟩,⟨⟨Z336,Z2235,(R Z6843 u98 98),Z336⟩,⟨(R (R Z907 u2 2) u50 50),(R Z2679 u115 115),(R (R (R Z7641 u21 21) u85 85) u89 89),(R (R Z907 u2 2) u50 50)⟩,⟨(R u32 Z1535 32),Z3189,(R (R Z7751 u98 98) u105 105),(R u32 Z1535 32)⟩,⟨Z1899,Z3704,Z1899,Z1899⟩⟩,⟨⟨(R u42 (R u10 Z475 10) 42),Z2314,(R (R Z6981 u21 21) u85 85),(R u42 (R u10 Z475 10) 42)⟩,⟨Z1137,Z2821,(R (R Z7663 u21 21) u85 85),Z1137⟩,⟨(R u96 Z1608 96),Z3317,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z1976 u98 98),Z3827,(R Z1976 u98 98),(R Z1976 u98 98)⟩⟩⟩,⟨⟨⟨Z181,Z2028,(R (R (R Z6456 u21 21) u85 85) u98 98),Z181⟩,⟨Z657,(R u112 Z2436 112),(R (R Z7342 u21 21) u85 85),Z657⟩,⟨(R (R Z1279 u9 9) u57 57),(R u113 Z2930 113),(R (R Z7687 u21 21) u85 85),(R (R Z1279 u9 9) u57 57)⟩,⟨(R (R Z1788 u3 3) u51 51),Z3489,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩⟩,⟨⟨Z263,(R u42 (R u10 Z2146 10) 42),(R (R Z6825 u21 21) u85 85),Z263⟩,⟨Z773,(R u113 Z2550 113),(R (R Z7528 u82 82) u98 98),Z773⟩,⟨(R u96 Z1445 96),Z3080,(R (R Z7715 u89 89) u105 105),(R u96 Z1445 96)⟩,⟨(R Z1865 u98 98),Z3642,(R Z1865 u98 98),(R Z1865 u98 98)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R Z2239 u105 105),(R Z6865 u105 105),(R (R Z349 u67 67) u69 69)⟩,⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R u49 Z2692 49),(R (R (R (R Z7645 u21 21) u85 85) u98 98) u105 105),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R u96 Z1557 96),Z3248,(R Z7819 u105 105),(R u96 Z1557 96)⟩,⟨Z1924,Z3763,Z1924,Z1924⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z2336,(R (R (R Z7108 u21 21) u85 85) u98 98),(R (R Z538 u3 3) u9 9)⟩,⟨(R (R Z1146 u82 82) u85 85),(R (R Z2834 u115 115) u117 117),(R (R (R Z7667 u21 21) u85 85) u105 105),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u96 Z1649 96),Z3321,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z1993,Z3856,Z1993,Z1993⟩⟩⟩,⟨⟨⟨Z187,(R u112 Z2061 112),(R (R Z6719 u21 21) u85 85),Z187⟩,⟨(R Z669 u69 69),(R u112 Z2473 112),(R (R (R Z7424 u21 21) u85 85) u98 98),(R Z669 u69 69)⟩,⟨Z1316,(R Z2996 u106 106),(R (R Z7693 u89 89) u98 98),Z1316⟩,⟨(R (R Z1814 u67 67) u115 115),Z3528,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩⟩,⟨⟨Z293,Z2204,(R (R Z6832 u89 89) u105 105),Z293⟩,⟨(R u48 (R u32 Z796 32) 48),(R (R Z2651 u50 50) u51 51),(R (R (R (R Z7633 u21 21) u85 85) u89 89) u98 98),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1456 96),Z3103,(R Z7727 u89 89),(R u96 Z1456 96)⟩,⟨Z1885,Z3649,Z1885,Z1885⟩⟩,⟨⟨Z380,(R u112 Z2274 112),(R (R (R Z6971 u21 21) u85 85) u89 89),Z380⟩,⟨(R u83 Z1022 83),Z2738,(R (R (R Z7649 u21 21) u85 85) u98 98),(R u83 Z1022 83)⟩,⟨(R u96 Z1600 96),Z3261,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z1954,Z3771,Z1954,Z1954⟩⟩,⟨⟨(R Z559 u67 67),(R Z2343 u105 105),(R (R Z7113 u21 21) u85 85),(R Z559 u67 67)⟩,⟨(R u83 Z1192 83),Z2840,(R (R (R Z7671 u21 21) u85 85) u105 105),(R u83 Z1192 83)⟩,⟨(R u96 Z1654 96),Z3326,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2010,Z3875,Z2010,Z2010⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2018,Z4168,(R u65 Z32 65)⟩,⟨(R u10 Z567 10),(R u48 Z2406 48),(R (R (R Z7332 u21 21) u85 85) u89 89),(R u10 Z567 10)⟩,⟨(R u96 Z1232 96),Z2878,(R (R Z7677 u21 21) u85 85),(R u96 Z1232 96)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3359,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩⟩,⟨⟨(R u1 Z195 1),(R u112 Z2071 112),(R (R Z6799 u82 82) u105 105),(R u1 Z195 1)⟩,⟨(R Z720 u74 74),(R u112 Z2481 112),(R (R (R (R Z7502 u21 21) u82 82) u85 85) u98 98),(R Z720 u74 74)⟩,⟨(R u83 Z1395 83),Z3031,(R Z7701 u89 89),(R u83 Z1395 83)⟩,⟨Z1822,Z3561,Z1822,Z1822⟩⟩,⟨⟨Z300,Z2225,(R Z6838 u89 89),Z300⟩,⟨(R u49 (R u1 Z840 1) 49),Z2674,(R (R (R Z7638 u21 21) u85 85) u89 89),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1508,(R Z3156 u117 117),(R (R Z7748 u98 98) u105 105),Z1508⟩,⟨Z1893,Z3670,Z1893,Z1893⟩⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z2295,(R (R Z6978 u21 21) u85 85),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨Z1095,(R Z2785 u117 117),(R (R Z7656 u21 21) u85 85),Z1095⟩,⟨(R u96 Z1605 96),(R u112 (R u96 Z3306 96) 112),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z1972 u98 98),Z3799,(R Z1972 u98 98),(R Z1972 u98 98)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z2022,(R (R (R Z6353 u21 21) u82 82) u85 85),(R (R Z164 u2 2) u3 3)⟩,⟨Z618,(R u112 Z2431 112),(R (R Z7338 u21 21) u85 85),Z618⟩,⟨(R u96 Z1245 96),Z2892,(R (R Z7681 u21 21) u85 85),(R u96 Z1245 96)⟩,⟨(R u42 Z1723 42),Z3430,(R u42 Z1723 42),(R u42 Z1723 42)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z2109 u9 9) u57 57),(R (R (R Z6822 u21 21) u85 85) u105 105),(R u1 Z207 1)⟩,⟨Z762,(R u113 Z2508 113),(R (R Z7525 u82 82) u98 98),Z762⟩,⟨(R Z1409 u89 89),(R Z3050 u115 115),(R Z7711 u89 89),(R Z1409 u89 89)⟩,⟨Z1853,Z3635,Z1853,Z1853⟩⟩,⟨⟨Z346,(R Z2236 u105 105),(R Z6849 u105 105),Z346⟩,⟨(R (R Z908 u2 2) u50 50),(R u49 Z2682 49),(R (R (R Z7642 u21 21) u85 85) u89 89),(R (R Z908 u2 2) u50 50)⟩,⟨(R u96 Z1546 96),Z3190,(R (R Z7753 u98 98) u105 105),(R u96 Z1546 96)⟩,⟨(R (R Z1920 u69 69) u117 117),Z3706,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z2329,(R (R Z6994 u98 98) u105 105),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨Z1141,Z2822,(R (R Z7664 u21 21) u85 85),Z1141⟩,⟨(R u96 Z1643 96),Z3318,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z1977,Z3852,Z1977,Z1977⟩⟩⟩,⟨⟨⟨Z183,(R u48 Z2035 48),(R (R (R Z6466 u21 21) u85 85) u105 105),Z183⟩,⟨Z660,(R u112 Z2437 112),(R (R Z7343 u89 89) u98 98),Z660⟩,⟨(R (R Z1280 u9 9) u57 57),Z2946,(R (R Z7689 u89 89) u98 98),(R (R Z1280 u9 9) u57 57)⟩,⟨(R (R Z1789 u3 3) u51 51),Z3493,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩⟩,⟨⟨Z286,(R u42 (R u10 Z2156 10) 42),(R (R Z6827 u21 21) u85 85),Z286⟩,⟨Z774,(R u113 Z2553 113),(R (R Z7546 u82 82) u105 105),Z774⟩,⟨(R u96 Z1446 96),Z3092,(R (R Z7717 u89 89) u105 105),(R u96 Z1446 96)⟩,⟨(R Z1870 u98 98),Z3644,(R Z1870 u98 98),(R Z1870 u98 98)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R Z2241 u105 105),(R (R Z6889 u21 21) u85 85),(R (R Z352 u67 67) u69 69)⟩,⟨Z989,(R u49 Z2693 49),(R (R (R Z7646 u21 21) u85 85) u98 98),Z989⟩,⟨(R u96 Z1558 96),Z3249,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z1930,Z3765,Z1930,Z1930⟩⟩,⟨⟨Z539,Z2337,(R (R Z7109 u21 21) u85 85),Z539⟩,⟨Z1148,(R (R Z2835 u115 115) u117 117),(R (R (R Z7668 u21 21) u85 85) u105 105),Z1148⟩,⟨(R u96 Z1650 96),Z3322,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z1996,Z3866,Z1996,Z1996⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),(R u112 Z2064 112),(R (R Z6736 u21 21) u85 85),(R Z188 u67 67)⟩,⟨(R Z670 u69 69),(R u112 Z2474 112),(R (R (R Z7427 u21 21) u85 85) u105 105),(R Z670 u69 69)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R Z2997 u106 106),(R (R Z7694 u89 89) u98 98),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R (R Z1815 u67 67) u115 115),Z3553,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩⟩,⟨⟨(R Z294 u69 69),Z2205,(R Z6833 u89 89),(R Z294 u69 69)⟩,⟨(R u112 (R u96 Z813 96) 112),(R (R Z2652 u50 50) u51 51),(R (R (R Z7634 u21 21) u85 85) u89 89),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1458 96),Z3105,(R Z7728 u89 89),(R u96 Z1458 96)⟩,⟨Z1886,Z3651,Z1886,Z1886⟩⟩,⟨⟨Z403,(R u112 Z2285 112),(R (R (R Z6972 u21 21) u85 85) u98 98),Z403⟩,⟨(R u83 Z1023 83),Z2750,(R (R (R Z7650 u21 21) u85 85) u98 98),(R u83 Z1023 83)⟩,⟨(R u96 Z1601 96),Z3262,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z1959,Z3773,Z1959,Z1959⟩⟩,⟨⟨(R Z560 u67 67),(R u48 (R u42 Z2360 42) 48),(R (R Z7115 u21 21) u85 85),(R Z560 u67 67)⟩,⟨(R u83 Z1193 83),Z2841,(R (R (R Z7672 u21 21) u85 85) u105 105),(R u83 Z1193 83)⟩,⟨(R u96 Z1655 96),Z3327,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2014,Z3878,Z2014,Z2014⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11388 ok11388)
