import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s35691 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3473729) (lf 135251071254566) (lf 286731)) (node (lf 127005338443943) (lf 7379481334988652527632) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107668906121) (lf 9372080996614564446262) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108474212521) (lf 1157560357452955718) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 25839664226315) (lf 3178869) (lf 25839664226315) (lf 25839664226315)) (node (lf 97318524477583) (lf 7379454319987958022172) (lf 97318524477583) (lf 97318524477583)) (node (lf 1522266157846528083) (lf 9150548944137946316878) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 2023543) (lf 9395404812) (lf 2023543) (lf 2023543))) (node (node (lf 118209782145171) (lf 878304192388087836) (lf 118209782145171) (lf 118209782145171)) (node (lf 8120639541) (lf 9371873817837565493278) (lf 8120639541) (lf 8120639541)) (node (lf 8120901717) (lf 17248124940) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672658288700) (lf 1098960780235292692) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 990895282853224588) (lf 927843783054671907) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819292335) (lf 7896026214343152943150) (lf 12819292335) (lf 12819292335)) (node (lf 14967070935) (lf 1157516374034399258) (lf 14967070935) (lf 14967070935)) (node (lf 3408145) (lf 9002956946363166375958) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1188989886728896521) (lf 3490121) (lf 16509747274) (lf 1188989886728896521)) (node (lf 89462576903014139050622984) (lf 9150512881256066826256) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 630859) (lf 9298122885732774887482) (lf 630859) (lf 630859)) (node (lf 200119438671916) (lf 1126027460996972648) (lf 200119438671916) (lf 200119438671916))) (node (node (lf 927837191354318991) (lf 3219847) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11879702673) (lf 7379535384781250838556) (lf 11879702673) (lf 11879702673)) (node (lf 1744981) (lf 9150566962934502342742) (lf 1744981) (lf 1744981)) (node (lf 140204310323415) (lf 91268860657676) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 119309428007049) (lf 963857187447529502) (lf 119309428007049) (lf 119309428007049)) (node (lf 1414164371881811994) (lf 8855256902879259574312) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 67626206978131) (lf 747686058359308302) (lf 67626206978131) (lf 67626206978131)) (node (lf 140204310257855) (lf 945847186716147732) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 87421577519247) (lf 954876383787122766) (lf 87421577519247) (lf 87421577519247)) (node (lf 2105535) (lf 9150548926545760272430) (lf 2105535) (lf 2105535)) (node (lf 106390194915959185433296928) (lf 11007172644) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3424537) (lf 9002758790178584969242) (lf 3424537) (lf 3424537)))) (node (node (node (lf 900812294652559497) (lf 3359063) (lf 1108013059601662026) (lf 900812294652559497)) (node (lf 128104447385737) (lf 7527028270378879615000) (lf 128104447385737) (lf 128104447385737)) (node (lf 6375989323) (lf 9298086864632337252424) (lf 6375989323) (lf 6375989323)) (node (lf 140753663295664) (lf 945830694041583624) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 6493974569610265067656) (lf 702640709056036880) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1098981675520925860) (lf 8855419025868775440412) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134155184283858) (lf 9372081032898448162936) (lf 134155184283858) (lf 134155184283858)) (node (lf 136905775554793) (lf 1125976880844455948) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10404368998033204142090) (lf 819749693805658147) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4094124061) (lf 8043708250025619996712) (lf 4094124061) (lf 4094124061)) (node (lf 999920078253867162) (lf 90170758299668) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3187075) (lf 134148203823124) (lf 3187075) (lf 3187075))) (node (node (lf 1319071) (lf 1080981565829988387) (lf 1319071) (lf 1319071)) (node (lf 21743894600) (lf 8855392017465150701620) (lf 21743894600) (lf 21743894600)) (node (lf 2900002) (lf 141298384846886) (lf 2900002) (lf 2900002)) (node (lf 3522847) (lf 1125984577425850394) (lf 3522847) (lf 3522847)))) (node (node (node (lf 86321394720901) (lf 3178857) (lf 86321394720901) (lf 86321394720901)) (node (lf 33538124849165) (lf 9372026936926361485336) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436416017) (lf 9150539935839179931724) (lf 5436416017) (lf 5436416017)) (node (lf 1675407238955171892) (lf 9224110701968642834440) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1237015) (lf 756688302966595608) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 8043591150937750011934) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164807) (lf 945844441561317384) (lf 135804116164807) (lf 135804116164807)) (node (lf 1702428837122097210) (lf 9076536752677232869390) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1286173) (lf 918833285130780707) (lf 1286173) (lf 1286173)) (node (lf 16980091053) (lf 8043618180232095678508) (lf 16980091053) (lf 16980091053)) (node (lf 14832853149) (lf 738678859641421846) (lf 14832853149) (lf 14832853149)) (node (lf 3383707) (lf 9076536757075279380502) (lf 3383707) (lf 3383707))) (node (node (lf 125906229469349) (lf 5829855753602429288464) (lf 125906229469349) (lf 125906229469349)) (node (lf 1035941177416278210) (lf 7896134305132256542774) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 16577781927) (lf 14094180434) (lf 16577781927) (lf 16577781927)) (node (lf 3506473) (lf 127554355527716) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 1597587) (lf 3178821) (lf 1125991174495617062) (lf 1597587)) (node (lf 1035927981531660455) (lf 8043618164838932889616) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1044953874296258696) (lf 8043699252721969889338) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 136904835670185) (lf 141301337702474) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 43433863553039) (lf 3211639) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015105872015) (lf 6862972507520915324956) (lf 105015105872015) (lf 105015105872015)) (node (lf 120410953392339) (lf 9150566958536455831630) (lf 120410953392339) (lf 120410953392339)) (node (lf 69826975031351) (lf 1044912086343385100) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 963870386017198226) (lf 954870333855924252) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12416639157) (lf 9150566932148176764958) (lf 12416639157) (lf 12416639157)) (node (lf 8120901657) (lf 1157540562351046668) (lf 8120901657) (lf 8120901657)) (node (lf 9445872513900345000124) (lf 747682203089190932) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 52228882915351) (lf 954873077803057187) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325167) (lf 8855337970971087274030) (lf 17114325167) (lf 17114325167)) (node (lf 14967038159) (lf 1157533966220705818) (lf 14967038159) (lf 14967038159)) (node (lf 3522833) (lf 7305649328194964455450) (lf 3522833) (lf 3522833)))) (node (node (node (lf 110510650499205) (lf 3244363) (lf 135254024044626) (lf 110510650499205)) (node (lf 97318121824421) (lf 5829873772398985314328) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436448781) (lf 9298140900131284402234) (lf 5436448781) (lf 5436448781)) (node (lf 8523751471) (lf 1126035157578367094) (lf 8523751471) (lf 8523751471))) (node (node (lf 26939175854093) (lf 3391869) (lf 26939175854093) (lf 26939175854093)) (node (lf 16174686381) (lf 8043618171436002656284) (lf 16174686381) (lf 16174686381)) (node (lf 5704933397) (lf 9298239994716249522262) (lf 5704933397) (lf 5704933397)) (node (lf 9372063017957968363734) (lf 9002758782482003574796) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 7969822190145161576584) (lf 1116999920575774750) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1414197357364863002) (lf 7600896320263237877800) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 50033349713947) (lf 88520216100878) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153061709118423230) (lf 606228) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 122606218076303) (lf 1080977167783411747) (lf 122606218076303) (lf 122606218076303)) (node (lf 2105533) (lf 9150666020136072118318) (lf 2105533) (lf 2105533)) (node (lf 2105567) (lf 141298250629156) (lf 2105567) (lf 2105567)) (node (lf 3244315) (lf 115459056353306) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1812062219) (lf 3408225) (lf 1126035154961088586) (lf 1812062219)) (node (lf 8560118009301034123428) (lf 9297969744653746339864) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 122609439662223) (lf 9371909869724328706120) (lf 122609439662223) (lf 122609439662223)) (node (lf 16846332147) (lf 5682272789415183171592) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403111059) (lf 783705503086960656) (lf 10403111059) (lf 10403111059)) (node (lf 1098981675520925860) (lf 9298239962830412316700) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 47834326425623) (lf 141303619682337) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641238713) (lf 82472901722126) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 102815008792731) (lf 981879282806915107) (lf 102815008792731) (lf 102815008792731)) (node (lf 8389107765) (lf 9371873823335123632168) (lf 8389107765) (lf 8389107765)) (node (lf 1126021967331868826) (lf 1318932) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3252619) (lf 1099005860212703252) (lf 3252619) (lf 3252619))) (node (node (lf 303139) (lf 1080983764853276707) (lf 303139) (lf 303139)) (node (lf 47834058006599) (lf 9298239976024551850036) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990887) (lf 1098969579348983846) (lf 1990887) (lf 1990887)) (node (lf 3260709) (lf 9224317877447106904090) (lf 3260709) (lf 3260709)))) (node (node (node (lf 112711552868493) (lf 3178861) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686309) (lf 6715326497336932417564) (lf 11879686309) (lf 11879686309)) (node (lf 14027448521) (lf 9298122895628379537484) (lf 14027448521) (lf 14027448521)) (node (lf 139104933028021) (lf 9127411720) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 47832447049751) (lf 837753097467224088) (lf 47832447049751) (lf 47832447049751)) (node (lf 855785096552431766) (lf 8043618172535514284062) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 122609976533143) (lf 1157560353292206088) (lf 122609976533143) (lf 122609976533143)) (node (lf 138005018534075) (lf 9530064910) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 33537051025421) (lf 981891933230809140) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228341791) (lf 9298077842039919706156) (lf 4228341791) (lf 4228341791)) (node (lf 16980353229) (lf 1157533965952270358) (lf 16980353229) (lf 16980353229)) (node (lf 3293449) (lf 10066935830) (lf 3293449) (lf 3293449))) (node (node (lf 125905692565637) (lf 6862891436130552741904) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436416071) (lf 9298086854736732602422) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642313) (lf 17248878696) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424565) (lf 891802891139465252) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 11074117765) (lf 3293509) (lf 115462009143366) (lf 11074117765)) (node (lf 1384489) (lf 7896107262643771342864) (lf 1384489) (lf 1384489)) (node (lf 50032947060747) (lf 8043708259921224646714) (lf 50032947060747) (lf 50032947060747)) (node (lf 9150634525732254580904) (lf 137449758998602) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9961593105864873598986) (lf 3375481) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3288703017) (lf 9297969746852769595420) (lf 3288703017) (lf 3288703017)) (node (lf 133605361377491) (lf 9298239990318203011150) (lf 133605361377491) (lf 133605361377491)) (node (lf 1684415537855774774) (lf 6051225687487578062860) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 13745439023113) (lf 1116978477548199964) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416622761) (lf 9372026940224896368670) (lf 12416622761) (lf 12416622761)) (node (lf 14564384921) (lf 1157560353560641548) (lf 14564384921) (lf 14564384921)) (node (lf 8523833463) (lf 945840589646282772) (lf 8523833463) (lf 8523833463))) (node (node (lf 34636696838159) (lf 927853678659469347) (lf 34636696838159) (lf 34636696838159)) (node (lf 516153) (lf 9371864819434403758126) (lf 516153) (lf 516153)) (node (lf 14966972575) (lf 1157540563290570778) (lf 14966972575) (lf 14966972575)) (node (lf 3326229) (lf 9002749782979330211866) (lf 3326229) (lf 3326229)))) (node (node (node (lf 92919001391241) (lf 3293521) (lf 137454523727976) (lf 92919001391241)) (node (lf 97318121824393) (lf 8043483061248158040088) (lf 97318121824393) (lf 97318121824393)) (node (lf 13960323212) (lf 9372026955618059157562) (lf 13960323212) (lf 13960323212)) (node (lf 201219084517422) (lf 6124949611188743929864) (lf 201219084517422) (lf 201219084517422))) (node (node (lf 82209907429036952849072136) (lf 3539325) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8855234388183685070992) (lf 9371783744745506291740) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7852433429) (lf 9150666044325327929434) (lf 7852433429) (lf 7852433429)) (node (lf 9372063017957162926262) (lf 115458116829196) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 32437673631771) (lf 837761893560287267) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325083) (lf 7600959370658021179432) (lf 12819325083) (lf 12819325083)) (node (lf 138003542139091) (lf 1157552657113350158) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056893) (lf 16509747220) (lf 1056893) (lf 1056893))) (node (node (lf 8191210140627843104918) (lf 1144027563506122787) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1450145) (lf 7896026217641687826484) (lf 1450145) (lf 1450145)) (node (lf 2105565) (lf 1157559255659610148) (lf 2105565) (lf 2105565)) (node (lf 3391773) (lf 137449289236506) (lf 3391773) (lf 3391773)))) (node (node (node (lf 24740957921293) (lf 3514795) (lf 24740957921293) (lf 24740957921293)) (node (lf 8560118009301034107016) (lf 7379535382582227583000) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 122059751022734) (lf 9372026963314640552008) (lf 122059751022734) (lf 122059751022734)) (node (lf 16846315731) (lf 84671522357256) (lf 16846315731) (lf 16846315731))) (node (node (lf 29139004497941) (lf 918813493921341456) (lf 29139004497941) (lf 29139004497941)) (node (lf 65425170161703) (lf 8043537107742221467678) (lf 65425170161703) (lf 65425170161703)) (node (lf 103366625961301253300994070) (lf 141296371138568) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9445854497302006923448) (lf 693632412906897422) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 102815008776339) (lf 1144008871808172067) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685107381) (lf 9150566937645734903848) (lf 12685107381) (lf 12685107381)) (node (lf 8389369947) (lf 115459526115348) (lf 8389369947) (lf 8389369947)) (node (lf 3318163) (lf 6051225692985136201750) (lf 3318163) (lf 3318163))) (node (node (lf 10773132750418941878306) (lf 1117024662070427760) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 179226167279687) (lf 8043618185729653817398) (lf 179226167279687) (lf 179226167279687)) (node (lf 16443580645) (lf 1157562554328760358) (lf 16443580645) (lf 16443580645)) (node (lf 3211559) (lf 9224480007033692536858) (lf 3211559) (lf 3211559)))) (node (node (node (lf 112711552966797) (lf 3342701) (lf 112711552966797) (lf 112711552966797)) (node (lf 12684992653) (lf 7822131141761518780444) (lf 12684992653) (lf 12684992653)) (node (lf 16174948557) (lf 9150666036628746534988) (lf 16174948557) (lf 16174948557)) (node (lf 139104664330421) (lf 135249057988616) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 87421443301523) (lf 954846689523687448) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651826838) (lf 7600959365160463040542) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 88520081440780) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135045111048782010) (lf 135249460641806) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 85837127663781805736280076) (lf 927841584031383587) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523341879) (lf 8855419034664868462636) (lf 8523341879) (lf 8523341879)) (node (lf 6376087639) (lf 1157552657650221078) (lf 6376087639) (lf 6376087639)) (node (lf 3293453) (lf 135249997512726) (lf 3293453) (lf 3293453))) (node (node (lf 1026919682362613892) (lf 7379409277394614468624) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 57729259986953) (lf 9298122883533751631926) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621361844068098120) (lf 17248993398) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3506487) (lf 1125990074983989284) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 40133852274697) (lf 3227975) (lf 137452242026566) (lf 40133852274697)) (node (lf 26940786647049) (lf 9371846788543219826704) (lf 26940786647049) (lf 26940786647049)) (node (lf 1486237360156401674) (lf 8043735281518988918842) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 8389533741) (lf 1157560358258262098) (lf 8389533741) (lf 8389533741))) (node (node (lf 113811198828687) (lf 3473785) (lf 113811198828687) (lf 113811198828687)) (node (lf 7583703081) (lf 7527091322972686172188) (lf 7583703081) (lf 7583703081)) (node (lf 8043744303020015894674) (lf 9298239993616737894484) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140204444672183) (lf 8559982881516640485388) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 84628054252200188107194376) (lf 878300893987373086) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16711622825) (lf 7379508369780556333096) (lf 16711622825) (lf 16711622825)) (node (lf 16711885001) (lf 725162012908371982) (lf 16711885001) (lf 16711885001)) (node (lf 8523800671) (lf 1125984577425457172) (lf 8523800671) (lf 8523800671))) (node (node (lf 86441664234464075638292494) (lf 1117004865827602467) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1564861) (lf 9150512897748741242926) (lf 1564861) (lf 1564861)) (node (lf 761937) (lf 1157562553523453978) (lf 761937) (lf 761937)) (node (lf 3277079) (lf 7305658335394219212826) (lf 3277079) (lf 3277079)))) (node (node (node (lf 756688309946753156) (lf 3277139) (lf 1126008766681661510) (lf 756688309946753156)) (node (lf 128104447402121) (lf 7600770210677578252312) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695823) (lf 9298077857433082495048) (lf 1695823) (lf 1695823)) (node (lf 925801) (lf 78074452492296) (lf 925801) (lf 925801))) (node (node (lf 114908697059465) (lf 3539327) (lf 114908697059465) (lf 114908697059465)) (node (lf 11363716799950966136868) (lf 8043699236229295472668) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1098999269854716114) (lf 9372081016405773746266) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 113643749955258445950943320) (lf 137448349712396) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 50031738724379) (lf 981891932425502760) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004373065261210) (lf 8855355982071061905448) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 122610245066907) (lf 1157562552718147598) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105597) (lf 1098987168514752532) (lf 2105597) (lf 2105597))) (node (node (lf 270367) (lf 981901280086278228) (lf 270367) (lf 270367)) (node (lf 1630403) (lf 8855355988668131672116) (lf 1630403) (lf 1630403)) (node (lf 1777825) (lf 11141390374) (lf 1777825) (lf 1777825)) (node (lf 3359007) (lf 9224263834251578359834) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9887652997286160605194) (lf 3228003) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1523884) (lf 7896107267041817853976) (lf 1523884) (lf 1523884)) (node (lf 5436448841) (lf 8855365009061525962828) (lf 5436448841) (lf 5436448841)) (node (lf 66528305913909) (lf 9002704737087451774984) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1243022086335823893) (lf 981891930814890000) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 93696104730989123407757334) (lf 7600842271570151194654) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441649815) (lf 10805641224) (lf 119311441649815) (lf 119311441649815)) (node (lf 69827377979451) (lf 9076491716680959082510) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 981871590655615122) (lf 981891932828155950) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12685058221) (lf 9372062974519473537064) (lf 12685058221) (lf 12685058221)) (node (lf 8389369885) (lf 141303619682324) (lf 8389369885) (lf 8389369885)) (node (lf 3449251) (lf 9224065673668950442006) (lf 3449251) (lf 3449251))) (node (node (lf 99517413531813) (lf 1144046259834699888) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023060679) (lf 9150485880549023481910) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577798375) (lf 1318986) (lf 16577798375) (lf 16577798375)) (node (lf 3326247) (lf 9224119724561060380708) (lf 3326247) (lf 3326247)))) (node (node (node (lf 918828892453732493) (lf 3260783) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4228243471) (lf 9150296715071022415900) (lf 4228243471) (lf 4228243471)) (node (lf 16174948497) (lf 9372062994310682837068) (lf 16174948497) (lf 16174948497)) (node (lf 9298276040563618382004) (lf 78074720927756) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 118208171548823) (lf 711654505380560924) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825655849) (lf 9298077834343338311710) (lf 3825655849) (lf 3825655849)) (node (lf 9076798001593970114710) (lf 725164211797442572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615709) (lf 1125977980356083726) (lf 8389615709) (lf 8389615709))) (node (node (lf 121508719730843) (lf 1116992771199516707) (lf 121508719730843) (lf 121508719730843)) (node (lf 12819325111) (lf 9372080991117006307372) (lf 12819325111) (lf 12819325111)) (node (lf 8523604055) (lf 1125988427595989014) (lf 8523604055) (lf 8523604055)) (node (lf 3244303) (lf 1098960780235718678) (lf 3244303) (lf 3244303))) (node (node (lf 1324083581899038754) (lf 6715371526736136437776) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 128107668906183) (lf 9150666024534118629430) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789404873) (lf 141300532330566) (lf 132506789404873) (lf 132506789404873)) (node (lf 3350935) (lf 11140677670) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 17314365450) (lf 3506497) (lf 137450094542886) (lf 17314365450)) (node (lf 127005875314855) (lf 7379508356586416799760) (lf 127005875314855) (lf 127005875314855)) (node (lf 1044953874766045382) (lf 8043681238323460374586) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 136905372803273) (lf 1126008769299300422) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 43431850270731) (lf 3277173) (lf 43431850270731) (lf 43431850270731)) (node (lf 12819226791) (lf 8043537106642709839900) (lf 12819226791) (lf 12819226791)) (node (lf 185823237144659) (lf 9298122896727891165262) (lf 185823237144659) (lf 185823237144659)) (node (lf 69827109511255) (lf 891789696731086860) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 118209782210711) (lf 900805692213190684) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825541145) (lf 8043735266125826129950) (lf 3825541145) (lf 3825541145)) (node (lf 5973385241) (lf 88520081883148) (lf 5973385241) (lf 5973385241)) (node (lf 139105067245789) (lf 1107967979624251412) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1302559) (lf 963872580610506787) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 9150404811357684154414) (lf 12819292319) (lf 12819292319)) (node (lf 14967070927) (lf 10805788698) (lf 14967070927) (lf 14967070927)) (node (lf 3440913) (lf 9076743922658138800150) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1188989886728962057) (lf 3539273) (lf 16778215498) (lf 1188989886728962057)) (node (lf 89464347826477860678582308) (lf 9371873810140984098832) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 5167996941) (lf 9371909862027747311674) (lf 5167996941) (lf 5167996941)) (node (lf 200118633070636) (lf 1157562558757945448) (lf 200118633070636) (lf 200118633070636))) (node (node (lf 113261375897743) (lf 3244411) (lf 113261375897743) (lf 113261375897743)) (node (lf 16174686383) (lf 7527109337371195686940) (lf 16174686383) (lf 16174686383)) (node (lf 5973385299) (lf 9298140915524447191126) (lf 5973385299) (lf 5973385299)) (node (lf 140204310323383) (lf 747674508923813900) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 828750302635278472) (lf 981871586225446942) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1414197357364871227) (lf 9150404808059149271080) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 67626206978123) (lf 10805690382) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153061709118619870) (lf 1098969576328445972) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 105014032031895) (lf 963883575726948387) (lf 105014032031895) (lf 105014032031895)) (node (lf 1548473) (lf 9371909855430677545006) (lf 1548473) (lf 1548473)) (node (lf 1827037) (lf 11006910500) (lf 1827037) (lf 1827037)) (node (lf 3473689) (lf 9224119719063502241818) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1006739467) (lf 3391835) (lf 1126027458379579466) (lf 1006739467)) (node (lf 128104984289417) (lf 7379472332187444281368) (lf 128104984289417) (lf 128104984289417)) (node (lf 5302214671) (lf 9371873840927309676616) (lf 5302214671) (lf 5302214671)) (node (lf 1153054011328954544) (lf 1044909887320129544) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 7674638256168252850316) (lf 711647908310794256) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134153036562613) (lf 9150566931048665137180) (lf 134153036562613) (lf 134153036562613)) (node (lf 134155184308437) (lf 10805583892) (lf 134155184308437) (lf 134155184308437)) (node (lf 136905775554777) (lf 693632409685622798) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10404369013426366930954) (lf 918828887084204067) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 8389107771) (lf 8855364989270316662824) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956933029675162) (lf 141298250317844) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195139) (lf 137447141359636) (lf 3195139) (lf 3195139))) (node (node (lf 1319069) (lf 1117010363385823267) (lf 1319069) (lf 1319069)) (node (lf 21743960136) (lf 9150539922645040398388) (lf 21743960136) (lf 21743960136)) (node (lf 1892581) (lf 1157540564095877158) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 8560235090792355086362) (lf 3178789) (lf 3178789)))) (node (node (node (lf 95117487743109) (lf 3211625) (lf 95117487743109) (lf 95117487743109)) (node (lf 4094009381) (lf 9372080980121890029592) (lf 4094009381) (lf 4094009381)) (node (lf 7583965201) (lf 9298113888429124780108) (lf 7583965201) (lf 7583965201)) (node (lf 139104664576213) (lf 91268592222216) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 30238650343447) (lf 774702701744513048) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505322663) (lf 7600878300367170224158) (lf 135802505322663) (lf 135802505322663)) (node (lf 118211661586583) (lf 1157540562082611208) (lf 118211661586583) (lf 118211661586583)) (node (lf 1702429936633724986) (lf 9224110705267177717774) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 15944730714125) (lf 954870335466537012) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091037) (lf 7600977387255553949740) (lf 16980091037) (lf 16980091037)) (node (lf 14832804045) (lf 747686058896179222) (lf 14832804045) (lf 14832804045)) (node (lf 3178761) (lf 91269531746326) (lf 3178761) (lf 3178761))) (node (node (lf 125905424130181) (lf 7379382255796850196496) (lf 125905424130181) (lf 125905424130181)) (node (lf 1035945575462789314) (lf 8043708257722201391158) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15503777959) (lf 14093918290) (lf 15503777959) (lf 15503777959)) (node (lf 3391789) (lf 134151425392676) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 13020315780) (lf 3195205) (lf 8560235097389424853030) (lf 13020315780)) (node (lf 126455515512999) (lf 7527172381168909221904) (lf 126455515512999) (lf 126455515512999)) (node (lf 8560262142083443769480) (lf 8855355991966666555450) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150666052579048063176) (lf 141302814277706) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 25840603750411) (lf 3252619) (lf 25840603750411) (lf 25840603750411)) (node (lf 855780697969049742) (lf 7379481341585722294300) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 118211795902611) (lf 9298140911126400680014) (lf 118211795902611) (lf 118211795902611)) (node (lf 1684415537923154006) (lf 1107962482066096140) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 963870386419859607) (lf 963856087935901724) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12416639145) (lf 9298140884738121613342) (lf 12416639145) (lf 12416639145)) (node (lf 14564384981) (lf 1044923633632083980) (lf 14564384981) (lf 14564384981)) (node (lf 1153060609606779068) (lf 10334978068) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 34636696870927) (lf 1080973869248479267) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325151) (lf 8043699246124900122670) (lf 17114325151) (lf 17114325151)) (node (lf 17114587351) (lf 88521021407258) (lf 17114587351) (lf 17114587351)) (node (lf 3178773) (lf 738675006250450970) (lf 3178773) (lf 3178773)))) (node (node (node (lf 92919001325701) (lf 3260747) (lf 137453047332946) (lf 92919001325701)) (node (lf 101716168335525) (lf 6862891440528599253016) (lf 101716168335525) (lf 101716168335525)) (node (lf 761933) (lf 9371927876426256826426) (lf 761933) (lf 761933)) (node (lf 7583948847) (lf 1157562559697469558) (lf 7583948847) (lf 7583948847))) (node (node (lf 44531361898509) (lf 3416479) (lf 44531361898509) (lf 44531361898509)) (node (lf 11879653521) (lf 8855274910680699322396) (lf 11879653521) (lf 11879653521)) (node (lf 64327135158293) (lf 9372026971011221946454) (lf 64327135158293) (lf 64327135158293)) (node (lf 9372063017957968363702) (lf 9224119711366920847372) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 972878685320454280) (lf 1134993975837745182) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685107355) (lf 8043618178033072422952) (lf 12685107355) (lf 12685107355)) (node (lf 67626072694811) (lf 141296774234126) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153061708849987774) (lf 14093533204) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 105014031999119) (lf 1117005965339246627) (lf 105014031999119) (lf 105014031999119)) (node (lf 1515697) (lf 9372026949020989390894) (lf 1515697) (lf 1515697)) (node (lf 1826977) (lf 945846092506480676) (lf 1826977) (lf 1826977)) (node (lf 3277083) (lf 127553684439066) (lf 3277083) (lf 3277083)))) (node (node (node (lf 5033287691) (lf 3440993) (lf 5033287691) (lf 5033287691)) (node (lf 8560081976655523119240) (lf 7379517368183718068248) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 122059751022790) (lf 8855419050058031251528) (lf 122059751022790) (lf 122059751022790)) (node (lf 16443662547) (lf 82472499068936) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161207443) (lf 810727101253836816) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 9372026939125384740892) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 1157502079175065608) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641107641) (lf 6051225688587089690638) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 102814874558611) (lf 981891932693938220) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094009373) (lf 8855401018067335692328) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 2105364) (lf 1810525) (lf 1810525)) (node (lf 3260675) (lf 1126027458379579412) (lf 3260675) (lf 3260675))) (node (node (lf 319523) (lf 1080983770423492698) (lf 319523) (lf 319523)) (node (lf 1468220762757857351) (lf 9372026952319524274228) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1892547) (lf 1157559255793827878) (lf 1892547) (lf 1892547)) (node (lf 3309861) (lf 9003056027753991962650) (lf 3309861) (lf 3309861)))) (node (node (node (lf 95118293049477) (lf 3195245) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879686285) (lf 6862900449926877265948) (lf 11879686285) (lf 11879686285)) (node (lf 16174948559) (lf 8855419052257054507084) (lf 16174948559) (lf 16174948559)) (node (lf 136905641074869) (lf 115457848393736) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1252047977422454807) (lf 900803493189935128) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1107989974287311014) (lf 9150422816960100646942) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804653068439) (lf 1125988426656464904) (lf 135804653068439) (lf 135804653068439)) (node (lf 1144052860663513306) (lf 115458251046926) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 51129237069837) (lf 1080962874132037667) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341883) (lf 9371864818334892130348) (lf 8523341883) (lf 8523341883)) (node (lf 14832738461) (lf 141297311105046) (lf 14832738461) (lf 14832738461)) (node (lf 3326217) (lf 115458787917846) (lf 3326217) (lf 3326217))) (node (node (lf 810742502202318980) (lf 7379400270195359711248) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5973286983) (lf 9371900852629469298742) (lf 5973286983) (lf 5973286983)) (node (lf 66528037642281) (lf 16375881844) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359031) (lf 7748524313849688014884) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 90169349832837) (lf 3342661) (lf 127556637229126) (lf 90169349832837)) (node (lf 22542605918217) (lf 8043681215233716191248) (lf 22542605918217) (lf 22542605918217)) (node (lf 50033081278475) (lf 9150512904345811009594) (lf 50033081278475) (lf 50033081278475)) (node (lf 9150666052579047833768) (lf 141304022384714) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 96217938927759) (lf 3408249) (lf 96217938927759) (lf 96217938927759)) (node (lf 3288702993) (lf 9371756723147742019612) (lf 3288702993) (lf 3288702993)) (node (lf 120410953375891) (lf 9372062995410194464846) (lf 120410953375891) (lf 120410953375891)) (node (lf 140204444672243) (lf 6125012663782550487052) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 31337759301641) (lf 1134992876326117404) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416622745) (lf 9372080983420424912926) (lf 12416622745) (lf 12416622745)) (node (lf 14564368585) (lf 1157562552583929868) (lf 14564368585) (lf 14564368585)) (node (lf 69827243728959) (lf 1044919782924828692) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 52228882882575) (lf 954875284275494988) (lf 52228882882575) (lf 52228882882575)) (node (lf 516145) (lf 7896134300734210031662) (lf 516145) (lf 516145)) (node (lf 17114587295) (lf 1157552657918656538) (lf 17114587295) (lf 17114587295)) (node (lf 3162391) (lf 9076536759274302636058) (lf 3162391) (lf 3162391)))) (node (node (node (lf 110511187435657) (lf 3162451) (lf 135256305746036) (lf 110511187435657)) (node (lf 128104984289447) (lf 6862900447727854010392) (lf 128104984289447) (lf 128104984289447)) (node (lf 120960239378572) (lf 9372080998813587701818) (lf 120960239378572) (lf 120960239378572)) (node (lf 201218144714798) (lf 76974940848136) (lf 201218144714798) (lf 201218144714798))) (node (node (lf 82209907429036952849055752) (lf 3359103) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1482805) (lf 8043681221830785957916) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 9298239996915272777818) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372058511608756486326) (lf 127552744914956) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 50029859676187) (lf 927833887449874467) (lf 50029859676187) (lf 50029859676187)) (node (lf 16845889723) (lf 7896107275837910876200) (lf 16845889723) (lf 16845889723)) (node (lf 121510733439131) (lf 1098966829294845966) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056889) (lf 16778215444) (lf 1056889) (lf 1056889))) (node (node (lf 8191210140627843104910) (lf 1144027568137027662) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105521) (lf 9371765743541136310324) (lf 2105521) (lf 2105521)) (node (lf 1810593) (lf 1157560355171254308) (lf 1810593) (lf 1810593)) (node (lf 3440925) (lf 7748524308352129875994) (lf 3440925) (lf 3440925)))) (node (node (node (lf 42333143965709) (lf 3539297) (lf 42333143965709) (lf 42333143965709)) (node (lf 12550791341) (lf 8043618169236979400728) (lf 12550791341) (lf 12550791341)) (node (lf 999913480378695822) (lf 9372062992111659581512) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 2007157) (lf 7305604282303086018568) (lf 2007157) (lf 2007157))) (node (node (lf 46731190542357) (lf 927820693310300176) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424633159703) (lf 6862963501421172195358) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748167) (lf 725162012505718792) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854496202495295672) (lf 7748326143371455447054) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 120409073901723) (lf 918829986595848227) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107373) (lf 9371927866530652176424) (lf 12685107373) (lf 12685107373)) (node (lf 8389369941) (lf 141301337702420) (lf 8389369941) (lf 8389369941)) (node (lf 3326211) (lf 84672461881366) (lf 3326211) (lf 3326211))) (node (node (lf 1315075283132653602) (lf 1135039055815114787) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 179226167328839) (lf 9297996782744185028662) (lf 179226167328839) (lf 179226167328839)) (node (lf 15638241445) (lf 13288874054) (lf 15638241445) (lf 15638241445)) (node (lf 3227943) (lf 91270471270436) (lf 3227943) (lf 3227943)))) (node (node (node (lf 774704907479523460) (lf 3162479) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 846773498580074636) (lf 7895918118056491204636) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027432081) (lf 9298239989218691383372) (lf 14027432081) (lf 14027432081)) (node (lf 134705544077493) (lf 137448081276936) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 100615582834835) (lf 954870333587488792) (lf 100615582834835) (lf 100615582834835)) (node (lf 1107989974220062870) (lf 8043681222930297585694) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798002144061571222) (lf 141296639574028) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1144052310303523002) (lf 137448483930126) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 85837127663781805736230924) (lf 963870381587218467) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228243487) (lf 9298140892434703007788) (lf 4228243487) (lf 4228243487)) (node (lf 8523604059) (lf 1098966829831716886) (lf 8523604059) (lf 8523604059)) (node (lf 3326221) (lf 137449020801046) (lf 3326221) (lf 3326221))) (node (node (lf 1026919682631049348) (lf 7526983229984559317008) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 7047028745) (lf 9371909859828724056118) (lf 7047028745) (lf 7047028745)) (node (lf 1621361844068098088) (lf 16778535034) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3359035) (lf 9224317882944665042980) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 40134926016521) (lf 3260743) (lf 14093533258) (lf 40134926016521)) (node (lf 57727649128485) (lf 9298077826646756917264) (lf 57727649128485) (lf 57727649128485)) (node (lf 1486237360290619402) (lf 8855392020763685584954) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 7583932461) (lf 1157562557281550418) (lf 7583932461) (lf 7583932461))) (node (node (lf 95668115996815) (lf 3506553) (lf 95668115996815) (lf 95668115996815)) (node (lf 7583703057) (lf 8043600157037493141532) (lf 7583703057) (lf 7583703057)) (node (lf 8929188018558074372242) (lf 9372026969911710318676) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905775308983) (lf 9002704739286475030540) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 101715094462601) (lf 819741997224189982) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711622809) (lf 7379517376979811090472) (lf 16711622809) (lf 16711622809)) (node (lf 14564270233) (lf 725164211931660302) (lf 14564270233) (lf 14564270233)) (node (lf 8523800639) (lf 11006148628) (lf 8523800639) (lf 8523800639))) (node (node (lf 86441664369572614550798358) (lf 1135019264605519907) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564857) (lf 9298086850338686091310) (lf 1564857) (lf 1564857)) (node (lf 729169) (lf 747687708901818404) (lf 729169) (lf 729169)) (node (lf 3293463) (lf 747682205505208346) (lf 3293463) (lf 3293463)))) (node (node (node (lf 900803498022609028) (lf 3293523) (lf 9002956972751445442630) (lf 900803498022609028)) (node (lf 128104984289445) (lf 8043492068447412797464) (lf 128104984289445) (lf 128104984289445)) (node (lf 5436465227) (lf 9371864833728054919240) (lf 5436465227) (lf 5436465227)) (node (lf 925777) (lf 693629111150739464) (lf 925777) (lf 925777))) (node (node (lf 97316510998665) (lf 107212987195422) (lf 97316510998665) (lf 97316510998665)) (node (lf 93091568025198314593222676) (lf 8855355975473992138780) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 120960776315090) (lf 9298276037806919712880) (lf 120960776315090) (lf 120960776315090)) (node (lf 113643749955258445950812216) (lf 891789696999931916) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 50031738740763) (lf 1080956277062172707) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548349) (lf 9298077839840896450600) (lf 1548349) (lf 1548349)) (node (lf 138003676356763) (lf 88520752545812) (lf 138003676356763) (lf 138003676356763)) (node (lf 2105593) (lf 1107994367903711252) (lf 2105593) (lf 2105593))) (node (node (lf 270365) (lf 1080980466318344227) (lf 270365) (lf 270365)) (node (lf 1728707) (lf 9371864822732938641460) (lf 1728707) (lf 1728707)) (node (lf 2105553) (lf 17248337958) (lf 2105553) (lf 2105553)) (node (lf 3408159) (lf 945840589646675994) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9887797112474236461066) (lf 3260771) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1523886) (lf 9298059816646293913624) (lf 1523886) (lf 1523886)) (node (lf 7583965261) (lf 9150512914241415659596) (lf 7583965261) (lf 7583965261)) (node (lf 68727329169461) (lf 9076491713382424199176) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1243039678521868309) (lf 1080943082922598416) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 101717107859607) (lf 8043564129339985739806) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415255) (lf 17248092168) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727731871803) (lf 9224065669270903930894) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 981886983952629915) (lf 1080959575597105187) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685058205) (lf 9372080988917983051816) (lf 12685058205) (lf 12685058205)) (node (lf 14832853205) (lf 141303753916436) (lf 14832853205) (lf 14832853205)) (node (lf 3482023) (lf 90170020102166) (lf 3482023) (lf 3482023))) (node (node (lf 95119098552453) (lf 1144050653250650147) (lf 95119098552453) (lf 95119098552453)) (node (lf 127008023109831) (lf 9371846809433940754486) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257863) (lf 1056842) (lf 15638257863) (lf 15638257863)) (node (lf 3375401) (lf 108862657576996) (lf 3375401) (lf 3375401)))) (node (node (node (lf 918828892453707908) (lf 3285391) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11142112670088899641358) (lf 9297870667660967264284) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 8855378520966094717072) (lf 9372081008709192351820) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9150688575524852891828) (lf 639588117866725388) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 118209782161559) (lf 878288799225069596) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825655833) (lf 7896134291938117009438) (lf 3825655833) (lf 3825655833)) (node (lf 5973401673) (lf 1157509776025010188) (lf 5973401673) (lf 5973401673)) (node (lf 8389615677) (lf 10066509844) (lf 8389615677) (lf 8389615677))) (node (node (lf 846764701413228684) (lf 1135007169977434147) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12819325103) (lf 7379508373079091216430) (lf 12819325103) (lf 12819325103)) (node (lf 6376054815) (lf 1157562553255018518) (lf 6376054815) (lf 6376054815)) (node (lf 3260687) (lf 1107967979624677398) (lf 3260687) (lf 3260687))) (node (node (lf 1324087979945549858) (lf 7379454313390888255504) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 119310502125705) (lf 9298239977124063477814) (lf 119310502125705) (lf 119310502125705)) (node (lf 136905372803301) (lf 1157540566243360838) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375425) (lf 115459861659686) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 1204357) (lf 3522881) (lf 945847186716442662) (lf 1204357)) (node (lf 127005875364007) (lf 7379517363785671557136) (lf 127005875364007) (lf 127005875364007)) (node (lf 972891882211819656) (lf 8855337977568157040698) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 136905372803241) (lf 1157562556476244038) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 25840603766799) (lf 3309941) (lf 25840603766799) (lf 25840603766799)) (node (lf 11745419407) (lf 6862963500321660567580) (lf 11745419407) (lf 11745419407)) (node (lf 185823505580115) (lf 9371909873022863589454) (lf 185823505580115) (lf 185823505580115)) (node (lf 69827109511223) (lf 76970780164108) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 819742003801809042) (lf 918820090991108124) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8120639529) (lf 8043744273325080887326) (lf 8120639529) (lf 8120639529)) (node (lf 8120901705) (lf 141296640016396) (lf 8120901705) (lf 8120901705)) (node (lf 139105067245757) (lf 1125982378402168852) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 17044242358287) (lf 981891933633462330) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325175) (lf 8043618181331607306286) (lf 17114325175) (lf 17114325175)) (node (lf 17114587355) (lf 17248239642) (lf 17114587355) (lf 17114587355)) (node (lf 3457297) (lf 9224480004834669281302) (lf 3457297) (lf 3457297)))) (node (node (node (lf 84122371432581) (lf 3162443) (lf 127557442535506) (lf 84122371432581)) (node (lf 89464347826477860678582280) (lf 9372026932528314974224) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5167996941) (lf 8855419042361449857082) (lf 5167996941) (lf 5167996941)) (node (lf 200119438377004) (lf 1157560360539963508) (lf 200119438377004) (lf 200119438377004))) (node (node (lf 1187857) (lf 3277179) (lf 1187857) (lf 1187857)) (node (lf 11879686313) (lf 7822257242551085383708) (lf 11879686313) (lf 11879686313)) (node (lf 6241820755) (lf 9371927891819419615318) (lf 6241820755) (lf 6241820755)) (node (lf 140204310192311) (lf 7748380185467472363532) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 972865490711134344) (lf 981891931754414110) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 11585104751533025091610) (lf 9371765736944066543656) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 67626341195859) (lf 17248141326) (lf 67626341195859) (lf 67626341195859)) (node (lf 1153061709118619838) (lf 1125991174495322132) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 122606218076311) (lf 981897974504865827) (lf 122606218076311) (lf 122606218076311)) (node (lf 1548465) (lf 8855419035764380090414) (lf 1548465) (lf 1548465)) (node (lf 1827033) (lf 17248321572) (lf 1827033) (lf 1827033)) (node (lf 3490073) (lf 108861986488346) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1812045835) (lf 3318163) (lf 1108019656671526986) (lf 1812045835)) (node (lf 128105521160329) (lf 7379481339386699038744) (lf 128105521160329) (lf 128105521160329)) (node (lf 5302181903) (lf 8855401035659521736776) (lf 5302181903) (lf 5302181903)) (node (lf 138005287182579) (lf 1107960283042840584) (lf 138005287182579) (lf 138005287182579))) (node (node (lf 7674638256168252850312) (lf 756683904920084496) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 134152768102564) (lf 9298140883638609985564) (lf 134152768102564) (lf 134152768102564)) (node (lf 1761367) (lf 141300532297761) (lf 1761367) (lf 1761367)) (node (lf 136905775456441) (lf 9529622542) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10404369013426501148682) (lf 927836086473162787) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4094074925) (lf 9150512894450206359592) (lf 4094074925) (lf 4094074925)) (node (lf 1126021967399051418) (lf 91270269943828) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3219847) (lf 1044950569250865172) (lf 3219847) (lf 3219847))) (node (node (lf 1319065) (lf 1135024762163740707) (lf 1319065) (lf 1319065)) (node (lf 21743960140) (lf 9298113875234985246772) (lf 21743960140) (lf 21743960140)) (node (lf 1990885) (lf 1044926383820439590) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 9002956948562189631514) (lf 3195173) (lf 3195173)))) (node (node (node (lf 95118293082253) (lf 3309929) (lf 95118293082253) (lf 95118293082253)) (node (lf 3020201997) (lf 6346391615862070296604) (lf 3020201997) (lf 3020201997)) (node (lf 101553901283135817486237712) (lf 9371900864724097204300) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 139104933028069) (lf 7748380183268449107976) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 47830836387863) (lf 783709901133471768) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802505322647) (lf 8043600158137004769310) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116164759) (lf 1157552656710696968) (lf 135804116164759) (lf 135804116164759)) (node (lf 139105067032763) (lf 91268994875406) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 33537051025429) (lf 963869282075574307) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228341815) (lf 8043699245025388494892) (lf 4228341815) (lf 4228341815)) (node (lf 16980353237) (lf 10805755926) (lf 16980353237) (lf 16980353237)) (node (lf 3211529) (lf 7748380190965030502422) (lf 3211529) (lf 3211529))) (node (node (lf 99517413499013) (lf 7526956208386795044880) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575865442498) (lf 8855364996966898057270) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1108013067185733798) (lf 17248698450) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3440943) (lf 135250937036836) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 9463472261) (lf 3227973) (lf 9224317884044176670758) (lf 9463472261)) (node (lf 126456052383911) (lf 7600959357463881646096) (lf 126456052383911) (lf 126456052383911)) (node (lf 1044953874766045320) (lf 9298077849736501100602) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 9150666052579048063144) (lf 141303619682378) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 43433863667727) (lf 3277175) (lf 43433863667727) (lf 43433863667727)) (node (lf 1450033) (lf 6862999529118679597084) (lf 1450033) (lf 1450033)) (node (lf 133605361361107) (lf 9371927887421373104206) (lf 133605361361107) (lf 133605361361107)) (node (lf 1684415537923153974) (lf 1125976880844013580) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 963870386419851410) (lf 981891931620196380) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12416639129) (lf 9371927861033094037534) (lf 12416639129) (lf 12416639129)) (node (lf 14564384969) (lf 1157552656979132428) (lf 14564384969) (lf 14564384969)) (node (lf 1153060609204125884) (lf 891797393312530452) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 52228882915343) (lf 1117002666804314147) (lf 52228882915343) (lf 52228882915343)) (node (lf 9371806279240076607646) (lf 9150503890549486485550) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14967038111) (lf 141297579540506) (lf 14967038111) (lf 14967038111)) (node (lf 3277077) (lf 7748371185964799000602) (lf 3277077) (lf 3277077)))) (node (node (node (lf 110511187370117) (lf 3293515) (lf 134155988795496) (lf 110511187370117)) (node (lf 92919941079177) (lf 7379400274593406222360) (lf 92919941079177) (lf 92919941079177)) (node (lf 630797) (lf 9150666026733141884986) (lf 630797) (lf 630797)) (node (lf 8523472943) (lf 5239505895649074839560) (lf 8523472943) (lf 8523472943))) (node (node (lf 26939175854089) (lf 3441021) (lf 26939175854089) (lf 26939175854089)) (node (lf 16174686377) (lf 9150422815860589019164) (lf 16174686377) (lf 16174686377)) (node (lf 5973385237) (lf 9372062999808240975958) (lf 5973385237) (lf 5973385237)) (node (lf 9372063017957968232630) (lf 108861046964236) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1269787) (lf 1144001175226703902) (lf 1269787) (lf 1269787)) (node (lf 16845873339) (lf 8855274917277769089064) (lf 16845873339) (lf 16845873339)) (node (lf 67626072629275) (lf 945844441963970574) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105473) (lf 15570108436) (lf 2105473) (lf 2105473))) (node (node (lf 122606218043535) (lf 1135020364117164067) (lf 122606218043535) (lf 122606218043535)) (node (lf 1515681) (lf 9372062977818008420398) (lf 1515681) (lf 1515681)) (node (lf 1810649) (lf 1044925284308811812) (lf 1810649) (lf 1810649)) (node (lf 3326235) (lf 134150754304026) (lf 3326235) (lf 3326235)))) (node (node (node (lf 5033385995) (lf 3473761) (lf 5033385995) (lf 5033385995)) (node (lf 8560118005452542083208) (lf 7527091320773662916632) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 999913480378695822) (lf 9150566955237920948296) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16846348531) (lf 6051225685288554807304) (lf 16846348531) (lf 16846348531))) (node (node (lf 14161240211) (lf 819734300642795536) (lf 14161240211) (lf 14161240211)) (node (lf 65424767508519) (lf 9372080982320913285148) (lf 65424767508519) (lf 65424767508519)) (node (lf 65427317907479) (lf 725157614459142152) (lf 65427317907479) (lf 65427317907479)) (node (lf 9445854497302812360888) (lf 84671925010446) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 120407060603027) (lf 1080958476085461027) (lf 120407060603027) (lf 120407060603027)) (node (lf 8389107757) (lf 9150548923247225389096) (lf 8389107757) (lf 8389107757)) (node (lf 6241869909) (lf 10805133332) (lf 6241869909) (lf 6241869909)) (node (lf 3285391) (lf 1126034055449444372) (lf 3285391) (lf 3285391))) (node (node (lf 1351717) (lf 1144034160575987747) (lf 1351717) (lf 1351717)) (node (lf 1468220762757857351) (lf 9372080995515052818484) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1990851) (lf 1157560355305472038) (lf 1990851) (lf 1990851)) (node (lf 3326245) (lf 9076843004048964386842) (lf 3326245) (lf 3326245)))) (node (node (node (lf 112710479093893) (lf 3244397) (lf 112710479093893) (lf 112710479093893)) (node (lf 12684992677) (lf 7379409283991684235292) (lf 12684992677) (lf 12684992677)) (node (lf 14027448465) (lf 9298140910026889052236) (lf 14027448465) (lf 14027448465)) (node (lf 139104664461525) (lf 127552476479496) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1252047979033067543) (lf 918817891967852568) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1107989974287310998) (lf 9297996769550045495326) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804116066455) (lf 1157562552315494408) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144052860663513274) (lf 127552879132686) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 85837127537679366701088780) (lf 1135006070465789987) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4228309039) (lf 7896134299634698403884) (lf 4228309039) (lf 4228309039)) (node (lf 16980353181) (lf 1157540563022135318) (lf 16980353181) (lf 16980353181)) (node (lf 3178765) (lf 127553416003606) (lf 3178765) (lf 3178765))) (node (node (lf 1026919682631073957) (lf 8043483056850111528976) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 7047028807) (lf 8855401025763917086774) (lf 7047028807) (lf 7047028807)) (node (lf 62129453998121) (lf 17248977012) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424567) (lf 945846087204814884) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1122313) (lf 3162439) (lf 134153707094086) (lf 1122313)) (node (lf 57727112241189) (lf 9150485859658302554128) (lf 57727112241189) (lf 57727112241189)) (node (lf 1486237360290627659) (lf 9298086856935755857978) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 9150666052578913616040) (lf 1157552661676752978) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 113810124972175) (lf 3424633) (lf 113810124972175) (lf 113810124972175)) (node (lf 7583703085) (lf 6863008536317934354460) (lf 7583703085) (lf 7583703085)) (node (lf 133605092909203) (lf 9372081009808703979598) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905775538391) (lf 84671790792716) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 84628054252200188107210772) (lf 1144000075715076124) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16711622837) (lf 7600842277067709333544) (lf 16711622837) (lf 16711622837)) (node (lf 16711885013) (lf 88520215658510) (lf 16711885013) (lf 16711885013)) (node (lf 8523833439) (lf 1098962979258581012) (lf 8523833439) (lf 8523833439))) (node (node (lf 52231030431767) (lf 981896874993221667) (lf 52231030431767) (lf 52231030431767)) (node (lf 499769) (lf 8043708253324154880046) (lf 499769) (lf 499769)) (node (lf 778329) (lf 1157559254988521498) (lf 778329) (lf 778329)) (node (lf 3211543) (lf 9224110711864247484442) (lf 3211543) (lf 3211543)))) (node (node (node (lf 110512261177481) (lf 3195219) (lf 137455463252086) (lf 110512261177481)) (node (lf 101716168335497) (lf 7379409281792660979736) (lf 101716168335497) (lf 101716168335497)) (node (lf 14765629580) (lf 8855355999663247949896) (lf 14765629580) (lf 14765629580)) (node (lf 201219084238894) (lf 630578719588712456) (lf 201219084238894) (lf 201219084238894))) (node (node (lf 79724190736521) (lf 3383707) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987297813) (lf 7822338307344378200092) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771155) (lf 9372026973210245202010) (lf 134704738771155) (lf 134704738771155)) (node (lf 2039929) (lf 134149814779916) (lf 2039929) (lf 2039929))) (node (node (lf 32437539397643) (lf 954855485616750627) (lf 32437539397643) (lf 32437539397643)) (node (lf 138001528610971) (lf 8043681228427855724584) (lf 138001528610971) (lf 138001528610971)) (node (lf 138003542139035) (lf 1157559254183215118) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056881) (lf 945864778902454292) (lf 1056881) (lf 1056881))) (node (node (lf 8191210140627843072142) (lf 963886881576763476) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2105505) (lf 8043618184630142189620) (lf 2105505) (lf 2105505)) (node (lf 1777873) (lf 1125990077601628196) (lf 1777873) (lf 1777873)) (node (lf 3473693) (lf 8560181047596826542106) (lf 3473693) (lf 3473693)))) (node (node (node (lf 42334217707533) (lf 3162467) (lf 42334217707533) (lf 42334217707533)) (node (lf 12483674284) (lf 7527172385566955733016) (lf 12483674284) (lf 12483674284)) (node (lf 122059683840142) (lf 9372081006510169096264) (lf 122059683840142) (lf 122059683840142)) (node (lf 68727597867093) (lf 7748326140072920563720) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46732801155093) (lf 954842291477176336) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437260579666835849238) (lf 8043555122140730982430) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 119311441748119) (lf 725164211529007112) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056315) (lf 8559982882616152113166) (lf 2056315) (lf 2056315))) (node (node (lf 120409073868947) (lf 927837185984806947) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685107357) (lf 9298239969427482083368) (lf 12685107357) (lf 12685107357)) (node (lf 6241820701) (lf 127554154201108) (lf 6241820701) (lf 6241820701)) (node (lf 3350935) (lf 693636810953408534) (lf 3350935) (lf 3350935))) (node (node (lf 1315079681179164706) (lf 1135039060579942512) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 118211393167559) (lf 9371783759039157452854) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443547813) (lf 17248600134) (lf 16443547813) (lf 16443547813)) (node (lf 3260711) (lf 7305658340891777351716) (lf 3260711) (lf 3260711)))) (node (node (node (lf 918820095555379332) (lf 3211631) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1433647) (lf 8043492070646436053020) (lf 1433647) (lf 1433647)) (node (lf 16174948553) (lf 9372026965513663807564) (lf 16174948553) (lf 16174948553)) (node (lf 9298276040563618513108) (lf 5682236762817187397644) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 118207768879251) (lf 1080947480969109528) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515577) (lf 8043699237328807100446) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 725162012774154252) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072701) (lf 945833992576909326) (lf 2072701) (lf 2072701))) (node (node (lf 103914386186381) (lf 963877534855512118) (lf 103914386186381) (lf 103914386186381)) (node (lf 8523341871) (lf 9150666019036560490540) (lf 8523341871) (lf 8523341871)) (node (lf 6376087583) (lf 1157559254720086038) (lf 6376087583) (lf 6376087583)) (node (lf 3162383) (lf 945838390623420438) (lf 3162383) (lf 3162383))) (node (node (lf 1368103) (lf 7895918111459421437968) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877768) (lf 9298140897932261146678) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1621357445551554600) (lf 17249026170) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3391803) (lf 9224416962136467374116) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 40134926082057) (lf 3293511) (lf 15570108490) (lf 40134926082057)) (node (lf 57727112224777) (lf 9371864802941729341456) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 8043744288718243676218) (lf 1679437) (lf 1679437)) (node (lf 8389238829) (lf 1157559260223012968) (lf 8389238829) (lf 8389238829))) (node (node (lf 113260302041231) (lf 3539321) (lf 113260302041231) (lf 113260302041231)) (node (lf 11879702701) (lf 8855256896282189807644) (lf 11879702701) (lf 11879702701)) (node (lf 8929206032956583854226) (lf 9372081013107238862932) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 140204310421719) (lf 9224065668171392303116) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 119307280507017) (lf 918821190502735902) (lf 119307280507017) (lf 119307280507017)) (node (lf 9150418326558640242840) (lf 7527091329569755938856) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16711884953) (lf 1157509776159227918) (lf 16711884953) (lf 16711884953)) (node (lf 115457138711704186634616894) (lf 1125990074983677972) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 86441664369572614550798350) (lf 1144026463994478627) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564849) (lf 9371873826633658515502) (lf 1564849) (lf 1564849)) (node (lf 1056857) (lf 1157516374705487908) (lf 1056857) (lf 1056857)) (node (lf 3326231) (lf 7748380193164053757978) (lf 3326231) (lf 3326231)))) (node (node (node (lf 900812294115631236) (lf 3342675) (lf 1044950569250865226) (lf 900812294115631236)) (node (lf 101716168319113) (lf 6715371531134182948888) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302214727) (lf 8855365006862502707272) (lf 5302214727) (lf 5302214727)) (node (lf 925745) (lf 9126969352) (lf 925745) (lf 925745))) (node (node (lf 114908697043081) (lf 113262784528419) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702591025317) (lf 9371864809538799108124) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269854716114) (lf 9372063014101892137072) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 113643749955258445145505848) (lf 945832893065281548) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 50031738707979) (lf 1116985074618007587) (lf 50031738707979) (lf 50031738707979)) (node (lf 4094124085) (lf 9371864816135868874792) (lf 4094124085) (lf 4094124085)) (node (lf 138003407855771) (lf 141297310679060) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105585) (lf 1126008766681628692) (lf 2105585) (lf 2105585))) (node (node (lf 270361) (lf 1080980471888609364) (lf 270361) (lf 270361)) (node (lf 5704884297) (lf 8855364995867386429492) (lf 5704884297) (lf 5704884297)) (node (lf 1712289) (lf 1157533967026012198) (lf 1712289) (lf 1712289)) (node (lf 3440927) (lf 1098962979258974234) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9887797121270329483274) (lf 3309923) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1417261) (lf 9371864807339775852568) (lf 1417261) (lf 1417261)) (node (lf 5436448785) (lf 9298086866831360507980) (lf 5436448785) (lf 5436448785)) (node (lf 1675407239156768820) (lf 9224065665972369047560) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1243039680132481045) (lf 1116971880478433296) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 135802102669479) (lf 6862999530218191224862) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976631495) (lf 1157533965012746248) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827243499579) (lf 90169483231246) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 981886983818403986) (lf 1144009971319816227) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16980091061) (lf 7822230229749414133804) (lf 16980091061) (lf 16980091061)) (node (lf 14832853197) (lf 141304022384660) (lf 14832853197) (lf 14832853197)) (node (lf 3514795) (lf 738672807227195414) (lf 3514795) (lf 3514795))) (node (node (lf 125905692598437) (lf 1144052852273938467) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486466157489772093634) (lf 9150503894947532996662) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638257831) (lf 2105418) (lf 15638257831) (lf 15638257831)) (node (lf 3424553) (lf 11006459940) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1171471) (lf 3309935) (lf 1171471) (lf 1171471)) (node (lf 11879702695) (lf 9371657643955939688476) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 8043744299713359953998) (lf 1728595) (lf 1728595)) (node (lf 9298262528114529304756) (lf 8559928838321111941132) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 100615985488019) (lf 774704900767768604) (lf 100615985488019) (lf 100615985488019)) (node (lf 8120639543) (lf 8855364983772758523934) (lf 8120639543) (lf 8120639543)) (node (lf 8120901719) (lf 747686058225090572) (lf 8120901719) (lf 8120901719)) (node (lf 8389566557) (lf 82468338319380) (lf 8389566557) (lf 8389566557))) (node (node (lf 990895282853224602) (lf 1144014369366392867) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819325087) (lf 7600869301964008489006) (lf 12819325087) (lf 12819325087)) (node (lf 8523604047) (lf 738678859909857306) (lf 8523604047) (lf 8523604047)) (node (lf 3293455) (lf 1125982378402594838) (lf 3293455) (lf 3293455))) (node (node (lf 1324087980348203042) (lf 7527028265980833103888) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 128106595147913) (lf 9372026953419035902006) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789388489) (lf 1157552660871446598) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408193) (lf 127554489745446) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 1597573) (lf 3547567) (lf 1107976775717699622) (lf 1597573)) (node (lf 100067236446375) (lf 9371765723749927010320) (lf 100067236446375) (lf 100067236446375)) (node (lf 1044949476249747592) (lf 9150485882748046737466) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132506789159081) (lf 115459526115402) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 43432789811215) (lf 3342709) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819226767) (lf 8043555121041219354652) (lf 12819226767) (lf 12819226767)) (node (lf 185823505596499) (lf 8855419053356566134862) (lf 185823505596499) (lf 185823505596499)) (node (lf 66528440148023) (lf 945832893064839180) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 963857191877664914) (lf 918841536836894748) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8120639513) (lf 8855419026968287068190) (lf 8120639513) (lf 8120639513)) (node (lf 5973286937) (lf 945844441829752844) (lf 5973286937) (lf 5973286937)) (node (lf 1153060609606975676) (lf 738675003700232212) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 34636696870935) (lf 1080966172666970147) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819226783) (lf 7600959373956556062766) (lf 12819226783) (lf 12819226783)) (node (lf 14967070879) (lf 891801247240732698) (lf 14967070879) (lf 14967070879)) (node (lf 3490065) (lf 90170288537626) (lf 3490065) (lf 3490065)))) (node (node (node (lf 92918464454789) (lf 3195211) (lf 134154512400466) (lf 92918464454789)) (node (lf 89464347826477860678565896) (lf 9372080975723843518480) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 663629) (lf 9150566947541339553850) (lf 663629) (lf 663629)) (node (lf 8523751503) (lf 1157562559563251828) (lf 8523751503) (lf 8523751503))) (node (node (lf 9346855575561) (lf 3375485) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879686289) (lf 7896044218846057807900) (lf 11879686289) (lf 11879686289)) (node (lf 7852433491) (lf 9150666042126304673878) (lf 7852433491) (lf 7852433491)) (node (lf 135805189939383) (lf 8560036924712169029644) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 972878685320454294) (lf 1116979577059827742) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1414197357230645274) (lf 7379535391378320605224) (lf 1414197357230645274) (lf 1414197357230645274)) (node (lf 67626072694859) (lf 891801246435426318) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445881521099733975230) (lf 13288128532) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 105014032031887) (lf 981897981551394894) (lf 105014032031887) (lf 105014032031887)) (node (lf 1548449) (lf 9371927869829187059758) (lf 1548449) (lf 1548449)) (node (lf 1827025) (lf 90170758610980) (lf 1827025) (lf 1827025)) (node (lf 3195163) (lf 10335371290) (lf 3195163) (lf 3195163)))) (node (node (node (lf 5033271307) (lf 3375457) (lf 1126034055449444426) (lf 5033271307)) (node (lf 6789194545579406164104) (lf 7379508360984463310872) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912858267791) (lf 9150548940839411433544) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577896691) (lf 1125974681820758024) (lf 16577896691) (lf 16577896691))) (node (node (lf 7674638256168252833928) (lf 774698303698001936) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 134153036538020) (lf 9371927859933582409756) (lf 134153036538020) (lf 134153036538020)) (node (lf 65426781003847) (lf 17247584289) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775325369) (lf 1044913185855012878) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 87421711769747) (lf 963864884028997667) (lf 87421711769747) (lf 87421711769747)) (node (lf 4094074909) (lf 9298086847040151207976) (lf 4094074909) (lf 4094074909)) (node (lf 1126020867820241050) (lf 141298384551956) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3227907) (lf 1126015363751493652) (lf 3227907) (lf 3227907))) (node (node (lf 1319057) (lf 1144031961552699427) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 8855419039062914973748) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 1157552658723962918) (lf 1876163) (lf 1876163)) (node (lf 3227941) (lf 9076743924857162055706) (lf 3227941) (lf 3227941)))) (node (node (node (lf 112710479126669) (lf 3342697) (lf 112710479126669) (lf 112710479126669)) (node (lf 11068316686594672459788) (lf 6641539521041959993372) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027448525) (lf 8855401037858544992332) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028053) (lf 108860778528776) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 47832447000599) (lf 878300893584719896) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968320663) (lf 9371765731446508404766) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068487) (lf 1157559253780561928) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204578660539) (lf 108861181181966) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 51129237069845) (lf 963877534721294388) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228341807) (lf 9150503889449974857772) (lf 4228341807) (lf 4228341807)) (node (lf 14832803997) (lf 17248206870) (lf 14832803997) (lf 14832803997)) (node (lf 3260681) (lf 108861718052886) (lf 3260681) (lf 3260681))) (node (node (lf 125906229502117) (lf 5829873768000938803216) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 9150512902146787754038) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 15570575464) (lf 1908841) (lf 1908841)) (node (lf 3391797) (lf 137449960325156) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 11074084997) (lf 3260741) (lf 13288161350) (lf 11074084997)) (node (lf 126456052433063) (lf 7822320286348798918672) (lf 126456052433063) (lf 126456052433063)) (node (lf 43435877294091) (lf 9371864826031473524794) (lf 43435877294091) (lf 43435877294091)) (node (lf 8855486620552901755048) (lf 141303753916490) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9961593105863934074890) (lf 3309943) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 3288719405) (lf 8043591149838238384156) (lf 3288719405) (lf 3288719405)) (node (lf 120410819158163) (lf 9150666037728258162766) (lf 120410819158163) (lf 120410819158163)) (node (lf 1684412239320891446) (lf 82472767504396) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1253401) (lf 1080949679992365084) (lf 1253401) (lf 1253401)) (node (lf 16711622839) (lf 9298239963929923944478) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 1157559254048997388) (lf 16711885015) (lf 16711885015)) (node (lf 2089087) (lf 84667361607700) (lf 2089087) (lf 2089087))) (node (node (lf 52231030431771) (lf 1144024264971190307) (lf 52231030431771) (lf 52231030431771)) (node (lf 516157) (lf 9298077843139431333934) (lf 516157) (lf 516157)) (node (lf 17114587343) (lf 945844442769276954) (lf 17114587343) (lf 17114587343)) (node (lf 3293461) (lf 8560027925209495666714) (lf 3293461) (lf 3293461)))) (node (node (node (lf 110512261111941) (lf 3342667) (lf 135255500439656) (lf 110512261111941)) (node (lf 128104447402149) (lf 7526974227183351070744) (lf 128104447402149) (lf 128104447402149)) (node (lf 14765654221) (lf 9298239979323086733370) (lf 14765654221) (lf 14765654221)) (node (lf 201219084517454) (lf 630578715964833800) (lf 201219084517454) (lf 201219084517454))) (node (node (lf 82209907429036952849072140) (lf 3506557) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16174686353) (lf 9297996768450533867548) (lf 16174686353) (lf 16174686353)) (node (lf 6241820693) (lf 9372081014206750490710) (lf 6241820693) (lf 6241820693)) (node (lf 9150697582724241866934) (lf 9395847180) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 17044376608779) (lf 774711497837576227) (lf 17044376608779) (lf 17044376608779)) (node (lf 138001394393243) (lf 9150422822457658785832) (lf 138001394393243) (lf 138001394393243)) (node (lf 104576584825608357357895706) (lf 1044923633766301710) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056895) (lf 16375513108) (lf 1056895) (lf 1056895))) (node (node (lf 8191075032088930599054) (lf 1135020368882270286) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 2105529) (lf 9372080992216517935150) (lf 2105529) (lf 2105529)) (node (lf 1810641) (lf 1157552658589745188) (lf 1810641) (lf 1810641)) (node (lf 3375389) (lf 135250265948186) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1155085) (lf 3490145) (lf 1155085) (lf 1155085)) (node (lf 8560118009301034123400) (lf 9371765728147973521432) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114363102445710) (lf 9298239987019668127816) (lf 114363102445710) (lf 114363102445710)) (node (lf 16577880275) (lf 6125012661583527231496) (lf 16577880275) (lf 16577880275))) (node (node (lf 115459056910483) (lf 900799095143424016) (lf 115459056910483) (lf 115459056910483)) (node (lf 65424767508503) (lf 7379454321087469649950) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 88519813005320) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445854497302812229816) (lf 7305604285601620901902) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 120409073885339) (lf 1135001672419213347) (lf 120409073885339) (lf 120409073885339)) (node (lf 8389107741) (lf 8855419032465845207080) (lf 8389107741) (lf 8389107741)) (node (lf 6241869901) (lf 17247584276) (lf 6241869901) (lf 6241869901)) (node (lf 3293443) (lf 1126035154961088532) (lf 3293443) (lf 3293443))) (node (node (lf 29140078370853) (lf 1117024657037197347) (lf 29140078370853) (lf 29140078370853)) (node (lf 179225630408775) (lf 7896044233139708969014) (lf 179225630408775) (lf 179225630408775)) (node (lf 133056343867586) (lf 1125991177113255974) (lf 133056343867586) (lf 133056343867586)) (node (lf 3162407) (lf 9224416956638909235226) (lf 3162407) (lf 3162407)))) (node (node (node (lf 112711552835717) (lf 3309933) (lf 112711552835717) (lf 112711552835717)) (node (lf 11611185293) (lf 7526983236581629083676) (lf 11611185293) (lf 11611185293)) (node (lf 14027432137) (lf 9371927886321861476428) (lf 14027432137) (lf 14027432137)) (node (lf 139104664461493) (lf 134149546344456) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1252047979033116695) (lf 927825091356811288) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1107986675685179542) (lf 9371783745845017919518) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9076798002144061571270) (lf 725157614727577612) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144052860663316666) (lf 134149948997646) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 85837127663781805736280084) (lf 918834384642424867) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228309023) (lf 8855392013067104190508) (lf 4228309023) (lf 4228309023)) (node (lf 9298154428528259072156) (lf 1044923634303172630) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3244301) (lf 134150485868566) (lf 3244301) (lf 3244301))) (node (node (lf 1026915284316102788) (lf 6715326490739862650896) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 4899528713) (lf 9150548930943806783542) (lf 4899528713) (lf 4899528713)) (node (lf 66527500509225) (lf 16510099574) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473719) (lf 1044925280483360804) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 22541666230281) (lf 3211591) (lf 135253218738246) (lf 22541666230281)) (node (lf 57727112241161) (lf 9298059812248247402512) (lf 57727112241161) (lf 57727112241161)) (node (lf 1486230763086635018) (lf 9371873833230728282170) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 8389533773) (lf 1157559258746617938) (lf 8389533773) (lf 8389533773))) (node (node (lf 113811198713999) (lf 3449251) (lf 113811198713999) (lf 113811198713999)) (node (lf 3288670225) (lf 7379517370382741323804) (lf 3288670225) (lf 3288670225)) (node (lf 8929206034056162730178) (lf 9150666041026793046100) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140204444672215) (lf 7305604284502109274124) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 84628054252200188107210760) (lf 783713199668355102) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416524441) (lf 8855220874082240544808) (lf 12416524441) (lf 12416524441)) (node (lf 14564368537) (lf 141296773791758) (lf 14564368537) (lf 14564368537)) (node (lf 8523833407) (lf 1107970178647539732) (lf 8523833407) (lf 8523833407))) (node (node (lf 86440483642843358226989070) (lf 1080976068271767587) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 96718788214909369626001440) (lf 8855364992568851546158) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 761945) (lf 1157560354500165658) (lf 761945) (lf 761945)) (node (lf 3227927) (lf 91269800181786) (lf 3227927) (lf 3227927)))) (node (node (node (lf 110512261243017) (lf 3227987) (lf 1107994367903744070) (lf 110512261243017)) (node (lf 128105521160359) (lf 7526983234382605828120) (lf 128105521160359) (lf 128105521160359)) (node (lf 120960239378572) (lf 9150503904843137646664) (lf 120960239378572) (lf 120960239378572)) (node (lf 1974385) (lf 5682236760618164142088) (lf 1974385) (lf 1974385))) (node (node (lf 97316511015049) (lf 3506559) (lf 97316511015049) (lf 97316511015049)) (node (lf 11363464596172608667668) (lf 7896125283639350624284) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 134705007206611) (lf 9372063002007264231514) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528440393833) (lf 135249326424076) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 50029725442059) (lf 963862685005709347) (lf 50029725442059) (lf 50029725442059)) (node (lf 16845856923) (lf 9371846801737359360040) (lf 16845856923) (lf 16845856923)) (node (lf 138003676356819) (lf 1157560353694859278) (lf 138003676356819) (lf 138003676356819)) (node (lf 2105599) (lf 1044943972181000212) (lf 2105599) (lf 2105599))) (node (node (lf 1318945) (lf 981901273039798307) (lf 1318945) (lf 1318945)) (node (lf 9445588753034933305504) (lf 7822338320538517733428) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105561) (lf 1157562554194542628) (lf 2105561) (lf 2105561)) (node (lf 3490077) (lf 9076689881661633511450) (lf 3490077) (lf 3490077)))) (node (node (node (lf 42334217805837) (lf 3195235) (lf 42334217805837) (lf 42334217805837)) (node (lf 1425580) (lf 7822320290746845429784) (lf 1425580) (lf 1425580)) (node (lf 5436465225) (lf 7822347340931912024140) (lf 5436465225) (lf 5436465225)) (node (lf 68727597867061) (lf 8559982879317617229832) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46732801187861) (lf 963849490866135056) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544570728486) (lf 6715398556030482104350) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 135804250415303) (lf 738678858701897736) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827377979483) (lf 9002704740385986658318) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 837756402579759250) (lf 963865983540641827) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16980091067) (lf 9372026945722454507560) (lf 16980091067) (lf 16980091067)) (node (lf 6241755165) (lf 141302814277652) (lf 6241755165) (lf 6241755165)) (node (lf 3416479) (lf 8559982887014198624278) (lf 3416479) (lf 3416479))) (node (node (lf 1315079681447600162) (lf 1144046255204073507) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 127007486189767) (lf 8855337975369133785142) (lf 127007486189767) (lf 127007486189767)) (node (lf 134155989721252) (lf 606241) (lf 134155989721252) (lf 134155989721252)) (node (lf 3309863) (lf 7748380198661611896868) (lf 3309863) (lf 3309863)))) (node (node (node (lf 918828891648401540) (lf 3244399) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3154436111) (lf 8855148809891132719132) (lf 3154436111) (lf 3154436111)) (node (lf 14027399313) (lf 9298276018015710412876) (lf 14027399313) (lf 14027399313)) (node (lf 9298276040563618513076) (lf 6124958620587021942796) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 100615985504407) (lf 1143997876691820568) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825655861) (lf 8855355976573503766558) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061472918) (lf 1157507577001721868) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615733) (lf 1044913185855455246) (lf 8389615733) (lf 8389615733))) (node (node (lf 121506572230797) (lf 1080963973643681827) (lf 121506572230797) (lf 121506572230797)) (node (lf 8523341855) (lf 9372026947921477763116) (lf 8523341855) (lf 8523341855)) (node (lf 6376054863) (lf 1157560354231730198) (lf 6376054863) (lf 6376054863)) (node (lf 3211535) (lf 1044917583901966358) (lf 3211535) (lf 3211535))) (node (node (lf 30239724216359) (lf 8043492064049366286352) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035271) (lf 9371927874227233570870) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621361843598065704) (lf 108862456283206) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3440955) (lf 108862791794726) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1188972293469110281) (lf 3342663) (lf 16375513162) (lf 1188972293469110281)) (node (lf 57727649128457) (lf 8855364976076177129488) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436448843) (lf 8855401027962940342330) (lf 5436448843) (lf 5436448843)) (node (lf 200119438671948) (lf 1157560359734657128) (lf 200119438671948) (lf 200119438671948))) (node (node (lf 113261375783055) (lf 3187075) (lf 113261375783055) (lf 113261375783055)) (node (lf 11879702697) (lf 9371765730346996776988) (lf 11879702697) (lf 11879702697)) (node (lf 8929206034056095482002) (lf 8855419057754612645974) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 135805995245751) (lf 90169349013516) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 119309428007063) (lf 927828389891694622) (lf 119309428007063) (lf 119309428007063)) (node (lf 1531963) (lf 7896026211044618059816) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 738678859104550926) (lf 1794139) (lf 1794139)) (node (lf 140204578889919) (lf 11140382740) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 86441664369572614550765582) (lf 1144026468625399884) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564833) (lf 8855401021365870575662) (lf 1564833) (lf 1564833)) (node (lf 729121) (lf 11006148641) (lf 729121) (lf 729121)) (node (lf 3408153) (lf 8560036932408750424090) (lf 3408153) (lf 3408153)))) (node (node (node (lf 900812294652502148) (lf 3424597) (lf 1098993765584617546) (lf 900812294652502148)) (node (lf 128105521160357) (lf 7379454317788934766616) (lf 128105521160357) (lf 128105521160357)) (node (lf 43435743043599) (lf 9150512912042392404040) (lf 43435743043599) (lf 43435743043599)) (node (lf 140753663492272) (lf 891787497707831304) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 114910844559497) (lf 684626310546522128) (lf 114910844559497) (lf 114910844559497)) (node (lf 103366442524836) (lf 8043735265026314502172) (lf 103366442524836) (lf 103366442524836)) (node (lf 134154915848402) (lf 9372081028500401651824) (lf 134154915848402) (lf 134154915848402)) (node (lf 113643749955257345633878072) (lf 1098955282677579788) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10404224882845128286218) (lf 810742494416699427) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4094124077) (lf 7896134297435675148328) (lf 4094124077) (lf 4094124077)) (node (lf 1126021967399051474) (lf 88521021014036) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3162371) (lf 127550328750100) (lf 3162371) (lf 3162371))) (node (node (lf 270353) (lf 1135023667417153620) (lf 270353) (lf 270353)) (node (lf 178126521466952) (lf 8043735278220454035508) (lf 178126521466952) (lf 178126521466952)) (node (lf 9445732885817342951584) (lf 91270270238758) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3490079) (lf 1107970178647932954) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9887797121271134789642) (lf 3342691) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 26941055082509) (lf 9298239960631389061144) (lf 26941055082509) (lf 26941055082509)) (node (lf 7583965257) (lf 8855392030659290234956) (lf 7583965257) (lf 7583965257)) (node (lf 1675405039931916340) (lf 90169080578056) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1243039680132513813) (lf 1134986279256350736) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 135802102669463) (lf 7379508364282998194206) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068499) (lf 88519813447688) (lf 135804653068499) (lf 135804653068499)) (node (lf 1702429936701104218) (lf 738668409180684302) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 981886983952621714) (lf 900818886352863267) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12684992669) (lf 9371765739143089799212) (lf 12684992669) (lf 12684992669)) (node (lf 16980353243) (lf 1157509776696098838) (lf 16980353243) (lf 16980353243)) (node (lf 3547567) (lf 7748371183765775745046) (lf 3547567) (lf 3547567))) (node (node (lf 99517145063557) (lf 1144052856904466556) (lf 99517145063557) (lf 99517145063557)) (node (lf 963883583378350274) (lf 9371864823832450269238) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16577781959) (lf 14093533217) (lf 16577781959) (lf 16577781959)) (node (lf 3457321) (lf 115459727441956) (lf 3457321) (lf 3457321)))) (node (node (node (lf 17043571204107) (lf 3482023) (lf 17043571204107) (lf 17043571204107)) (node (lf 11879702671) (lf 6862945485923151052828) (lf 11879702671) (lf 11879702671)) (node (lf 50033618231379) (lf 8855401038958056620110) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298276040562678857908) (lf 747674506507747340) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 118208171532435) (lf 819740897712562204) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825639449) (lf 9150512888952648220702) (lf 3825639449) (lf 3825639449)) (node (lf 5973401625) (lf 10805673996) (lf 5973401625) (lf 5973401625)) (node (lf 8389566525) (lf 945838390622994452) (lf 8389566525) (lf 8389566525))) (node (node (lf 8117414157133615939724) (lf 1144021519950659638) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17114325179) (lf 7600878309163263246382) (lf 17114325179) (lf 17114325179)) (node (lf 8523603999) (lf 747686059164614682) (lf 8523603999) (lf 8523603999)) (node (lf 3375377) (lf 8560235088593331830806) (lf 3375377) (lf 3375377))) (node (node (lf 100617059377319) (lf 6715398548333900709904) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107132035209) (lf 9372062982216054931510) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835899593) (lf 1157559257941311558) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440961) (lf 134151559610406) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p35691 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xed43c048018e721cdc600834f0ab21cf45fe8463053606fc39d8bff0e5a0ed432a85010f031afc44988950eae1d643d88783109605c405785a1025a063403e912d15cd06562dd85b712fe179c20687370e7a2ff439c8c0122d21cdc39e8bfd0e762ffc4bf85eb164a00d45038037149e45c48b685bb0b6210dc39b873d17fa118c39d8bff0a1206f439c8c01009e02cc3c087830f0a1d5c3ac875b0f621e84400884d022e065454f80712161065607087390e6e300439685a9076a0e842ac834f0b4205c41cb8195025a06c4573497f8e6e1cec5ff873d17fa1ce4600897f0b7616dc2d886190c2e2d7c5ef917722ea10dc027806900e2281c54f81bf053615641a791630f021d5c3d8817102e6459c25d84fd0a122fcc527848b165e45aa8bbc7370e762ffc2db83b5075e0c1c8b8915aa2eb1cdc39d8bff17d6140439c8c010caa1cf45fe861717be18645af872d07660ea435f88950eb21e0c8ba8ce522b2339c50385d1053619fc33a91630b9209cc0ec860ca2eb1cdc39d8bff17d6140439c8c010caa1cb435f88950eb21e0c39e8bfd0c2e2f7c30c8b5f0b7616c48b6843722c7013c0348a07037e458a8b9d069102945c61828307164a00dc527516f8ca6130a8b6c29905362c9401a8a06a2d716dc1da83af025545a630b8bdea2cf04b439b873b17fe1cf45fe873918021cb42dd85b70b620ed41d484c302fa194c54f86bf02c6225430c86170eb22d7c5ef8783086e01a450391658536458e23180b2a2c314b4704515f9126457645588a8a2b704ac52751598b760ed41d98069018d07466d7875503a120463e587cd908a20423aac7cd0eaa0f128abc6571bd9455632a8deca2a712a46ac515183b20afa8a7c02f0015356e6ad86b71aad45368728892a2970f04404c5c11012452644f8854a28f16c41da83a9030145161d483a121220ce2867c651219d450e0258416a28310f4702474b800620e443d874aa27f06840ac513d8b7616dc006840ca2771f3c3b1c89f0ec544e684d81fca26f01840c050cf8e721cdc375853d21211f663ec90cf07a144d62718bf6a26703340055131856a075a897c2a503b2091a5fbc3b907c92f563438683153e2f5409c8bf6a25b0e842d481b2a257052c0055129838605f2893c5a10e3a22cc4235125877613c2891c1c306aa0de41db5121a22a150288fc6490b9d447628984bc8c871cf423a8642a2371cf43214d439a8635041db51198ffa0e5a88bc6390c65445624c849b0ca21512889c24704a244462ee820ea21f191c35546ad8d5a1724358510d8c9a1aa2885c75f10a544260ff82e8a20f1d6444a484f8b421ec445588488fc722ac3f1475d8eba213c2d048b3916a22ca3cac8a10f293fce7f985291fe1441645587e6a207146436847a991161ea2880c5ad081943fe23e80cea1fb18243694db59b6a36dc1db50fb838a43bc2db83b68fd3225c3f450f98c9a173a87bc1d921eb0d6416050f38bba173a091c1c5024543c6237840c9a8f35146a383b6a16b42d43ca50ef838a04a23bbc7771142209a876d0b50fa143ae4148836a1cf0d3c87350e991161de21eec3b907b9439e3988559072e05cc3fe90e591561ec2871c88b114543861378072a1bf17542e74841916a2102434c89f10d1437684d81f88c8b407c811864520411f563ea879990f61e625c8c73d0e721cdc5d78bab0c2e2e42597c5bb0b62002c596c00d086d2c9e39e873b165e2c9c2f48b2ca1b7193c849481d908a207286cd0850f9d430e39e873b21851d563aa8812a1af106c86ad06d079d434e3aa87d8a1a31f641e990cf8eaa207a3d3c185028a02443d390cd91421dda865c4e30219432621f9076a18f072c39e873b0c1618341f38211079e07e440e88450fad43163a5800297f31cf439d85ed0bde2fe2861c5ed0bde329a860c0cb001542fe26390bd87a6121c85dc817216b228441a4829911620a2848c1cb0e721cdc84886eb0c9219446f68de5094e42d42e050b9808a42de1e2874190121d0439fc73f000542d642d874d10721214859cddd0a523612858c61916bd42be3aa87cca15b129c85150aba0d220ca854c3af07520b0a3c5c89f0f15429e10881ee828701140b1814297cb18b43148be4a133072c84c483b908a20ea852c2c31799428685085c0a147170424290a190b6427e43d88388e8b205c3a2909d90ae170284dc5c10fa2228442b509984ee07f284bc21503f5425621e8e00a1271cec39b83af07421aa435584e505d142466c28ddd009a147c0e5908f88421d22846c0d51ab1422e2db85b1098542260b180dea10f216c2e05085913e1f0a841c73b0e720ebc1d49081857e19da83fc89f0ed941f682888288e8f222c3a3507b816a027a5d6c689175941e63438c92a0ef41c420d482d908a20b283ac42108311d2620c88290e9241ce3a38002a0e3416c414506f87a641b682e8826a0d72094834c89f1011419e39d873709c21aa2830c02d02552e9e0fe90610fa11d462e0885d0e9f1d443a78002974b1cf439b8ba5174e189c20d5065809a0994212816300bd418e1e9881720c31d143a1c7430005417e2e083d310ae41764508816a0b71d2482cc8590b812df639d873916fa2e6432b8b9aa0af32343148c86a0ab138c24f50538c361874659505191162162827c8a10fa141360e581fca09716ec2db83d50805) (ReplayFast.packedGroup 6 0xebc1d4919900162f5468e82c321271cf439d87390e6e16dc2d483af074217548c782e90cea06540738cab091613c48b184f29a3b1cf439d87390e6e2f2c68e85d5231e19da68ec7390e6e1cf465f873b22ae32f25eac7370e7a1ce465f873b197a28745e586571bda46248cc87370e7a29848ca89d9233a002c50e919f0e7632f439c85b70b620ed41d983af07520e8433c918f0cee170c2e88249097600e424780cd0916424c05a86eb02fa0ce465582e91a3a2f5469b519f8e721cdc39e8cbf0e7632f45e5865714c216ec2db83b3075e091c5ab8c3b233e463c33b85d10819463e39e87370b6e16a41d783a10c8e192c17884f3231d46860738caaa33f372c6d8821319cd467639b873d2312298439c8cbf0e7632f42dd85b70b620ecc1d783a9002200341238c3b227a10142ed860d0ba2466e26182c9167b326c59e8bcaa32b466439b873d231229842d483b5075e0e8403e81b5232a2c428cccd6b0b7616c4217842104f1465e2db85bb0809465607182e90329464e0de8119016646463d088970f05463e65580e7032946268c09189231b1cf439b873b197a03d4079918b9956065435686871be146268c191878e7a1cdc4ec800aa30b22d43f551838b6e0ed41d7800d025546061da83af0b6e049a427c84f02e145fe0278436a2fb226c8bdc8510f4945e61f78ce6a2ef37f421e8e0aa2eb0dbc1cb5171869e05ca8adc3010d7d2cde39e8737166e17a48ad4b378e7a1cdc59b8c50a2df1e8444b884a8eb71d6c3c2516d887a324a8b5c8b50f7145a608c8bfd02e522264508888a2cf07246d24c658b6e16a42798c651be1458e39d87370bbe1aaa63cc73b0e6e0ebc1d082e905d6191c2ef84ed0d5131be1d983a900ea09ca632c73d0e761cdc63c467f8cfe0fcc6324bf38e7a1ce439b8bf318de32fa8adc5ef16ad45662ea81f0a11b16ec2db840d0e761ce439b8c3b0c2e330462a8a63181f2d6c2f48c0ea10310847074b378bd62cda63ccc750c2e32f43438caa98eb1cec39c873719821a1c6574c6f8c362de25f9c73d0e6e2fca632c3ef1bf930ee39e873b0c2a1cdc65e8a6116ae31442f78c0f803a33925f9c6170c3a2dda193c73d0e7616ec2db83b3075e091c20285dd0c150b062e4908084f30c9c16085d104f20ea41d78bbb857e2daa5c8c3af07520e8417681ff01920ce412d4b3d8cae4232160c7370e7231ec13c873b18f20ebc1d482c122ae2eea50ec3af07520afa4cfc3c51022075242dc73d0e76177411c860c90731d7c3c447f3876609e439b873918f61cf463a83a904e620e2193c73b0e6e31e439e8c75064e2cf42f58de8864f09e439d873718f21cf463a885b07660ebc1288327187617a46f4432787520ecc13c8273001a1cdc4cf800b009e005439c8c7b0e7a31d42d883b5006a287403a81bf0536118c059877f0ec21fcc0be812d225605346078c6f06861b6c19342798e6e1ce463d873d18ea20e4137827887971d141e54b6b8e761ce42db85b10cee19e432584ba84f31cdc39e8c750c7209e242dc7370e7a31d439c883918f51d362dd83b5076600d406342798e9a216c39b873b18f21ce463d85b70b6209e432a84c318c92af639c87371b761bdc6fa8a5d8dda267619b909084f337a439e873b0e6e31e459e83050c2a1f9c0e6827890b737a43f38737039a1cec63c873d0ca61d3459e8615060a09e639b873918f60ea42d883b503022af41a781bb0b6e0ebc42d8a1d04f200545f942798e7a1cdc63a846305321cb41d983a1044e1f743ac87830ffe02c41cb807d04f20a2c5c8485b8e7a1cdc63a82990e7631e439685bb076a0ecc06380150066089c52e87df0a121d6c44c86be8e9b1cdc3a68bbb0e7231ec39e8c7503b220e630c8b6a8fcf174c39e873b0bba08bc306474d8e761cdc39c82b31bd2174c4ce873d075e0e843f386770b92191c325860d045e0bac0ca85c105661ce439d86790e6e31e442d874d107212846f891591bc91f9e39b873918f61cec63c83010692195c0e6872d05721f9c3ab88930d7e14048458c64a2b31a1c24150b190120f1283ec8550b81337627e86be97ff170483e841697e7005c5f94bfd8f6222ac3cf4bf3825629725f5c3af07520b225edc3b30752002c0f28bb3801a09ca5afc73d0e76183401b860a964b1cf439d8e1d1b62090430ac6150b86184a33fccdd07da339233cc67f0b8a19e2549c0d501a62a4a54fc0110015024e0498bae940f0ecc1d78249049e2006007800a8f03073416441d18b7616c421b4195832a422c40041958e6e1cf45fe8739180242c40e885d10e761ce439e81950c16172433b8615075e0ea48a841d18ca6200425087370e7a2ff439d8bff032a2f6c2f4850512fa1ce460085bb0b62186430b8b5f17be10dc027806900e2281c54f8781060a0c045928bb303b20742400c73717d616c42dd87370e72300439e8bfd032a2f6c30b8bdf086e013c39d8bff0bd20ebc1d4861916be01a40388a07153e20041828301164a45445d941958e6e1cf45fe8739180206548b44ae78192002a4bfc64b0b9d06560ca80150e6e1cf45fe8739180216ec2db85b10c3245dc5af9159140e10dc206804f00e2179c54f880117d625fc8b7878092ff065400a87370e762ffc2db83b5075e14248ad47818e721cdc600834f0ab21cf45fe8463053606fc39d8bff0e5a)) (q (ReplayFast.packedGroup 6 0x2ac079c053015b10dc3f940ab8b6e16c41da83af19ee04ac25d84c30196138c63c810881531cdc39e81bb043e1cec65e872d0b7616dc2d883b507661e7c44980a914c214241838117022a005406980c71936289400c8c51081a130c32985e70d7d02a62db83b5075e049c449821f0e6e1cec39e8cbd0e5a16ec1da83b3015a32ac27e80a9144a031c453803100662d5c30a83051a1a355c35e8163015502a639b873b0e7a32f40568cab01520c140cb8b5681531cdc39e80a9179602b465587370e7a1cb4449873b197a13f42db83b5075e0ea409580f3001e0d2416486530d7d03ce1d787370e761cf465e84fd13b21cb41d4800b01e60b0c32986ba832f0ed41d785b702561cdc39d873d197a13f44248739197e15640dd89d90e5a00dc0158c5108c216842bd8b1101e2002a056c7370e7a1ff439c8cbf069e06ec39d8cbd0e5a03e407a80fb1622065417e836f072e1cdc39e87bb0376087c39d8cbd0b7616dc1da83b3075e04ac05682d9144a00c406188a70c2a01f46ab8d0d02c6065a16cc73d0e6e276414b8b570056002a056c73d0e6e00cc01b8a25052e2d5a054c7fd0f761e7c39c87370e7a32fc1a781bb043e1cec65e872d0b760ed41d9830105b229843b0859509fa14146558c51230203e407d8b11032a0dbc1cb819f00fa030c51280ad0e7a1cdc2db83af07260a5c0548b57033e00dc58880f921dd02b639b873d0e7632f43b0850518a213f465585950f3e0b6453083010ffa1eec39c8cbf069e06ec10f872d19ee03e407d8b11032a0dbc1cb819f052e02b45ab80371995229e0188033166d02ae42487bb0e721cdc39e8cbf0ab206ec10f873b197a1cb42dd83b507661a1c0ca80f7162215ec2d0819900fa02ac0618a2481e71cdc39d873d01e632f23b0c7370e761cf465e83010e7232fc32b872d11261aec35f879f05b229842db83b5075e04ac0938349230e03ce07a80f319561a1c0ca4349805a00ac59b42d9860206ec28480d10229087e39c87370e7a32fc39d8cbd009e462453081bd0a120c1c10f8bcb167a2a4c59e8bbb0e6e1cf416c8b11231229840de89d90b620ed41d4817d025a44ac1a4800b1862229c0a683690ec232d43dc857503350d2639c87370e7a32fc39d8cbd043e2f2c32b834917762764396912b001630c40a68cb50aa21b6c3804b3d8e721cdc39e8cbf0e7632f410f8bcb0cae2eec16c8b11231229841838509009e276439683af07420384071819505da1a0435d88930eae1ec48a68acb221e002c0668b3ca29b06f42ac80d122e1443e2d883b5075205f26adcd5b1ab1347643f87de843f087c5dd83af075242a415f85d504de07ba147c1bd22d1087e10f83af07520afc16187e7045a0764329828e97ab1cec39b910e9757192c33a428f8e721cdc39e8cbf16ee0d345dd82d91622087c39d8cbd231229841838509037a276439685bb0b6e0ebc1d0840d18a219fc2f183e107c62f540ff8bab06e60a3c1cb87ff0eb2225435d868105da04040054bd58e721cdc39e8cbf069a0b64588821f0e7632f48c48a61060e14240de872d032a083c071836f17aa28941498019072e045c3ff87a1912e1e825eac5bb076a0ecc04b80c497771cdc39e918914c20ecc1d783a90022003468e8bd504a217445dd4d1d8e721cdc39e8cbf0e7632f42db85b1075e0ea48cd4bd5801a462439e873b0b7616dc61d913d080a176c2e8860c85b3462439e87370e7232fc4ec873b197a0ecc1d783a907420b645ea82ed01fa002c008800d057e2f2c32b8ded16d6174489e825118752f5610f87370e7a46245308739197e276439d8cbd0b7616dc1d783a90bc22f540058011001a0afc5e58657167a193c833840518a230ec33f83270ba245e46ff4b3d8e761ce42db85b1167a12ec33c4bd58e6e1cf41d085a9076a0b6410f82e7036204b4340873b197a462453083070a1206f40278739197e1cb40a380cd15962cf42ac834f0ca605c48a686ba85b3087c39b873d2312298439d82d90bc21aac323864f167b1ce439b873d197e1cec65e85b70b620ebc1d482c3097a2cf216cc2d903292a4e565855901a245c45fe811485b30b646a548a98ffe0e5a16cc73d0e6e276416c800b07520ebc00882bf1796462453080d1159601ac03687eb97e609e216cc7370e761cf465e85b70b520ed41d082d90d0e32ac07f84f3019a06c216cc7370e7a462453085b70b520b6406480cd1aee13cc8d042d98b520ed41d082d90361051e2d883b50752051c0be42d981c2087c0fa87370e761cf465e918914c20c1c2848739197e1cb42d883b507520e84549817d0ca62b2c35d8559069e224444987610eae1fac45482d90e020d9436a83391861087e39e873713b21cec65e919d17aa002c10f8b1101fa03fc8c5421f8e721cdc39e8cbf07522f548ce89d9001603242d883b502fa2b2c1a7918914c22a4c32980e10e7632f41838509037a1cb41d983af074234743ab879f0ffa224c08b86bf0d7600542f38681049e0bac5ab8195043e45d268ec7390e6e1cf465f83a917aa46744ec800b019216c41da817d15960d3c2ac918914c22a4c32980cb037a013c39685a90f6222a40b8870102661b542a18cb495271ce439b873d197e1cec65e85b70b620ed41d783a90196032416184bd02fa2f2c64d8a930cae35625ead19d0e6e1cf48c48a6113b2) (ReplayFast.packedGroup 6 0x100a245c7370e72122c5e6873b1982277c05483b50b7616dc1d983af091e04ac2068a6318aa17a46ab87c119ca00740888b5b1ae2094406581df0015123e39b873909162f3439d8cc1015216ec2db848f0bd217ac62a8b5b080600bc01a80ab075e0ea48a88072891f1ce439b873b198229842848307002a2b340dd865313be1cb41da85a90742355c3e086bf01a6226c64e88510f4a045c07087df001a002c066848f0362364c65c813316251f7e3ef87390e6e2b343e0848b179a277c1d783a90af60334503822d057d1f7e39c87370e7633043298a61060e142439686bf113221fc3ef801509162f3405483af07522d6c14c8227039a0afa558c42d086e31ea549c00d0015298600a87390e6e2b340dd86530e763304054872d076a16ec2db83af14c6049c5308403006600dc0558a2716b6013c14d84630bd60c1405987c10f0e138c4288caf11363372530c3b5075e16dc39b873914c6049c2458bcd0e7633044ef80a918aa17a43e080cb17b62fcc5978c7a8f831ce439b85b70b6212ec5308c9c891707441598b6a83a31ce439b89df0e760ed42db83af0742170c2e285d50ba22a4c0e88ab10f82002c065848b024e1aa45318ac785da27623afc25d00f507463af81d095631ce439b873b198202a41d983af227a460c0068c5514c6094460747c187520ebc2ea87390e761f02549c5d50e721cec2db85b1075e0ea453ec4bb0f8129866ab84a91c292896325908293b31e7c60048ad8c8e1744453c5d90b9d224e39c87370e7633042db85a9075e0e8427982ed195e065434380e91aed1ff627181068f830afc33c40ab815607460e887ea8f3f1ce439b8c750f3e32ba3dbc1bd060e142408a917d0d7d1ec645783e590a21eda16cc3b90b7616dc1f283df02ff176c20640ad8e7a1cec44940ab8ebe05fc1dc85bb0b6202ac3d88c79032a0b643fe800b0f8202b2449c5db0c191ff60f28b6a8f8303240668c648f6305fc055875f0772178c3f381d104f21f0400580c9019a1ec43f9c6470b9d1f062db83b5075e003c0ed812b21191ec605487390e6e16dc2d483b5075e0e84279812705da185c0ca8c75195e298c3cfc0e71aed1d660d0828a82ff0ea41d0817f067207443249091077202a43f587570bc6176c31c8dc68eaf1d7c2e7434986922b1c558813b14f905fe3ac875703a205fa1a4c34915de04cc615417f8b620ea41da817f01521ce439b82790c2e1e7c5668cb9027230ca3afc3b30752175413947598e721cdc32486ec8eaf16c42d485448af734346c981631aad13361dc80cb0c964152214c75f0f810d2609c813116190b663239162843f14b464640ab87660ea413940a98e7a1cdc2d883b50752087c0548181159502a610f87370e7a16ec1da83b3075e0ea41d080a901c20b6406390fb144a2984055827900a6332c0888cf285b3087c2dd85b1015a13340dd87390e6e1cf465f8559069e00541a48c9b05b210a40b8857b14c21cec65e8509060e1d640688bcb0152038410f89d90b760ed41d983a900a6015c5128b77018609cc00781d90016424c142820b0ec2081a266c7390e6e1cf465f8559069e00541a48c9b05b215ec530873b197a142418384cd0eb110a639c87370e7a32fc2ac834f002a0d2464d82d90af6298439d8cbd0a120c1c3ac84290ca6133606890a9179510a63d887571126212439b873d0af6298439d8cbd0a120c1c10f872d0d76340410f873d0e6e00541a48c9b05b216c42dd843304f21e7c1d483b317e609cc00786810e7632f42bd8a610a1202a40708739197e15640dd872d0b6e16a421491870b42033426684f319551e7e6c6842519f51d660dd879e85b302a4070873d0e6e16dc2d483b5075e0e8409681b1162204cc16c8cb4869302a407087390e6e1cf465f834f0ab21cec65e872d0b6e16c42d483b5075e0e8432a85010fe604b40d88b11026632d42a285410daa11f438088ad0eb220fc25980d306911fce39b873b0e7a32f439c8cbf015203841a785590b6e0ed41d783490a0206ec18380d30f3f04645fe816e86db16dc2d484f309e2177c1f042fd85fa0db41cb4761875e0e8417485e105d915ee05480e123010b6616c8349824e298216cc7370e7a0e842d480a901c20ed40d88b110e7232fc39d8cbd0e5a16dc2d88509060e0394655848909e6150c34086d505b2194c25c42d9869e1564380915f0d7503ce24484ba815302a4055c21f03a102a6054821f07660ea413c827317e502a610f85bb0b6210dc055800f01521d5c2db85b101e60b648c384bb0196033469e81631abd0b660548757015603cc00787370e7a087c4ec85b70b6233dc0cbd0c1097503ce13c800f0e721cdc39e8cbf193603cc3d88559037610b48b840f38e7a1cdc4ec80d314c2002c1da83af0b6e463409340ab8e7a1cdc0548757032e326c2dd87b10b6e03cc16c80ab08190b6639b873d076a0ebc2db812b14c203445e585bb0766087c0638a2518a230ec16c81d900a22dda079c7370e7a16ec1d983b5043e031c5128739197e15640dd85b101e5065e39b873d0b760ecc1da821f018e28943d88739197e15640dd85b1032e03ce0799170832f1cf439b85b7076a0ebc069819685b31cdc39e85bb07660ed410f80c7144a16dc1d78ccb0032065e0958a6081571f9c39b873d0b760ecc1da821f018e28942db85b1080a))) (q (q (ReplayFast.packedGroup 6 0xea42d883b500da003c0558181159a02a4052873b1982277c2db83af18aa00ec01e85e9024e0904573857a815700540548463053606fc03383c70e721cdc39d8cc1009e02cc3c48785100e21fc42988230f4602ac62a85e90a0a0fd2055c01500ce024c39c87370e763304054872d076a16dc2d885a907420ff42618c9d0a02074422d8d351c3a17ac2578b5b0b4200dc53182fd060e02ac08b445b8e721cdc39d8cc1012616dc2d884c3193a0ebc1d482c083a335646ad84a70bbe02b46a9406d81261ce439b873b198216dc2d883af07520744008806d1ab2130c64e82c18cb24292056c64f20cd01b639c8737051e31541da83af0b6e04ac53180930b6202b4036428f8e6e1ce41da83af0b6e04ac53180930032339c3db8cd083a31cdc39c83b5075e16dc0958a63012616c41d4818103a201b64498acc80cf024c39c8737076a16ec2db85b107660ebc1d48067018a289c036812b0302298c56681d101a242920e8ccf319a2029c68b406d8e721cdc0368acd0b760ecc1da8067018a074451342258f12201c41141d18e6e1ce41da83af0b6e04ac53180930b7616c420284c318aa327400c80d319a101b639c873713be0744005806d00d616645bc41d18e721cdc0e88c550b760ecc1da8067018a289c00280930e721cdc4ef83b50b6e16c42d483af075204ac0be8a6315ce03340a68019097a13c465c8ce3193a11fc65741d180ce465a056c0930e721cdc4ef83b50b6e16c41d783a9025605f4531800b019a44741618c9d01aa2f32033c7390e6e1cec66080a90b7616dc03385e70bd2100c62a40678e9a1f0422d87370e72019c51381bf002a02b442887870166013c39c87370b7616c455840ad8e6e1ce43a682c10f82005439d8cc10fc202b40fa823916b60c1411240678e9a1f0400a80930e721cdc39d8cc1076a16ec1d980c3006a00cc0278b5b14c60c140de850900ce074464e859916f2019456680d3051e04641a387a5179a21445f587e1039a089a2ccc7370e7231ec30d80a883a3024c84540678e721cdc39d8cc10a12013c04985b70b6201a40338b79159a0d2c0e8828f81a61554147445b802a024c39c87370e76330405483b50b7616dc2d883b30b361664231845b144e31ec0618035006601a4033804f16b6298c5bc8acd060a0d2c147889381a607423efcd5705920ad45e647c181521ce439b829905362d6c01a8a268e9b1d34160cd311bfa1ce439b85bb0b52111416047b781261ce439b85b70b6212c40e8474d8e761cf430a8239015b16ec2d483b3074202b2245c0930e721cdc39d8cc10b6e16c41d783a90592130c5e6865919390b062298c9483a3130c64e40ad88a60a2c39c8737192a02b4054419790a21e1a0c9c29b08c602ba056c62b175d02ae0da81931625024e24585e703a2194c39c87370e76330439e872d076a16dc2d885a9075e0ea41d08093002a216c05682c107fa1edc0c08acd0376065c53183070a121afc44a889b112e21443c187a5022e0384055874d0c1a176427b82f113b102ae0dd801501521ce439b83b30752289c01c829b08c6090405541978e721cdc2d883b50916024c05681d10e76277c2db83af032d1ede2458093015a074439c87370e76277c1da85b70b620ebc3db8a63032f049c5af85c9032e19d23dbc04f0126005424585e70ca61ce439b873b198202a439681bd060e142435f8895112e1e0c3db9165144d1ede39c87370e7633042848307012600540de86530916179c39686bf113621443d2811701c20b041fe81d10e7a0ed42db85a9074202d401a81b50c1a2c4c2ec80e509ee32ba160c3a9075e122c049873d0e76185412081d10e720b0430540ad8126005424585e703a2194c39c87370e7633044ef80a90e7a1cb41da85b1075200140068b6b03022b340dd80ad18aa185422f85050056009c5318a27060e0a6c35f8895112e1e0c059805117b62de2056c7390e6e0ea42d883b5001a060456681bb001e005424585e70ca61cec66080a90e5a0ecc016802914c6289c18385090536118c35f8895112e1e0c055c0b300a209cc5bc40938916179c0e886530e721cdc39d8cc10e5a0ed42dd85b7075e0ea40958a63012602b407087b716d6101405582fd00220afa17ec7370e72298c4ef83b50b6e16c41d48ae702fa2b340698197193902b624581d10f8202b42ed82fd03a22dac24587390e6e277c2db85a9075e0ea41d082bf045e0ba45ea897f09e50bf624587c10bb61cdc39c83b5075e16dc0958a630e760bf23e0d19701251e7e39d87370bb21aa217ec2fd0c8e1aa217ec7390e6e0ebc1d08ac681271ce439b873b1982194c1da83af0b6e04ac53183070916179c39685090d7e226c42887a5112a225c3ff81d10e7a16a41d983a118aa185430585c90bb2176c2ee8677048e44bc0ef8b7905d630045f98c7b012613dc3cf40938e721cdc60080a9052a1cec6608a630a120c1c0de89df0e5a0ed42dd85b70b520ecc07081170032289c06380c500ce002c56680cb069613bc17e80930215122e39c87370e7633044ef80a9076a16dc2d883af0752122c0be81810f8204ac53187df18aa17a46ab8ce5003204445138d7100c22b9a3efc5b70f8216ec20647c1875216c41da848b030205f40e887390e6e1cec4ef85b7001a002c066814701922c4c4498647097619d2247c5bb0b6e) (ReplayFast.packedGroup 6 0x2c9c10a82171b6a003c676413d94c604f459b85291c252cde39e873b189632c42f78b4e827b072c3138b79027a418a55ec3a907420ce412d8a2584ea2e023b0c73b0e6e16dc2d48b5e8cff17642e5873b0e6e2cdc0668a07091e1d843568df5164236ec066848f0b96281c2e485c30e7a1cec39c8de914c62d0c5c48b1704a618e444986d7157a37b433a8a25091207bc007867f18952c5e39e873b0c722c5a5c4c63916792d0e39e85bb0b521ee40fb862908962d0a590caef1bd11d8606685bb0b521a9c3b081a108962c8259bc73b0e6e0ea41d0833904b609d459b86ad05962e065c38dba966f17641d083a906721cf439c8df51bd22d3431c8b81185e2cdc36b849318492e062e5873d0e72208c36c8cb30926281c2478892969b22d46f44b378b961cec503848f164e2cf42f685eb180d22d631c80a8843f349439e85b70b520ebc1d082eb1baa087c2778b4d165e2c3459b819517da37c44b987110c4e18a445a8dd0969b16dc2d484ef1baa37c42d485b10a861cdc6fa8d851bca1c44263852b1949087e2f283a1075e0bac10f80cd169a2c345c04b4d8b960ed42db83af0342002c0828b4d005604aa5a6c73d0e760ed42db83af20c2185210fcb4d04ea37541d083af05d6172c2e485c3076a16dc2d8821f1be22e2458680cb0212002c24d812b1753003c5d0ca2509852e260ca87111ba22e1e0e59138843f13145a682751be2087c21c8b8387a637d440c8711111621dc31a421f8e6e37d46c2871100ce2e0c6ee843d043d2e0e2e485c30e761ce42448675157a37b25c0c1951be21c446fa4b4d87420ebc17585cb0b9216ec2db85a90752096c19c80cd159a13dc24f844b02a6028a5a5cb37169a380259bcb4b166d2de60e58b2296ef18a464749df8e7a1cdc4ef8b9296c72f940ca4b5f8ec213c43564b5b8e761cdc0548cad0bd231225accbe10d0a32025abc73d0e76329c3428bec969b37ec2658d689697131c2678d6c96631cf45984b45a12a383a586cb0d1b752cf6531873d0e76224c36c8b27185a17bc60248938e7a1cec39c8892966f38642648d7696632d2c8618c4494c71cec39b80a9166e298c2f68c52962f2ea458b85ef17112b360d08acd01352cbe06481a102192c9606481a102bd2c8e85084869643172c1da85bb0766041c005809d23062c4e01280c695df1cf439d8aef17f22f5c2f58bd8962336940078cda961b37c41698d6695df1cf439d8b21164617a458d4ad9a13607ea566c5cb00162b2e1da85b7075e0414012812a958f383c6fc87370b6e16a44ec8d6b09ee133c5d14ab196862d142f48b3094c71cec39b8b3716b1298638886348b331cec39b8598944f1cf439d8b99172e17a45c349df990a18a463f45998b32277c34286831701277e39b873b0b3206543438ba293b306840514875914221d245ad0d103f9229e2f48b4c9133328c36c8ca490bf217c2e04895898a0f4a449ccbb16aa17bc627487f8e7206545e886d717a5208e36e86db00cd20863f08c8d0db2322a3f0c7390e6e304460b86d718291f7e39c8279181a1b5c60447d98b7616a42f1844a8f83109468947b98c5a18ac05447b7839643723c3c4250f0d1e9639e873716022bf43148ad88f3f26c42e0478998da31ac30c8b648f0f09e439e873918b2189c5b1861918b91de65c38c430c5230f23a3c1850122000c3a387788f0b06ec06983030231198e331866d0b9d1dfe1af81808e9b18cc20b882d10f91a362c2872a8b332e0c5d68ba08af718c42f5868c881311e415780c4880f101c2da840886c70d8c38544af838a03e40da448b88ee030a22fc739062a19a436741818386060222dc64d114d024e07d830d01250b062d185a7086505f60df80530aae05ca0a6c3070a1216848b781148127144409340678e6e1ce4245845b00ce01f439c873713be02a41da85b10752024c00a80b50016289c22f81bf0536118c0588acd0efe05f48958147029a22d40968c33162632e43dc83690aea0672049c093075e0ea439b87390b6e16c42618c9d0e76330416087370e720ed41d785b70256298c04985b10986327422d89df0752339c6ac80d302222b346ba8ae702f9116e006801108b5122e8a3845f159911fe32686ec88bf024c39c87370b6e16c41d783a90986327422f80d72149117e39c8737012616dc2d884c3193a1cec66083af07520b046ac428f8fb207ea056c28504b501b62ef80ac80cf01b4033828f08be0ff422dc0930e721cdc1da85b70b620ebc1d482c90256122c2618bcd14c6116c6ac445f851e01b404987390e6e1cec66080a90b6e16c41d983af07520b2422f8bcd0bd62d6c12880371a96130c531845b81aa3272147c28f08b5117e0498e1d1b5e1ce439b83af07521f7a22dc0a90e721cdc62a845f0e7633042828067078e17a41fa882110a2226c03680930e5a0ebc1d482c90916456c5e6428f8e721cdc62a83b50b760ecc00a80c5051e289a17ecd351a621adc69b41d18c9e1e7a055c305044d01b60e6806701261ce439b873b198202a41da85bb076601b451380c5015631542f4845b164902ae04987390e6e1cec66080a907fa00d422d8b5b0bd63872036c06701261ce439b873b198202a41da85b70b620ea4036800f0156060456681d107fa130c22d8c9d1c3a356468780d70bd601445e68b5b03b22de20e8c7390e6e)) (q (ReplayFast.packedGroup 6 0xed42dd85b70b520ebc3bc8249049e003c137800b01860f6c4ef87d987b213cc07a803a87b704f403e83b3076a16ec2f183a10516095c2ed83af049209bc06185cb049e003c005825b0bbe0f5c1ed803b05d61e1c8a28dcd1b8e2d6c31c8b568f0f0ed42db83af0192049a3bcc13d00fa1d842f183a107660a2c12d85df0bb61cdc3ec89df07b21de46e38e1f04ee2e74388899d1c451de63bc873d0e761e1c53147d9827a01f42f183a107660a2c2ef85db075e0f5c1ed87d91b8e387c13b8b3d85d616623b0c5a90b921ce439b85b10ec21bb437583370a812ca61d783a9057e1cf439d8739191e32448ab8bbc8f0f2ac46008a268ec316a42dd813d00fa1d8422985e10bba1e1c12d8201168e2e9c453848f167a298c3138b28968f1d843c3825b040216dc2d485e109de17745c948a396b232123c3c5b70b521d842f084ef0b7604f403e84530bba172c2d883a907420ce45a38ba716960324247800b11460814100825302122bbc53191830d1210cc6888b210f0e383a451c5cb0016177439e873b04ae30141018a63162e1ee4314877911462ac2602c3b3075e081c08481db005700ac1284b478b6e16a43b085e109de17745a382011727123c3ec8de8968f16dc2d487610bc213bc2dd813d00fa114c5a349f59726022404689f48ec304f403e83a107660a2c12d8bd30ec12fae8a28dba8ec32fac09e807d07420ecc145825b0ec217641d483390192123c5d48c05180f2c5c6f44c0597d617645d4848f027a09dc03e83a107660a2c2d485bb08a61cf439d8dc717461de45318ab1180318a44514ab18e7a1cec5584beb827a01f41d083b3051616a41d782eb0b6e13bc5e6899f04ee2f862cc8df0979b01f41d083b3051616a42dd84530b6e13bc5a3cdd5088a277a594cb3d0e761ce45a386d9165217ac60948a79c0a229c715499f933e37325d4c5cb140d2db639e873918fe320c30c8b6c974f37f470f84c71c292d4639d8b50974711146de4b938e7a1cdc5c98b9f973e189c5d14b51966e2cd65a885e91669267e6de84c71b851f6639d87d9133d2cc638886f700cd2c8622184451bf12c7e37b8dfe914f131c70d47d98e762cc486188a6827b349409e85e30b960ed42dd83b3050a095c58f800b0fb22f3404f800f04de031a58fc13d050a2c7c39b85c90e721bb419b83b50b520e8459080cb0fb206c40514b218e6e172439c8b1f0dda0cdc37585a90b62150258fc13d0bc2178c2dd85a9075e0ea41d08b1f050a2c8412b825b06722e9c176844b13b12e9e2e5800b0bc6081c0ed8bcc96a7041c589809a9667076c5d98250963f04f42f085dd163d2c8609e85e30b7616a41d483a1050a096c19c81510896028a58fcd391a6234dc45ac7111169267e5988c470bd62cca3e1c1d70b8245243e142d98392267a09ec5c90e721cdc5eb813d0bbe176c2e585c90b6216a41d783a1174e0bac6928a0700162c7c5a9849b093e0b645908b2f0a892c861d083af05d62c8216cc5c30b6e16c41eb8ba905b12d4e2ef83a1075e0bac2ed83d909c62c865868b20959706845654b1f8b96002c2ed8a070bbe0e841d782eb16a62c7c59781a107b62b2e565809c96a7177c6f883a907420ce42d885a90a7e37d42ef83a1075e0bac2ed8bef17d637a45f08b5297f31c440ca8a631b8e0b4c6b84bef97de45846c84bef8a56149c6c64b538e761cdc0548cb70bd62d4a5f0c73d0e761a243428ca119622d441ec85ed18992e9e09e887f16bf16c42d48545019a14fa43fc5df07420ebc17583a916be03340658339161a096c13a887f1ba2366470981cb009a2e9a43fc87f10462faa5afc5df0bb62f840648b1f87420ebc1758b0d032a16a42db84f30e762fd47118e2b1c3635ec2658b5717de18a42f58b5f163d2fd60ca8bf38e2237c25f0c3a907420ce46fa85db17c22f6c5f6c6391bd12fae39c819510fe1b645fa4be1a16637925edc73d0e7202a465986d918492f6639e873901521b5c648413d8b921ce439b813d17af1bb45e9c337212236ea5a3cb470bda310242cc3d30c662e5440c46e18dee170437090e310b12f362dd85a907660ea42258bcb813e2eee0318272975f434482647798e7a1cdc3bc4bad8e721cdc6418c850dae31f233fc7390e6e19fc4118c230dae30825cac88b10ed2e262948c7c9703227c3e181d291331cf439b8e0f1c3210f4293889896f32de48a08e1296f338ac70d8d991c262d0e29490be964f06543138bec959b413c4054abd8c2e09e23f5ce0f0e221faa512c2110c29228e2f78c8e9133415c5ca467f8e721cdc44c8c1c843f1b8c82d88a2827b349410f8dd50cfe1d842e5873b0e6e04f406481a100162af4356810705962c4c512809a957b172c064800b0342176426286a7159a041413a8abd02b2147c589809d08721db46e38dc30c72121c319887510692c4e8c183b50b760ecc5894abda306451a09ec67f0ec2176439d8737157a0b2c35684c5027a36ec3b6843d1c1236342958b788edb072c82f413d898a0ea41d0833904b609d412c825d0b5216c42a185bb0b6e37447118e1b1b322d0c00280f51aba2d7c09e876d007e2c9c10b8cec96bf37445a7c1cb0422437209ece230b7616dc09e876d87ce102c1e88039102a029405a889f1a261db4022816300b12d0e7118dd10b960ecc1d783a90742281c247800b027a) (q (ReplayFast.packedGroup 6 0x37d2370c9b31bf207f409e81f521b637ec2938dfd0b6216a436a853f0dc218e45ed46e1936637e40fe813d03ea436c6fd85271bfa16c42d486d50a7e072c39e831f0c721b844e587f31bfd26ce0fe813d03ea436c4d988218b6216a436a853f0b76112c50687e18fc2208c41049b38b5204f40fa90db0b76112c50f89b3141b10f46ee49b38daa0ea41d083390396170442b88a1141a09d413b89d91a4926be39c8737134e26bc36b89b294430eec2e7476d8d5213143b648218e721cdc41041fd83fa433c6fa85bb0b52112c0fe813d0776173c6ea864b1be21cec39b87111bd237b46ee86b722d91f462dd85a9089637a431c80a917b61c445a28bd88a870eec0fa81cb0b821edc42b8215042e22843e8904d161a032c588800a864b07d41d083af05d616dc2d484ef076609d41458b2f0f8507f62db85a909de07d40e5873907660ebc1d08a2105d6150c096825b04ea0a2c03e8b2f161a2d2c0ca81fd179e2fc43eb836b0db20d0c42283250f361fd445587bb0f8638046628d690e32067407747c383ea2c341d083af05d616dc2d484ef16961cf43e145438b6e16a427790911baa37d42d485b12122150c33f8a23911a37c2510c5b70b5213bc0fa873d07660ebc1d082eb228a375444c827505162cbc5868b4b0f872c9c3e14899a28a0cdc2db85a909de37542dd844b1bea16662d885a90a7e07d41d083af05d622642cc87b9111a277a50fc13d0e761cdc2db85a9075e0e8417484f10d61283639d8737102e1f441e98b15209927d61f683ce911b131c6f247c3961a2d2c5d747a5827a431c2e2813d0e761cdc35586a90efb0b2c2628bae8ef321143be45e583921f0a1edc4cf07a504f61ed85cb0ef20ebc2f185e50766176c1278249001e002c06683a1027a01f41458beb04b51de63bc85e5040217741ed85cb07660ebc1d4825704b61e940668b3300151e962d485bb027a01f43bc84530bca08042e585c90e7a1cec39c8737076a0ea41d0912d15de0ce43758b210f4a002c4468ab1144e283451047a58b5216ec09e807d0ef2114c2f28203040217841ed80cb09262bc44ef4779827a2c8409e807d07420ecc145825b04ae16a42dd84530bca0f6c2e585c90b8616dc2d887790f4a033450f89f502a6127400581db1741287e2ec8df093eb04f41d083af0bb20bac03e83b30516179439e873b0e6e0ed42dd8a6313ea09040628a1e93eb0e841d785d905d604f403e83b30516298c2f2873d0e761cdc12389f5143f288c510868517c927d62f285cb004e002a3d2c3a1075e1de42ec82eb027a01f41d9828b04b616a42dd8453228a36f46e689f5162e41ba3bcc13d00fa0e841d9828b04b6095c2d485bb08a617941ed85cb0b92170c39d8739076a0ebc124877904de07640ed80c30cee1e9489991448f4b01f41d083b305161cf46e38dcb0f4a18e45be8085143d1de62f2813d00fa1de45d44af1876a01f489687a5162e365c0c28d76941b2bc40428a0d0bd2287a578cafd0bd22bc257fc2771b99288e58080851445288657f808514411d1e0248746962f1cec39b8b1720f2065258bc6830d122f9a558c3b50b760ecc062800d018517962f285dd156237a2577c5dd1bd12ac62f285e30b5216ec09e807d08a62ac4590876095631794446c5e30bba123a2f2c13d00fa0ecc1d0828b0bc91d8639e8ab10ec217bc2f58c3c8ec31cf439d8c8f0bda30fa2f2c13d15de17942ed85df1b9a387c13b8b1707ae1d842218e0e8bcb2bbc09e807d0b7616a444685e51b9a17642298ba30ec2371a2f2c88d15de0f6c09e807d0e7a1cec39c87370b7616a4867845316422e743b08b9b0bca176430a8e011c56383c1f386d70096435a2f2c13d16420f6c867873b0e6e17946fe8e231c161b5c025841b104e228440b87d107a6426458ac4c505961ab2577c3db111a2bbc2ed8b3d0b322c541ec90cf162e371a59ec681075e0e841754b158bb60f6c2cc83d909c62c5c5fc8e2295df2234340813d00fa16ec2d483af07420bac2298b2114c72dfc39d8737173a1a145cc488d911a36ea4fac13d0b921ce439b83a907420ce46c086eb0092147c20d8dc0914b032c086488d84ee04f243fc3d30d1e206c3ecc87b1119075e0e481d68f0f21ec45247618e7a1cec58a8b990bd62e5a1edc3db098a04f403e87610bc60e841d9828b0bbe176c2e583af04ae096c3c387d90492093c0ed800b07be1de401b82eb0216033c19b815510fd1f6609e807d0ec2178c1d083b30516096c5e987610bbe0e842f183af05d61e1c09e807d07660a2c1ed84c50bb62f8439d87370f7209dc6e38dcd1ba21c440548c930bd62d223c3c13d00fa1d842f183a107660a2c12d82570bb6172c1da85bb075e0f5c3ec8249049e09bc0ed800b018600ec3c38bea8fb304f403e87610bc60e841d9828b07b613142ef85db075e1f6413b8b17167a387a3ecc3af0742371c6e68a630d120bac5774779876a16a41d081b3019206d21edc13d00fa1d842f183a107660a2c2ef85db0b960ed42dd85b70b520ebc12b825b07b61de4124824f04de076c061800b168e1f6421c89f4968f0ed42d483a102a206ca3bcc3db027a01f43b085e307420ecc14585db0ef20f643dc8c068ef30f6c09e807d0ec2178c1d083b305161cf439b87b9173d0f6e09e807d0ec2178c1d083b30516095c2ef85db0b96) (ReplayFast.packedGroup 6 0xce40d0809d081616642e3860b0c1a00d42024599827a36ec3b685ce8817068406485cd0eb107f60fe840b00561f9c8b38b110b32229c7098b331a7116666f885bb0b621c442a1c0670152185c2178278881716a42dd81fd08a616dc27783b307420a2c5318d25179a16644cf41fd8b7616a41d483a1089607f40568af1067107f62d885a90a7e16ec2258df507420ebc1758543141a16dc2d484ef175a1f845a58b2f228900ae6ea81fd00561cec39b813d0c9e1aa427284c50e720ed42dd85a90742102c23f86eb21b60cdc28f81b108961d5c58883d3102e22844138d251bba012c20d4757850a028a205cde903fa00ac327813d21b6102c39d87370d5213142d485bb08a62c446fa8d251bba012c1e988171142209c589440b827a0eec2e785b70b620ecc1d783a907420a14056825704160ce40ee80cd04a2002c013800d01361d5c2618153093907f601581fd027a1cec39b85b70b52102c32687618d561aa427882e71b75102e015813d0b6e16a43b0840b111a13c41738bd51bea16a42dd84530b6214fc58889c58e7237946f68ddd0a4e1bdc645488d8056102c3b087370e761ab41738b111119269e29390bc911b37d439c87371bca359c26490bd07a6205c45088570b82271436b89c68ec300ac09e873b0e6e16ec2db85a907660ebc1d483a108961d8414283250416096c12b80a3013e0b9c19c815109e21aa42e6800b03b62c523b0c5b10b5214fc2dd844b005607f439e873b07520e846e38dd11b86287c6e08527104210f44d38c8719120ce42f580c9140e2d0233fc445217d123e142825b07520e844fa8338881707f46dd402b8cfe07f409e87390e6e0ed42dd85b70b520e842258dbb111a0eec5638b111bea19442e786eb0a7a06cc6f8848f09ee124c0158de90b7616dc20581ff168d102e09e820b027a173c1d983af0016102c12b81e304a200bc0068a270eae18a4594402b827a0ecc1d7802a891f123c6f488a30e7a1cec3b08b0103fe277c513868316ed2b1e1dd813d07520e845788ac70672194459385ce911b07f433f8dbb0b7616a422587390e6e16dc2778a5d16222cf444683370dde096c28f8b3f1693228c6f84b3f8b6e16a427785bb03fe2cfc5d38b4788061d8259fc73d0e76320463f8b3f0bd642f470a488d9be219fc2dd85a9089607f46dd8a5d16222cf439b87390b62150437785b709de22344ef825316d92d162d485b10a8216dc27783af07420bb45a588a318fa386470785291b2d2cf62db85a909de1cf439d8e2b1c46229c4518c8113be31fc2f581ff167d29762dd85a9089604f439c8737076a16c41d983af07420a1419280a3013e2bc410582ed01fa150459e86eb04ae173452e4b3d8b7616a42258e13228216a42d885410b6e13bc7098e1b114e2e246cc4b27827a0ecc1d783a1050a0c94051809f04ae082c17680fd03ba002c58ac02704a1228e58b873b0e6e228a015c00b041a04140f1802a96031cec39b80a9192617a4621467f8daa16a458a85bb089619fc1dd81fd16022b1c58887e116be2c9c6f44ac7827a0ebc1d08285064a028c56380fd05d92c560fe867f0b7616a42258b0107761b541d483a1067203345788b11162a37a2599c04b20c52c9e1dd8b1597e6102e39d87370b7616dc0548c930bd617a45a4840b18852c4e20d863917b12bf639b8c850e22383c69b804b15f92c46590843d1a552c0639d87370b7616dc6e38dcd1b821c4421e80a9192617a42018c4295fb2eb41e9851f0fa12bc609e83af07420c943e182ec95df0944013809a958f04f41da85bb07660a1404f8255041629760058063004e031a4fac13d075e0e84142832504160bb45c881a116a6002a45ac711169919fe2db85a909de1b540fe85bb0b620ea41d0844b0a7e150c33f8b4b174e208419c87c3116a38647078d37087a149c02589f50fa341b420d47c3850a276233fc5bb0b52112c36a83a907422eb433f8b210f7210f419c8d2b1c1e0a143888ac68a8716c42d486d50a7e16dc277899f1b8210f45d64325850a083a0fec7390e6e07f42e28543064a29747024325864a04f40e581fd0e76171439b86ab05961f0c35443258a860c948678df48f8713143e843258b6e16a427781f507420ebc17585430b76112c3e189b3064a2cbc5318ab1866e096a531c8a7179a34924d9d09116f11f0e0fa83a1075e0bac39e8b0d16c61f0a44cc28b04ad1f4644c87d107a522660e58744843f1c4410f45439baa07f40fa813d0a86436c410876d8b8a1cec39b813d0d521aac0fa90db143e040c08085b10b521b5429f85bb0896171c1da83a9228a0564005876d1642349489b809c8edb04f42e2873b0e6e1db23e8c7b92271150e36a85b10b52150c2a291450fa1150e44c81cb0b82215c450881703ea0e841d782eb0b7616a422583b31366150c1e983cf098a2c5c1f38b2f1c3e0a2c6928277144d150e2dd85a908962c848bb8d250a86272e13a89d89133226441049b387420ebc1758b0d17e922668a283251131102e8a7840a8fe709d488b47598016027458981050d3e041a370d091066e11fa0fec6e10b7616a422581fd027a07d486d8a1f0b621fcc23f8e1b0a7e384c3ac8e231b3214a48a089b28eb30ecc1d080c902be1d6412d49b38e7a1cec39b8c8d1912321c2f586290f6d11fe39c873708fd1fce3709145066e))))) (q (q (q (ReplayFast.packedGroup 6 0x2ba08cc1bd023104560de8114822f06f408b47018e621c023dfc8510f7d000e3fc80028f5b1fe43d6479d8ff21e723c8c7f90f211dce3fc87728ed71fe43b54465908a11923cdc8450f351e3e422878e8ee321143b84769908a1da2418c897107d1fb644b87ec904322ac42147f591561fd240bc87b11051eae43d87aa8f1b21ec3c64807911621b23b7c88b0edd201645088628ecb22843b24803913e22023ffc89f10c1170642e85c08b43214c2d047fb909a16823f0c84b0b411f7642485a08ea7211c2d04465906211921cbc803072d000e3a98002833306e40cc419b8372066a0cec1b9033902c60df80b083f7072c0fd41f9839607e20cfc1b9033d12be2c684ae8eff01ac3bf468d8e6e1a323d2c73b22050d8e39c83628917071c2454193837e064a3cfc1c922611db6188912e8ec300448704759862243da063c1c7018d03060e380c0818b071c06240c3838e030a0bdc1c302f506d60e081b4836307040d846418e7a190231fc73d0c7d126e1dd849a89330eec24c44978776125a1f1c3b907c50f7e1dc83de87c30ee41f0449d8776127224fc3bb093d04ae0e2812a824b07140924127838a049a386c7390e191b4e39d86d28e571cdc39546d18e761b42367c73b0d9d1b3639d86cc835f07040d741b3838206ca394c7370e511c9e39b87268e4b1cdc39247238e6e1c8a385c7390e151c2639c87088e0f1ce43834409838e1022049c1c501251b861cb87ff0d63225c3ee4599872e16848858804891f15ac217447f8b822e0442a44558ff60e5a229c397100e2012227c1a101390ed605a807683fb072c84b41d1898e269a094c5c120a221da015c4550b4e113a014cdd503fa04a4014864f005604f41dd85cf0b7616a422590db0742074427283b508fe0cdc0d887570ba6459c3ac412982523752193c277088a1d1a094c029025200ac3f391670b7616a422581fd03a213141dd859907520e840568757064e054419c412983fa00a409e90da805307f41dd802b027a1ce439b80290ca21bac2e7851f0a7a174c8b381291b1237e4205c04d211d04a6014802b027a07f41dd86510b9e174c8b385bb0b52112c8678dbb0252032c1938b11213a228440b889503fa1944065802b027a0eec2e785d10b6e16c4247432787660ea4142800b1796095a094c1fd0052433c39b87390ca21bac6dd802b027a0eec2e785d322ce16ec2d4844b0a3e16dc1d783a109ee0bb41928b11114634dc707804b219100a6015840b00523814700871100ce1b8419340298056102c3f3916700520ebc1d0812905da2c4422984c520bd114e0fe80cb00560eec2db85b108a617142e8848e88a700ac193c7e7027a1cf439d8326825304f420581290056083411c86b10fce459c01484530eb313142cccb1120bd114e1da85b7075e04ac08441298d6200ac20587e722ce16a42dd802908a607f41da85b7074213dc0da8b11114638ac69b8e0f1aee2bf402581290a3e41da094c3bb076a16dc1d7849f0b32171407380e910b604a451c46b18b5216ec014845303fa16dc1d483a1019603345af84f706722c4445186b0891f130c24d4029881607f41dd802b027a0ebc1d0832505da032c005813d064a0a1424781030051102e2058dd48dc3174458f440b8b7616a422581fd077600ac09e83b30742102c1458d25164237d43708759098a12441e985cf102e174c450916721391d662dd85a908960e841d7840b05d634945908b488dc30e841d782eb0e721cdc1d487e10672033437084c507a6205c450882710ae1d647078aff00962e745d286d717351d6639b87110f3d1b861dd813d093e228c2e28dcd15fe431a2ccc739032a2fa436b8be2881716ec2d4844b03fa0eec2db85b1075e0e8417585990a8a2d7c20583a1075e0bac5978df1161a228c0ca843d0e22384a2ccc5bb0b52112c2cc46b19c56383c21e87e08b330e841d782eb075237d46f88ddd0e2210f40ca8b170fc22c345c189cb0671102e27b8acb001507f609e873b0e6e16dc2d481fd08161934370876088173754015840b0b6e16a427781fd0daa04f439e873b0e721cdc2dd85b10896297458885990a820cdc376825b0b8a18340ff8b488c2741743e24599881607f436a8a5d162216ec2d4844b005616dc277813d0e7a1cec39c8737076a0e8437786eb066e17140d98b450c1a216c2cc81ff1446277a2ccc3b50b6e0ebc095810a881737540fe83a1075e0bac2db85a909de1b54015813d0e7a1cec39c8737076636ec0e589b3066e1bb412d85c50516182c3068b2f07ce08445a58b0d051d07f60fe8dd4864f183442d8326879709cc12b41fd827a1cec015873d03fa1cdc205861305ce1aac2e2860b07ce1f9c35884c50b32459c58883ca8c2716a40fe840b0b3200ac09e873d0e761cdc2db83af074213c435486ad0b8a183488485b70b5213c42dd84531622277c6f284c91acd166601587e7027a1cec39b85b70b520a14192820b05ce08e427886a90b8a0c9a014c13d0e7a1cec1da85bb0766095c04d8063018e009c0148612881707f4015840b0eb2374469c8b110b311d6620585b10b5214fc2dd844b03fa00ac58889af115a27122ccc2770f49102e2dd85a9089607f450f802b07520e842058dd11c2645043d2827504b6276419c440b83fa287c2dd85a9089600ac09e873d0e7616dc1d483a11042) (ReplayFast.packedGroup 6 0x1b5c37c86fb060214fc37b85e7027a1cec39c8421191e383432586751a0e0f8a180c73d158210b40b8414986da1be4282872d08b21d4c8b5875d0bde187437b863901521b5c36a83e70e7a16dc2d885a906021fe429f8bdb0292420458387130d06066c64f80e109e51fe61b6861d0c7202a436b873d0b620eec06687f9029e2dc43bf800a8ff30db431c80a90dae1b6436a873d17b642043418c1f1a0e0ef460d430191361b542d885a90d02075418087f91a2614fa3fcc73d075e0ea45a88b7122a22f1a1b6c63901521b541f3873d0e761ce439b872d0b6216a41d088931976274c4ea85051a5614fc65988230ae62fbc83e8c2f025a21a430f862108b2153c12e8a5f17f62b240a48b0f03720ddc1b687530d5a45ac0cd80e10ff2095a5fdc1bb0696015c427436d8e5a16ec2d481b906ee1d4c8b5819d033601f4070845106d9297e39e87390b621b542d4853f1966153c5f7812d015215cc39d8cbb0e5a16dc84087130d0a1a0c5fd8ca909e6038407d810314be2c3c0de819b085310a42d04d2b8e721cec39e8639197627544e9813d1a26173c325907d10d2187c84086b708423832692c4c5090d1a2e388868a9a2f04f41f04897827a225a689c06d00512e265c4862488ff072423f4d11842a07e2687c22d03dd342615a81be9a0f16c42d484890a7d340610a81d321b207e267dc1f921a6219a67bc00500520ee42d883a9225644a2679c1c9197133b60c0815899cf20440eb4ce5903a0f3a671c21119bb09740e94cdb85da0832668c5c50dd9332e253885c998b16dc2d8848909713306024874e997f2f541e14cbd8026002a65cc809078532de4168418996b45743ee4caf82ae018404d4cad8a4e121a64ec7d9210d1a7e34f8c9c995708442fa4ca783964162652cca522a6385a652c4a70962354a3b7c0430edd328e71187111c3d328621c8414993b0ebc1d082ec99371f1482781fa992b435420b4c93845a082a647ce0b07da37e2646c3ed1911322e8b983ce99130f3c5be8814990b0fb48a5414787660ebc128800d016a01d400581470135320e2d685a50a2e14448904c818ab6151263fc2a30c8131f61c381b298f700dc18b812a98f3144c28583dc98eb18e45c4862298cb194429e8c55819a1272629c3e70c1d314641d8486914f176c45349df84ea277a627c43d082d31261c082ec988f20a420b4c459ae235bc1db4c438a2204aa620c70122ba44625cdc421173530fe250851f093930f6165820c97c3174c12083fd17c207bc1f082a916ad30ee16981fa9867128424d4c318a7a03345c04c2d84ba429a615c4392269308e1dd91328f4b0c643d24c2186b20a741db4c179a12341c1db4c1588422232609c6b70bed2e865d08e62981f129c3304c0da0d2218a603c2a90c81301612e90a703f52fae2ee8bea9803041428884ee97f31bfc2a8859897eb131c1e84bf388d60f825f5c22f04152fa61f9884a97cf20a420c4be5847e0af48ac4be38962218a5f0c5d304820ff43074bd989062f561f38bd3898a0f8a5e7c4170c3618ca5e6c5db07c12f2e8898206977b1284431453789c644d41f1846907c62e041fc8536975b41cc5b6882910c12ea6328849d0936134c29b4ba78de21bb41c2868c974b0d743864ba3861e1b3a5d0c3ef10952e7e1e082f39022074a177c2f307360bba5cec3ed07812e6e20c851f093a2e6625083c4972f1adc169868e9727085c0fd486187ce21825c8c51f098a2e0229bc5310a6e16fa5c4c86920f92e0e8428b3e9703194424f4b7da0d20f025bcc483106e20cc4149069082e227c1df4b7787ce0f825acc5dd16b12db63a083c096c7207459e4b5b903a0f4a5acc23705b608325abc46b0c812d4e1ce83ab05d92d3640e83d0969718e42fa4b498466082a5a3c6490ba2173a4d7c529135d2d163b9881296832fdc1f1843907ce222a59fc21303a51d163a28b3d887a0f4a1e6c43d07992cce20b862b0c450b46169904c859b0b44166859896531d141e84b2788422ffa590c50f0d9d2c7e3fa9118962f084c3db4b1587da0f42589c3f107a12c4611681ea96031adc32f485d90ba170257fc43f20de105a57ed0bb09052bc6076879921892b2e37a8624958f068404d4a63841e082c0d38a5d86160bb219ac4a91e250cbe1978334944f0af41159158944711cc0624335866a0eda50fcfdb108e3b72506c3ef07a1218643083e0940f108425483c493eb08740e949df8596083a4e5c21103a52716262843917ed26ce29483e107c610e426289af883643ac42449a78422082a4cfc829083522ae41d87ca914f0f84451c3e7078122861b0870c913f0f9c44bc43907c1225632487030de1223625488568edf029c839876f00b9222e20b8883a0d60f02440c80d100e189243dc2b304ba07ca43bc8890d1d21b637a86370c3d218e21083c490c310e420b485d9076120a42dd0eb0831215e24190ab0789215632490de90a7109420b48518c6e188a426c41720d60efa425c421078121262948486908f10fc1e948458d22121c387851f0de505360de814c90870eec88a483f8376439a3c2c5030f091fe618591088e3b1cec87e46bf8e661afa35ec7330d791ae639986b882e306ec0b8416f837605ba0b6c1bb02d905ce0dd81728d771cbc38e41d58e661aea0e9c1c903a506fe0e481d4816706fc05940af837e)) (q (ReplayFast.packedGroup 6 0x15e40dc83771b661af4448889d1166114c35d826313a11c6e39e873b0c2a2fb4389c4b9043600a42e2813d0e7a1cec39c87370b7616c464887130d520f5430a88931c1610842178c728e2716ec39c873d0972086c64880670052079c2d8899d085e31cc84087110e26108438d499d8e7a1ce43108c730e721cec39e8cbb00ce175c84086150d060f54654482382aa1baa310c5bb0b6210ba25cc21b0052079c2e2813d0e7a1cec2dd85b1085e377431085d70c2a0ff425c80a9104610846388b3918b20f5463386831b6633a41098b0f1b99208e09e873d0e761cdc35483d50842316225cc3e70b7616c421785c5027a1cec39b85b70c2e208c354806d07aa12e462d915518ad208e30c86170b7616c42178279133a208c7138b6f1b6d208e2e287390e6e1bac28f84151052459c82c46218ba22fb431087370e721714375851f1bba16ec2d8842f0436108439e89970925188605485d11bba16ec2d8842f043600a40f3873d0e76208c6518621133b1c4436b8db3210207242494823815217442dd85b1085e1cf42d4806d0a7e208c71184210dae31aa411c5b10b5201b429f85c5027a1cdc39d86a9015216ec217873d10461b5c310c71318e22ce431085ef0781208e39e8c8707aa2cda38dc5d10e6e1ce42e286ed1c16079c6d481c9043604f482c8b95222e09d4105899d1b8115f6026841a892741c420a41558b8a1ce439b85b10b52124c5af854102aa1bb210dc73d0e7216ec2d8842f043609e42be862718e5086e210821a8afb16ec2d8842f157a10e4014813d07c20f9c2be4621932e20222bec5bb0b6210bc39e8997229510ae210914a884f441c3f0421b887200a40f3813d0e7a1ce46638da916a2019c313857d16aa0f841f3821b1c1617447068427193212c46a7442783ce36a40e4882284371cf439c85bb0b6210bc639842708561cec65d83050bce086c2eb871b094219cc1e18bc9101a073c40386208e37194c39c873b0e7a32ec033872d193219e428082b30eba168444d81d50e361794131845296a316ec2d8842f16a22af63138abc96a3079c6d481c90e7a1cec5a88e0d0bae18541f3914b0c3a2dbe0e4885f20fa42bc83481d70cb60f0a5a8c1e71b5216ec2d8842f039210e439e873b0ba2382c5a8861d167231c42f7914a96a3079c6d48029039204f439d873920fa179483482b30cf212845bb83c2825304a45304b2387ce0f0a587c9d50415154e25383c2869b327434541e78ba617541a68e0b0c72079c7058e0d0e7a1cec39c85bb0b6e16c465d88930d6e100c707806d1c1212e42538c9883cf16ec2d8842f0baa38342e98e0b0c722c3c2168d050b8a1cf439d87390e6e187437b8e130dd6154c2e98e0b0baa38342e2813d0e7a1cec39b86b70cae195470786a9198a2f040f38b6e961f1cf439d8b0f18e22ce44cb86550bde2c8a1a6c5d31bd210841a6455384de2dd21a6c639015216ec2d8842f0ba617542e2813d0e7a1cec39b872d161e31c459c8997060a17bc61a8b5119922e6462f85010aa60d3471281d50d52226c8258c590afa10ec3ae434d860a1c4438d8c75069a0a446204b9989422c8a5a8c73d132e1cec6388655164741f483483be961f1cf439d873918e62cec2f58c768bdb17b40e942f385e60f0a57bc27504ad2b26054861700cd274683e8c7510d2387c31285d10dee38924d9c1cb2136426244bc4cb16451e9e02487a6909f10fc86a91429047128465c414f805205260a4814f1be91a3e09e90911b02370c6e083cb809a26ca0fbc26f002207ba0a7c1f70796053c1f388970e7a1cec31c89cf027a16c42d49059213a2e5440291170be609d41088ab1041642442a08d811b8614a465841f78772053c1f3813d0e7a1cec31c8897139e0f8c26285cf0c9a416484e8e0f172a201444491170be61a3c13a821103ee082c6e043cb87720db20a7c3cb00520ee40a7851f104605246fa40f581ea049a411c13d0e721cdc2e786ef0c92193419b88232122373234fc2770f6d0f2e1e5802907ce04f41f083e30772179c1d983af13aa082c1078251109e002c080869f0b9d213e0ed8256879700a41f3813d07c20f8c1d983a9109e27444ea8ac9001a0f2a564c5bb027a0f842d4845113aa0f8c42783b3075200ec05a83ca93a30f9c014813d07c2274452fc20f13ab16ec2d4828508a127461f38029027a024c1f1484f827a1fe411680930419208e35b8dec8ff3003c116803e891b003c687414f829e0524389802907721232389c4211c251236210813d0b9e19243268e0d0d6e42020a7cddd0bd20f9c09e814f0b8220b420a843907c200a21b6c13d060319442e7414f8e7a16ec2d8842f132d052639e873b0e721cb42dd85b10b521b5431c80a906da1b6436b86f90df61bdc0a483010a0a10bc6358997181614fc2a285c1029e054c096882d15762bdc2bf848d0e262eac706471383761d2420a804708ae213a246c73d0b7616c4217899720fa41a45cc43018e7a1cec2dd85b1085e31c20a4c36d0c7202a436b86d50e7a1cec0a48cb10b6216a429f873b0e7a274409e85cf0e7a1cec24683bd192d05261b6863901521b5c36a85b10b520ea41d08149025a151419c8bda829318e4054871506da1c4c3fc850508b21be439687dd0292439418047f98842331a389c4211b190c062d886d50b520f9c31c80a906da) (q (ReplayFast.packedGroup 6 0x32c06485cf0c9216dc2d884bd0b5215046a58de51bda42cc25589b721451c560368d668df715fc1bb912680db01b41d0c4211bb9052609e873b0e6e4432036c5bb0b6210bc1d0806d0e7616ec2d8842f133212e40338029006a04f439e873b0c1630dc0a48e22875f18e44e743a180da038401483b9006a04f439d85b70b520ebc1d0836d0b9e193417684f317ba2fdc37d8b0c8e27129c42b443388660f12280d09d100a2d2a036c06700520ee40368df506db00d41b6406d80520ee401a813d00da43e4280406d81c20ebc1d082ed0a0200a409e80e10b5216dc2798bf70df60ee403680350e720ebc1d485cf161a19241618df10d062fc48ab8bb08df704f452f46f995722bd40988c088c77033429e81588c03299456a813915a5151605a803a8a8710443a84523866e0962280c0671be9078e0f18bc089fb00a4232c3b9001510a62ac817282ab1d6c3da406d8b7616c42a140679bba108423285bb0b6200a4033842f04f21c4401a873d027a1cec30583e70c1a08446ee86d50b5210a40aa853f00da37341e0880b101a413c41481f90f721052214c4650b7616c40148067085e09e438b8715006a1cf409e873b0c16377439c872d07660e84291852d0dae31cc63b86290c76189c5c78c5d051602641ea807d15f231a40dc819d09fa10a2232c067006a1cf409e873b0c160f9c6ee87e71096459c4044279959209e20cac73d0e7211945b28b730c2e2dc20aac73d04f205540ca8c6b04a618a45c5446584ba1cf439c905302a910ce0e488088153072c56c4067805202a40368035077204f403388b512fe389220fc275042e07e2033c6f700ce00a4054806d083e1cf439c86390e22274c82c88072102187a20fc029015201b470f841f1662387220fc02901520ee401a813d12fd02a60548de8829f41644149087213e180420a40a99bba02a42938de48153379401a814f086616c436a85a90a7e15146ee8029077204f439e873b0e721cb431c80a917b632c465989c90e221c5438b86fb0dee1be484e90870b82428c402909f0a02002c2fa8cf7060a121c56081d5098a06ec44d889d17ee1d742298439083e0a5c23244338b621b542d4853f0e2616ec2d884331bba1e2438d8d0c8f1316ec2d884331bba108439e863918d51c6e02384250832265483847138b7616c42198ddd0e7a1ce41d983af07520e842938e15182e109413c86d70c7231ca300c4391a4a2fda2a2c73d0e760ecc1d7913d001a00446268c4b04a217ac59a4505801a308a1fac1cb099e0b4c14743b589da0baa112cc2902622b120f3c4e3093d078e30c8b5c832b1ce413c8c6d0db21f7a0aac73d0e721e2207ac869104900d62e385c5027a1cec39b85bb0b6e0ebc1d081e701ea180431081550baa07740f181e1081a08b428280350016089406482e90d522c340ca8713194626746f6403581ea18840f3815503c616dc30085bb081a00d40ee8077076a0fd468243b58a0a03d431081e702aa07740f185b70c0216ec206803500ee16c42d4854503c217541da871b0e7238746c986f7084214b4636471b8e7a26746ca8639084214b463543b59c4e1f041da8e228a0b079c07a860102aa16dc2dd840d045a171439c873717ad089609e873b0e6e16dc2d483af0742033406484f305d21aaa0aac0f503ce0ebc1d9860104a200bc12482250a0a0552389c7eb1c25141601485c70b8a04f439c873707520e8412b8259001627540668bf710460ce20aac0f5075e079c1d9860104a200a4112802f0492171c2e2813d0e761ce439b85b70b520ea41d0825704b2002c4ea81ff17ee1aac0aa84f30dd6032419c422583ce03d430085d7075e0ecc1288035005e188439d87390b6e16c41d48c6f2252308c53e40f583ce084407a822504ba077423f8da8844b16ec2d8842f005203d40f38211027a089468283f51b5209940e990850a0a1c4c1f045059b82072c83e43f58baa174c0f08e0d1c1610b41dac6391125089601481e7027a16ec2d483b3075e095c1f0845113aa025c0a380770022091a0a3c00d076903d60a385d303ce084409e85bb0b520ecc1d7802907c2114403e80f504ae0a1404b8247002a095c13a85d1044a1edc6e542258b7616c4217842104ae09d401483c70ba6179c39c8b0f0c762af411287b71b39089638d8b691872286c1328505032608941fa40f58b7616a40a385d303ce00a409e83e108a20f8c2e383b3075e097407a89d1048d03d61d483b304e616dc1d780b5001a03d400549d18ba6174410889d513a211fc6d849d18b7616c4217842104f22c3c31489d0961f16ec2d8842f0ba617441d783a90592224a4e8c4210e761ce44a98b8f171a41f432a8c0c8e37195c32a82d8828f079c2dd85b107660ebc4e885d5085e092438d81e70b7616a40a3802908a2345a0a3c3a9076609cc1d782490b8e0a140a349d193a237a255ec73b0e7231dc30c8b6693a337b40f385d703c216ec2d8842f133b18e421088938e7a1cec39c8c7318e2195c5dc40f581ea00ea38dc0291a2e1c4e4ea8256843714a424241e784361084389821b0c3618e40f38da91c1607242e88e0d10be42bc3cf8d4e89730f9c8a5421b8972019c38986290c7218f410d802903ce171409e873b0e721cdc39685bb0b521c6c3108c5d171e2cec63b899b08a20f5404c83050d5231a457c868309fa) (ReplayFast.packedGroup 6 0x248c7c38b371fce149c38889cc966f0cdc37786f304b2192445049238a5206144914b3183922cc476e4b35865a09624e4c9c913ae1b744c34b3183923f740e58fd30bc62fdc21c83e307ce212e4258421101a20a48a1403784220f9c0e4810f006e008c72f4b0f802e23d246ec8c50bd6237257ad1171fc10dd62f183748ef7095c1bc830b05190dd6105830b04b60de4194c37504b509ee0e481cb1fa609ec1948ad515ea1dec7ed8af98bc62fda57ac3290392072c7e9827b13492b561c181030fef16340da477b8fee2b544c0877b0a3e0ca41c181c903963f4c13d8af5036606d406482e702063f9439589a3098e26c47ef86dd17023f9a57ac7f715aa26043bd851f039216342c989a313621b747f386f30ca219347ef84c71fc91dee0c181c904f61dec76e49a5870616440158451036a178c234810307c51fde0e4827b0fdb3b742218fdc8653072413d8edd03060ca428f877b8ef609d47ee800108861dde20d877701211dee56a825a86532bd456a81c904f63b747ee84430ef626044d2897104b60d940e4889303963f4c13d8edd1fba110c56a8183000209d413e828318fa02440da812d0ef2038443e86350e1e1b747f383290dde1fdc12c83610fda0b1c17a82d48ef707240e58fd304f63b7457a8fdd08862b540c18001005611442f1820f08d209d414183e3012206d426284ed09c61dec3bc8fe50e563f7c84f887d14c2120c7f386f30c92129c7f14ad583923f740e4837d04f62b5457a81b3066e3f9c0a981cb1fa63b740c1800108862be47ef852708362694413802b219a178c107827501212be60e4889303963f4c13d8edd08862b5457a837d03660cdc3948fe7065605440a981b515f213942718fe500562c3638889b095f3042424f85c9041e083413e8317058d2bd60e481cb1fa609ec76e85910b1a161c2c98fdd088626c44d289a312e21a247f285e10d6619343278fe70a4e3f7a56ac1c91126072c7e9827b1dba060c0008ad504ea094c57a85911fba110c0488945219a1de4413887d179d2bd613e837d18fa06d419582db058d2b560e4827b1dba095c56a85a70b22164c7ee8443136225543148c0713512b561a9837d0392224c0e58fd304f606cc0da8ab105b60b9c7f38729051a0b1c7f2820b05521c442ee89d715a718e47f04ac98506095255ec27104b11f961c1820e84f707240e58fd304f602b236dc0010bce18e431f898713a6188c36d8cb710dd09ee0e481cb1fa609ec10882850fca0eac11b823506320c2c7f08e5f041e178c2f08fdb1fca0fc40e48fe10c7e18e45a58977139e21943438b4c8fcb0df40e4889303963f4c13d828506eb095c146c2a506a60b1a13dc1c903963f4c142807d1126082c1038a1d0bba178c2f082cb015a095c7f08fdb1fca0d4c55e80e105b603dc08181ad058e1cac14682a9054e18e44ad88db1276275c47a89c106060dd400b84ff04f6045c3d087e4957b060c0e48f5b099e1fac21e8fdc957318e452f4a9189620f0a53ec22f14cb17743084a5f921e01444a64a498456170c2ea85d3041a3bbc776863f05ba0c3c31c8ef10d6e273a50ec20714370de412d49d584d2095a449c1cb038607040e38db911261d844e88cff19b22754053899d1a4527564ea81cb1b72224c4e88cd91a9216e40e381c1038616cc0e288c1117e034c08888d51aca032408380f302b127560e58db91126274466c81c3038e1d8467f8d491b06058c4e288c1014e348a4e8c1c7038a003c1168038938b071c0e0899c936f26641e2499d850a026a347c5df0d1d26668558484932b12a485148b5842607e45c187ce912707246d0485788d60a8c88d482387da17d41e78811903a21923f9c5e307c11fae07783d30fcf1e7440f47df8a5a106a3e0c2a717751ee605a800d028e01d41af91288f13031c15082568e831a6c5d1473d8a1e1b422cfc5970b3a167c36c836b18811cee06584e50c9e126a38ec3190e391ce606884ff02291cde07b81268e5b162c1c286a50e4d1c6e28e831b02551c5e286851b02111c5628e81268bf3446c38585f9168e1c32374c00d03011a3e2768bf68c432ff408a45bf8a3a1b4a2ddc5d303d916de2e585c70c1916c612b837b04b116a647688eb077a23c229bd0cd0f2a02444e280ee89fb08dc16e820c805300a461044bd805214da1dbc02917510cbe014832e876700a489143af805216fa163c029076d0b1616383a305890ea63a083c2874331d484e825d10ea1fcc12b436d87ce2df217ec225161509e65e28a4901a62a420cac133155d05264558484827b0f0c40881be80db17d4616862280cf1adc1d7403584ba095a014c0671bea00a41dc862106da052403685b70b6212ec0088ddd006a28745b58ca508421cec39c8c6318c2455c5db406d8292001401483b9006a04f439e873b0e721cdc2dd85b70b6216a41d983a90742065413981db03ca173c007860d16d619340c0806d097610341f0843904f21bbc12d851f0a8209d40ab818303420bf46528c6085fb377420a8827219a0bf4025809084f316dc0a483a9076609cc00785bb0e761cf409e803503b618342068029066e094c105868e832b379401483b9006a04f42e78259066e1ba48598194829312f427e406d80da34f46b682790e7616dc2d884bb111a12a42628c6102921a0c6bb44bd80520ee401a813d0e2a)))) (q (q (ReplayFast.packedGroup 6 0x139e37187ed017e25c40e481cb1fa60a1476e82831fca178c3f9820d17ee139c39589b10d0a26ac30483190e791fb60e481cb1fa60a143f647f584f602fc48d88bb0392072c7e986e3050a3b7413a8fe50002247c048877910fa18d453086850d123f9c49389210a1e00ac2f187a7841a0c6439e8b470d9d1b8e0e48fe50dc607240e58fd3017e1e647ed87bf0f4e0f4c40c882911260004103825b06520cc41998f871fce1f7c7ee46e383923f940e58fd3017e1e647ed87bf0f4e1b8a3dfc0bf04f6072426284cf098e3d6c4528fde8f4f07240e58fd3017e1e647ed827b08721d5c59846e38392072c7e980bf0f323f6c7f283d30f4e17743f38e5f102a41a43df86e28fcf08d410347bf894207247f083f107851e9e0e481cb1fa602fc10747998bc6083a396c11100451b8e05f81c903963f4c103820f042208dc18c8311046a170c2e485e31fc219ec72f8fdb1fc60fc41e986b7102217da101c527124502fe0e4889303963f4c05f828506ea080a274c51b18f511e630482508407224c0e481cb1fa602fc142820305c6178416e8b38840707247ed889303963f4c05f827b050a26747f284790406082c19483790159080e1018257060a287415382c688f309ec0e481cb1fa602fc14280a308720b2c185830905b60c3c1058f5b0b8617242ee83db099e3f8440a887f0d6e41a47f1867b09420abe1f683c2820317745a340bf839204047ed8edd088a072c7e980bf1eb60b9c7f282db05c20abc13d889308f2268c2638fdf0dc219442748ba704b6096413e8361058d1b860e48fe51fce1c9458644e9917a032c0058107123e224c5c0832d066e0b1c641827d02562554012808511a511e6080802a860b096c1a98256817f0abc0e481011fb609ec0e58fd3112602fc49084cf1fca0b8c2f082dd060a0b1c13e8b38868b126c640849e864709f41548256860b07247ed8edd088a09ec48f81c91fb624842648fdf1dba0c147c38323063e0cb41ab83531fce24ac1a286d7125a106e2c78728868b2bdc3d3432384f6072412c827106be3a7c47c81631e350c1613d80cd04430cac1908156817f038415781c902023f6c76e827b000206147c38221017e0e641d1832b05da3f74182841b0a3e056c190c35f04b10c160e48fdb1dba06147c38fdd065609ec413882520ba1e2c50f84c901ca3f7c066864f0936055c250816101b63c6a110c1c9166102fe0e48edd030a3e1c07082af02023f6c16581cb1fa6224c0008221060a13242678fdf1fca0334327849b05c6178416e849f0ab60b1c28f85390a7a3f747f3841b10561e1c05f827d11ca145c8778231041502fe4498275010a096c18f86e30e1e1aa428a83af005623bc46980bf21dd0c161e987e701d908860e48edd03220abc0808fdb0596072c7e9889301ca268c1e9881b0fb2088413a808511ae11b419189c10c52271c34883851fca0b7416382a704ad08860e481011fb60f4c40c90e9055e3b746d18d9f03963f4c449800112ae023c13e828303fe0b1c49b830910b20a641108965068a0cf44a3825313050abe0e481011fb63b7416581cb1fa6224c00084c516760f4c40c881b21d22e543cc87d916a20abc13a827d050607fc048808f10b218d414d857f06ee0c147c3847901c203b4190832b066e0b1c7f382dd09d10c860e48f87098a09ec0e58fd311260c8416382dd1fca1c447f3872d0dde2cdc2b6815a864307246d18d9f06760e8c176869b044224c449e8321060e2c7a110c1c90396005c18186e1044111e60e48f871b46367c0e58fd311263d6c0cd82db01f61eec3df82c70fea0cec1958321072e24c418188e8860b00040e48edd02023f6c2628b3b07a6206487482af04ea024418281851eb50abe16581c902023f6c2628b3b07a6206c3ec8b510056072476e827b03963f4c48f89551362021446989af0c523f944d485e108f21024157911b16ab08e41054b51898a0b2c0e4870f0d4a1a447f24b3b839204047ed8b31888a3b72182c4c50392040416581cb1fa60b9c7f2830500562cc259cc32904152cc60e48fdb135f072476e827b088a0f4c4aa891f103602143ec88d30d2218a44d4888f88f20c8e1578640860b07240e58fd305ce3f9416d82e1098a04047ed8edd0596368c6cf8893000209d413e81ff058e0cec22283d310b221fc40c90e9172a02440478a6103160a6c7f3832d005626044998323060a2c7a080c1c91dba2cc40808fdc8d1b1a943464101888607240808f87098a072c7e985e3059600044d78fdf09c613847ad8fe5030a03bc3cb879b21d220a444780910afa1f7c34882750a3e3f9c387820b0ca20c2c379899f86f20bb2080c4c503920b2c00081010a3e1cb47f3899f090e3f7c2708fdd1fca110c20d8827111227363888690933f20dc41481c90202147c7ee80010886106a396c51f0392000429e8fdd1fbe121c41b8443133d04060e484e704f6072c7e988930e5a3f9c558833704fa0a0c12c815b02be0d7c08080cd058e0b7439584f30b5a2cda491c41b21d6121a396c1c91fba1b5439681c9098a072c7e985e3059609ec49185271fbe033427184e102be3f941bc82ed0616082c13a84430e22298434887d910f1248e26281c900022734221841b1056427c2438fdf09c213a63888fe489cf09ec0e485a30b02139c26e84e90b163f947ef8f5b1fba) (ReplayFast.packedGroup 6 0x1114733463d9d5a111473c44718872190c2038bf70a1a103423781ba8573080415c445584da099c0f64435801e08b41b84429806e09b421485c3064a0e9410681e104b20d5404783570ba618fc13d81ba88631bdc4a7891300a2237a214c03704da174c2ea83a3074a072c7ff825908520d54195835106ae0cb41278f97200607ac37b801112263a840b18f1e885300dc0e5826d074a0e64182825906aa0d5c19690030dee10a4750842d04f6266a214c0370ec202d4145437183de0d640f8435b845e1774106433b84da096217bc1f304cf0d4412c4053806e09b41d2805316ae190431f894508e2264430e826706ba26b2029c05306090ae61368256856f123411682958b86083213dc4350b5e10c20ddc27b132e250c30c899a818709b406140db874a0304062801108e607cc1ad807a81871d84008835b03e5014e01b826d00a6096205fc00f1621023e3b0801100f607ac239822d0189014e196835706a20d5401b826d07460e6406d872504f6014c4bb894d13ae023c14280bf0d1220444e0873d045e16ea029c03704da0d5c13d832d07321c941a8832b06aa0e940298619128a250c49f88fd1282254423382f706e2023c14280c303761b5c4a482918b0611420ddceb90ec2004431c80c503d6090481840c38376186439a833b074a072402780c3118e0a6c88c910505720adc37b81631f61023e0e590030e224002029c27b074a244c4a789ad011e014c028809711bd09ee13d861b0c2e253a13dc2911299099e01b81cb0ba616ec0f9822f002210b475040db865a0d5c1a8832b06aa00dc136868104f6036c133861b052318744e9427b806e072c2e985bb03e608bc00380111f2e400c4568ea11e3e3ffc0b186f71225099e196835706a20d5401b826d0396036c05f82851ffa18e44d4890f012e236c3b080511d41036e19d8399039625144a6893f11fa250420d873505ee06ec4a8837105ae461431e8454817f0e8c19d83a50732072c029808f12ee26a4487896b13a6106c0dd82f70e62275c1b882d70fe246141f2845508524534148829301ae23d449d88db1376145c018812a811f0cec1cc81c90e6a0a5430c8267122625b44d6897b0fc606ec17b841b22320dc44ee4053809e014c30c899b122626b402884670186237a029c04f1352265c52f84670186236a01bc893039200040e58fd3017e00dc2f083251dba083c106827504fa0a0c3f680db1cbe08d411c82c71fc209ec74f8053222e18e431f887d10e61de4434808f0c46014412e890f06aa09622f4c6ab0d66143c3694053839209ec74f81cb1fa600dc2f080bf041a036c72f82391fc2083c13e8893050608d416387ed04ea0c9476e8001222e18e431f887d0ef2023c02a8053129a0d7c487427b8392072c7e980bf006e1784107827d11260a0c10680db1cbe08d41638271001a08e47f087ed04ea0c9476e8001222e21f43bc808f04b202941aa807281b707240e58fd3017e00dc2f0820f041a08443f6828304fa09d41928edd112617a434580a5014e3a7c06d841d04f60f04405880510ea1b84039825906aa1b8a13dc0db083a07240e58fd3017e00dc2f0820d042217a413d80230eeb0f043b3c76b1025036e0e481cb1fa602fc01b85e1064a3b7410782750fda083410885e90d16029c74f80a50eea205443983cf0c6a1b847ed870f00ee01e413d81611e36008c3b3878d01b612a47ef864f0f4b138435947758392072c7e980bf006e17841928edd041e09d43f6820d042217a434580a71d3e0294141827d11261d8c3ff802304f601dc13886e3858e13f45a58fe084f7043c0e480bf04f600140828f1b02223d6a370c1c903963f4c05f80370bc2083c3f6828304fa09d44498271058e13f457a468b8002023c01087630ee917a61f381c903963f4c05f80370bc20c941f78fdb0fe60f8c2c485e90d07119c22845e9839200dc1f78fdb07ce072c7e985e107c613b47ad83f31fc213f400a84d721de13847ef80bf041e09f44498283058e13143f68275064a3b7413d80010bd20ef42418835219a023c04880a5030a3e1c34180a71d3d1a0e138817500f117a648e896f01c623b2273c3ef078100de37181c903963f4c1428edd050609f47f280bf1126139c2f48685006e1a0c38885dd1fce083411c82371cbe0b1c196825904e23a7c06080a7119a1a2446b46858b1e1caa341c5e903923f9405f80370dc21a2c342868312e51b8637184e710ae07247f085e91fca02fc0e58fd30dc225cc3df8fdb0bc60f8c3d2820c8dc307247f286890c72270201bc5e90dc61fb43fa81c903963f4c13a8fe5017e09ec4be8635138e21f43df80e90ed23f6c7ad85e307c6042c01b820c8d1725e44e1868913b517a627386e30392072c7e9828304fa3f9405f88930b121cac37083b90bc60f5410685e91fce1e9c3458fe110ae206e31c881192ee275c34289ce8d1708dc163832d16ae0964305836119a117a60e481cb1fa602fc27386e10bc608341ea86e30506162439584c50fda0a1476e82751fca00043888a61131e21f443c87790fb2023c34585e9047208dc72f8019188623da2f4c1c91fc2215c2f489d68dc31b8c0e481cb1fa60a1401544e78dc61fb40e481cb1fa60a0c13a8fe5017e25c445e86e109ce3f6c3df885907a6268c40c8b950c6a1a144d587a70bba2b4a3d3c50f0f4d)) (q (ReplayFast.packedGroup 6 0x95a2d4c27d04a616a23c9c25904b609b4134877585060b1a38dcee7087a3ba2191c0370062224c19185d30b5209b4371825b05060b1c3738c7f08ea29f2373c5dd045e0c3c10646e384a62faa2d4c22f04ae09641ad85bb05060c242d44031839600c47fc465d84de1972344c46b0d111a2e2e9845a8d13215c4ea911a8cbb095c12c85b10dc518b64c389d70db2274a315c3c9090d08fe11f862b12b618b44d4462b8c52189c4aa44558b0a1b9c39342c187120dfc12d423f9362275c315895c83bf0e0450d40ff87121a1207cc6ef01e31bcc324870c806310840e58f1f01f2131407880310fe210f47fb83b90eea1eb401b81df1ec622347fd84d301fe002c0078e63024a197408888bf08e6031a07fc1cb01f2131478f888d1ff603fc1d187ad1d4203347cb817b02c609ec48241df81f213140e58031087a3fdc2718ffb111a3c7a07fc0f9039600c43f8871b087a3fdc143877511260b1c02983b505d103e60e580310fe21c6c21e8ff7050e1dd421c889317ee170c2ef80f901fe0b1c175805281ff00dc0ef8309061607b207cc1cb006210f47fb843917ee1eb475085db08aa3ff4078825d0c721a2a078c1cb00621fc438d843d1fee0a1c3ba87ad1d4210e407c80f117ee0f7c2ed85df1ffa190c80084550c72265c4bb89c105821a2439589d681e31fc43ba889303961c6c14380f900a60b1c0788f63006210e4052809d030610f47fb87ad1d42131478f80ff01d61e5c403823f07c2170c2ed81df1ffa097421286878c72188a11fc79320d2072c3d68ea107ce08f621183c081ff00dc0e5810f0222398c007823d007103e60e580f11ec61c6c0188439014a02740c1843d1fee0b2c17785df17ee131427080ef1ff61e5441a8f1f0952120a078c71b039600c421c87f1014a027421e8ff7050e1dd43d68ea1034206b47cb80f102062fdc1ef85db0bbe190c78f872b05d6058c1d1817b122a189c48740f183961c6c01884390fe2029404e81a11f2e10f47fb82870eea1eb4750889300a60b1c078831b01f21a1a078c7f10eea224c0e5871b050e014c16380310872029404e843d1fee0ee401b80f1047e002c07f882717ee0c542e181f0847f072c018843d1fee1eb4750800502123c7c26284e3084622347fd40f18fe21dd444981cb0e360a1c02982c7006210f47fb83b9014a10e404e80f10f5a00dc18c823f104e002c0ed87e2904f014c0e5871b03423e5c018843d1fee1eb4750843901fe1a1e78f817b17ee058c2ef88ff12162444343900081e300dc449800f001603f407888268e37072c38d8030904f014c01c823d058d20462c68c7c8feb022404389168fe3072c3d68ea1006210e42218ee5013e029412b825d084a1a2c315827b12a51eb601b826f04ae00dc0e587ad04de00c444984431dca0a1c37182588f5b072c01b85d51ffe1eb40e5803704de095c3ba84210ba63ff42e18031087218fc31c843d1376265c7fb83e10ac61fb6237842e8f7f16c414547a782c202943b047758062072c13f871b88863b92018c0010062218c4068421188d1b8e008826f03ee10a437181f28b530d44163423b996a1c02018c7a703963a8421187750f7e000420b8825100621a4834878b20fe0f9c01b827b132200c47fb83ed17423ff4007824103de097402e80a5007900c60e583e71d42128401b803100b616a411d80051e3e12c42548fff1ff6192c24d865d83963c7c73184e309a63d8c092811111d908ee01b85db03de07cc11d8b570566250c0e589970376182c30c86b50cd219747ff45a98396398c2ed83e70002097402e8623003218dc2d4871b0c15016e2ed800f17c100c61f3803703963ff41f98e631e3e003c00087ed128607bc0f982b30fe20294018805b01a623b23f8c8d10076014408780d88fdb003c000825d00be017406b80a512c2076401e47bf83961efc01b47a7839600dc3d387bf8baa3ffc3d6c4b11e3d1e9e01b801104de224c0fb842903e6096412b85b10dc70d4437147758002222a371c29f058d077e029803703960eac21486e30ef23a8473180051e3e1eb410881df047e0c5c7fe83f30f7e1e9c3ba80a702223b943f18f628eeb238c01180550ee91f8e0e58e631ffa0fcc78f8ea100a604140d08f9702f6058c47e890300aa1c5c87889048f7f031c2d784770302257c47580d112051eb60e580370ef23c7c00286e31cc610a475083ab073607b41598313057a3ffc25888990f7e1eb406385af0b6a11dc261893511e200744c447bf8f7e238c47080dd00aa006c3c6880f07811efe00b8019125e0f0c02888130f22037a3d6c1cb118a22fc088801d1ec60f0c082881303421e448448f968f4f077c18b88cb117e034406a88c111aa159c0c0477983e60c440f746e3801e08f40f7468b80020174311877310e118f6007823d03e111c61f983c088ab072c2128ff8885309bc00881f7062207ca17bc49d0a1613da029c053006e09b4214800103963fe417b831f06560d441968f9703e6400c29680111d423c7c211814308321eb441742f7867600da029c03704da10a402982f6857339e455c8eec81b7231c46f861911b5014e01b842908aa0ae4192835b00a600dc136843501b6004421c83a504b20d54195835708e21fcc31e86e10d16233c2228e6707e6404a370ceed1d9a38e47628ee707e2058c481468b814e) (q (ReplayFast.packedGroup 6 0x1eb606b8725857e291a38dc5d10d821842370c00519fe004400686e1002e3362370c6e111260eb40e081c30762071409e86db14da2a0412382510bba1c6c0ff8105152e038c39f807f064a346238dc1c3038229b40e3809b1516021469146e1875a071c0e081c30762071466b8111002e358408286e114da2a0412381ff01361c6c54546e1838a070466b81111ac2041400b83ad038e0ec406886e116322b7c12381ff01362dec38dc0851a3d1b861d683a7057d1b6e8349085078603540df413d81a6034409e46cd8382071456780e3147d03ce2dc85b301e51a160e381c51636292c00b8a048bdf0c442f7463d87e61adc1e181bb0bed18b629584868b6f068459280c909f3055c2b0818089eb0ff41f04491807e00e42868477075d122e14f82a30b6d10c62e685c70cea19ec1ae8311058d045e1838509022e4644058440989f2169427a433b877216b42d7840286470eec1dc850d09dd0c4e0428373033d0be61dc85a70b4a100a17ac30b053e07fc12742e1860e075216bc59303690b56289850b07c50a562d185af08a1088e24190ab078507ae2f182890fca026a0ddc7cd10c903d62f090f881b70b84107408d8992120a033c791102501761068381061200a2029c00f03760c4c186829503e100de13782588063014c01880f5050a0a0c13e808d006e224c06d85e3041a0cec163830d03d609bc02e81e900ce06ee01c848b0ff1019e01880f504fa224c1418037011a014c191833b058e0a1406d85e3041a07ac02e826f061a0304033405d806e00c407a827d11260a0c0468053064618fc19d82c7050a036c2f1820d061207ac137825d061a0b6c16e83b90b9e18f43f181bb04460b54392805c85ab0ee442a86510e1a168c2d685af09e60a6620683e2837700c42f18053041a03d413e889305060b1c18682db006e0c2431e828503d609bc06081f1000a0ee42e782dd064618fc04684390fe62fdc2868ad5081a16bc2d381810e5613cc0ab84910ca20a640dd87ad1ce50a6611f86270691088e1918037006203d413e889305060234029863f06760b1c14280db0bc6083418481eb04de0b6c31e830d0fc609ec1dc85cf04ba0b74111868500ba1944377858308a216d423484f307c5088e4d689a90c2e264206dc03101ea014c142808d006e224c015835701b61e4c34080f500a60c8c018827d0c7e26a44998299011a26040e481cb05ea0b744b8836505ae1fbc68e86390445014e01880f5050609f401b8893045607fc02982c681b7023416a8259006203d4142835700560c8c13e863f13520a0c01b889304da09bc16382db01b50b56018820d006203d414283570056170c10085e1040a25c401880f5050a0d5c015832304fa18fc499803703ee00c407a828506ae00ac4d4829905f202344c08365064607240e580db0c72038411182d5230a1f6a1abc71b0573110c222900e81b7036c31c80011d6640747b6902f202610942678afe847f18e47d540f5811a096a02ec3230c7e023407a805d0c72407202ec08d064600042128417104a41fc434805d0c4a1bd411f80a71dda1b6c779423f811a0c8c73686db1ce503d600081bb2046109420b80f50c4506ee31689c90abe1c2a06dc02b1dda1c6c31c89a8817f11b4063408d864600c401b8893011a09f4141828504a607ac163805306a20d541ab832d03fe02fc0f6808f0baa030431f823f01b606ec15c80a708121b34759440988de440421b423f9cde39cc2188e3283d700c401b822b047e0adc20480c1018a00442d78473144e07ac5d281ba856f02fc18482b6847f00dc01887f1045608fc0078038847f00dc018822b047e00440fb81eb0b8617be184820c8b530fbc644423f864600dc01887f10456019c0f68309062a0af410685e30bc2101c11f8e6d1d661b84776423f8b5217bc7338e711cde0fb411f45ef8dc217ba2d4ce331d5a3adc2d48eb480cf00c401b822b0b861754524820d0c7e0c3c16e82db0fc61fac03380a711ba1eb23f5c7eb1ed91fc61158313061a0a540f647eb9cda029c45f81111e591eb646d8b0f1275019e73880671cdd1b3631c87f08bdf3b9c7788eef0b530fc411fc6b71319023601b80310b5208ac12b826f07460eac1cd83231126081c105830f06ea0c2418682dd05b6170c31e863f080e1b340468439112600c410383750646101c165803704ae09bc3f187ad047e26740c187eb0c72273c49d85ef13151fae8178f6d2026133c3f547f191b624ec00d898a8fc738cc7478e811d6618e408888f48f5b101c3708e671cda10b464646e1814e22fc467801d118908fe73c8e391dda3b9c1f8842d19110236191809f047e1cac39285a30b262ac40c0808d0dc239e2366c037006216a4115820b0b86081c184863d04ae0c8c1d5863f05ba09bc1cd80c70b4e11b4395823e8b53095c0188037112609b413482c706f2081c449803704da09a4163837906660df41bf85a904de0c8c018822d0d9a178431f87ad0fc62674063846d0ead1f8e776881b1de11eb603e80c100621e6403e802b011b023448f87f5118502363d688c9011a234a3d6c0850fea2552366c031112600dc1368269058e0de410745a9806200dc13683230b5207740ec820f0b92178436886cd0b5a14543cbc70b0cf916a61038030864700c401b88930ba608bc2ee83230c1a1b9c3c985a90dc6) (ReplayFast.packedGroup 6 0x192437846938dea07040e18a75084e02c40e286930d321a5c54d810b01c61bc46bc40b18b560e7c36a872901611b660e081c315d604cc55641958382070c0ca46d78382070c0e28a2b026628ca313c19302c60452302c1310ab22c2a213c1c10386071451d813114610bf639983070a12109c35e41138b7a0ec4302911a816316cc1d386d50e1607040e1834905fa1b5c5548c290ab20d3c574857f06ee071452981c714121cbc2d581b70b7a0ec43208c250536118c3138c110896114403e86d90ff61d4c2cc875b22d602c4089819e8db313fc2838c1d07aa300a17ec1c103861b7436c82fc8daf07040e186d7032b065457647158196001411c85dd041a00fc308830d0e291eee1c4828b0bc21caa3a5c29d04e5088e1f08bf707ce131411142998e9612120dec709053106e62c084f081d706f40dc84c901d505063d481408f6b0fb459447af850a082a081c1030b1a06c23d6c2a7018d1dde02480028ecb072c00146a580961a92392c44304ee1dda384c3e308d22fda372c1c90b811b861f9821d13ea17d440287c48d4b110c83b468d800a44fa339c80f213e155a310c28704fe0b1a2cdc675062a19f20bfc5a50b4e2fdc0bf83de8aaf12a424244b38f1a1f22249cb95222d11760028074876b0eb40e0839f038a04141da810688ab01041d4c03b001e09221cac5bd0b72013c006840d199a0fcc037438f8382071451c80e715f50b262dc83ad0b7a0ec40e282190492003c201803a843316e40e385bd038a100c020419b838e070404e419187ce00ea0b6cd8707de3352000cdd90002012c69140018002071c0e0809b138a3764023804d19fe0eb40e381c103860ec40e2876100f201d412e8253000a00340ab8cd5048e35fc6be8213084227f45208019173d05561f7806e800337640e381c1013a10e420e851f000104f60e081c501961ff2097c6c10ced03ce32785ce8003000424940af8002022e37b8b8880ff36fc66f8b3f1b4d01be2dc81c70382070c2d981c5000a33fc008800d00de27ac4f189f100fe034c0688a0f1406130c33586710ce6194c50a8a17060e14241a78559011603cc0ac8a13026605c466a8d7d0f6604f4883821d0d7d022e0e381c113e207144f181c313d60eb41d383b1073e041c50880e51ac2334c09e8211043a084c6228a651ac501fe0e381c100de27c40e289e3038627ac67f800d002200141d683a707620e7c6678cc31a8601fc05780f30116283c69d85550a0604140aa8191025e066c69f857f02ae05b450c412f838e07044f881c513c6070c4f581b7025e0b243f5830304320d1c08a819d8f4222a20c8c7bb0f7a43943d08173072a04520b6c6a508a905561c783910c4205ca057c1c7038227c40e189eb02b2284c0998d3e81170eb467f83a7073e0ec40088d43001a333c037808b0426351c10c81c7038227c40e289e30226001403f8cc3038627ac0db80f3141e155405787eb068e05cc1f2839703221172057c1c3038e01bc4f5800500fe03cc5078555073e07044f881c513c6038c502812f02da1ebc8b580af0d1a28642bf8377033902be00281c3038233fc0e3806f13e227ac0978d3f02ae003466783a7075a00441d8839f1a86022c10c81c513c6044c2d98191107e0cdc3858a168117071c0e089f1038a278c0718a05074e0eb41d8839f1a8627ec164824703fe026c500808b1a2901fe0e381c113e207144f181071422039469d406f800a33fc008800d00de02bc03f8ccf002e0eb40e081c3076207145368a81048e05540ff8105152e038c69d41558386070453681c701360554545407f99fe00340378ccf015e005c1d383ad00220ec41cf8d43000a070403f8acf048e0b240e381c1075211764ce8d148753012c6a6407f874e0eb41d8839f1a86071c0e081c30b7a16cc164807f025e345469f809b02ae0ea45cf825d085e01e21d4c1c70386107412980788593224c0e381c30e7e2db4842841d0fca074a057ccff00de07140e18a2d038228d4057812f026229441648893038e094c03c841d16d90b260e281c1146a071c04d8a4502ab021468a40af838a070c51683a719fe0eb400883b1073e01bc6a1800d199e05542aa80ae82ab07140e08a3511260eb41d383b1073e0f0c40590690eca1cfc011807f042634544e28d46815f07040e1800519fe01bc69f815902aa14f400883ad074e16cc0e280af0ca60b243848a470cb6296a057c06f038a070c516816d0f6a1d6c3d988310f5e45ac0aa847d1a7e070451a8005096616542cd83a9033a0e4c05743a98382070c0ac8d4d0a3e071451a889300fe021c83b4155800a070c0e0806f1a7e055c0ac81c5145a16e42d585b31aa212ec52b8555094e05b41f288af0a7e1b543728a5b01af0d3c380406f838a07043708a35038628b467f80d7025e01fc0088005075a0e9c0378d7d1a3e05643f187db1ac207040e18159038a28d41d6839f01e629640748a4b138a0ba2037ccff001a33640e281c10dc228d40e18a2d19fe035c097807f00220eb41d387ad0786202c40987650f22008c06e8297068e073c521806f14aa155c22e817102aa02ba06bc011038a070c51688930e4a035c1d44725875a0e9c0e287248fd7224c39f9085038e070c5b681d7083a1f9612e807889ef16e42d585e10bc613da3f1c1c5038628b41d681c1074e041c07987db94ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2caa08ac14d08c60a6c2cc839702ce05ac0cb917b0326061408a414d85360532089c29b0a120c1c1a78113029b063c0c68189072e065c8bd862682270d3c2ac84630536142418385990b42062c0c388390326058c0a640b3823202ac0e28a5303862aa40e38a0903822ba405885b9075a06dc1d385b3033a02cc18182fb05fe2cac5e88bb502260d9c612834908c615fc0b9870d0d9e1c7411286811806156428386fa82e7071452981c31552070457481b70ca619ac3348c19044a1554281823a823302ac2de83b10e6a034e3208c24816702ac100819d0232071452981c31552071c50481c115d202c42dc83ad036e0e9c2d983b1072e4464454819722f605f48ae86b11806034c59580170f0a30640b9870d0da608942f38603044e30940e684630c3202cc5b0804f04e5034e0558201033a04640e38a090162044c0698463184908060e08ae903860ddc1b7834906ce2f420cec1c301562aa40e08ae9074e16cc1a3834f176a117c11240d3838a294c0e18aa9038e28240e08ae90b7206dc1cb911922f645740be8c030e3a05cc60c85550a06034c2cc8189022905f68bd81970a0e0cf20b9c6530cce08942ac87008233071c504829705362cac0898c24815702c40e381c1036e070c213820102620d044fb80ab0b2a16742cb850309fe141c2848b03160a2bcc5848119026a0d240b9817d08a60a5c14d8ad1067e2c1a0bec5b903820c0c17f8ad115c219ac38e41738b720eb40e088b911621aec34086cf0ca6199c0be41358b560e7c34b872a823307040e1836506d62b941b38348815707041008131038e27dc1a08427075a06dc0e183a7026a2b4400b8297060605cc1a487c5160e1cd4231819d06ca2b941b38b090bd604648c980b301a21e0c57091070d621afc05586530f0104661818297002e07040e183a70762013c02881630c02046413987a3039a3474055419d86060a5c00b8397033a065c15d4173884e0c0c0e381c1026227dc14b8017068206dc2de83b10e5e0dac0ce839702c6065c059846302e504d60e082010262071c4fb8427016206dc0e183a70b660a4c09a839105f60c1c17f8ae516122b840898b0708c60d9c1a483e50d021a6c58285790d7622dc3ae860508bf19a438643e58382070c09883670692071c4fb8463068216e40db845f1746181458586ef0ca638a438088af0e321d721b3c5ab073e1a643954135840204c40e08925038604d41b3836506d62b6c572834903ff07fc1b4c5ab073e0da20ffc1ff0b560eb41d385b307620e7c385870d0caa092439586a310a90da639586fd0e5104d61008131038e07044fb85bd076204d414d81738c822c1a09ac20102620a4c0e381c113ee0d0421380b10b7206dc22988a9072e22c43d08197067a2bcc0b98ae1026a2c2438e86530cd218140bec701161504d61008131038205cc5708427038e27dc0db8293068222a43d08397032e0cf4579833f160e0f9422988b1026a224c1d385b306d21c34338817d160505ce0db820102620a4c1a088a90f42109c0688173023105f6069817d16d90da61008341026202c40e081c30c0a2c2c38086570c32194c57087590c010cfe2de83b10c0e446a19ec01908c2046415dc16301650a4e0e087350e662c1c0898b0882e707041008131038e27dc4928427074e16f42d983b100322bcc0b987350e622c1c2fc8b0a82e708040e081311126109c0e389f7026a000c409801901a20d040db81c3072e0f940be86f9077e16f42d9855522fe05ca100c427075a071c0e081b703860e9c2d983b114ea27b41b48293158a1c3432982010cd2199c5478abf067a0bfc06a850319860674541811315820a6c45487a10fd2046415d80150032073423c8ab2833b005c14b819d023108062d983a703860a4c562870b0e1a19240e08a7506d2243421385bd07622b0c349911b15821b74393833f067a2a1c547866f0b9e080454185eb1bcd08061d683b103b20924100825a8e4f070c0e389ed0536142418387330ca616ac0db839f08a6227439346dd83860a4c56285b3074e03c6078870a8d27070c2d983a70e161c34324890d0de619562d5839f115a1caa149c1c1038629d41b481c713da109c2de83430d262b0c32a85e705261424183873103860eb40db83a708a6227435f86530cae0b0c5474655860e142436e87310386071c4f681b70b7a0ec488d8ac10536114c1cb819722f61bd432a86ee8dfb1934378465583860ec42de911b158222c444e81c713da118c28483070e62070453a80b1112606dc37e87010b42195432b818d0312217c0c981150f22422237ec5090b560e7c37e872785c21a0439546dd838607042d585bd07620e7c36e872706921f242f3911b0f791f260e081c314ea15fc39881c713da06dc3e28ac10536118c2298599113a1bf435f47c58b7a0ec432046dd8e62070c0e389ed036e16f434086dd0bce1af444e845305270a4c14d8a87180e2b0236ec0b1038616f41d887c48d271bd40e18427016216f41d886930dde1b743e2d11b1c421ef631c8ac08dbb02c40e181c713da070436e8ac10c2e186437c8a870eb633ac00c801715661824541475b838e16f42d981c50eb6182459680388eb7071c1d383b1038a010401d824117651b760e181c713da071408986031506010400b8cea8d271bd42dc85ab075a0e7c34987270d9e) (ReplayFast.packedGroup 6 0x169426145439da210f4767450987da10f41b345079dba11e41708eee89fb126c27e849e8a070e1c0da44c187aa13041ea8b570c2913fe0df847988f23bba27ec55b098513d626983f9030d13661c4872889830a8c30a44bf87ce061a25ec5fd03c511e615a8ec488c714a420c42ffa0d20bfc1e244618062117e4048a0688a70c643694427809a1d42208c2d313990f960e4885f215e084c59f834b0f6d0e5e1f783c286830d041f14393898e21721c8c5c110be1f3485183c50822000a1bbc3f909b20f8a1bac42108290dce026800286df14a42ab436b8ed6219a1b4c03503ad0a6e0e484210536170440e874f08260f4a1b3cc8b07850d961f7821307860bcc405825d209e095c13a81f886c7084c59f81f90697097457b43498ab60eba1a1c1c90866150c8514341898a217219fd0ed09050cf61fe83e2862f14a4026874886270f142088484860f13b41f14303898216b425f42ff856a4214401879f0c3a303a17ec1bf0cb217da17dc3ed1a222b341e142f5884210ca170c1c9210e217c2198817215e198430e81d685af1d9442f42bb884242c214dc5c1105a1f34843909f082a18ac1e0429788423ba2149c52721450a3e77784b11d8909361388b34849712c415a908710be10cc3c690af083a08ee06f879f02c21d7a047c26f011d089e2ed8be0844b176c25e4053845a014a100c1c9210d07fe17f873883cf0a0c50e41d98f5a1e220eac3750f3106de13e89d4833f00342a240f98a1203e2069c5d901a502ce2ec80b281af156406b419d849a0eac12541978196079a0cac30d0e6d064e2ec84fc831f01343ef418d8ba629f2081c3830205062e2ed84f483130e2c16b41878bc60f8a0bec31b0b7d05ce287874082db159c3bf416b8ada0d8a0b4cbf5098e2bf20b3c51f098a127a0b2c3f30785056e106820f045608a43ba414d862e049a09ac3610aca1c2a098c3b90bc6173a08cc5490b46151a08bc4cf07a104565ca87d282271784173820e81f30c1c35e40f1a1121e2c39f40e982622a3a073c5e10b9d035632784e1093d01be2dc85bd02da101403740d38ba21b0430540b38ba21b0430640b190ea18c200bc1c10386056c00b8d82815710846c540178382070c0558017027604e43e28a7711f6071451485ab073e034c06a80b10e561a8445686a3021629cc53480e70c7235ba058c0d50ca6034c05981c30156005c09d81c7038204e44f387c514ee118c14d8735038a28a40588893036e0e9c2d9834901f20dac3858a7b0c7215441a187011c4222bc45885dd0bb61d742298dcf1c0613fc283830305f60a3a06ac0d30b9202cc0e180ab002e04ec0e381c10272279c3e28a7708c60a6c39a81c5145202c42dc83ad074e16cc38680d514f61bc41a4855106860dac31c80e91c4214242ec86cf14f1034e05981c30156005c09d81c7038204e44f387c514ee118c14d873511f6071451480b10b720eb41d385b301a61c3453d8551068603541a486ef06d618e471080e909fe141c2848a7314da29e436785ff0d2a173a074c1c1038a070c51485b9036e1d4c2cc88b305f60c1c35d8a6914f21a045d140d58b660e9c386836881a702cc0e180ab002e04ec0e381c10272279c3e28a7708c60a6c39a81c5145202c40db865301a629ec2a883430e0222bc3ae850309fe14245388a7314f219ac09a8a6706920bfc2cf40d38b660e9c38580b3038602ac00b813b038204e43e28a7701f2070c0e085b3074e1c2c32481c713ce118c47d81c5145216ac0db839f0e561a042e786630cca29c453c854d0c720bf2059c0ab002e04ec0e181c1027223ec0e28a290b560e9c2d9839f0ae215cc53983490e561ca434e86a10b9e1bc4386866d0cde29c453380d51a91005e05581c10386005c535813711261d4200bc0d30b660e9c07881c7038602ac09989e90f8a2aac231829b0382034c1a4872f016615d436b80b1036e065437785510c32185c31c8a851546388400b86d9060e14242cc875d0dfe226c35f4017838e070c4f4875b19d6006400b8aa10c1229fa069c1c3015604cc2de83b101a6190455540d3815604cc0e18117151202cc0e389e90aea1b5c2d583a70b660e7c395872902261a0432686d90a1204542a88aaf0e1a194c06982e10d421a8c4488aa7152a45ac0748312822f02cc055857502661b5c2d581c3074e16cc1d8839f0e561ca4340864d02261b6428481150aa22abc386865301a60b8435087bb0d462244553807d152a45ac074819e822b02ac36b8509060e071c0e1813313d2118c39a8575036e0e9c2d9875d11360754329870d0de1044e2d5839f0e56071c0e1813313d2118c14d87350aea1b5c1d681c1036e0e9c2d983b1038a0d9c09a8a9502162a9c07182fb09fe18e462286c10e1a35cc5fc819481a7070c48083a70b6615442a68aaf154a198c38640b3838e070c055813313d2240436b81c107260ddc0c5818706e60dbc1a48a89152a1f141b38aab0db2118c08b801703fe29fa055c0ab0b7a0ec406981c50156294c0598c270a120c1c08c898503862aa40e38a0903822ba41d681b7074e16cc1d8829b08c6044c112870b0e1a19240a68115068e0d2c0b28169176a2d848c9866f002a005c59581d90eda43cc128414d930a071452981c71412070457481c306ee062c0c3837306de0d2408b8b8517a2195400a801705ea)) (q (ReplayFast.packedGroup 6 0xd9c40588131d5e10e482787771dd209bc30e872f04ae39a420f8ff88ce30134294907485f703e42ea85d30ce20bec816901d08421c4a338cf2d07da19c47974463809a118a407cfdf01963d6a1b7c80f213e0dba34dc4ab090903e607c8fdd109e1c747ad8f1b009a032c7ef85290d35213e07c80311fba213c7ef80cd084e3e1a3c0c4210f01213e07c8fdd0992305478d48478842216a41fcf6f0196409a3d9cf6d019640923c8cf690196406a3c1cf6901923e9a3afc12d0ebd166618786d2853702d483d809b04b616441be81b084c71e0c7d540f981f2098c14d84210b32216c02681c910ca17ea2ccc5990f0b20fc06680cb1ea516660e4888a8537098c7b480cb20363ca425382e084c7098c21081c9053601342cc87810f0a032c7b785d11ed917ee79580cb1df516660e4831685371fbc2e8829b08e73db40648faa85370fb45ce884f0f9a09e63bf87e884c707247b4901f019603242e8901b1e523e9c80e84a907da0f0c40987771dd20bcc43e41e3856a3ca207cc59901f205c60e4842681f30a6c2cc84210e26194c2eb85e70392001446682b50962198c1628863216e043c4058813008e41743c890af1036037c3cf823b02c20974131807308e610bc2a585630aba15a40b88279177e1ecc0f18413220e17ec1ed80f917851c4e26487128fa310fc3e88846917b132445e429b85361662466cf2b1197033478548c99e5a1744797429b83921d44026887f05361fc63c280cd1f5a17447d54321864217443f846e590761b92463c8c32035231680f85d1203921f63978ff88b33072400285c1107621f42cc8751008a3abc1258f288b3307242e0883b10fa04b43b480e10ea23304022901f1d5e3ba479485d10b32407432b8e6890fb230c80d808d094e21f2461c0cd1f4d21f6264808d0f6a12a443e48c1918203340658f5091833e340648f5e917f0ccc12d48bd8b82207441d8655090e104c3a848bb825a033a45cc12d0e6d22ce7f680cb1eb922c645985d3116122ce4598f8e916f3c4c0668f44916717447c848b18baa3f2a457c8af019a032c7ab48af9f8603247bf48a9915203340658f5491533eec0648f74914b132459e489d9e1e032477e485b809a14a442d821b894e086a44cc82f189d2246216806780ce42222ccc3c70b31223625882ba9117129c15d45998b3218723fcc7f91dad0a6e264829a90ff1084642487d9e82174479f46198c32027a43cc1cb0ea121ce01890b690cb12c485b4859a04e17547ef4857968a017a3c2c785204d20fe7b580c91f5120e63978eea906316440d84827896203c240dce951007033475847fd9d861cbc78447fb885a099402f47f98e5e3e823fac0310ea11fc6777872f1ffd03c602281c9056a03c23f7cf6f01923eb23f4c7e901921fae7cb872f1d991fa67b1872f1d910c861908eec8fcb10b485c47e39d8a1cbc78f43218e5e3ff20bdc17b06aa0c823efc42d008a2db23edc42d21610abe25382ae8f9301143a747c784ca31d21acc639042e33ec2fa42b78ec20a8413780050516165c04782b706b20b0a3e2c7bb1e211ef620e823a8f7712c4170c2b505c11e8e66e82568f432e743c6d0690af100d601a86228f13326c0df47858ba240923c1c0cd204915d637a85748f030fb45b645f78d6a17da3bfc2150f961f5c1a5c1d3069634423bdc27505a11dd6107830b04151cd621c87348edb02d401c476b816a01ca3afc0e1019d1d6e018875980921d423a0cefb01923c2a39cc2dd041d1cd686687950e691cde07090fe8e3b1c747c347358122277c0774731842a2d2a397c9c50b860a1419287af0ef602b2393c4a708651c760648f5a8e330a140894701842200e237fc3ed0ddd1bf6105820f0616094217ec21d05f91bee1f786ee8df300c42e046ef879e1b7682e86d98062427236bc28504ad1af625486bb894e3cba358c3f3043a2e7a351c03907ce08445cf45738ae6188a350c2e7041912ce25980dc8d3b14a4026869b88421814503469981ba12cc684469787de2a42349d0af1a1119c625381268cdf0fbc336c4a9024d19ae82e8b3c8c3b18742d185a70cd310bc3dc414d816a00140a6466787de0f3a14cc529009a0a620a6c19f029a00f22ccc6650b321ee2332c5a30b5e112a331c2b509620374033c0670789048e0918038822b18cc08a8d108cc312c421946598a56428a2f6c5ed0c45195e1f8821d0e59195626483d28477001415a823a8c57129c2548f388c4f09740a3461d816a41ec30cc09d070e06c2302cbe71019180e26486018a5217fe21e90bc85f712a41f68127878645cc09342f387da085417d834b05e5049e26483d08247048c093851b007917f628584ba8bf3168c2d684f08bd701cc03b856b225116fe2c18c808983131457c4173831608e4105820d02e613022d0c3e7098a061a2cfc4e307c516762e38a928b33119c217459780e6288c03d45958386071c039457f900615e6018907c86b30d64133457583ae18942b9c8070f8d15b61f68cb88a0f339c1e2428f851e141a2aac81f07a108ce1ce83ab0466336a2a8c3890d5515161bc82c682770de42a8413987320e941d182ed04a20832099c5c50b861512074c13301d2299c09c8ae081d304ec0744133951a2ed40998adc8aa30dec3cc454986aa44a22a3d0af04ea269c0df454589a60b5424d44c38b46) (ReplayFast.packedGroup 6 0x3c401880cd0682053403e842103c208ec45b83a10ff908ee0a6807d009a08a403e41e1829a01f421085d501e200c406687c703c208a402687f8845300c443f41e1829a01f40eec031111905360ee814d01e200c4066814b1e1507760a680f1006221fc023814b0ba6175406683410b8a170c7d6881b096209bc431823f04ae202c13a904f10ea18c4168904d0e1e3ebc16587a4829b0534794416189261f4a0a6c5d5203e12c42e980f10062170c83e908720d21f641e183e707c61314270901d172e4082078c3411e56000c1a08fdf0baa03c40e583410ebe409c25882bb118d052e026887e822b3bac0668ecc811f0fcc5b6407d9ff203c40a5814d10fa00c42e1807d1e5212c44618049030a1ddc3a18813022901f6018823b05b217542e18049030a1d0c42d81e10452077402490c50f56061403e8259063e04fc0b08163011e3afa16cc5d5019a3ef211dc5d51e8105360788003029a1cbc76f414d800603343fa80491f15052e07c900e822b0f0c1f383e307c2131439a40f186821fd4078804b10722392078c341200a1fd400183410e5e216477a86530e5e010c0248fdf1f52052c75840dd89623cd2033c2b50962019a001c1cd01c204543f5812d10ce1ef406e8663056a12c400180f1009a08ec757814d0d3239a20a6c653039a02d416c841d0f7216b42eb83fd0299198e43387eb10ca3ca206ec7eb022a2334026800301b9019e211806685b312c415a80050cc60b6408787008477194c14740dd8f7a1f8a001c4b101e212c415a81c9000a1d3c001873f216e1f2c409878b083a34241e180dd047608441f3810f02222312466c7bd10fb21f477447bd90ce23ac3de48c5807e38ca3dec1c90fd6012439f878b0e9e1f2c08a8f29096203c485b87bd1d5d219e3f5811501f23c9c43388c48d33084c0888698918b12c40e480f901e242dc3a7873f1d5a10743e5878b04751fae08a83410f762332190cfa5019a404215cc4b102c904563f5812d039203842e182b906422314469877f0e9e01340228ee9022a3aba469c1c90b86234c2e887f1203d234e0e485c30fe24072462c2b903ea1fac0e481cd01f2234c3a78867809a403a2f6c3f30e590c8615c81f50fd607240e680490e9e1dfc46288d285730ae43f5886506420ae43f588671ff10ae619087eb01f23fdc3978ee70092403c15c85ec864303e419088f1118b23ac46248f1a02a174480948ef8842218242dc20d04160b2c42d48ed89c22fda474c1631575238e2248447075d21960268421039221922f6c63908421d3420b8275104a095c12e85ec91c307243ac47f1884201345d647eb83920d0407080f90b861fac47087f11f4a231c21088eb175a3b34023881b0efe1f345f483c10e4e3942470c7eb03920d0407080f90b860334470842120221fc44758bad1dd6011c40d877f0f9a2fa41e08e6b07ce067c1f185110299237e10a869e90c31f34416886107811fae47488e111be238c47587ea91bf238406688df11d60d0441c48eb839210843e348df8682237a474c8e5019a3e5a472c3411ff5238e07c8fa491c30d0446348df819a03e480848d183922342189c7cd10760c4a302c605078923760e4875091b700c4001434b842a0d2a46bc0451cf523560e584808e6306ec39848d381f23fdc80a8fdb0ba21dfc80948cf84ba232613a8d00868300c446483409177099445d48c988be03e4240900e9177011442bc42d02c6215c1e244818cf21702231c3610dd90dbe1f1836f17ed0efe2e184210a52118c412882b20d2427c1df8bd509010d0623e80e10682233c45d888b8baa3cbc2538f0b006223243f18ca72146201c794851f0a4e10844458f32919317547978f29109f129c2e18421109d0d061a08f1a8bdb41a41e08869210a17b2393c3e70dc3107c0a643419e52072421088cf0f8e1c9c2f385d70fc60a6e10a8340822b18e414d8275022a344421c87cf07c21ffc1f387308537095c14d825d0dc239a2433cdd90062170c39781d51dd209d431c8049030a1ddc3a3874310ce10e429b83e105960f9c655820c8f4708543db885f04ea42bc3d147279e52108446487271e352346001861c82e705cc19e48cf81f23c9a445c5c5066e148c378825d159521fe21088658b862eb2205c529081505163d5814490b709d429b484f809621365bc84c507c62fdc1f3843910992026294814e8797170c1b6c46307960db441243a188860e823e3c5c30f03012c5d64713a0fa21748348cbe8c3b170c30e44d789ae0fec1f1414b84de00dc2d8814b04ad0ade1f985008297052c15b461d907a204c30e46798952170c334c7cd107618765ec83c28be7132c42e43418b8614042f883e7068117c6250907d10d21ffc84286390a0217cc0df83bd0d6a0acc30f86f50cf10e1621687c686df0f9c21c85f10c5e1ad438786a885f70e1420d42af8c721b8207cc2fb01f2174c01882af0f2221fc3d942af80620bec07c85d50ba618741578421140e0dbc6428472855f03e401885d30baa407480f8809055d18760188f2911163cba20fc5ad0b6a19a217dc61d083e108407c85d50ba600c417d804d0f0242dc258902c85f700c420f842105f603e42e98c8504c5187620f842105f603e42e980311e5a23341f6804d16d9107e17d8f29118e04b407080f90baa174c018901d203e0fb425883c30fbe))) (q (q (ReplayFast.packedGroup 6 0x18740bd8227113a108430f80c90476198c78c423b819210840e580090b8208ec25388551e29187e30e817b00da0364113889d0842072c30f84a71e0219e400488548c3f18740bd806d044e227421081cb05b1089e3c181cb08bd05ee06c81cb00da089c79481cb0952088c0bd8659204505ee2548223025a11f4001800910aa0c0c6ec865d04f63abc0bd842d02c62ad230ec1cb00da18c4210861d0c3e19e40e580030012217c86990f915621dec798461f80da18c430e84210396187c33ccf330cc7149c0a7461f80da187c30e81cb000600242e790f90c923ebc25ec4bd1e5d18c630e8f288c470fcc10b81650ece1cb230fc8b900d918760e5807c897b129c2f940d981b23c6a25cc6c10d5108ee189884c844f108440440d9839601b403ec4a90e2501b6036807d01b2176c81240d981b201f479540d98c3a036403e806d0006001425c84bd04760bfc11380c905863d9211dc031047512e601884b88c3b036403e81cb0972072c001861d0fe21e1230ec1cb1c0e22a43a880450cba3af211dc23b0fe222ba25cc0d911821fc445940d980da01f406c84b8826b19ec09a867681b300c406c42279b1e01747ce40d9a03610845d68047204a0014113800301b1181633d86770e0612ea2fdc3f70c81036607080cf000a39ac08885c110061da43c780d889d30b1c310833104a912f681e8e0700ba401225cc07d1fbd0dc6195827104a90dbe0048b4680fb01b403e836f0bb63cb2161c22f00ba08340f881ef06e20e7c2de83ad0586301c05982ec892b10d4649822d091a08340f8829d070217bc163436f86de01f4465436f80fa00c43f88f2885ff00c43f842fb898a273203ec06d00fa0bec2ed826285f701f401880cd00da000c3c28f871f4e098c21082fb1f5e2eb484e8047209e206c0fb8211045e30ec7cb42fb884200c427082fe80fb00c4036807d05f6176c42f837320390bee01887f10196000c002901d1ed2089c7348111006200143a8907d008a1d8c3c58eaf01b309bc0fb81f304220acc00f87a701b101765f5822f03e201740f742798d5e1aa417d8bf680fb00c4036885f00fa176c1b98fee80fb00c4066907d20d20dba036c07d1e5601f413c80cd0006001479484211e1600c40268bff0e9210e428f852d1e661944018907d10d21ffc31c806d0c3e0f9c37a83e107be177c26e86f10dd60dfe1bf872a84f33c6c03ec07d04f200c400180051fbe406c3a880471036124e32e826f0b2912064e2828503a90f2e80d8be3204d0e8633e8675062a1cf214dc1cb0eb101f613c829b0bc6179c00183cb084212040e588931fae197431c807d04f6265a14dc03104f241f483483a12035042e085811305361a3c2c88c7c8903109c1e5c6390bce3fb4703812d000601f432e8ebd04f605ec21688e8877f12542e742ff89720f8a15dc421009a2d02151c003001203ca13cc2ff0b92178c2ef803110be434c83e88690c7203340018005077e09e43c288c71f5e3e5c21082d3054509e601885c1105a41f443490690c72032c2f38003000a09e47b4842110c6013430f8623094212c420c86f504ba20fc28f86750ef21cf424b427981960bbc018885f0c7203342f38003079609e47fc8421057509e6018885f0c72179c169837304f10f2e018837320410efe0188fdd06e63e1a1b7c0311fba0e847c342ff8c7200c483e906920b22e543ff82ff06dd0e86210804d0782227c593436f86de000c00485ce86df194424a864b07c62fdc1f3843907820f0c317842109624114388904685ff193c270836e85c3032c06686e0857736e432e807d02f609ec4748ea08547301431142799bb204b432e807d02f63abc0b18a9c80fb18fc13482a304ad000e07c807d1e4e03e403e8279000603247d2400381f2000c03e8f6684f303e403e80031ece032c808823f8952403c111c529009a1084302407d800601f43a0800300fa17ec15d8f2882970974291407d8006052c3c284a908fa088c0e685c3047e11cc2e882c506061fbc15a82ff106601f433c8483215e2214262879f181e0f8c12e84bc847f052c00187830006052c3c28223140e1f3411f804b04f108fe001814b0f0a170c21084a91099052e11f8003029601343c884a9044640742e882e1203d08fe0a5804d0092000c3c8823f03ea21f20a5c3a102950a6e347810b0132044a11fc5e7044607342eb81c905363fe20ddc1bb1695052e0a5823e874312a446882228643058c3fd423f80063da44328223847e000c1118f1b111617ea11fc003044617ec78d85d51e5e211c7944223800600c411184810f09088e11180310901088e111814b8062032c0a5901a8447000c111871d0baa1fbc00187850f06213c46a87e88447000c096822321fe203c2e987b28447179c190847d047e0e8432985d7060612a42e182230bce1a2425483be8743000c1d043bf8c7226ec24043a19ef217547ae432180060c8425880031ed20d063c688628643203c2ea8f6e85b3213418985c0857710841e5423f89520efa11dcf77019640f2085c2e709da042c183414d890e42ac1e0410b841a13a4085407d89521872001c14d0006175403e834101f20c847939015009a12c4210887283c3072c85b414d81f201f4807400380fa03e40018fda81e301343fa407d829a01f40788031019a000c0a58f86829b000c7ee807d8ba6) (ReplayFast.packedGroup 6 0x16401a8003084e12a4111900f00120e4c07a9020847f000c30e84a904463fe40e587e50c5208fc30e84a904463fe40e58fdd05320e4c810423f806a08fc793429980620164001800908b6129414c8ff8894b00c414c82f32039109e2138f28891b417482783cf0a6e07e221ac9c5050a02b43d78257066608dc14642cf886a2744116848d04d20b3a189c313094a12a404644a586263ca4251c03111790c4e01a8f2709520c4c80b83d189960b5a189c035201e3c9c25480590006002418980f51fed0c4e0e5839081d7091418e40598fea016407583d1096612a401885c106263df40648fc087a303ac79984a9006a023480c42d780622172149c6b50c2103ae02c82d701d612a4018829286973e940648f668687142c357428985c60a2410740e78a4e039a16bc0eb09520b5c046c03101190b5e16b80eb006a3f6c01a8dd3095200c4001865d0fb63ab216bc0eb095200c404684a9006a0d0c807408da1420232167c1e7058d03ae381805900621d04075805900621c0c3a084c90f6a3cb400488ad19963cba075cf3109920b642f9834d0b821ed444b82cf094e129425187330d7e20743cd852511360f4407583e90eb9089e30882ad0c81039e4cc886280b3089c073812d0062170442f84270ee233048578ef9050a02b4380830504ae0ce41be865904ba079c3ab809b009e0114052846d03b2016411681631e39089e1a580e700060b5c7ec8dcf1e4a12a4113862c85af039c01882d7084e011432cc0031fe2384432e8ec08c5b1974755434b81ce3ccc25483432045039e1a586590a56000c004871d0aae121431686bd098e039c798471d806242821a5c6590a5600c44ca834b0062000c6a48f1b0b821f2432e8e80869714ac01889950a56002478f90ad210e427442f8f2f213e413c857862d098e0d2c79888ad1e5901762ee805c8e27191c36086748cb31964381c0351e4d039e32380e68e0302b4142830504ae0ce412e89cb03cd1b7e19287af03be297232cc4a9006219622ffc4c90a4e17fa344c4c70c01074621e81d08cf3177411c87ae8cc71c4436f429385261e0a313c04b00863aba2fbc5290af917c62c587228aeb191c36082788ae7043c0c845378422314a274c38b0e5512f631b86328967198c782445f894e18f2208c1850a6d102e08880ec87970acc2fb867a84f3177c13c42ff8ace12ea085c5df0192042a170c52920110a8e2ef800921f1092e2b981d280fb12cc0df4035849601f42ed85e3054612f401a81c910be170485790d30f9a0b84344834b20390b863b981c91ff23ff421090650eee2fa41e08ea11dca398c1f382e0856f07243d14297a1a642bc1a5424b80fa00d40e485c10f9a176c2f184bd04963fec80d9025079615d417a424b806a072403e885f215e176c2f182a3097a102c2548ff9203a10cc3ac8215070a107414b82b703a6189c757407d854612f401a81c900060024002807d05fe1d440228eaf049625fc80f42ff85fe0a8a03ec03503920a8c3f884bd00fa406a1b7c58b0e510bee66e8254854700d40e4836f08fa033415185e30bbe176c3c28f971f5e098c169821515b10a8e1b780cd08fa00d40e480030012231c3c284210cf204541808fb109023e5c10085c10fb21f3415183c11f5e0f9c16982fb07c50dbe25e803509d20dbc2f185db20363fec17a84b1204e17c4812436f89d2117c25e80350392000c80d84210e023fec17a85c1210e12c43e687d9204e0f042f883e707c20f8c262902506de01b4815841120511c06274901b0cf2120408a4699800a1db2274c4bd006a072425486990bbe0bd427490208d3308ec25e445f8f0a12f401a81c908be1e0a25ec4bd019a1a6478544bd897a1a66794868982e200d225ec03503923cac3a086891e3e12f42e485df0bb63cc410084cb05a6217c84f87d9139a434c79981fb108a085419b8faa897b000c00485cf0e8200d40e48f29029a3ccc87c8649097a3cc2344c5e309023b147948679884200d40e487808ce7147c628440b806a0724205466381923c620a6c527084205322f8c1c90aeb08542f84145809206140a290c4829b053421c8415104a20ac834909f07822f54243414d87c22fdc1f384c502990366159857480db1b040698611055a2d5a01ac0d900da00d425482230cc63f7219fc2d109960cfa331c06d01b212a401a8223044e000c314ceaf1bb2197206cc06d006a03642f1861d9e3e329c41486711e510dc67d780c91ee100d601a80d90bbe01b41b8803109d312a422f85f30f050dc6018845f204100d606c85e300da0dc40188f29084200d21b8c0d90bbe3cc201ac74109964164843909d100e1f648278f1f05a60b4434882750c5200d216cd0870fb227320a7cd210cba39da06cc0d900da18740a7863105b211843a042d980da0db431842c38e1206f42d28450844f000c0028045044d053e318823b0cc6000c0188005092a06dc21080e100121cdc16182d90d76289c42a814f1aaa2eb402580471d8e3a24142826f06e1053e21085c1029e1f342938be91c8d0dc61b884e88cc71084004803105b2129c79188550cc63c9215bc0311cd20adc80e463184763ca224ac9d109290b0e00282c286db10841b6461d8c3a3c6a30fca070a4e19ca0bdc64702f51876036823b806201f2113c89110f6215a0bdc6c10cf5036606c81cb00da)) (q (ReplayFast.packedGroup 6 0x26741d683b1038a0ee41b6803900160904124436d800a1fa46ec8d8306da3782415c06702c2071c0e0899d05920ee487c85b9000a003c3f48de71bb236e46c18da10d1701343f745b98006002a164c06702c2071c0e0899d0591019e41f81c702c207141dc833d07fa016c2ed803b033e2d1c00285b909c21fa46ec8deb1b4233fc6a480671b0516e61dc85db168e16e40e28161038e0ff40cf81c10136016c19e8275133a04f42d581c309e618ec345882b1ac91a2e6df8dc91b3633f46a280671afd05860e381c1133a336441f809b04ea05841938db907721a2c415c7f9170d1a2e3458b171b411d3621087a482c3071c0e0899d02c236fc3fa8001009a005c19b8d7e82c3071c0e0899d19b2026c04e843902c209d43a681c70386379c6ec8da11a02097403c84e5083a01340474803808e1fbe3a7877e8e9b1db467f8dd904ea07e43eb8595808e1d3a272c5231b05058613a81c703861d840b084e4803b00744f244e59b8a33f46df80470c7210943a6416184ea379c10b816103f10ed60238852864f04f46b2415599e2029c68a4143838e070c0068074827b071c0e18dd9028633fc1938d23009604f46e9843f02aa01d420e87ef2285055667f800d02aa336209ecdd9064e348c02581c1038a04f46f083b5020e1fa426288391b050ed609e8de1028633fc6ec80c908ba1f7c6c14327828633fc2d581c7038216cc4ce809b107e04f41da8005019216542a0882a828737642d585b3008e0c9c06480cb1a92360c6f085410a52005c18f8142864f071c0e083271a4626741da883e864f139428f8dd9038207144018d83064e1fa2401c4e50a3e37642d581c10b6607140968541064f0c9c08344e59bb2071c0e081c51066360c2728db9133a041c69184c5100604f46f08849106e20a4422c4430bed200e0e281c109ca36e408384c5038e26746918dd9008e200c6e944e589ca376241fc5ab0b7a112c0cd44e583ea20cc6c1839f074e005c19c831f008e0eb40e081c51a92050c2948de1170213941758104907314a4202483589520b5a3b6c8350eda371241ac213042e36b2043c1c70382021a193c4c5027a0c9c6e941558b7216f41e38154880b2084243414382861ea43c14155880a0552419c1c103860562418c43d192920ae12980168c5b1d3c316482191b620f22aac8db0aa9206e00285ab0382070c2d9801702ae1502407c4230fb9202621287a2900710fc3b847fd899e1dc21facdd307ea37ba3fcc2d31bdd1f663ec877a8fd711143f58df68fe30f3c46d881e8fdf20a43c1408796fe27fc0438ad6871f06140e0838f15c511760e381c308b91fae21e84431a4d1fa62d581c1038616cc0ac8157066e14fa3f2c3ad07622f2a3f1c3ad074e0ec41cf8c170ece34b23efc41d062d1f7625888728fb7345469987558f3e12c43aa47d3838e07143b1873f07ce42144e58040806300c4847442b806210aa1c9c03107251f4601887de8e8b00c43a247c98062332a1c8c03107210b6601882d88f8f00c43e4408f8062023a1c2c03107091dde0188776862f00c418b437380620dca3dac0310f69022e018808a8f7b00c45c446a580621a923dcc03121451eae01890768a0300c42804129806204a21a6c03106991e9e0188c74843f00c410f47a580622eb23d1c03117fd1e660188b268f1700c4578474380621d0a39fc0310e7d1e0e01890728f0300c442f477b8062421a3bcc03120b11d1e01887468ee300c4831474980621d2200dc031038e07040e28b6d0e7e421459f81d31a42358c00d801d030a27823a8c03100021d420a2c03102891dbe2de85b3085d1db610e82171b351d9e018876e8ec700c45b642418b72071c2de81c5007600e4120803508051d3e018874e8ebf147c18f80168ebb144428b849a8eb30aac06341af870604240d7452f8fba2084297474185d20bb42f0820a8e7b0ba414c82ec8e73178c24a44b7896e15b230dc215191a186c41145458612151239bcb93042e44ec2f647358bb6173a399c55b0b0a0eba392c7251f2a3e342938f8a8e4b3fcc296852b1fd91c7601589a50b2231f43cc42e185c240347ce852d20090b86170852b0a4e3e6a170c2e11f451c4e2358c7e8e071bdc7c84701881213cc28683e0854f0a9c03282728db7026c418809e80471d8c10986db004515b6325849c839307242b646bf808e108c20c451d8d961474084810707060baa35ec583075d19761fb8bf30c1519660ab858702b9142e14e850a8c5b1f5c84c406d8ba201b2193c04b0fa1072e0e5832684671774119462980961c9230ec005195d014e1d58052872b179c1ca412f8ba204ba144c5e1051117ce2e8871286030eec18044d78bbe135a1bbc5db06ed0cf62ed833c860f177c18345c1801a02d401e450b82be0e1c14545098306057a25ec51f02bd051e67181468967002c2e583250f5e02b414c837914b9129601386fc891b2e4c56681648533178414289c50e720a62239c011092510d61fe861086e311d4603405d8ba601720b9c5dd02e50d2e2ee823904190c4e2ee843480db17640c583fd00d90a663d7828505120ca211fc3b9115904be323812e80b308fc1898741095200d41a5878300b21424239405980b20a6411f83130e8212a401a834b06e2131c241883520ba2cf43c14427897a123214cc0030012116a11fc031047e) (q (ReplayFast.packedGroup 6 0x14561dc8734868714541a144b98bb212e22c2c821090515fe01a84648afb12ac37284848a8b10b427344f78886108c8a144e58a5a1d22248c5e3041911de29188cf1561117638b81bc88ab00fc01c847708050cbe0ac832f02b910de2628c33078510c6632853d0a460cdc0b6815c8833096412b833106560f52208c4210f410fd621e86ee87b3138c03f43d7887e1e8a1eac27d01410e2e2bf865e80ff171403f849e864f0e2c19343b786720dec12b43b1809a14b43d543af8b8a12721d6c50d014d04ce1bc813287530eec2c2853e874f00242c88589020d0e7e3a58ab0872b0d4c1c7c33301410db615686070c850d2602587aa865f0df40da432981ee0c9e2c981b085e31a3457342c989ba032c2668587020d0b1e1a8837b01410aee13284250c72092a146c46d0eb109060d581a10132096c1828338846b0fb47334231842a39b2112c3ef004506be0d781b284331ec40b741d59e5a0ad4816417f8b0605fa0e3c5e315f21c242c180a680ab041c086851700a907160d0810681f303e42e741c38bb644d40cb84e302020ddc2c1818f0e1214cc05341c18b260e2c14c872a816318e405886d8833708c411a80a0832339bc15a8e3c831f126c2df849e830b0ff401e400180021cca0b0c0010a890176000805c82b7000447141558002056a0a2c0010861050e000879282830004248413f8002188209ec001065104ce000828c825700040ea4029800200a2080c0010449038e00083b68157000419740a780020eba050c001058d021e02588da80ff00042e18bf70b061c2424d8133069101d63c683c480df00042ef855b0976138438486bd17ed019e0d08b2f00af041c02ac30d025501461c080a0803710fc8a140198dba195200bc43d031d00063b780a7002e000400d8cf91b16019c68d8075028602ac025806f00321e9200dc001014e0eb40e081c3074e0ec41cf801b0c7611740b0401b8382070c31d87e88003005c00080a70036108c6c581c1038618ec0cd87e88003000402382191b15006e0538067014e005c0288d83009e07040e18523066e18ec12e815710361d9c02c8ce10482006a028c1c10386346c19b863b02ae01646964017814e0c9c09e83ad0382070c1cf81c5002e01143c187a900ce015c211805500a234540b187dd120e29bc5178d3301ca038c42a8ab7153213dc15d405188460c9c0e381c1038607140c2805114de1d9c0b18ccf0fa2003c0c84057808a0c9c6a68d2902c6061409f875f02810156022873f20fe015468f8d1520ca34a202ac045064e07040e1818500a229bc3b38163199e1f4c6a04051838e07040e1805514de01444f94055838e07040e1805700aa279a00dcdab0fc61f4c6704017838e070c00b876119fd005e67f80a700ce01fc0e381c300f201d412e80070036005c6948d1f072a108469781010fb5005e0e381c300f20974193813d075a0e7c02481450e7e147c8428017010e094c3a0821103a6368200dc1c7038601e40a1825d00ce0c9c1d681c1074e0ec41cf81c502aa01240c2873f210a006c6d38cd71a8610840888a368037012466c813d167e006c2108dbe82ab04f46948d1f199a0134210801a80ff029c0e381c3063e005c000873f210a019c164807f19de348403c876104ba050c0aa407f802e000439f908511b6204c41785ab0b6604b42a08651038e070c1b682f108ba01e412e8143173601fa178c327030a005c28f82f086db0c9c0c280170a3e071c0e1876105e3340c3148cfc8593019c18f80170a3e071c0e182c90ec2340c3528cee85930c7c00b80010e861cfc84288db105e147c1648d030afa019c2218cee8593019c00b80010a3e071c0e1807904ba096c13a82c903a6084469183270e8e1fac2f18c3d08210b2668f86a51b4d0aee35382f0849f149c3a441559a3e2cfc6664141830a05043c140a782aa029c3a882198382070c0ac80cd0337016470340a782aa0eb40e081c3074e0ec41cf80a70002011c0ac845d019a058602c8c16814f05542108160810f071c0e18079010e029c12987e482c31e0c4148df3083207040e1851f0a4e05640668de082ab0e7c1d383390ea2005a03ac1c7038601d2053c76f02850226857878080eb1dbc03a40878386071c3b0401d8c9a1aba00cc01900ce04f41d683b1073e178c2ef83d707b20ba41458ab11a4635946dc8d83038e07043fc838f030a021c04489ee8033019c00c85ab0b7a11445e6401980321fcc03385ab0b7a114200cc1c7038a05840208cd9003a0c9c0b0876d027a0eb41cf82e900321b341f98de68033071c0e2868513f2006451e401d82c2019c0e381c30b7a16cc3b08219086e00740aa8cfd1a420fcc021842d0ec500760e381c51a1634bc053842d141600744fe41558336071c0e2821707e627ec51f811102a908660e381c5008233620cdc1c7038a010409e83ad074e0ec41cf8cd31ac6311467a8d190336085c05389fa833704f41d683a707620e7c66983f3188905861d681c7076207141d4824e80cf0eb40e381c1076207144ce81610336019c10c82c907ae115210cc83f04320c040e083bb00ce05840cd81c7133a0eb41d383b1038a16e4006800f049201041ea827309ca0aec6ec421980ce05840e381c1133a04f41d683b1038a20ac1b6821904220924007803b07ce35941fa8db886db019c0b081c70382) (ReplayFast.packedGroup 6 0x214244dc3bb1102219244bc4e307c6224e1f3842a912300342bf488b8776222c7488047173522362118b9c91173e242108a9309ce3932443c2d31ea5220e67984a110651e3e271878e9103108c3498c3f086521fe7298a931d2d21f62088f9890f723bc3e54863894e0e423e2c7c51f890f861f083e28f131744180459d8b3a1e24431486d88c23c32433c4c70e89218e7d388630af21be4834882d1f4a3ea4328842101f22e6c273804710cb39445498e9490c70eec7d4459d8f12167242cc4611e2d1e267d384611e1508a6114911e8b3b3ebc42b8fa710b21e247cf8f9d006a15e41c290691d260c045f4859d1c9d1e261dc87891f5a447c7d483d91f563d4c42fc21505a602a242ec215015121667c683010452175a3c4cfab1f520c041ec8f530f120ad4785485790b2215c42dcfa70682129c7d648599f4e3e1c2bc86f905ea41a441684a11f5210841e083e7006a194424e851f06ea10e45e6485787722d1a42ac21301512046082881102111ffe254884e87971e042bc8cf3215e1ffc25083cb037d1306356849104ea0b2c09482d9087213022bdc2110d5a124413a82cb0af5214e0448740909f10b403a46978f1a1a5a1dfc3bb077d21362e8864b14411c8e2f187228f1f192c065834709991c8e1dd878e87c31c8c1f045478252151c3c048478baa11ca3f5c64f0fd521062e88514907f128428f883286b30fcc1ac4839841631fc059465385ce0d2a114cf8b0ca622c4114883788223e223dfc04b0f7d08a632988b11f1608a4726879b87e610aa114cf8b00061cd47488047045103b60fd87d70ed21e6c07645178a2e144c01d483389c6032c24c482b95aa062435443ad8b020eb2410c43d0e2d147628786c30a3913e627c815e8e47134c0ad458f8b1e1c8a21fced9087e3efa0d7c1af020d1b4622882910de1166635485990d6519d627180cb00ad18a606590ca80af015c08643158b920d7436883a3062a1e5a1aec5c90c520d7433a470b8aba158c24c44bb8a2612ea1aec35d0e151bc624f84990c96130a1b6c0030b9d0ab6156836d16ae2f3431f43bf80060efa1bfc6f106fe1baa40dc74b04b520262ed8b468f4720bc3d147f98df2111467243d5956208841ea47f7831216320e3c5e30936071c24f45f38bb61c242f983e28fd7178406a84e1038e126a396c487216a102a366cacd08e118ae258807483231b340c845f5842e17d22f9c3f9014d03b6396811107ce2f4c07640d982f603642f9462588421892163c42111060dd206ec62b01ba40ea014c27f050e00a416347e9809a012c73a47e5814204fc3f1c0b70db502c638880b08fbb162404e4685860a028231ec4b10d090bf63ff908507e6087417e863c8c27184c58947db8006171c400407f800601fa3c4c21505a61e223eac863084222023e9c4c5165d01fe270807e8fa3000c2ce47bf8b861e923dac7cb0fae0d8a3d8c0030b8a1ea63c188db10521e8e4098b9a8aef0ee4892416f8aee0f2427d816e8f271434278476d873a1db23c7c5d512fd0f6e21e83da8edf01647ef476d85561b6a288c511033d1d9e13180f120391a6e2a4902b0a5a406a2a4c5290a56408a043c0870f01083e10787750dfa0e7417642c7858e0962255c8750c6510962128316818b15242d780c4826f131416b40df856a34243e5878f107612ac34d80df026e1d3a3b1c0b50e3e0df404d4761809a1d3a16ec2dd02a9089e113860a876f0edc12c475f8842218c1e084a107ce034a3acc5e30f491d4607687d520991c3612d824d027d071e2ad82d5038d023e0238423011d1a3e2af870c89cb194c3474493809a13921ebc04b07ad0d3e0088492846b0fcc11a40678192019a06bc34f01ad052625581488227042c08944b98c8e12e22c8c5d10b210ca61c183288e73003c39c41c58192071207cc00901f11256007849482f717440bd410181960402099c30b026516f632785bc87b3032c1ec47478bba2d52274c59309d1181632486048b171abc2c586aa8e8713243da458d8d661aac2fc86a70b1a143c053474184ca2cfa127c425008e093a150c2a10f7d1a8615f867a8d1f12c435d455989520e4a10cc61303a5035e06b855904310dfe2c5837e81a717cc43680d28c132d3437c42e38a521a92089c30709da176c17381130d42043430483870d1d0b7617182dd01411cd600684648e67177c476414982921e7a061c0b504de030a395c3ef087a1fc238fc0b50db51c5e02388088d5b178c10542a9855202ca00ec6c10bb212e400e871f05d11a3e34784ed0bbe007420d86ac88630eec218800a8ddf0e1c3fb46e58dca3c042548f808dcb129c2588efe8d9b08740ea46598012196235ec6dd022d1aee35d8f2a8d4f169c2da84f08d27011c3a4466b8cd6202a342c2b51602085434988868c87011c3fa45fb89da177c32785fb0e7518ee1f681168c53170c2e4867a8c43136c27580a68c0f1be42228b5a886f0fb421b8b148bf70b540de81c38196070a26ac0cb09aa047408445b985e22c941aa81808187030c2f544938926171c2dc45bf80961d3a2dec0050b67177c27084d1893e0d1e24d8bf70e12160c2ad82d5014d07fe32784e109f905861a8816082df1d4c42084d081a303441a381ff17fa05ba28cc5190d9d16ae2ed86110bf6183209ec29f07560e7409e45918d82191c0bd85650ced))))) (q (q (q (ReplayFast.packedGroup 6 0x1be41c9883b095202ca1d7c5571f4e219c2088fcd06260f021b6c28116910a3e00d828f10da3e9a1a3c21105f7087c2bc831f210a0bea0b9c2390e8e05cc1fe818b0ba21c4c307433588461e92156c5270d490a3e00d85571f4e12043a6804b08c23b0a00dc01b051e155c7c68fa705320ab4769428f8aae006c7d3828f0c820cd432783bb06da193c37a43358c9e0eec1b6864f07763e9c19a83af0b9d0a3e147834700350a3e147801a87af1dc45c887aa851f0a3c7d385570c9e0eec07a872f00061fac381841107ad0ebe39780871d9d0a3e7d385570776193c07a83130ba20a3a113c0350fd5006e2ab8fa70036089c7e183af08223eca1d7c481075d0f060438ed8844f3e9c00d82271f5610447d242279f4e155c00d8f87044e00d437c87cd0aae0eec7d383c1084e0e144778be900961fa4005800d1c6d109e14282ab064a1dd41c182ec8783120430542278df200d421087cd11de0f04025804707ce3b5474c859f050a089a155c99d050a1ebc15584a500150f5e3318ed4855b012c46e42278d5a1cd43b686fc8037155c7d38427044e0ab47e38fb31f921be43e6882d0842139c00d85431ca90ab61138427055a155c7d386791f6e108439983d71db11cce21082850e8e10f42d48e5a8cf33e9c33c8fa50df21b643bd881d0f9a20b443a87870842139c00d8fa70a861ccc1ed8e488a8708e43a387af04ea150c094473381960bd4250814d0a3e15b444b47258c961ea233ccfb908421be43e6882d09ce006c72e86791db5089e21385571f4e089c7e38fc908421be43e688610782012c1f38ed3030e1c941924227844e3eba205c2390869089e2ab8427055a3e9c37c87cd044e0b2c21083c107ce061c26282d91f61089e3998fa70df21f3427a820d064a08dc30586cf08161714210865d1146089a39dc0350f51102e39d8035038e131416c8f5908163c6239dc6f905960c940fc88ee88171b6444087950816221a399c64b10811c9e4d286748c17138c89a859f0e120a441f38882885721dc36c44278aae3e9c42b84270856182a381c0031d9e198e02587a88c1719442ab8fa706260c04147c0030df21f34416828f173510ae42b85571f4e1e24213cfb3087a0c4c769804b0f310ebe769804b0e990a3e025828e855b155c7d38f931f1a109c7ca8727055a3e2437c881d087a04a433382750e8e3932156cfa7084e3e542ab803508421c0c27a8f930af21dec260842b20d21e1c11b82ad07ce0f1433186cf0c16128428f83ae8e4b13143924727909a3e3236ec6dd07b51c9616582d88c5f029c1fb83e0884f155c7d386510602000c21383131d960c0421087be8aa70f9c2a9461b89c215d22abc0af1f2d092e15d886480ff01fc2e740b3995a3c62057c0af01663e9c7d885270ef6427c2ab8f0a815f3ea430d8fa7015e1904317824b01963e947d384210df2104443c87cd0b7e011c27383c11daa3a643938e568497193c12586f588420eec37c888108221f3474c84e71526395a125c3bb04963ed2320cfa71f1e20dc317c0350669186e7d380af0c363e3437c85790f9a21a43af87c48c3702cc0578347868e3e1a245c76511310d1e1a38fa708423e9437c857905ea1f3441688690942139c1e0801b0ebe1cec1f3848b11ba011c728861b0f763c2a30dced70dc23a6a245cfa70c9e226a213c5790ef241a4414888a868f193c2708035031e1cca10cc21507da10f41e7861b04310cd6270864f068e0352114c4270db102ce059848b015e08a47d382b7066a0bd2059c0af091608a47d3885b168e174436080b286b3091401c4147828e1702114cfa706b23e3c21088631f2208a43d08f8884530ee411443599f4e1de437c88070f9a218c3af8f908497108410a86390576092c12e887f04ae09d41ac4611887a3232245cfa909160c047d28fa70842000c1dd87b1008e219421e85a8891702bc03f830083f3012c76640b3825e097412b8275091618bc82781f9042202cc30884750c8118be405886b0ebd04be21080d909421f5428386f5056604ba213c875084d16760238e94852708441494405898e10120a6c711087a198c3178617082902be7d380af029a2162170c6f9105a1dec84f857920d2149c210837507820f24656414d8b3a02bc23e814d05c21dec84f85571e1105362ce80af1f4e053445385270ef6427c2ab81d11e190536392859d015e3e9c454814d11650f8e45783e291673e9c7e7857908420e148348471110d22a64548fa70a4e1dec84f855711620f9471d48b1867a22be2628cac91533e9c453c4611e311c962ce80af08fa1c943bd909f0aae3c1a057c0af1f5d03b610980ec815f02bc7cb40d781ae189244fcca1114d221e72e88911d39214619e84c505b102be0578fa91f4e3e1c36c8579209e41a47d5821518760eec3c2838517d22192057c59d015e3ea2330c4390e2d02be7c388511f4e198444f88870db2413c1dd80030b9e192c210904d0fea09d412b825d1f6202bc7d6489f910e1b64827889f0df220b42bc886907762194211804704ca2ccc826466181960eec454864b0cc122a6065889b113f3e9444ec3ef0855225e72c87bb1c7519863c090af0db2413c1b18fad1ca22a4c74a8f0b08461982428cfa70af221a483486d9209e225c4438855006a226c2e28421015241341e0821104ea0f9c12b860f04ba) (ReplayFast.packedGroup 6 0x1d521bfc70d048a170219fc3911e5505ee35d84e50952409a06cc14901be091c00e82f501be148c12e8ab104ea052419b843101b20684592822102ae14d4210813f0e961ba408d837e81b310f406c84a91ed604bc33c40d99e56219c0978f30803b148c12e8431025a1b5480d8f291bae376c254801d203e11643cf401d866e3ca4218901b0a46097406c85670c9210c480d84a9156209d40fa854f1ed219b419f83e720421c6c122801c81b312a41c9902102f60364159842d089d091e06f852304ba2ac413a8149066e091c2b883b90016004c03584fb02ba055c29a80990be62f341fb83ac8ae322d4733424781be052419b84311562091c808900f08c23c9a2b3c5fd0a6a22522a7c1a1038a088408d813e848f062c39a8099048d14be2ed84dd0c5d142e17885670b71038e0c583fd01c513ee29d81a902b1113e2548eaf016a01f41f3866d06ce3da421c844e80fb067c2e0810f042201f2242ceaf0e6a403a10dc8ab090d037e06f821b049607fc3288397090a39a21cbc7b5080a1f341cb448587762a4c1908435808a3aba190c73f20fe3ca41908eae81bf037c80d83e18e66092a1bfc0b50d46067a1acc04d0869038e22385db01c5086e12580f104350aa63b9906481c719441f084e101c614c42b2837e8437086c151c3e51cd1086e06f824b2036403c1dd873510123abc80f88271e51051e25487b881a70f9c43480d2824f090c15440df8496037c34e82a306e6174441e821b1e5d037e1ac824b02923ca47b484a901be403c09381470cde0f9c0228e691d5e170412682450985037e1dc8809203e037c41382131d5e1cd473444358e9e1ed2202c61314190d6612584050d3a092c20283590ba20d963dd901e86b305241258405095210d400383b9201e051c0228eaf06b20d947344359849a02d42f5826b083a046c1ac441d849a0e3c386414789521d94439874f102610743e587b5078639a41f388bb028e3aba21ac4a908b6408421a900f02d212141f780451cd22a4c75744358952176c33488090f961f5c442901f06c60ad4684865f1cd2084435a8434890b131c2c2440588fa3ca420285d10d76088a202cf290547013415183b90efa3c9a151c45b1e6214a4026847d080a088c79388090d750526151870304960524066850b1dd50a8e29787030496052424287030496052429784fb00960a8a297c7030496052428580cd0006002446387850b7e1f5c28ccab108b609d4305450b80b20522151c74f0fae236c40f80c90fde2ac47b6827505a240bc151901306ae195227dc4772039137e0218eba890b033423b902488b31f2c3e6883b078a0f0c24184850ae2153c27d84590a5d12f666e85228973138c6184247844213e20a4c703049605241238703049611dc0a480872039091e23b8eec82930524381824b03ea091c1e383571562148c25e8275053a147c29e828b0712137c7758ec50afa219c7778ef10c9212e226fc51f0691091e0a48703049607d419b8ab10a46137c25e829d04e2147c145839b0712091c77383570691091e1dc85db0e6a202434782470dda171432685ab0a322c84307871307b912f619b8ab10a16148a0a4c703049610c477481490e06092c25e901a8b0b12a42c244bd9562148c14e8275066e0f1c36a81f505160d5c1c3838902be147c794857d0cfe191480f90210973176425c41858d6a28920a4cee90292406c2e88277201e407c2538b170f6e213c0c28e688293406c381824b03ea403c1dc85db02923ca20c2c1851d5d052688f83371562148c80f829d051609741c384bd02911df63b2877c8547000c151477d905e17de21e85f689af00d48084397898a30cc1cb41ff809a0a3a06ac4e101aa07fc24d85b5052231e2037c0d509c2135c037849a89731b0425c877d0d551db634786ec830b08440c2475f8842122a38dc5d90e351cce02688788e6309ac0504185801a062c19e81850b1202f422847038eb603c477446fd8772202227bc4f71052329a37ac82f10891a7e026804911ad19e681484cf05a62eba331c5a91cbd14061f985008c83010c3fa462d84261a7a2fac3f10be9140610b850089bf096c26f82588c2720743da460b85a240a2150c2a104ad155e253884e8a8701143fa44df853a137a273c3f30a01137e14583991035130e3f2813f117d1296024862c892f137c2618496887f01143f7424b8496045c02c8fa88497045c00d8fa7087e092c7d28fa91f2e17844338fae887f006c2f18f9704973e1c00d8fa7084e1e0485790d306c608542e5824a87eb12a42118074822f3e9c00d8f87084e10fc08b43cd87e20fd208bc1170bc2177c43e4117894a11f47d78fa50df20fb41e6881d022e1e12252c5e31f2d10fe21382b71f0d109e1d78faa879b0fb42e486f903922074250849b098a0f321ebc3f30e622fa21d7c01b075e17647d785db1f4a3e9c37c881d167a131c7d443c184ee29821d7c01b0bba3e5c00d83af0bb23eba011c3ef0cce008c40a43af9f4e006c7c385db1f4a11f42e585790df21b64842881d209e0f6c46e804706c61e1443243458846011c245428f887a0f5a0fcc103035a0d12059c61313e9006e00d855705323e9c0fc87f48037006c059828e82670c9414287af015a04cc12b40b39f4e0ebc2ab80b31fa2149c1e084110e663f321e0cfa71db210fc1a440b3898e)) (q (ReplayFast.packedGroup 6 0x9fa045c08b030a021c1bf8eec830b01e41dc818b067a0d7414a84dd014e11ac1df8a93030a0b4c75b84f71de1061619e84c507fa0e44215818501510e461dc8a9320663adc1688f30811701e404582d31fca3bc43168e708117022c03c435d8b5a169426985f286b31c2c1ac408b81161fd40258ef281171e043bc90d3100e413413a825704ba022c42a8fe30dee1892045ce6f0842022a1acc42f08de119c1ee432f843a0fcc1e5416d88461d6203cc16d00f20cbc0438eed0af241a45f48358865f0cbc05bc78100be02da197c16d0bc60ee4197807f8c9e01fa197c16d0bc6021c197835d0df21f341bf85d5092a2fa471c437f9dba1be43e68be9006a0e141b3ce390e6a39e21aecef11de63bbc36c880511121de45ca86b70e220d342bd84c5097e304a1acc5e3077200d43a68047001600440078e2c86930bf42bc432f810e01e47764233806a2e6a105c6f90f9a167c89a83e708720f0c41f87aa829f016c1ad805d0b7a082c2ed84f5046501e603c805b0bb6053c27a835b00ba16f410582338e4e44d2105c35b0bb608bc10583810ba608cc176830f0b55053e03c85d30fea011c025814e82570ee440040798bce01e42f3805f02550c862ed874c82df115c0b742d1808e203a167c5c306b901be327806e854f176c32e417f8b0205fa151c7db059d0a3e001871484ff193c2d941738bba05ca11bc0470fd107ee1af82a6803b073400e41638c96058c26884d30a5d078621c83b0837f138c06581fa80f301e40b6c0871dc901e603c812b81e2109a087c7090c360a4424b845080f313d42ed83bb019a1fac005816d046606fc0e384c509ba05cc08783f702561fcc35a81e108721b2411b851f00f20d24771834d1dc101e60b68079037f03343f584f50bb606fa03cc0cd0fd605b411983bb001613d42ed81c709ba05cc08783f702561fcc0f0843908d61a0c23685d10d92183c11b82110a3e122403c87cb049b20b41ba416d8776033400585db09c62fdc3848b5908a20a4420c81a502b205b441941bf8b8a192c0f0865d08160eec066800b021e137429c86f080f306fc0e982b304ba19f40b58079002508de1dd80cd001615b4197801302da05d4050813b1591043e053810f002504ae1fb87f308d604ac30a82830dde08dc11080a083ff138c0fdcbf70e121b420f0c6cf174608dc2484163819a14cc25b41498cc2062a087c0cd0b4605dc299832e81b3146c03340b786e6092a02fc0cd0861013e05b809a803b017c13f801d0ece017c027814902c6033412587ef009a10d4066800501c20a8c12680b5098617ac1cd825d11921b6a00fc111003d017e087832100be00741ac80d90ca20eec1cb8244821f0c840fd832100be007480e8047051d017e02f804f03c2036410a810f0f6a1da42f68f2883c3078402f81fb886210fc12541e180be058e13f80d92035017e00e8f2d003a404c027801d04fe40941dd901d0862002c12585bd009a40bc39f874f05a641fc3eb81fb05a2084c13a824504ae058c12e842300bd013e13f801d009e1ecc3c2868b0f21013e00e804f1eda03647b4404f83c20c840ff804f01b20d6632883bb1d5e0e5c19fca931cd1013e1dd8149009e10fc125853d0a1631920ffc32103c20074218824b03fe4072190c27f2036007406c902483c309fc00e81e106421e1402687ef0f650c86190824b08620524190824b04fe40441dc800b1ed60cdc29181a10442055c03585b6866b3ab45498e6686430c8434581e08643078413f801d009a40947b690130ca2138c0cb82878936147c250873f0f5641a421c8b2307bd07860f0827f050e092c18bd01b1ed212e480742878f22406c7b4900f0ca2138c24d84a1052e1dfc40987c702ca043a13fc05901ad078600e901c8297052c12540d98fde11dc026824a81af0adc06c801d203a035c80984c90cd6281c79640d7803a407406b83b9048a3cb450387cd0f69035e36a804708461d3c39f81e110de41fc25384a904ca109406b87fa848b3acc5498e6c81b30adc0a480d9003a40747b6873304960cdc55885230342055c13a828704fe09741af80a1116a219c736902f02360b7c08240d9862e0914190833506b20cfc06c435988ee0d64125433f87722a4c2308e80866b0074759873507ca39b2190c01d203a043c79482970952204c0b24245803a09147b48f6d0846085477d84a9136e0f142948813049642bc25e4245829200741c2824520390c5e0a48f67062e3ab400e9013042a403c0a48781215e434c1b181d31cce097400680b50a4601dc3ef824a862f403c122c423062e1a4c125851f066e2c92087c4851cd10076087801d00060024122845b06420cd41258785019a146481487d7099e2d8a19ac0f1021d0c86122810f003a000c004817104961e1406685230a324044795825d0f9e2024842879f204d091602c801c821f00740a480590006002422d8321021e0912190c035201d091673487912042133c202410f8006002422d88c7025a001480d87912042032c26782d306420114757824d09860e6c122871f0d3209d4087875086430c842aa878b016a15ca123c047066908a627486ec81bf10f4114401d81be148c12e8ab104ea10c400e88b51cd639a406cc4611c79007612380df0a4609740a483370862007406c817b067e10f41b383e706fe11848138eb10846) (q (ReplayFast.packedGroup 6 0x45a016c03109c6061c57c80cb003e0ee4005914f005a1ab404c810680ab025401880cb09c6007c32584cd093605fc64081a100a903560e28b2f061a077c17540af8062032c271801f0bc62be40c381bd089216b416a851b038a210a054c481003d025601880cb09c61944080849b094202a406a80af012a13f43ae8109059640742468e68812b02bc04a40d58062032c2718651038e02a47fc40af803e00c406584e30ca2126c2508b810a6212d40ad83df07ce043a054c03101960ee405484e3153e30c403f804d0b3902a601884e31862025e0788116812b007c01880cb09c619440e3827f09fa135408e83fb020e0f7c0d5809505d60c2c020407f832e00c61dc80310bbe01fa049c17902b9020616982d880f308e43a38093010100c6018807920423cc408a8eb7008e0b4446d9033105e03b203cc01f0062120417781150276061403c85db06ba174c1808125012e02a47b48e691e52408c16980ae815306141ae81250ba6176c18080a9029e3a3a054c2d304f603540548423149a2f7c08887111e6502a675c80af1d0101e6018801f0902045409d818500f2058c7b44079803e00c424081150276061403c8f6d1c961084238821707e606ea03cc0790c863aca03cc2d3084202a47198079008e05920c2c3b9006a200209dcf1f1ff23a84023878305a2236c4148fff01db204c325823281632a7c0018472806300c40768eb7016240bc2ed8247204102c601880ed1d6e3f94058900110064082076c0311fca02c4800889107ca39c2058c0e3003d02a63668b9281071e0486982d318760a4c21540318276020c01880a91fba3abc4298e6881533f747b4801d05a6016c4289022806300c4041813b0152176c0588f5b1c963a3c3a0804710f502c609d8083006202a42ed82d3037e091c74f40a984f607d4177818503ea067416980a91fc2397c10b8421163900c60418031031610e405887171d1d02c6018833d098a020c09d82d301da02c40f540ed85a6176c13d81f505de007404b842117be1c4475c80470f4900c6041813b00623d6c7b688031d1d00c60188f1b1d3e00d416880470e4a3f8a018c2d3003a00d442f90311d66011c01840838276020c44881e10bb63f747b48f291cd20b4c07641e1810622447b4813b02c70b4c7948e690e6e4072041c13b1122058c2ed81e11eb63bec00e84211ee6124c3dd8f5301063dba0f0c35d024a176c09d81f505de0b4c0f08e5f1e3600d421081110f4a293402683590036131402f81eb85b23f9a0f0c2d3037f07d4177801d012e215406ace73006a108438880d482c704ec4488163030b3d6c7b683d71c95058e16980a91fc2397c39b8f1a81530b4c0548855046104ee09d801f09023fe209dc01f02c606142ed813b1fa63c7c3a687bb009a3ffc0418f968277176c1dc801f050a0c943ba82ed073204ec0f582550f8200d4005418581c63ff43cd8e6282c7007c0b180e31ff1058e00f889102c6176c0b982471d41058e0718ffd1fa60e1475040c3801e030a0a7c04706410456008857e81c7178c36f40d597be0b6426283588163007c19e803501c502be3888111149d025e2f8858f17ed022e17681a702bd020e0668163003d020604b804080f339bc7198e3d00df12c4427405b9d5e40741c28fdc803f007c0378ee8803f020c00f807900b601bc040808b0bf63da2045c5db00de06fc7bd4081810209dc045808300f2176c037812918563da2045c0b100de408a041c081016201e42ed806f01aa02bc8104081803e01e40a785d300de11cc3208ea280f301e40378185204101e6040807900de40740419022810301bc23e83c701020c5c045408180f201bc02f80811f4d01e603c806f022a401c0c2c03504fd04560378227204101e600f807909c60f6408a806f1ff104562f18495038501e6058806f022a3fe4340801f00f2070c26281848387178c1618af8830b01bc80e901f20461adc1a6411580de3fe4391801e8163017c037808b8eb63e9a041c2770161020616984a4803f01bc774801f011600140378f691fba07fc2ed85e3203a237c7fc401f811616f40379021003e03547fc401f811601bc2de90210eb6045c02f90230982084437c874f0df21da4313800d1cd23ca400f8083010204a206ac2d31365022e0378465019a045c3ad8ee880f301e43e8873880f308b402985e319263124106406f80de021c764808700f2011c04583b90196002c0088e7880f3065c0438ec900df021c0c2864f00de070c39d406f830a021c03c847d0fea013408a864f0bbe0354037861b1dd9070e026805f1d9900c6018857905b2147c83484c5177a12620c2c079010e022c77882d3006a15e43fa80a920d2011c10881851cf2174c0fb41859dda39e45f48184832f032c271820b0b920a1c24f410f8f1a0f0a045c0790116017c1f0408b80f211f4045864b021e177c270878f0c36065c7798ec91dda01bc08a81e117ed01be76284e1093601bc25086231c71065e02581658c961cea087c08b010e3bc47798edd00f2192c37c87810f9a20b4869810f1d92138c06581c3032e126c776851f09421afc0b28366830b1cd471c410f85a60b6442a81fd098a38e419e8eec811701e404585db0f0242bc0438eed1dba085427f40af8c9e13840878bf68117022c0df80871d91022e04580790fea07d402680af019a) (ReplayFast.packedGroup 6 0x408c29580e30966022c14485e10db60c943d780270596403c7b481671cd1022e295808a81c7092c811852b0e32022e056831f043e4082036c33907360e740f3837d15dd019e14c806700da149c01980ad063e1be410f881d202e22947b8406d80ce00cc80c84a31ee5019e01980670bc20c94165900f1ed2132400c87810f3a038c0774067811600cc142806d015a0c1408783310142019c3f382cb0276410481b87431ef5019e80e86f9103a403c0b18b131cd100ce14287c30342199404d846d089616942c18589006602d4033413b85b2131c2658f6681170a6481a808b02763dca045c2850e3240e4036808a82c740842658f68829f12a46794149843a139a0a3c3f10c11013e140804e8117410c824808b1e8504ae0e88f2881b302d4006803880db058c2ee91110eea1d1c06c814f133e1994095806c81b306840a380d90291059e264872c82cb12ac36c41638bba0db20adc2390e360ffc41c414f94c6028a063c09b051a031c5a982068293057c1d9815881b3036429f85a500cd051e2d185ad09de015a09dc4a907a104de05b81371fbe3c6c2308fdc826f007c7ed412b8b0614fa019c03302bd049605b8fda8223158429f40b9984604440d0899d024a009c05c85c90f5d02de054812b016e3f72095c0a9025603347ee843d049601343958137009a1eac3f8852d07ce0fb4730828f1fe904de026843d0f5614b43af8fd8825702a41dd8fdd087a10843318a9310423a7a06bc3ef0846011c41840b98f86068406b8583133a02e422541258eae267423681d8822306841dd8ae70eae26742368061089614e4178410f815a0cc4142825707560a9439e82068217143c16740a98ede02a476e80871fb9036e28f810281533f7c7ee843d021602a47ad84c90caa1f2430088191fc6092c4148b950c920cdc55882750c6a1c3c379851f06e902a605480db1fb902a67ee843d078e3f942638b4304960cdc55880ad164a09d47e9853b01522eba085cfdd05c23f9a081c43d049a1be206dc43d01e2036c125410184d6095a076c36f0d55038e21c81830ead0206267808080632d642ee803081b70cdc55881a1164a088428f813f217a0b7c3e940d98b0214fc2d684ee81530b2c05440d78776142c24e40918a120242057c4a10a3e15b2012c105021a047401287dd09dd02a60d08c01165d029632787ab02ce1dc204ac4450781022e1f684a902d1020e3e38fa680ff12a4087407d8bbe042c18384ed05ce1172036cb25011500ce1958cec805f1f345f18f20805b01ac37781568043007c010901b00b204ac00f802120360164010801f20363ca4254802d1ff200bc80e8137067900be01082b71fb900b60108173203a00841dc8a930bce016a010c035025600bc02c802f003e3f7c00f8021005a1e147958003056e098c2ed833d07fa062c28a84c50b12020c814806d0d2a409c0bd82a7056a0b44228807d1d6100be0108643005e0ee45498e9f003a3ae429381471d0100be00f83b915263ac4795802f02924092017c01f1d62108c02387a5003e3f7c10a801d20563ac42118de31bbe177c81487170f021a4c37c8433088210ec85790d30a9a1f3425681d3187608f4130825f02de0b3416c402180fe01641dc880100fe01641dc802d04962a4c03f80330042011c2408ea080430ee40058a93014a02542ef83b900421cbc3d790f9042200bc0c387f3098a10e41018eb920620aec7f340a587722a4c04a85e300420aac0d080e28133012c0238e7880670ee4549807f012a021c0198e78812b3a841fa8f1e80ff007c7fd801f006622447584079895219a202ac13f04b5014619b8ab10a461d2c1108705045100ce023816c805b03c4019801f077201640168ff910023f7406b869b028e3ca2016c03301e201641dc802d10023f72016c03301e2016409681cd00a23ba4010802c80a303c4019805907722a4c757877710e205cc132842d0d0e4072019c0f1003e406a018c0a10506036a016c3b90016178c3d78325055600bc081818680430cf41fe818b00f20d2a00fc01f00fe00847d3401f805a00c4271801f038a014406c8186804300c406583b900422a7c03f85431d5d0086016807f012a007c01880cb04fe00cc02a85db226a167c21c83e7204640847ee8e690df204a4109876904ea008412080a50135015601880cb04fe01fc016805520423f7480f901d069239a2019c031019609fc04a802d00aa01fc01985db226a10e48118ff920423f7480f81e30a8d00ce016807f015e3fe2016c03101960ee44008031019609fc019802d00fe138c19e8ff920423f7480f901d0c7a3ca2019c3b9003e00c427180cb04fe00b4080803280ff02a40fa803101960ee404c805100fe045c54f80ed1d2901fe026807e80a3007c01880cb04fe138c1dc81a115ce0714597830d05d60e741c083790146026c30e8447018d00ce04a864b099a126c0c78c8107be06b41648629023600cc02882ea8203068457381c5165e046c01282eb0702026a054c0a9003e00c4065827f0132015427181012002398c7ff8fd30af2065c17e804d1ffa0ebc1bb80668203026404a8031003e04042ed8377226a090433a4101877200c40658a9f013202a402a86f9032e1f340238ea71c623aa415c8e7e81db011c0cb40998062032c1dc8801003e00c427180cb04fe02a40cb804d01aa)))) (q (q (ReplayFast.packedGroup 6 0x57c0ab872102210246313874e8117008473440878096011c73e4055872a015203ec76d0de500a6014825680db0cc40d1815e80a7014c00c4027804e006200ac0150031018e0e68018804b009400c405f86562af2028c587036900b6409881f086d006601680b700be0064779802d00a2018c77486f9105a005c1258505104239e202fc01900c6017c774802d078e0d5c2f08651009e03e402680a480bf00640318051005a3bc41dd83c700be3b347748357009a208473c8a9301961ff4764406b882a0ef41e7406380323bac028802d1dd2104477680630bba056c4318eee80c7219c7784019803201443fa80490c4e1414125401980a200b400c84450ff208043bc86ff07ce205c5ca90250bba08e43a382750c6618dc30786150ba21ad4813817b0cbe0ad47954019805a01443fa83c700960d5c30386ff0032131c80e8f690ca64082028c02d00a238e41e383570df50146043802d0df22074028405b84ba1ac202bc0ed0d5d01467348041888a199a016c137005a010477340318e9e16fc26f402d803e00b40188ef31dd63ba430f8ec48063007c01880510bc60ab43184051805a3ccc00f902b106a16840a7403586aa165a016c02d006a3b9c7ed80592022017c4708fa48083021c8074035806a00b60168ee7008240440278049201e19443bb87a280833b9c80782e31f4a2ac419b827500d900b601680411dda1bf47778ee9003e218c7754041804238e4774801f1dd63b742108be90d62203412e88290a4619c4125402d803e00b4018c087203500b601686fd004200c4326805b032601441258ab10a460cdc141827d07aa02840c48462806300b437e802100ae092c5588523066e0a0c13e806316b20ddc01883d50d9e01041b084e9034a029c37685c5054d018e19b8ab10bc6024c57c8709052a03fc1488b3680af01240968021012e236c262882f15f2061c38e83f900ae21140b140518092025c46d84c510261bd40c38553203d00b6010801f005a409480d8e6b07e6110c425402d80420ee4045805100b6070c3ad824b1562148c19b8063005a002a028c08b0c9200841dc875b04962ac42918337001609f412e81c300a21314048807d00d60b6c0ae84910a3e084410d81d3026d022e1dc808b0bae03d204bc04911b620f44248483094e407a045c0210bc61d6c1258ab1066e070c048809305b61244108808b1fc2397c7f1845f1fc9024e00f86ef02be05fc38084f30b6a0a42048cab104fa0a0c1ea825115aa1242045c0210386131429183370772022c1dc8cbc81170974005806b01c6057433987ca80fb0ee400585e302721bbc139806b02ad01b6025878321d21a94221851f0121018e2918ab10dfa0e7c0e186ef0441016e089807c809f017c1254027853200560128015026e013c0668171022d00560278015004a017c08b804d0ca21ea200ac04f004a1be400a80cd0ec2045a00ac025003e016c80c90171fb6013c1dd800b004e02e40318015066a1b7c2e48880804f0a140128117004e14b41a387ae80b7013c012805b019a025a02dc0250776007c027828501162a4c3a3805b0df202e440e87cd00da0f6c3a780471d6d022e02d8063804a0eec0058285003e02e4049820f0b9202b412b809f133a018c045409f803e06a40a982f7093d024e2ee809e80db3db44468e8e80b700941dd800b004e04ca027c025009e007c0498579210a078c1428368809f407c012801f08fa01b402d80cd0126403c8108791099e0c4c1428257060a02b480e825d066602cc0278e6880b702a401283bb00da192c189872f203a016c197833e8153009400f8093816e3fa2036c025026e01b404985dd003e11f436c905d201e40843c8863b2039024e2ee801f0126128480781c92039024e2e1864b093a126c049855f0741024e2e1864b0126126a036c0250c9601b405480cb0dbd02a6012801f07760c9436f82ab017207e204fc2850eea0c9400f80b9133e02b2049c10b062901b6426802589020092020c5350156024a012c04100da02a4012828504ae0974056833315620c14189804f204a0abc735404f8336081c0278763021e09ca027c2db01fa013c050406d80b201060128285156202b41998257060a031c00587c10db626740d6809f089616d42348665038204cc2e485410dd622840128285060a02b419980c704ae002c3e0899d00da066c0208195040d01b601282851562095c18287c1015a0ccc36d8285004a095c397801304d6107416d806d040e0c44302410f85021f8a077c7d90d21038e0e9819103ad009624080ef004a40ac808901b053240a436c86f920ba20b41ed80e30f0903be02c802481c7005c80d40a981523faa047ce671d5a404c047900e818f172c099408b850a1d5c4ce846d018d01b618c830f040d00ce0d88756804b120401980250496019e078901a804f0a142ee80ad060a01b2012c033004a009c1258f2701163c143018f42804b00cc09b8719004a006c03387af04220a1481590290d360bea033c033004a006c38c80271e4e019c0958f3080cf3d0c3448f4e80670a6401980672022406c81486dd1ed5019e14c806681173bec2ff8f2880cf00cc0138f3300ce149c056831f043e3cec2ff8f0280cf3ca4013c067049603c401340258e320a142e580ad060a002c19c839b073a0de40f381ab004a444a013c24b050a) (ReplayFast.packedGroup 6 0x2cc1dd85cd0b8e0afc17f816b0cf900ee05d80b3000217342e5800d00be0a94121807700e615ac21785a70b6a11bc229803b0e521aac07d86a880bf003401c80bb007a09ac158807700e611d42474039801a00e405d829d053e00f403b80730ad61fb201cc03904ea02cc09b83bb0b96028402f8271157a006c08c835100ae2d3c097405781660eec34d403f87560eec2e685c70622051433b85650bf900e600085cb0b9a003406982df0d5e136c0598009023603f42c582750b8e00e409d855f0ab600fa01cc001023609d40068057169e00e202bc001023609d400485cd0b8e003405e80a702ee0574129807b0ac615a401fc59b058a2d3c18e40018776044c2e685cb001a024c1cd83ab074602a405c80b301a6015c0728309061a0c2c0808039007e02f409086a900020a2c0954001875216b419d83bb02320ea4000812d0a9605dc2c886e51212258c4da80d111e504ae059800904b6095c19c81fb02b10486049800d015202e402b80e5061a0c2c01f803901a60ee41dd85c70b9617e40a0812b05f103961dc80d301660eac1cd83bb0b9a172c357858b0d4e17e429f844d0aee04841a18141028a1e0437288db137226842098f6880af003404980a901a602cc1cd85cd0b96015c00680930152034c05c81370b9a171c1658309061a0c2c01f810102661004289850d0cf6039409ec85d03a904ce0548093001a034c186830b007e00e405e83b90b8e172c201812b911e1832080c5cd0b9620aa072c9671232039447340d387720c6418d86c70d8a115205cc3bb0b9a0ee42e580b902561abc2c584f10f26144205cc31906360362054c3bb02260ee420482ef017202a405c83bb1ed60ee47b38101003a3d6a05cc0b91ec2007409940b9877202e480b84a3204102e61dd902881270eec04980d3017240a41dc9017206a0b84810413387763e147c18f7b0c3e3c0a05cc3bb0126034c08982ef0772102405480b91ece04067b481d11ee502e61dd8f6a81530eec1dc82d312ea133c2659010812704dc05c80a90776044c2e683b90b96007404980b520f6026c0d382e908361632049c0a90266007405c80a9077617341dc85cb001a1fdc049813d0202028209dc3bb0b9a172c09d413d877600242e685cb02ea055c0ac835300f6157409dc53f075216043594093877617341dc85cb0fee007405c80a900120cc40494123932626fc30b89bc817302a405c83bb0b9a0ee42e580b50e3e026c09483270b1902e62e5801b027621e2054c3bb02260034071813d00be02e412c82a10152048a05cc3bb001217341dc85cb053a094c0508381070e0e2405c40e3801a04fc13880e304b104f62e58139803604e409dc049009a3ba209cc8dd026d02e605c86b302be143c0dc413384b60c1412b83790e6104be4b48939039e252a095c30d06160362094c3810706026a089c5c70b9612540124111877201544008e64821f08ac2f781ec81530dec054410b88e6009a05fc9d9017e2b1a062c01104de00dc2cb80c50bd5014e11687db0546003c0f8805306120a141034103836e050c196838e81ff1f6c151847300a503f616f881081e70eec2ec80f281a7007409b4063842a208a02dc4731d41013e09b8017802e013c14c8062809f013c0108e631ff2007c7fd8f1f0952039c02d90031ffe0ad407e405b8842007c7fd80e70446400c7cb86fd0a46016c7fe404f9ff23fdc00b804f1ff610f417088630842400c7ff86111ffa04bc12e85231f2e14a42fb8223058e034c412404f802e3fdc0278ff881fb073421082230296141a07cc0b515261b8420f86190b4e100a069c4a101a503d637f840f0f41013e0e6878105ea040c1b984a10a3e092c3278c54802f073400a8ff9002e008402790031cc6007c7fd886302923ffc37e8ffc80c309d417d404f803e3fec30f8f1e802f073400a8ff91fee005c7b181cd002a1b748004017839a00547fc8ff7087a400478f8017039a15642108ffb0b520eec32880cb009e398c0268a930f460aa47504017887a073400a90012006080437c86d903a204a43c3882d0b7e21d47fd8275002e0ed4772814d07763e5c7508ae70a3e2b1c030868c81c70d543b540a58a4e0292059c01d0147015409b408b9dd61564773406f827e028a02ac0551e5201bc07a805580aa022c05985db003e08ec80d408b816601540458501203902ce0378055003e1fd402380b281730e042a840af86d617d202ac05500df211c037409f8e9202bc03a405581c6015475787f5008a3e9c04f87ff2035027e75783bb019a200404f8e6880ab1184321842101f23a5405c800f00a903e6026848a8173308c7584055913a38ca014c02904d204f40f74029805209b402a4029805207ca037c06f1e5201bc05c88631e5d02e603780b9003e3caa05cc06f01723c9c03784730ba63ca42088f2c81eb190c74040b980de3ca479388211d0101be1a7806f017203d481f87ff1d7d03d605c80f50aae3aba07ac06f203602e6321806f017102ae3fa804d008e3a547588ae709463a3a037c06f077602c2037c01f00de3ad480f8345202901be03782d1015503b671983cd1d65020e0418eae81c7403c3218eac81733a04059c4611d6101be7578f2900de407a055ce8103ba3ad2054c29f051502962958fa6813f1e342a2402b8c7e00ac23d40978d3e08dc7d34093871a)) (q (ReplayFast.packedGroup 6 0x17c28140078006148c1cd8337006e006427480ad036e0304013822b1562289c15e8649000e173c09886f304f60814203853b0a6a00ac0da80a7023e1b2c18e400f800606dc00785dd045e174c0fb801b04da1b8c01380a1050608241c1805c804f174c01386e706e2063200dc003001e08bc0db85bb06b6058412c400f8006003c36b801b0b8611cc002401b8006003c36b801b021e171c05880048037000c20c800f800606dc1378053001e1cbc14280c7017e002c00c81e503b61ab43d7820703ce1724176830f026a023c032801b008e03b200dce690d2e3ca2007c00304de014c12e800f0036010c71a86f9103a0104018801f0bc63af403c8e8480373bdc73d842d0f4d003e04384210f4d001631380991dd1000e03987f51ff2011c00180050022003c01740059ff2012c77280050baa006c001803917ca00a4170900280733fe402380050006211c07a8ea6805f2274718401b80363fea002c01b000a3fe47ff802f0df100167ff804d0079000e0278ff7039a001400d81151d4a3fe402380390006236c4178813082e11c421c900b11262f3200dc01f00363fda036c0890f3d01362108ff88037007c00d83bb1ff21be42ca8ff9087a013437d80b11c61000e00181108077000c01d40638006027a02ec00309f100b6001802c80b7000c19a40598006091202bc003110101460018220809b000c40040498006127a022c0030209002e001800a807f1b5c0ed826d03ce0282013c22b0bba0142012c3a305b6055200cc26900e9005e07f8018802b050c013400180060002006c01501a9002631b8164800b04dc7fc83410952015a001c059000a015409b800500aa00940668117001a007c00e800302e2403c81180812041000e0028025003e002402a80cd022e003407080f1201e3ca40e58ee9002e01147578003203a18e4031806d087203e47344017800a015401280cd022e03c400b80032039005e3f780048007009400180f2800b009400b807b019a00147cb8fd3007e398c001805b008a236c4098544807f1fd40668f9700060124022803f1d4100163fa8005004e017403b8071009901de0018263008a042c759404d804a007c11a8027001a01dc042804d0d7a4082042c411118d01ee066801f1fee3e9400186f90f8e042c756402589ae003407080cf00f600947ef8f2b001a0074815808120520024002901b043210f481280231cd6021413a827704b63bac0a8809b016a02aa042c5d90006037a012c0251ff501ee01280551ff50096006802500ee135c03d84cf205101ee012807109ae39ac002805d028e409203bc005000606dc03a81f304ce06dc2f082dc80eb178403a406787ca39aa006c059001a03240658fa900b20034065806680e7005c7e94071800601c4029400d9ed201643c2804d001a009c43c8f62801b01647b48785009a01cc00280551ec60174210800d1ed901d613682dc80e73dac00f8f6680e308b40fb406d815e195a034c2b70145019675a901f01ae39ba02fc5a30301015e00f83b900aa3c8402c8a9f0c8639fa028c6e70c1900fe0618ee4807b129c03a400d87da20c2000c00d0002002a01dc15d00a2055a01cc421200900062e3847300020eec08983b90037005c05b8fd480030ee4000801b007200740924039807a038c01d811b007100ee05a85cd0b96003401e80e305be046c069803b09b21aaa01ec0b520f6090404d4039816a0eec089800901b2067c01d8323021200e409482ea807706b41d3809c8037006c01d86f90b7e3bc41dd83b901163b1201dc3bb07724084794900f0ab2406a01cc00902360c2c084401b80720e641cd82bf000200e4172839b0b9a172c00d803b058217a201dc3bb022600e40598001001217342e385cb0b6204d428e803d0cfa0bfc01d403d8166172c0b5803b80ca04e200dc0390b62000401c82e5016604dc1dd80090b9600ec01e80650036046402f805706f60df401f810d017a188202bc13704b60e1c02b40658012068c198815680bf0e64059870707760c0c09b85cb003604642b78069007e0e1c1bd805781d20a6c23c403f81660eec08c8056807b02cc000803905ca00ec09b85cb00e2019401e85af0ac205dc00d803f00af096c1be805712d223644ac8925010a11e201fc3990e0e0eec18180090b8e172c13a838718fe043409184c5007e1edc29b8608807f0eec1dc80dc807b0b941cc8009027601b4894403b8b9a171c3608134807300040068039007600f402f803f0d09017e01c825704ba0acc2f28136807f0b7c08d80d301d500f601c825700760004006803d007e017c27584db036601cc08d8271014101ce1dd811300120ee422a810505be092202fc0090b9a172c02f81af020e16942c9859880bf02cc1dd81190b96006c09b85cd023604740be80a121ea1664357835f06a60ca4165813d01d100fe01e825d007602cc00083bb022600242e683b90b96003401f80a104920d7c1a981570cb2057429f85ad0da6115407b84af0d5d00fe00085cd0772172c00682df0236034c35784db08aa084423f8136807b00ec00085cd0772172c006827101420b7c08d80d30d5e136c01f8454807702cc1dd85cd0b8e00341d283ab017600ec02f8127054a00f419d82bf09761e5a02fc03b01760eac1d2805f0b9a171c00685170d861a8202fc00d017601cc01d83ab074a) (q (ReplayFast.packedGroup 5 0x1be43fa807f07ca1ee416b808d07d60fa47348549014a148429283c91ed21f843a980090002441c8b5901f0122001435c81990d8222b40d08928801b406430f900e80170054009800b20220eec8078003000e1b643c0904f215e0d8c02d8423008e18ac03190148017004c001801d000e0154007902320360eec0088001002e408438886f90102329c40e80831ed22e5404a8ee9001a0684262805101de0f4c1658439001601ba00bc3bb0c9e005a008c003000e39a41128578801f004c0018007087a0864011871700220eec00c800f00b1004600180230021006621e871700221d14262864b01b60122007c003087a008c38b800f00131be440e83cf07ce1e0485782b5096201b41c58d0904ba1ad410882570c2a09d4004400f801e39ba00bc017203a22b41b2401780060a5c01640158042007c009800300ce001c010801300060f9425482f51cd1004e0518002802339ac0008eb0801f000475a400b8006015400580450236004a003cf2900223cac00a80070006015409b8003003a005c7a58f4f10ce3cf42ed800f1c8e00041238e8c802f000c36c904f0af2421465388290a4e1afc00b8e8b00020d8c72240178006329c41485270d7e1dec84f857920d2074400b80191d063a244588e2e8033000471f8e430842227a00bc003042601843db4015802a00642938017087a1de436c882920ba01ac07340198022005c36c905d087a199c4108e4100023a1a00bc0111e56218c00b80111e55005e0018015000e015409b801d0a4e1dec84f80171e6e3d242ef864707c6121c12784c51d1209e438480010d86103200bc0150a4e000c3bc88290db2413c2bc908500aa04dc35f80171d0600041b18e3e802f005400180110ef6427c29380e7090e131402a8137003a15d40bd40158022001c0018055026e00747a58f47002a3cf4431823f1e9900560018055026e10f4001801d0fea011c74680010df6391a008c00300aa04dc00a80190022005c7404019803e00643258f3910423d0200cc0571e51005600a8011002f000471e40158006015409b8e810af24214132842d109e075c32d87bc8023000c02a8137001f0f94001400780d2000e3fa804f000606dc003801700321cbc3ed800f002a025c1378011006a0eda00cc4730006006400381b7012e031c01f800a8033005c003800307360e8c2148339015a025a00bc0070006040c1cd822b001e07dc02980970dae0a1410382db0db61eb42d3846d0065003e00183a3000e06dc39787db018a025a003c00f0a46001c2e381e90015001e001800f066e02b400b803702060e8c1cd85231562017400c84e9000e01f42e480250076) (ReplayFast.packedGroup 0 0x5400980070016000c00e84a9001a156417984612046375c6ed9021203a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35691 : (runProg 6 (evenMask 217) (s35691,get4 s35691 0) p35691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 1 [57, 58, 60] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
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
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h34 h50 h51 h54 h55 h57 h67 h69 h74 h85 h89 h98 h101 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u54 (R u49 Z2682 49) 54) 55)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s35691 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3617,(R (R Z7586 u25 25) u89 89),(R u1 Z13 1)⟩,⟨Z969,Z4816,Z969,Z969⟩,⟨Z1864,Z5707,Z1864,Z1864⟩,⟨Z2670,Z6596,Z2670,Z2670⟩⟩,⟨⟨Z303,Z3842,Z303,Z303⟩,⟨Z1180,Z5078,Z1180,Z1180⟩,⟨(R (R Z2105 u9 9) u33 33),Z5825,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2999,(R (R (R Z6906 u25 25) u74 74) u89 89),Z2999,Z2999⟩⟩,⟨⟨Z554,Z4148,Z554,Z554⟩,⟨(R u32 Z1426 32),Z5291,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2254 48),(R (R Z6060 u25 25) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3181,(R Z7185 u74 74),Z3181,Z3181⟩⟩,⟨⟨(R Z723 u74 74),Z4521,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1603 96),Z5526,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2428 112),Z6300,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3393,Z7380,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3658,(R (R (R Z7710 u25 25) u89 89) u101 101),(R (R Z164 u2 2) u3 3)⟩,⟨Z1010,Z4880,Z1010,Z1010⟩,⟨(R u54 (R u34 Z1930 34) 54),Z5741,(R u54 (R u34 Z1930 34) 54),(R u54 (R u34 Z1930 34) 54)⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),Z6670,(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩⟩,⟨⟨(R Z350 u69 69),Z3868,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1235 96),Z5138,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2136,Z5854,Z2136,Z2136⟩,⟨Z3042,(R (R Z6960 u25 25) u89 89),Z3042,Z3042⟩⟩,⟨⟨Z611,Z4229,Z611,Z611⟩,⟨(R (R Z1487 u21 21) u25 25),Z5359,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨Z2301,Z6118,Z2301,Z2301⟩,⟨Z3256,(R Z7220 u74 74),Z3256,Z3256⟩⟩,⟨⟨Z761,Z4624,Z761,Z761⟩,⟨(R u96 Z1647 96),Z5574,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2471 48),(R (R Z6358 u25 25) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3434,Z7420,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3716,(R Z7806 u101 101),(R Z192 u67 67)⟩,⟨Z1031,Z4943,Z1031,Z1031⟩,⟨(R u55 Z1991 55),Z5766,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨(R (R Z2890 u118 118) u119 119),(R Z6757 u74 74),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨Z400,Z3977,Z400,Z400⟩,⟨(R Z1355 u89 89),Z5183,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R Z2187 u74 74) u98 98),Z5872,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z3080,(R Z7015 u101 101),Z3080,Z3080⟩⟩,⟨⟨(R Z640 u9 9),Z4321,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1522 32),Z5392,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2343 u101 101),(R Z6178 u74 74),(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3318,(R (R Z7269 u74 74) u101 101),Z3318,Z3318⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4677,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z5634,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R Z6420 u101 101),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3467,(R Z7467 u101 101),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z284,Z3793,Z284,Z284⟩,⟨Z1112,Z5053,Z1112,Z1112⟩,⟨(R u48 Z2048 48),Z5799,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6805,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z512,Z4057,Z512,Z512⟩,⟨Z1403,Z5242,Z1403,Z1403⟩,⟨Z2229,Z6002,Z2229,Z2229⟩,⟨(R (R Z3130 u53 53) u57 57),Z7093,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z671,Z4433,Z671,Z671⟩,⟨(R u96 Z1560 96),Z5459,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2378 112),Z6238,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3341,Z7318,Z3341,Z3341⟩⟩,⟨⟨Z924,Z4734,Z924,Z924⟩,⟨(R Z1814 u67 67),Z5681,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u113 Z2616 113),(R (R Z6506 u25 25) u89 89),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3514,(R (R Z7516 u25 25) u89 89),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3632,(R Z7611 u101 101),(R u65 Z32 65)⟩,⟨(R Z984 u81 81),Z4854,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1868 u98 98),Z5720,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2674,(R Z6604 u101 101),Z2674,Z2674⟩⟩,⟨⟨Z310,Z3852,Z310,Z310⟩,⟨Z1191,Z5104,Z1191,Z1191⟩,⟨Z2110,Z5829,Z2110,Z2110⟩,⟨Z3018,(R Z6911 u74 74),Z3018,Z3018⟩⟩,⟨⟨(R Z562 u67 67),Z4164,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1440 96),Z5304,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2261 48),Z6076,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3207,(R Z7189 u74 74),Z3207,Z3207⟩⟩,⟨⟨Z737,Z4561,Z737,Z737⟩,⟨(R u96 Z1607 96),Z5547,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2432 112),Z6316,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3399,Z7402,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z180,Z3665,(R (R Z7716 u25 25) u89 89),Z180⟩,⟨Z1016,Z4904,Z1016,Z1016⟩,⟨(R u54 Z1940 54),Z5745,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u55 Z2796 55),Z6710,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨Z356,Z3874,Z356,Z356⟩,⟨(R u96 Z1242 96),Z5143,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u34 Z2145 34),Z5858,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3046,Z6968,Z3046,Z3046⟩⟩,⟨⟨Z616,Z4244,Z616,Z616⟩,⟨(R (R Z1492 u21 21) u25 25),Z5365,(R (R Z1492 u21 21) u25 25),(R (R Z1492 u21 21) u25 25)⟩,⟨Z2313,(R Z6138 u101 101),Z2313,Z2313⟩,⟨(R Z3261 u119 119),(R (R (R (R Z7240 u25 25) u74 74) u89 89) u101 101),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z765,Z4633,Z765,Z765⟩,⟨(R u96 Z1651 96),Z5581,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2475 112),(R Z6372 u101 101),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3445,(R (R Z7437 u25 25) u89 89),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3759,(R Z7817 u101 101),(R u1 Z205 1)⟩,⟨Z1037,Z4989,Z1037,Z1037⟩,⟨Z2021,Z5778,Z2021,Z2021⟩,⟨(R u113 Z2924 113),Z6764,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z443 65),Z3993,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1359 u74 74),Z5188,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2204,Z5942,Z2204,Z2204⟩,⟨Z3093,(R (R Z7057 u25 25) u89 89),Z3093,Z3093⟩⟩,⟨⟨Z647,Z4349,Z647,Z647⟩,⟨(R u32 Z1532 32),Z5396,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2347 u101 101),(R (R (R Z6190 u25 25) u74 74) u89 89),(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3322,(R Z7280 u74 74),Z3322,Z3322⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4693,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1770,Z5648,Z1770,Z1770⟩,⟨(R u113 Z2512 113),Z6438,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3493,Z7473,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z289,Z3810,Z289,Z289⟩,⟨(R u85 Z1122 85),Z5061,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u112 Z2061 112),Z5805,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2985,(R (R (R Z6831 u25 25) u89 89) u101 101),Z2985,Z2985⟩⟩,⟨⟨Z531,Z4077,Z531,Z531⟩,⟨(R Z1407 u89 89),Z5263,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2233,Z6024,Z2233,Z2233⟩,⟨Z3150,(R (R (R Z7120 u25 25) u89 89) u101 101),Z3150,Z3150⟩⟩,⟨⟨Z679,Z4452,Z679,Z679⟩,⟨(R u32 Z1575 32),Z5479,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2388 112),Z6260,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3357,(R (R (R Z7345 u25 25) u89 89) u101 101),Z3357,Z3357⟩⟩,⟨⟨Z928,Z4757,Z928,Z928⟩,⟨(R u34 Z1819 34),Z5685,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨Z2645,(R (R Z6512 u25 25) u89 89),Z2645,Z2645⟩,⟨Z3566,(R Z7531 u101 101),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3639,(R (R Z7698 u25 25) u89 89),(R u65 Z67 65)⟩,⟨Z989,Z4862,Z989,Z989⟩,⟨Z1880,Z5727,Z1880,Z1880⟩,⟨Z2678,(R Z6626 u101 101),Z2678,Z2678⟩⟩,⟨⟨(R Z326 u3 3),Z3858,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1212 32),Z5125,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2121,Z5833,Z2121,Z2121⟩,⟨(R (R Z3025 u51 51) u57 57),Z6932,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z567,Z4177,Z567,Z567⟩,⟨(R u96 Z1450 96),Z5309,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2275 112),Z6096,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u55 Z3222 55),(R Z7195 u74 74),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z741,Z4589,Z741,Z741⟩,⟨(R u32 Z1628 32),Z5558,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2436 112),Z6324,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3420,Z7408,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z184,Z3694,(R (R Z7722 u25 25) u89 89),Z184⟩,⟨Z1021,Z4916,Z1021,Z1021⟩,⟨(R (R (R Z1973 u98 98) u101 101) u118 118),Z5749,(R (R (R Z1973 u98 98) u101 101) u118 118),(R (R (R Z1973 u98 98) u101 101) u118 118)⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),Z6718,(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩⟩,⟨⟨Z378,Z3879,Z378,Z378⟩,⟨Z1250,Z5147,Z1250,Z1250⟩,⟨(R u34 Z2156 34),Z5863,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z3050,(R (R Z6985 u25 25) u89 89),Z3050,Z3050⟩⟩,⟨⟨Z621,Z4269,Z621,Z621⟩,⟨(R u85 Z1506 85),Z5374,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2327,Z6148,Z2327,Z2327⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7246 u25 25) u74 74) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z773,Z4645,Z773,Z773⟩,⟨(R u96 Z1655 96),Z5592,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2479 112),Z6392,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3452,(R (R Z7443 u25 25) u89 89),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z261,Z3763,Z261,Z261⟩,⟨Z1041,Z5002,Z1041,Z1041⟩,⟨(R (R Z2027 u101 101) u119 119),Z5785,(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨(R u113 Z2936 113),(R (R Z6782 u25 25) u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z471,Z4013,Z471,Z471⟩,⟨Z1378,Z5203,Z1378,Z1378⟩,⟨Z2211,(R Z5964 u74 74),Z2211,Z2211⟩,⟨Z3103,(R Z7074 u101 101),Z3103,Z3103⟩⟩,⟨⟨Z656,Z4365,Z656,Z656⟩,⟨(R u96 Z1546 96),Z5409,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2351 48),(R Z6206 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3326,Z7293,Z3326,Z3326⟩⟩,⟨⟨(R Z904 u2 2),Z4712,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5658,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2550 113),Z6448,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3500,Z7488,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z293,Z3817,Z293,Z293⟩,⟨(R u85 Z1129 85),Z5066,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u112 Z2070 112),Z5811,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2991,(R (R Z6837 u25 25) u89 89),Z2991,Z2991⟩⟩,⟨⟨Z539,Z4093,Z539,Z539⟩,⟨Z1411,Z5269,Z1411,Z1411⟩,⟨Z2237,(R Z6034 u74 74),Z2237,Z2237⟩,⟨(R Z3156 u117 117),(R (R Z7126 u25 25) u89 89),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z695,Z4481,Z695,Z695⟩,⟨(R u32 Z1579 32),Z5499,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2402 48),Z6272,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3378,(R (R Z7351 u25 25) u89 89),Z3378,Z3378⟩⟩,⟨⟨(R Z933 u81 81),Z4774,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1828,Z5696,Z1828,Z1828⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6528 u25 25) u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3578,(R Z7545 u101 101),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3645,(R (R Z7704 u25 25) u89 89),Z159⟩,⟨Z1001,Z4867,Z1001,Z1001⟩,⟨(R (R Z1896 u33 33) u53 53),Z5733,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u54 Z2749 54),Z6648,(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨Z346,Z3862,Z346,Z346⟩,⟨(R u32 Z1219 32),Z5129,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2131,Z5848,Z2131,Z2131⟩,⟨Z3032,Z6940,Z3032,Z3032⟩⟩,⟨⟨Z591,Z4204,Z591,Z591⟩,⟨(R u96 Z1457 96),Z5342,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2285 112),Z6106,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u55 Z3228 55),(R Z7201 u74 74),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z746,Z4609,Z746,Z746⟩,⟨(R u96 Z1643 96),Z5563,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2462 48),Z6348,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3427,Z7414,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3703,(R Z7775 u101 101),(R Z188 u67 67)⟩,⟨Z1025,Z4929,Z1025,Z1025⟩,⟨Z1977,Z5759,Z1977,Z1977⟩,⟨(R u55 (R u54 Z2841 54) 55),(R (R Z6737 u25 25) u89 89),(R u55 (R u54 Z2841 54) 55),(R u55 (R u54 Z2841 54) 55)⟩⟩,⟨⟨Z386,Z3886,Z386,Z386⟩,⟨(R Z1329 u25 25),Z5160,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R Z2183 u98 98),Z5868,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3073,(R (R Z6991 u25 25) u89 89),Z3073,Z3073⟩⟩,⟨⟨Z628,Z4296,Z628,Z628⟩,⟨(R Z1515 u89 89),Z5386,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2334,Z6168,Z2334,Z2334⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7262 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4656,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5621,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2483 112),(R (R Z6406 u25 25) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3460,Z7460,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3769,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5015,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2041 48),Z5792,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2962,Z6790,Z2962,Z2962⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4032,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1385,Z5227,Z1385,Z1385⟩,⟨Z2224,(R (R Z5986 u25 25) u89 89),Z2224,Z2224⟩,⟨Z3109,Z7080,Z3109,Z3109⟩⟩,⟨⟨(R Z666 u69 69),Z4404,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1556 96),Z5416,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2364 48),(R Z6224 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3333,Z7306,Z3333,Z3333⟩⟩,⟨⟨Z920,Z4720,Z920,Z920⟩,⟨Z1799,Z5669,Z1799,Z1799⟩,⟨(R u113 Z2603 113),(R (R (R Z6502 u25 25) u89 89) u101 101),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3506,Z7500,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3822,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u55 Z1168 55),Z5070,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u112 Z2076 112),Z5815,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2995,(R (R Z6890 u25 25) u89 89),Z2995,Z2995⟩⟩,⟨⟨Z545,Z4121,Z545,Z545⟩,⟨(R u32 Z1418 32),Z5283,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2241,Z6042,Z2241,Z2241⟩,⟨(R u54 Z3166 54),(R Z7151 u101 101),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z707,Z4501,Z707,Z707⟩,⟨(R u96 Z1599 96),Z5508,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2407 48),Z6290,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3385,(R Z7374 u101 101),Z3385,Z3385⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4787,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1852,Z5702,Z1852,Z1852⟩,⟨Z2660,(R Z6572 u101 101),Z2660,Z2660⟩,⟨Z3613,(R (R (R Z7580 u25 25) u89 89) u101 101),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3618,(R (R Z7587 u25 25) u89 89),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨Z971,Z4828,Z971,Z971⟩,⟨(R Z1865 u98 98),Z5712,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2671,Z6598,Z2671,Z2671⟩⟩,⟨⟨Z304,Z3847,Z304,Z304⟩,⟨(R u85 Z1185 85),Z5083,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5826,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3005,(R Z6908 u74 74),Z3005,Z3005⟩⟩,⟨⟨Z557,Z4149,Z557,Z557⟩,⟨(R u32 Z1430 32),Z5293,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2255 48),(R Z6070 u101 101),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3190,(R Z7186 u74 74),Z3190,Z3190⟩⟩,⟨⟨Z724,Z4529,Z724,Z724⟩,⟨(R u96 Z1604 96),Z5529,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2429 112),(R (R Z6306 u25 25) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3394,Z7381,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3660,(R (R (R Z7711 u25 25) u89 89) u101 101),(R (R Z165 u2 2) u3 3)⟩,⟨Z1011,Z4882,Z1011,Z1011⟩,⟨(R u34 Z1931 34),Z5742,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),Z6672,(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3869,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1236 96),Z5139,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u34 Z2138 34),Z5855,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z3043,(R Z6963 u101 101),Z3043,Z3043⟩⟩,⟨⟨(R Z612 u74 74),Z4233,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R (R Z1488 u21 21) u25 25),Z5360,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨Z2303,(R (R Z6126 u25 25) u89 89),Z2303,Z2303⟩,⟨(R Z3258 u119 119),(R Z7224 u74 74),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z762,Z4625,Z762,Z762⟩,⟨(R u96 Z1648 96),Z5576,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2472 112),(R (R Z6359 u25 25) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3436,Z7422,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3735,(R Z7807 u101 101),(R u1 Z195 1)⟩,⟨Z1034,Z4956,Z1034,Z1034⟩,⟨(R u55 Z1993 55),Z5767,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R Z2892 u118 118),(R Z6758 u74 74),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z403,Z3981,Z403,Z403⟩,⟨(R (R Z1356 u74 74) u89 89),Z5184,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R Z2188 u74 74) u98 98),(R Z5887 u74 74),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3081,(R Z7038 u74 74),Z3081,Z3081⟩⟩,⟨⟨(R Z643 u9 9),Z4333,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1523 32),Z5393,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2344,(R Z6180 u74 74),Z2344,Z2344⟩,⟨Z3319,(R (R Z7271 u74 74) u101 101),Z3319,Z3319⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4681,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z5635,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨(R u113 Z2506 113),Z6424,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3488,Z7468,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z285,Z3794,Z285,Z285⟩,⟨(R u54 Z1113 54),Z5056,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R u48 Z2050 48),Z5800,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2978,(R (R Z6807 u25 25) u89 89),Z2978,Z2978⟩⟩,⟨⟨Z518,Z4061,Z518,Z518⟩,⟨Z1404,Z5250,Z1404,Z1404⟩,⟨Z2230,Z6004,Z2230,Z2230⟩,⟨(R (R Z3131 u53 53) u57 57),Z7094,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z676,Z4444,Z676,Z676⟩,⟨(R u96 Z1561 96),Z5473,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2385 112),Z6242,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3351,(R (R Z7321 u25 25) u89 89),Z3351,Z3351⟩⟩,⟨⟨Z925,Z4741,Z925,Z925⟩,⟨(R Z1815 u67 67),Z5682,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u113 Z2617 113),(R (R Z6507 u25 25) u89 89),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3528,(R (R Z7519 u25 25) u89 89),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z3633,Z7612,(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨(R (R Z985 u67 67) u81 81),Z4859,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1869,Z5721,Z1869,Z1869⟩,⟨Z2675,(R Z6608 u101 101),Z2675,Z2675⟩⟩,⟨⟨Z314,Z3854,Z314,Z314⟩,⟨(R Z1199 u119 119),Z5105,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2113,Z5830,Z2113,Z2113⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6915 u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z563 u67 67),Z4165,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1444 96),Z5305,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2269 112),Z6078,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3208 u118 118),(R (R (R Z7191 u25 25) u74 74) u89 89),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z738,Z4573,Z738,Z738⟩,⟨(R u96 Z1608 96),Z5554,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2433 112),(R Z6318 u101 101),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3412,(R Z7403 u101 101),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z181,Z3666,(R (R Z7717 u25 25) u89 89),Z181⟩,⟨Z1017,Z4910,Z1017,Z1017⟩,⟨(R u54 (R u34 Z1941 34) 54),Z5746,(R u54 (R u34 Z1941 34) 54),(R u54 (R u34 Z1941 34) 54)⟩,⟨(R u55 Z2797 55),Z6712,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨Z357,Z3875,Z357,Z357⟩,⟨(R u96 Z1244 96),Z5144,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2146,Z5859,Z2146,Z2146⟩,⟨Z3047,Z6970,Z3047,Z3047⟩⟩,⟨⟨(R Z617 u74 74),Z4245,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u85 Z1500 85),Z5368,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2314,(R Z6140 u101 101),Z2314,Z2314⟩,⟨(R Z3262 u119 119),(R (R (R Z7241 u25 25) u74 74) u89 89),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z767,Z4637,Z767,Z767⟩,⟨(R u96 Z1652 96),Z5583,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2476 112),Z6374,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3446,(R (R Z7438 u25 25) u89 89),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3760,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1038,Z4992,Z1038,Z1038⟩,⟨(R (R Z2024 u101 101) u119 119),Z5779,(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨(R u113 Z2927 113),(R (R Z6768 u25 25) u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3997,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1360,Z5189,Z1360,Z1360⟩,⟨Z2205,Z5956,Z2205,Z2205⟩,⟨Z3094,Z7068,Z3094,Z3094⟩⟩,⟨⟨Z650,Z4352,Z650,Z650⟩,⟨(R u32 Z1533 32),Z5404,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2348,(R (R (R Z6192 u25 25) u74 74) u89 89),Z2348,Z2348⟩,⟨Z3323,(R Z7282 u74 74),Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4696,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5649,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2513 113),Z6440,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3495,Z7476,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z290,Z3811,Z290,Z290⟩,⟨(R u85 Z1124 85),Z5062,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u112 Z2064 112),Z5807,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2988,(R (R Z6832 u25 25) u89 89),Z2988,Z2988⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4081,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R Z1408 u89 89),Z5265,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2234,Z6026,Z2234,Z2234⟩,⟨(R Z3152 u117 117),(R (R Z7121 u25 25) u89 89),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z680,Z4453,Z680,Z680⟩,⟨(R u32 Z1576 32),Z5480,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2389 112),(R Z6264 u101 101),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3359,(R (R Z7346 u25 25) u89 89),Z3359,Z3359⟩⟩,⟨⟨(R Z930 u81 81),Z4758,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u34 Z1820 34),Z5692,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨Z2646,(R (R Z6522 u25 25) u89 89),Z2646,Z2646⟩,⟨Z3572,Z7532,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3641,(R (R Z7699 u25 25) u89 89),(R (R Z87 u74 74) u98 98)⟩,⟨Z992,Z4863,Z992,Z992⟩,⟨Z1886,Z5729,Z1886,Z1886⟩,⟨Z2679,(R Z6628 u101 101),Z2679,Z2679⟩⟩,⟨⟨Z334,Z3859,Z334,Z334⟩,⟨(R u32 Z1215 32),Z5126,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2122,Z5836,Z2122,Z2122⟩,⟨Z3026,Z6933,Z3026,Z3026⟩⟩,⟨⟨Z573,Z4181,Z573,Z573⟩,⟨(R u96 Z1451 96),Z5312,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2279 112),Z6100,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3224,(R Z7196 u74 74),Z3224,Z3224⟩⟩,⟨⟨Z742,Z4596,Z742,Z742⟩,⟨(R u32 Z1629 32),Z5560,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2437 112),Z6328,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3422,Z7409,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z185,Z3697,(R (R Z7730 u25 25) u89 89),Z185⟩,⟨Z1022,Z4926,Z1022,Z1022⟩,⟨(R (R Z1974 u101 101) u118 118),Z5752,(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),(R (R Z6720 u25 25) u89 89),(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩⟩,⟨⟨Z379,Z3880,Z379,Z379⟩,⟨Z1307,Z5152,Z1307,Z1307⟩,⟨Z2159,Z5864,Z2159,Z2159⟩,⟨Z3051,(R (R Z6986 u25 25) u89 89),Z3051,Z3051⟩⟩,⟨⟨Z622,Z4281,Z622,Z622⟩,⟨(R u85 Z1507 85),Z5376,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2328,Z6158,Z2328,Z2328⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7247 u25 25) u74 74) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z774,Z4648,Z774,Z774⟩,⟨(R u96 Z1656 96),Z5597,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2480 112),Z6396,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3454,Z7454,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z262,Z3764,Z262,Z262⟩,⟨(R u85 Z1070 85),Z5007,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z2028 u119 119),Z5787,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2946,Z6784,Z2946,Z2946⟩⟩,⟨⟨Z472,Z4017,Z472,Z472⟩,⟨Z1380,Z5211,Z1380,Z1380⟩,⟨Z2217,Z5966,Z2217,Z2217⟩,⟨Z3104,Z7075,Z3104,Z3104⟩⟩,⟨⟨Z660,Z4385,Z660,Z660⟩,⟨(R u96 Z1547 96),Z5411,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2360 48),(R Z6208 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3327,(R (R Z7296 u25 25) u89 89),Z3327,Z3327⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4713,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5661,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2552 113),(R (R Z6498 u25 25) u89 89),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3501,(R (R Z7490 u25 25) u89 89),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3818,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1147 u118 118),Z5067,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u112 Z2071 112),Z5812,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2992,(R (R Z6838 u25 25) u89 89),Z2992,Z2992⟩⟩,⟨⟨Z541,Z4096,Z541,Z541⟩,⟨(R Z1412 u89 89),Z5272,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2238,(R Z6036 u74 74),Z2238,Z2238⟩,⟨(R Z3157 u117 117),(R (R Z7127 u25 25) u89 89),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z697,Z4489,Z697,Z697⟩,⟨(R u32 Z1580 32),Z5501,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2404 48),Z6282,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3380,(R (R Z7352 u25 25) u89 89),Z3380,Z3380⟩⟩,⟨⟨(R Z934 u81 81),Z4775,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u34 Z1834 34),Z5697,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6530 u25 25) u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3589,Z7551,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3647,(R (R (R Z7705 u25 25) u89 89) u101 101),Z160⟩,⟨Z1002,Z4874,Z1002,Z1002⟩,⟨(R (R Z1897 u33 33) u53 53),Z5734,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u54 Z2750 54),Z6652,(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3863,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1221 32),Z5133,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2133,Z5849,Z2133,Z2133⟩,⟨Z3035,Z6943,Z3035,Z3035⟩⟩,⟨⟨Z599,Z4205,Z599,Z599⟩,⟨(R u96 Z1458 96),Z5353,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2286 112),Z6110,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u55 Z3229 55),(R (R (R Z7204 u25 25) u74 74) u89 89),(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨Z747,Z4613,Z747,Z747⟩,⟨(R u96 Z1644 96),Z5564,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2465 48),Z6350,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3428,(R Z7415 u101 101),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3704,Z7779,(R Z189 u67 67)⟩,⟨Z1028,Z4932,Z1028,Z1028⟩,⟨(R u55 Z1980 55),Z5760,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨(R u55 (R u54 Z2843 54) 55),(R Z6749 u74 74),(R u55 (R u54 Z2843 54) 55),(R u55 (R u54 Z2843 54) 55)⟩⟩,⟨⟨Z391,Z3906,Z391,Z391⟩,⟨Z1333,Z5161,Z1333,Z1333⟩,⟨(R (R Z2184 u74 74) u98 98),Z5869,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3075,(R Z7001 u101 101),Z3075,Z3075⟩⟩,⟨⟨Z634,Z4297,Z634,Z634⟩,⟨Z1519,Z5388,Z1519,Z1519⟩,⟨Z2337,(R Z6170 u74 74),Z2337,Z2337⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7263 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4657,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5624,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2484 112),(R (R Z6408 u25 25) u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3462,(R Z7461 u101 101),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3771,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5019,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2044 48),Z5793,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2965,Z6791,Z2965,Z2965⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4033,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1394,Z5230,Z1394,Z1394⟩,⟨Z2225,(R (R Z5988 u25 25) u89 89),Z2225,Z2225⟩,⟨Z3115,Z7081,Z3115,Z3115⟩⟩,⟨⟨(R Z668 u69 69),Z4405,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1557 96),Z5417,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2375 112),(R Z6228 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3335,(R (R Z7309 u25 25) u89 89),Z3335,Z3335⟩⟩,⟨⟨Z921,Z4725,Z921,Z921⟩,⟨Z1808,Z5671,Z1808,Z1808⟩,⟨(R u113 Z2604 113),(R (R (R Z6503 u25 25) u89 89) u101 101),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3508,(R (R Z7513 u25 25) u89 89),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3823,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1169 u21 21),Z5071,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2079,Z5816,Z2079,Z2079⟩,⟨Z2996,(R Z6893 u101 101),Z2996,Z2996⟩⟩,⟨⟨Z548,Z4124,Z548,Z548⟩,⟨(R u32 Z1419 32),Z5286,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2247 48),Z6044,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u54 Z3167 54),(R (R (R Z7177 u25 25) u74 74) u89 89),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨(R Z718 u74 74),Z4505,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1600 96),Z5511,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2408 48),Z6292,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3386,(R Z7375 u101 101),Z3386,Z3386⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4789,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1853,Z5703,Z1853,Z1853⟩,⟨Z2665,Z6576,Z2665,Z2665⟩,⟨Z3614,(R (R Z7581 u25 25) u89 89),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R Z7605 u101 101),(R u65 Z21 65)⟩,⟨Z980,Z4839,Z980,Z980⟩,⟨(R Z1866 u98 98),Z5713,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2672,Z6600,Z2672,Z2672⟩⟩,⟨⟨Z308,Z3848,Z308,Z308⟩,⟨(R u85 Z1186 85),Z5091,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5827,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3006,(R (R Z6909 u74 74) u101 101),Z3006,Z3006⟩⟩,⟨⟨(R Z559 u67 67),Z4153,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1431 32),Z5298,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2259 48),(R Z6072 u101 101),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3191,(R Z7187 u74 74),Z3191,Z3191⟩⟩,⟨⟨Z735,Z4536,Z735,Z735⟩,⟨(R u96 Z1605 96),Z5537,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2430 112),(R (R Z6308 u25 25) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3395,Z7397,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z178,Z3661,(R (R Z7712 u25 25) u89 89),Z178⟩,⟨Z1014,Z4900,Z1014,Z1014⟩,⟨(R u54 Z1934 54),Z5743,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),Z6704,(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩⟩,⟨⟨Z353,Z3870,Z353,Z353⟩,⟨(R u96 Z1238 96),Z5141,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u34 Z2141 34),Z5856,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z3044,Z6964,Z3044,Z3044⟩⟩,⟨⟨(R Z613 u74 74),Z4236,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R Z1490 u21 21),Z5362,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2307,(R (R Z6128 u25 25) u89 89),Z2307,Z2307⟩,⟨(R Z3259 u119 119),(R Z7226 u74 74),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z763,Z4629,Z763,Z763⟩,⟨(R u96 Z1649 96),Z5577,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2473 112),(R (R Z6360 u25 25) u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3437,(R (R Z7435 u25 25) u89 89),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3756,(R Z7815 u101 101),(R u1 Z199 1)⟩,⟨Z1035,Z4969,Z1035,Z1035⟩,⟨(R u55 Z1996 55),Z5775,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2920,(R Z6762 u74 74),Z2920,Z2920⟩⟩,⟨⟨Z404,Z3985,Z404,Z404⟩,⟨(R (R Z1357 u74 74) u89 89),Z5185,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2189,Z5918,Z2189,Z2189⟩,⟨Z3087,(R (R (R Z7042 u25 25) u74 74) u89 89),Z3087,Z3087⟩⟩,⟨⟨(R Z644 u9 9),Z4337,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1530 32),Z5394,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2345 u101 101),(R Z6182 u74 74),(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3320,(R Z7272 u74 74),Z3320,Z3320⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4685,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z5636,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨(R u113 Z2508 113),Z6426,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3489,Z7471,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z287,Z3799,Z287,Z287⟩,⟨(R u54 Z1114 54),Z5058,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z2053,Z5801,Z2053,Z2053⟩,⟨Z2983,Z6811,Z2983,Z2983⟩⟩,⟨⟨Z519,Z4065,Z519,Z519⟩,⟨Z1405,Z5253,Z1405,Z1405⟩,⟨Z2231,Z6008,Z2231,Z2231⟩,⟨Z3141,(R (R Z7096 u25 25) u89 89),Z3141,Z3141⟩⟩,⟨⟨Z677,Z4445,Z677,Z677⟩,⟨(R u32 Z1573 32),Z5476,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2386 112),(R (R Z6250 u25 25) u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3352,Z7325,Z3352,Z3352⟩⟩,⟨⟨Z926,Z4742,Z926,Z926⟩,⟨(R Z1817 u67 67),Z5683,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R Z2626 u119 119),(R (R Z6508 u25 25) u89 89),(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3539,(R (R Z7520 u25 25) u89 89),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3635,Z7617,(R u65 Z62 65)⟩,⟨(R (R Z986 u67 67) u81 81),Z4860,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R Z1870 u98 98),Z5723,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2676,(R Z6620 u101 101),Z2676,Z2676⟩⟩,⟨⟨Z320,Z3855,Z320,Z320⟩,⟨Z1201,Z5116,Z1201,Z1201⟩,⟨Z2115,Z5831,Z2115,Z2115⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6916 u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z564 u67 67),Z4172,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1445 96),Z5306,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2273 112),Z6080,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3210 u118 118),(R Z7193 u74 74),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z739,Z4577,Z739,Z739⟩,⟨Z1624,Z5556,Z1624,Z1624⟩,⟨(R u112 Z2434 112),(R Z6320 u101 101),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3417,Z7404,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z182,Z3668,(R (R Z7720 u25 25) u89 89),Z182⟩,⟨Z1018,Z4911,Z1018,Z1018⟩,⟨(R u54 (R u34 Z1943 34) 54),Z5747,(R u54 (R u34 Z1943 34) 54),(R u54 (R u34 Z1943 34) 54)⟩,⟨(R u55 Z2807 55),Z6713,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z359,Z3876,Z359,Z359⟩,⟨(R u96 Z1245 96),Z5145,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u34 Z2151 34),Z5861,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z3048,(R (R Z6983 u25 25) u89 89),Z3048,Z3048⟩⟩,⟨⟨Z618,Z4249,Z618,Z618⟩,⟨(R u85 Z1501 85),Z5369,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2315,Z6142,Z2315,Z2315⟩,⟨Z3264,(R (R (R Z7242 u25 25) u74 74) u89 89),Z3264,Z3264⟩⟩,⟨⟨Z768,Z4641,Z768,Z768⟩,⟨(R u96 Z1653 96),Z5585,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2477 112),Z6378,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3449,(R (R Z7441 u25 25) u89 89),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3761,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1039,Z4993,Z1039,Z1039⟩,⟨(R Z2025 u101 101),Z5780,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R u113 Z2930 113),Z6779,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4001,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1369,Z5192,Z1369,Z1369⟩,⟨Z2208,Z5958,Z2208,Z2208⟩,⟨Z3100,(R (R Z7071 u25 25) u89 89),Z3100,Z3100⟩⟩,⟨⟨Z651,Z4353,Z651,Z651⟩,⟨(R u32 Z1534 32),Z5405,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2349 48),(R (R Z6202 u74 74) u101 101),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3324,(R Z7291 u74 74),Z3324,Z3324⟩⟩,⟨⟨Z883,Z4705,Z883,Z883⟩,⟨(R (R Z1787 u3 3) u33 33),Z5652,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2518 113),Z6444,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3496,Z7477,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z291,Z3813,Z291,Z291⟩,⟨(R u85 Z1126 85),Z5063,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u112 Z2065 112),Z5809,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2989,(R (R Z6833 u25 25) u89 89),Z2989,Z2989⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4085,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R Z1409 u89 89),Z5266,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2235,Z6028,Z2235,Z2235⟩,⟨(R Z3153 u117 117),(R (R Z7122 u25 25) u89 89),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z693,Z4461,Z693,Z693⟩,⟨(R u32 Z1577 32),Z5482,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2390 112),Z6268,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3372,(R (R Z7347 u25 25) u89 89),Z3372,Z3372⟩⟩,⟨⟨(R Z931 u81 81),Z4763,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u34 Z1821 34),Z5694,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2647,(R (R Z6524 u25 25) u89 89),Z2647,Z2647⟩,⟨Z3575,(R Z7539 u101 101),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3642,(R (R Z7702 u25 25) u89 89),Z141⟩,⟨Z993,Z4865,Z993,Z993⟩,⟨(R (R Z1892 u33 33) u53 53),Z5730,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2680,Z6632,Z2680,Z2680⟩⟩,⟨⟨Z335,Z3860,Z335,Z335⟩,⟨(R u32 Z1216 32),Z5127,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2125,Z5837,Z2125,Z2125⟩,⟨Z3028,(R (R Z6935 u25 25) u89 89),Z3028,Z3028⟩⟩,⟨⟨Z588,Z4185,Z588,Z588⟩,⟨(R u96 Z1452 96),Z5332,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2280 112),(R Z6102 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u55 Z3225 55),(R Z7199 u74 74),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨Z743,Z4601,Z743,Z743⟩,⟨(R u32 Z1632 32),Z5561,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2457 48),Z6340,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3424,Z7410,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z186,Z3699,(R (R Z7732 u25 25) u89 89),Z186⟩,⟨Z1023,Z4927,Z1023,Z1023⟩,⟨(R (R (R Z1975 u98 98) u101 101) u118 118),Z5757,(R (R (R Z1975 u98 98) u101 101) u118 118),(R (R (R Z1975 u98 98) u101 101) u118 118)⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),(R Z6723 u101 101),(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩⟩,⟨⟨Z380,Z3881,Z380,Z380⟩,⟨Z1327,Z5158,Z1327,Z1327⟩,⟨Z2165,Z5865,Z2165,Z2165⟩,⟨Z3052,(R (R Z6989 u25 25) u89 89),Z3052,Z3052⟩⟩,⟨⟨Z626,Z4285,Z626,Z626⟩,⟨Z1508,Z5377,Z1508,Z1508⟩,⟨Z2331,Z6160,Z2331,Z2331⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7258 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z775,Z4652,Z775,Z775⟩,⟨(R u96 Z1657 96),Z5603,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2481 112),Z6398,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3455,Z7455,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z263,Z3765,Z263,Z263⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5012,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R Z2029 u101 101) u119 119),Z5788,(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,⟨Z2958,Z6786,Z2958,Z2958⟩⟩,⟨⟨Z475,Z4021,Z475,Z475⟩,⟨(R Z1381 u25 25),Z5217,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2219,Z5970,Z2219,Z2219⟩,⟨Z3105,Z7076,Z3105,Z3105⟩⟩,⟨⟨Z663,Z4389,Z663,Z663⟩,⟨(R u96 Z1548 96),Z5413,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2361 48),(R Z6210 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3328,(R Z7299 u101 101),Z3328,Z3328⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4716,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1796,Z5662,Z1796,Z1796⟩,⟨(R u113 Z2557 113),(R (R Z6500 u25 25) u89 89),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3503,Z7492,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3820,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1148,Z5068,Z1148,Z1148⟩,⟨(R u112 Z2073 112),Z5813,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2993,Z6886,Z2993,Z2993⟩⟩,⟨⟨Z542,Z4105,Z542,Z542⟩,⟨Z1413,Z5280,Z1413,Z1413⟩,⟨Z2239,Z6038,Z2239,Z2239⟩,⟨Z3158,(R Z7145 u101 101),Z3158,Z3158⟩⟩,⟨⟨Z705,Z4492,Z705,Z705⟩,⟨(R u32 Z1581 32),Z5503,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2405 48),Z6284,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3382,(R Z7370 u101 101),Z3382,Z3382⟩⟩,⟨⟨Z936,Z4778,Z936,Z936⟩,⟨Z1843,Z5700,Z1843,Z1843⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6532 u25 25) u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3591,Z7556,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3649,(R (R (R Z7706 u25 25) u89 89) u101 101),Z161⟩,⟨Z1005,Z4875,Z1005,Z1005⟩,⟨Z1924,Z5738,Z1924,Z1924⟩,⟨(R u54 Z2754 54),Z6664,(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3864,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1229 96),Z5134,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2134,Z5852,Z2134,Z2134⟩,⟨Z3037,Z6945,Z3037,Z3037⟩⟩,⟨⟨Z600,Z4217,Z600,Z600⟩,⟨Z1463,Z5354,Z1463,Z1463⟩,⟨(R u112 Z2287 112),Z6112,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3234,(R Z7214 u74 74),Z3234,Z3234⟩⟩,⟨⟨Z748,Z4617,Z748,Z748⟩,⟨(R u96 Z1645 96),Z5565,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2466 48),Z6352,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3430,Z7416,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3706,(R Z7797 u101 101),(R Z190 u67 67)⟩,⟨Z1029,Z4940,Z1029,Z1029⟩,⟨(R u55 Z1989 55),Z5764,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u55 (R u54 Z2844 54) 55),(R (R (R Z6753 u25 25) u74 74) u89 89),(R u55 (R u54 Z2844 54) 55),(R u55 (R u54 Z2844 54) 55)⟩⟩,⟨⟨Z392,Z3942,Z392,Z392⟩,⟨Z1348,Z5164,Z1348,Z1348⟩,⟨(R Z2185 u74 74),Z5870,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3077,(R Z7009 u101 101),Z3077,Z3077⟩⟩,⟨⟨Z638,Z4301,Z638,Z638⟩,⟨(R u32 Z1520 32),Z5389,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2340,(R Z6172 u74 74),Z2340,Z2340⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7264 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4660,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u34 Z1723 34),Z5628,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u112 Z2485 112),Z6416,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3463,(R Z7465 u101 101),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3773,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1095,Z5028,Z1095,Z1095⟩,⟨(R u48 Z2045 48),Z5794,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6792,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4037,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1395,Z5236,Z1395,Z1395⟩,⟨Z2226,Z5996,Z2226,Z2226⟩,⟨Z3121,(R (R Z7084 u25 25) u89 89),Z3121,Z3121⟩⟩,⟨⟨(R Z669 u69 69),Z4417,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1558 96),Z5436,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2376 112),(R Z6232 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3337,(R Z7312 u101 101),Z3337,Z3337⟩⟩,⟨⟨Z922,Z4729,Z922,Z922⟩,⟨Z1812,Z5677,Z1812,Z1812⟩,⟨(R u113 Z2605 113),(R (R (R Z6504 u25 25) u89 89) u101 101),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3510,(R (R (R Z7514 u25 25) u89 89) u101 101),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z300,Z3824,Z300,Z300⟩,⟨(R u85 Z1175 85),Z5072,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2083,Z5823,Z2083,Z2083⟩,⟨Z2997,Z6895,Z2997,Z2997⟩⟩,⟨⟨Z550,Z4129,Z550,Z550⟩,⟨(R u32 Z1420 32),Z5288,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2248 48),Z6050,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u54 Z3175 54),(R (R Z7180 u74 74) u101 101),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨(R Z720 u74 74),Z4509,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1601 96),Z5513,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2409 48),Z6294,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3388,(R Z7376 u101 101),Z3388,Z3388⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4790,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1854,Z5704,Z1854,Z1854⟩,⟨Z2666,Z6580,Z2666,Z2666⟩,⟨Z3615,(R (R Z7582 u25 25) u89 89),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R Z7610 u101 101),(R u65 Z23 65)⟩,⟨(R (R Z983 u67 67) u81 81),Z4848,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R Z1867 u98 98),Z5714,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2673,(R Z6602 u101 101),Z2673,Z2673⟩⟩,⟨⟨Z309,Z3849,Z309,Z309⟩,⟨(R u85 Z1188 85),Z5097,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5828,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3009,(R Z6910 u74 74),Z3009,Z3009⟩⟩,⟨⟨(R Z560 u67 67),Z4156,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1432 32),Z5303,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2260 48),Z6074,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3206 u118 118),(R Z7188 u74 74),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z736,Z4537,Z736,Z736⟩,⟨(R u96 Z1606 96),Z5543,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2431 112),Z6314,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3397,(R (R Z7400 u25 25) u89 89),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z179,Z3663,(R (R Z7715 u25 25) u89 89),Z179⟩,⟨Z1015,Z4903,Z1015,Z1015⟩,⟨(R u54 (R u34 Z1936 34) 54),Z5744,(R u54 (R u34 Z1936 34) 54),(R u54 (R u34 Z1936 34) 54)⟩,⟨(R u55 Z2795 55),Z6708,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨Z354,Z3873,Z354,Z354⟩,⟨(R u96 Z1241 96),Z5142,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u34 Z2144 34),Z5857,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z3045,Z6965,Z3045,Z3045⟩⟩,⟨⟨(R Z614 u74 74),Z4241,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R (R Z1491 u21 21) u25 25),Z5363,(R (R Z1491 u21 21) u25 25),(R (R Z1491 u21 21) u25 25)⟩,⟨Z2312,Z6134,Z2312,Z2312⟩,⟨Z3260,(R (R (R Z7239 u25 25) u74 74) u89 89),Z3260,Z3260⟩⟩,⟨⟨Z764,Z4632,Z764,Z764⟩,⟨(R u96 Z1650 96),Z5580,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2474 112),(R Z6370 u101 101),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3443,(R (R (R Z7436 u25 25) u89 89) u101 101),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3758,(R Z7816 u101 101),(R u1 Z201 1)⟩,⟨Z1036,Z4981,Z1036,Z1036⟩,⟨Z2010,Z5776,Z2010,Z2010⟩,⟨(R u113 Z2921 113),(R Z6763 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z405,Z3989,Z405,Z405⟩,⟨(R (R Z1358 u74 74) u89 89),Z5186,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2203,(R Z5922 u101 101),Z2203,Z2203⟩,⟨Z3088,(R Z7047 u74 74),Z3088,Z3088⟩⟩,⟨⟨Z645,Z4345,Z645,Z645⟩,⟨(R u32 Z1531 32),Z5395,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2346 u101 101),(R Z6184 u74 74),(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3321,(R Z7277 u74 74),Z3321,Z3321⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4689,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1765,Z5643,Z1765,Z1765⟩,⟨(R u113 Z2509 113),Z6428,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3491,Z7472,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z288,Z3800,Z288,Z288⟩,⟨(R Z1116 u21 21),Z5060,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u112 Z2058 112),Z5803,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2984,(R (R Z6830 u25 25) u89 89),Z2984,Z2984⟩⟩,⟨⟨Z522,Z4072,Z522,Z522⟩,⟨Z1406,Z5257,Z1406,Z1406⟩,⟨Z2232,Z6020,Z2232,Z2232⟩,⟨Z3147,(R (R Z7119 u25 25) u89 89),Z3147,Z3147⟩⟩,⟨⟨Z678,Z4448,Z678,Z678⟩,⟨(R u32 Z1574 32),Z5478,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2387 112),(R (R Z6252 u25 25) u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3355,(R (R Z7344 u25 25) u89 89),Z3355,Z3355⟩⟩,⟨⟨Z927,Z4751,Z927,Z927⟩,⟨Z1818,Z5684,Z1818,Z1818⟩,⟨Z2628,(R (R Z6510 u25 25) u89 89),Z2628,Z2628⟩,⟨Z3564,(R (R Z7521 u25 25) u89 89),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3637,(R (R (R Z7697 u25 25) u89 89) u101 101),(R u65 Z64 65)⟩,⟨(R (R Z988 u67 67) u81 81),Z4861,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1875,Z5724,Z1875,Z1875⟩,⟨Z2677,(R Z6624 u101 101),Z2677,Z2677⟩⟩,⟨⟨(R Z323 u3 3),Z3856,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1203 32),Z5122,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2116,Z5832,Z2116,Z2116⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6921 u25 25) u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z565,Z4173,Z565,Z565⟩,⟨(R u96 Z1446 96),Z5308,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2274 112),Z6092,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3211,(R (R Z7194 u74 74) u101 101),Z3211,Z3211⟩⟩,⟨⟨Z740,Z4585,Z740,Z740⟩,⟨(R u32 Z1627 32),Z5557,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2435 112),Z6322,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3418,Z7405,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z183,Z3670,(R (R Z7721 u25 25) u89 89),Z183⟩,⟨Z1019,Z4912,Z1019,Z1019⟩,⟨(R (R (R Z1971 u98 98) u101 101) u118 118),Z5748,(R (R (R Z1971 u98 98) u101 101) u118 118),(R (R (R Z1971 u98 98) u101 101) u118 118)⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),(R Z6714 u74 74),(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩⟩,⟨⟨Z377,Z3878,Z377,Z377⟩,⟨(R u96 Z1247 96),Z5146,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u34 Z2154 34),Z5862,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z3049,(R (R (R Z6984 u25 25) u89 89) u101 101),Z3049,Z3049⟩⟩,⟨⟨Z620,Z4253,Z620,Z620⟩,⟨Z1502,Z5370,Z1502,Z1502⟩,⟨Z2319,Z6146,Z2319,Z2319⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7245 u25 25) u74 74) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z772,Z4644,Z772,Z772⟩,⟨(R u96 Z1654 96),Z5586,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2478 112),Z6380,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3451,(R (R Z7442 u25 25) u89 89),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z247,Z3762,Z247,Z247⟩,⟨Z1040,Z5001,Z1040,Z1040⟩,⟨(R (R Z2026 u101 101) u119 119),Z5784,(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨(R u113 Z2933 113),Z6780,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4009,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1370,Z5198,Z1370,Z1370⟩,⟨Z2209,(R Z5962 u74 74),Z2209,Z2209⟩,⟨Z3101,Z7073,Z3101,Z3101⟩⟩,⟨⟨Z654,Z4361,Z654,Z654⟩,⟨(R u32 Z1535 32),Z5408,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2350 48),(R (R Z6204 u74 74) u101 101),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3325,(R Z7292 u74 74),Z3325,Z3325⟩⟩,⟨⟨Z894,Z4709,Z894,Z894⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5657,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z6446,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,⟨Z3498,Z7478,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z292,Z3816,Z292,Z292⟩,⟨(R u85 Z1127 85),Z5064,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u112 Z2067 112),Z5810,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2990,(R (R Z6836 u25 25) u89 89),Z2990,Z2990⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4089,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1410 u89 89),Z5267,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2236,Z6030,Z2236,Z2236⟩,⟨(R Z3155 u117 117),(R (R Z7125 u25 25) u89 89),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z694,Z4477,Z694,Z694⟩,⟨(R u32 Z1578 32),Z5490,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2399,Z6270,Z2399,Z2399⟩,⟨Z3375,(R (R Z7350 u25 25) u89 89),Z3375,Z3375⟩⟩,⟨⟨(R Z932 u81 81),Z4772,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u34 Z1822 34),Z5695,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2648,(R (R Z6526 u25 25) u89 89),Z2648,Z2648⟩,⟨Z3577,(R Z7540 u101 101),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3644,(R (R Z7703 u25 25) u89 89),Z158⟩,⟨Z999,Z4866,Z999,Z999⟩,⟨(R (R Z1894 u33 33) u53 53),Z5731,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u54 Z2748 54),Z6644,(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨Z336,Z3861,Z336,Z336⟩,⟨(R u32 Z1218 32),Z5128,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2130,Z5847,Z2130,Z2130⟩,⟨Z3031,Z6937,Z3031,Z3031⟩⟩,⟨⟨Z590,Z4197,Z590,Z590⟩,⟨(R u96 Z1456 96),Z5336,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2281 112),(R Z6104 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u55 Z3226 55),(R Z7200 u74 74),(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨Z745,Z4605,Z745,Z745⟩,⟨(R u32 Z1642 32),Z5562,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2461 48),Z6344,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3425,(R (R Z7412 u25 25) u89 89),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z187,Z3701,(R Z7774 u101 101),Z187⟩,⟨Z1024,Z4928,Z1024,Z1024⟩,⟨(R (R Z1976 u98 98) u118 118),Z5758,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨Z2840,Z6733,Z2840,Z2840⟩⟩,⟨⟨Z385,Z3885,Z385,Z385⟩,⟨(R Z1328 u25 25),Z5159,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2168,Z5867,Z2168,Z2168⟩,⟨Z3054,(R (R Z6990 u25 25) u89 89),Z3054,Z3054⟩⟩,⟨⟨Z627,Z4289,Z627,Z627⟩,⟨(R u85 Z1512 85),Z5381,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2333,Z6164,Z2333,Z2333⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7259 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z777,Z4653,Z777,Z777⟩,⟨(R u96 Z1658 96),Z5618,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2482 112),Z6400,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3456,Z7459,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z267,Z3767,Z267,Z267⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5014,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2035 48),Z5789,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2959,Z6787,Z2959,Z2959⟩⟩,⟨⟨Z478,Z4025,Z478,Z478⟩,⟨(R Z1382 u25 25),Z5223,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2223,Z5974,Z2223,Z2223⟩,⟨Z3108,Z7079,Z3108,Z3108⟩⟩,⟨⟨(R Z665 u69 69),Z4397,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1549 96),Z5414,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2363 48),(R Z6212 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3331,Z7301,Z3331,Z3331⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4717,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1797,Z5668,Z1797,Z1797⟩,⟨(R (R Z2574 u98 98) u118 118),(R (R (R Z6501 u25 25) u89 89) u101 101),(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,⟨Z3505,Z7494,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3821,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u55 Z1167 55),Z5069,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u112 Z2074 112),Z5814,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2994,Z6888,Z2994,Z2994⟩⟩,⟨⟨Z544,Z4117,Z544,Z544⟩,⟨(R u32 Z1414 32),Z5281,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2240,Z6040,Z2240,Z2240⟩,⟨(R u54 Z3163 54),(R Z7146 u101 101),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨Z706,Z4497,Z706,Z706⟩,⟨(R u32 Z1582 32),Z5505,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2406 48),Z6288,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3384,(R Z7371 u101 101),Z3384,Z3384⟩⟩,⟨⟨Z941,Z4779,Z941,Z941⟩,⟨Z1850,Z5701,Z1850,Z1850⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6570 u101 101),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3593,(R (R Z7579 u25 25) u89 89),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3651,(R (R (R Z7709 u25 25) u89 89) u101 101),(R (R Z162 u2 2) u3 3)⟩,⟨Z1008,Z4879,Z1008,Z1008⟩,⟨(R u54 Z1927 54),Z5739,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u54 (R (R Z2755 u50 50) u53 53) 54),Z6668,(R u54 (R (R Z2755 u50 50) u53 53) 54),(R u54 (R (R Z2755 u50 50) u53 53) 54)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3866,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1232 96),Z5137,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2135,Z5853,Z2135,Z2135⟩,⟨Z3041,(R (R Z6948 u25 25) u89 89),Z3041,Z3041⟩⟩,⟨⟨Z601,Z4221,Z601,Z601⟩,⟨Z1466,Z5357,Z1466,Z1466⟩,⟨Z2295,Z6114,Z2295,Z2295⟩,⟨Z3250,(R (R (R Z7216 u25 25) u74 74) u89 89),Z3250,Z3250⟩⟩,⟨⟨Z749,Z4620,Z749,Z749⟩,⟨(R u96 Z1646 96),Z5573,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2467 48),(R (R Z6357 u25 25) u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3433,Z7417,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3710,(R Z7800 u101 101),(R Z191 u67 67)⟩,⟨Z1030,Z4942,Z1030,Z1030⟩,⟨Z1990,Z5765,Z1990,Z1990⟩,⟨(R (R Z2888 u118 118) u119 119),(R Z6755 u74 74),(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩⟩,⟨⟨Z398,Z3973,Z398,Z398⟩,⟨(R (R Z1354 u74 74) u89 89),Z5173,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R (R Z2186 u74 74) u98 98),Z5871,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z3078,(R Z7013 u101 101),Z3078,Z3078⟩⟩,⟨⟨(R Z639 u9 9),Z4317,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1521 32),Z5391,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2342 u101 101),(R Z6174 u74 74),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3317,(R (R Z7266 u74 74) u101 101),Z3317,Z3317⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4668,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),Z5633,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨(R u112 Z2487 112),(R Z6418 u101 101),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3465,(R Z7466 u101 101),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3774,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1107,Z5052,Z1107,Z1107⟩,⟨(R u48 Z2047 48),Z5798,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6795 u25 25) u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4041,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1396,Z5237,Z1396,Z1396⟩,⟨Z2227,(R Z5998 u101 101),Z2227,Z2227⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7087 u101 101),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4429,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1559 96),Z5453,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2377 112),Z6236,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3339,Z7313,Z3339,Z3339⟩⟩,⟨⟨Z923,Z4732,Z923,Z923⟩,⟨(R Z1813 u67 67),Z5679,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u113 Z2615 113),(R (R Z6505 u25 25) u89 89),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3512,(R (R Z7515 u25 25) u89 89),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z302,Z3830,Z302,Z302⟩,⟨(R u85 Z1177 85),Z5077,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2084,Z5824,Z2084,Z2084⟩,⟨Z2998,(R Z6904 u74 74),Z2998,Z2998⟩⟩,⟨⟨Z551,Z4141,Z551,Z551⟩,⟨(R u32 Z1425 32),Z5289,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2249 48),(R (R Z6058 u25 25) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u54 Z3176 54),(R Z7181 u74 74),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨Z721,Z4512,Z721,Z721⟩,⟨(R u96 Z1602 96),Z5524,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2411 48),Z6298,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3392,Z7377,Z3392,Z3392⟩⟩,⟨⟨Z967,Z4814,Z967,Z967⟩,⟨Z1863,Z5706,Z1863,Z1863⟩,⟨Z2668,Z6592,Z2668,Z2668⟩,⟨Z3616,(R (R Z7585 u25 25) u89 89),Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35691 ok35691)
