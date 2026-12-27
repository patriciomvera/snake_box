import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s13298 : Store4 := (node (node (node (node (node (lf 17314365450) (lf 12819226783) (lf 1144052310303523002) (lf 7453232285785140805654)) (node (lf 151738242203676) (lf 15906480269) (lf 3211591) (lf 135256305746036)) (node (lf 127004935774343) (lf 8255135819) (lf 981870486713819164) (lf 127004935774343)) (node (lf 11879702697) (lf 1117024664621220008) (lf 134149546344456) (lf 11879702697))) (node (node (lf 1188989886728962057) (lf 1630279) (lf 140204243140798) (lf 1261594)) (node (lf 101715094462601) (lf 999912930287337614) (lf 3195235) (lf 101715094462601)) (node (lf 101716168335525) (lf 14832853197) (lf 819750793317302307) (lf 101716168335525)) (node (lf 135802102669479) (lf 1085497268139327664) (lf 7453223273088327909388) (lf 135802102669479))) (node (node (lf 112711552868493) (lf 128107132035271) (lf 3178765) (lf 137449960325156)) (node (lf 1946378253) (lf 761941) (lf 3187075) (lf 1946378253)) (node (lf 12483674284) (lf 14967070879) (lf 1135007169977434147) (lf 12483674284)) (node (lf 12416524441) (lf 1135041812513849524) (lf 9002920912068589207564) (lf 12416524441))) (node (node (lf 927828394321764486) (lf 12175328519692063694858) (lf 3178789) (lf 127556905664586)) (node (lf 999903581552427150) (lf 1108007568621101206) (lf 918813493921341456) (lf 999903581552427150)) (node (lf 15906218125) (lf 1982694) (lf 8559928836122088685576) (lf 15906218125)) (node (lf 12685107357) (lf 136905775456473) (lf 9002704740385986658318) (lf 12685107357)))) (node (node (node (lf 10134560903) (lf 1564861) (lf 14020088513050138345532) (lf 127553416003606)) (node (lf 1252047979033067543) (lf 43435743043599) (lf 3293515) (lf 129755660517446)) (node (lf 1035927981531660455) (lf 138003542139083) (lf 783713199668355102) (lf 1035927981531660455)) (node (lf 11879686289) (lf 68726792478765) (lf 7453124193896525578252) (lf 11879686289))) (node (node (lf 900812294652502150) (lf 113812943986823) (lf 3227907) (lf 111061009776666)) (node (lf 972878684850667656) (lf 16174948559) (lf 3342691) (lf 972878684850667656)) (node (lf 128105521160359) (lf 16980353237) (lf 1080959575597105187) (lf 128105521160359)) (node (lf 1107989974287311014) (lf 137455464251635) (lf 108861046964236) (lf 1107989974287311014))) (node (node (lf 918828892453732493) (lf 14027399305) (lf 3211535) (lf 108862791794726)) (node (lf 120958896808076) (lf 134155184308437) (lf 3416479) (lf 120958896808076)) (node (lf 1523886) (lf 14966972575) (lf 1080977167783411747) (lf 1523886)) (node (lf 16845873339) (lf 66528440148023) (lf 129751768203276) (lf 16845873339))) (node (node (lf 1187857) (lf 14631420107) (lf 3326245) (lf 137452510462026)) (node (lf 1315075283132653602) (lf 8120901719) (lf 1116971880478433296) (lf 1315075283132653602)) (node (lf 11879702695) (lf 16577781959) (lf 108860778528776) (lf 11879702695)) (node (lf 12684992669) (lf 1121531562716496056) (lf 127552879132686) (lf 12684992669)))) (node (node (node (lf 11208351879) (lf 1548465) (lf 1139548161054572732) (lf 135249997512726)) (node (lf 100615985488019) (lf 122609439695047) (lf 3227987) (lf 137452510462026)) (node (lf 1384489) (lf 138003407790235) (lf 927828389891694622) (lf 1384489)) (node (lf 1482805) (lf 138554573168844) (lf 5682272791614206427148) (lf 1482805))) (node (node (lf 5033271307) (lf 1035945575462789254) (lf 3318163) (lf 7453232293481722200100)) (node (lf 120409073885339) (lf 14027432081) (lf 3178869) (lf 120409073885339)) (node (lf 128105521160357) (lf 1826911) (lf 819754091852234787) (lf 128105521160357)) (node (lf 3825541145) (lf 1675407238955171892) (lf 1146892) (lf 3825541145))) (node (node (lf 43432789811215) (lf 8560262142083443769480) (lf 3326229) (lf 137450094542886)) (node (lf 10551960982613777399822) (lf 5839052823) (lf 684626310546522128) (lf 10551960982613777399822)) (node (lf 11879686309) (lf 1827033) (lf 1080983764853276707) (lf 11879686309)) (node (lf 1126004373065261210) (lf 9372063017957968232630) (lf 82472901722126) (lf 1126004373065261210))) (node (node (lf 792713258540826760) (lf 130306155323595) (lf 3309863) (lf 135255500439656)) (node (lf 98967590600869) (lf 14564384969) (lf 963853888912646168) (lf 98967590600869)) (node (lf 12819226767) (lf 66528037642313) (lf 1114120) (lf 12819226767)) (node (lf 8523341879) (lf 68727731871803) (lf 135249460641806) (lf 8523341879)))) (node (node (node (lf 13356032135) (lf 14228750536) (lf 14093884496544902398014) (lf 108861986488346)) (node (lf 7896026202252887867526) (lf 8191291231262545068174) (lf 3318163) (lf 7896026202252887867526)) (node (lf 57727112241161) (lf 1126021967331803290) (lf 1134993975837745182) (lf 57727112241161)) (node (lf 1098981675520925860) (lf 132506990739664) (lf 7305604284502109274124) (lf 1098981675520925860))) (node (node (lf 24740957888523) (lf 14027399367) (lf 3547567) (lf 127554355527716)) (node (lf 837756402579759250) (lf 22683533396) (lf 3277175) (lf 837756402579759250)) (node (lf 8560118009301034123428) (lf 8523603999) (lf 1135006070465789987) (lf 8560118009301034123428)) (node (lf 16711622839) (lf 139104664330421) (lf 7453376395475658784780) (lf 16711622839))) (node (node (lf 9961593105863934074890) (lf 50033081278475) (lf 3326231) (lf 1622086)) (node (lf 122606218043535) (lf 119311441649815) (lf 783705503086960656) (lf 122606218043535)) (node (lf 11611185293) (lf 1777873) (lf 1144052852273938467) (lf 11611185293)) (node (lf 8389107757) (lf 13872496543862660726840) (lf 84671925010446) (lf 8389107757))) (node (node (lf 10403111059) (lf 130306960629963) (lf 3359023) (lf 135255768875116)) (node (lf 1368103) (lf 14564368537) (lf 711654505380560924) (lf 1368103)) (node (lf 7583703087) (lf 1117024664621465800) (lf 8707754990291166740488) (lf 7583703087)) (node (lf 12819325087) (lf 1144052860663513306) (lf 111060204470286) (lf 12819325087))))) (node (node (node (node (lf 1204359) (lf 17114325167) (lf 2072701) (lf 91269531746326)) (node (lf 1237015) (lf 8707854109071898132620) (lf 3293511) (lf 137455329034356)) (node (lf 100617059360903) (lf 6107521051) (lf 1080949679992365084) (lf 100617059360903)) (node (lf 11879702673) (lf 8255283307) (lf 5534662810227242549260) (lf 11879702673))) (node (node (lf 756688309946753158) (lf 179225630408775) (lf 3162371) (lf 134150754304026)) (node (lf 119309428007063) (lf 7583965201) (lf 3228003) (lf 119309428007063)) (node (lf 92919941079177) (lf 16980353243) (lf 927837185984806947) (lf 92919941079177)) (node (lf 105015642742935) (lf 16577896691) (lf 7305658327697637818380) (lf 105015642742935))) (node (node (lf 112711552966797) (lf 119310502125705) (lf 3244301) (lf 108862791794726)) (node (lf 10478164998020038606860) (lf 958549) (lf 3219847) (lf 10478164998020038606860)) (node (lf 12483674284) (lf 14967038159) (lf 1080966172666970147) (lf 12483674284)) (node (lf 16711622825) (lf 1135043461982617780) (lf 9076707888363561631756) (lf 16711622825))) (node (node (lf 927837190414786694) (lf 120410416455883) (lf 3195173) (lf 1654858)) (node (lf 303139) (lf 1108004270018969750) (lf 927820693310300176) (lf 303139)) (node (lf 8707709976289488437388) (lf 16577798375) (lf 84671522357256) (lf 8707709976289488437388)) (node (lf 16980091067) (lf 136905641238745) (lf 91268994875406) (lf 16980091067)))) (node (node (node (lf 11208302727) (lf 1564857) (lf 139105067245805) (lf 129752439291926)) (node (lf 1252047979033116695) (lf 114912858300615) (lf 3342667) (lf 134153707094086)) (node (lf 1035923583082487942) (lf 121510733373595) (lf 810734797835231262) (lf 1035923583082487942)) (node (lf 16174686381) (lf 68727060930637) (lf 8559928838321111941132) (lf 16174686381))) (node (node (lf 900812294652559497) (lf 1035945575865450695) (lf 3252619) (lf 129752707727386)) (node (lf 118759605084296) (lf 14027448465) (lf 3178861) (lf 118759605084296)) (node (lf 128104447402121) (lf 14832803997) (lf 1116988373152940067) (lf 128104447402121)) (node (lf 3825655861) (lf 2007157) (lf 111060070252556) (lf 3825655861))) (node (node (lf 112161730035853) (lf 15638143177) (lf 3178773) (lf 111061815083046)) (node (lf 1302559) (lf 1761367) (lf 3473789) (lf 1302559)) (node (lf 1417261) (lf 17114587295) (lf 1135020364117164067) (lf 1417261)) (node (lf 12819325083) (lf 69826975031351) (lf 134149814779916) (lf 12819325083))) (node (node (lf 9346855575561) (lf 1679437) (lf 3162407) (lf 129757942218856)) (node (lf 1315079681179164706) (lf 5973401625) (lf 1134986279256350736) (lf 1315079681179164706)) (node (lf 11879702671) (lf 16577781927) (lf 111059801817096) (lf 11879702671)) (node (lf 16980091053) (lf 1121530463204868280) (lf 129751902421006) (lf 16980091053)))) (node (node (node (lf 13355835527) (lf 1515697) (lf 1139548160517701820) (lf 137449020801046)) (node (lf 6715326495144419672198) (lf 113813078204559) (lf 3277139) (lf 129757942218856)) (node (lf 31338833174565) (lf 999920078253801626) (lf 963857187447529502) (lf 31338833174565)) (node (lf 7852171301) (lf 138554573168812) (lf 82472767504396) (lf 7852171301))) (node (node (lf 1812062219) (lf 1035945575865442438) (lf 3326211) (lf 91270471270436)) (node (lf 102815008776339) (lf 16174948553) (lf 3277173) (lf 102815008776339)) (node (lf 128104447385737) (lf 8523604055) (lf 927840484519739427) (lf 128104447385737)) (node (lf 12416639157) (lf 136905641320661) (lf 134149814779916) (lf 12416639157))) (node (node (lf 43433863553039) (lf 1663051) (lf 3211543) (lf 111063962566726)) (node (lf 87421577519247) (lf 7986667543) (lf 702640709056036880) (lf 87421577519247)) (node (lf 11879686285) (lf 1827025) (lf 1117024657037197347) (lf 11879686285)) (node (lf 4094074909) (lf 9150697582724241866934) (lf 8707538820807587446798) (lf 4094074909))) (node (node (lf 936845489248256140) (lf 14832738507) (lf 3326247) (lf 137454523727976)) (node (lf 11544101029) (lf 16711885015) (lf 1080947480969109528) (lf 11544101029)) (node (lf 105015105872015) (lf 66528037642281) (lf 134149546344456) (lf 105015105872015)) (node (lf 8523341855) (lf 13946306040904549089338) (lf 137448483930126) (lf 8523341855)))) (node (node (node (lf 1122313) (lf 1671368) (lf 1720444884563509310) (lf 111061009776666)) (node (lf 7896026205551489900678) (lf 936862535504150670) (lf 3375457) (lf 7896026205551489900678)) (node (lf 57727112224777) (lf 8389369947) (lf 783718697226534947) (lf 57727112224777)) (node (lf 1499191) (lf 132506990739632) (lf 84671790792716) (lf 1499191))) (node (node (lf 9887652997286160605194) (lf 14564270279) (lf 3383707) (lf 1343524)) (node (lf 981886983952629915) (lf 22683533398) (lf 3408249) (lf 981886983952629915)) (node (lf 8560118009301034123400) (lf 14967070935) (lf 927841584031383587) (lf 8560118009301034123400)) (node (lf 12416622761) (lf 1135043461982863572) (lf 8707754992490189996044) (lf 12416622761))) (node (node (lf 113811198713999) (lf 12175256455500821782538) (lf 3391773) (lf 134153707094086)) (node (lf 122608365592719) (lf 135804653068487) (lf 810727101253836816) (lf 122608365592719)) (node (lf 15906218149) (lf 122060556402896) (lf 76974940848136) (lf 15906218149)) (node (lf 8389107741) (lf 136905775554793) (lf 7305604285601620901902) (lf 8389107741))) (node (node (lf 10335994003) (lf 121509793849485) (lf 3350935) (lf 1998964)) (node (lf 1324083581899038754) (lf 16711885001) (lf 783712100156727324) (lf 1324083581899038754)) (node (lf 3288703017) (lf 1117024664621465768) (lf 9002902895471056437256) (lf 3288703017)) (node (lf 17114325179) (lf 1144052860663513274) (lf 127552879132686) (lf 17114325179))))) (node (node (node (node (lf 1196166) (lf 17114325151) (lf 68727732084845) (lf 108861718052886)) (node (lf 30238650343447) (lf 1695823) (lf 3342663) (lf 137455463252086)) (node (lf 127005875364007) (lf 8255135771) (lf 1134992876326117404) (lf 127005875364007)) (node (lf 16174686383) (lf 7315742795) (lf 78074720927756) (lf 16174686383))) (node (node (lf 900803498022609030) (lf 179226167279687) (lf 3195139) (lf 135250265948186)) (node (lf 119309428007049) (lf 14027448525) (lf 3260771) (lf 119309428007049)) (node (lf 128104447402149) (lf 14832853149) (lf 963865983540641827) (lf 128104447402149)) (node (lf 135802505322663) (lf 16846332147) (lf 7453232280287582666764) (lf 135802505322663))) (node (node (lf 94568470151309) (lf 128106595147913) (lf 3293453) (lf 127554489745446)) (node (lf 120958896808090) (lf 16443449557) (lf 3244411) (lf 120958896808090)) (node (lf 1425580) (lf 17114587351) (lf 963880277192015907) (lf 1425580)) (node (lf 1531963) (lf 69827109511255) (lf 9224281840953506480140) (lf 1531963))) (node (node (lf 927837191354318991) (lf 13826097355) (lf 3260709) (lf 134153975529546)) (node (lf 319523) (lf 9076798002144061472918) (lf 963849490866135056) (lf 319523)) (node (lf 1433647) (lf 15638257863) (lf 90169080578056) (lf 1433647)) (node (lf 12685058221) (lf 1121531563521933496) (lf 108861181181966) (lf 12685058221)))) (node (node (node (lf 13355786375) (lf 1564849) (lf 139105067245789) (lf 1228822)) (node (lf 87421443301523) (lf 114912858300559) (lf 3162451) (lf 127556905664586)) (node (lf 1035927981128999046) (lf 138003676356811) (lf 819741997224189982) (lf 1035927981128999046)) (node (lf 11879653521) (lf 13429788191944845393964) (lf 78074720927756) (lf 11879653521))) (node (node (lf 1006739467) (lf 963883583378350214) (lf 3260675) (lf 135250265948186)) (node (lf 1269787) (lf 14027432137) (lf 3285391) (lf 1269787)) (node (lf 97318121808009) (lf 16980353229) (lf 1135002771930857507) (lf 97318121808009)) (node (lf 8120639543) (lf 68727597867061) (lf 127552744914956) (lf 8120639543))) (node (node (lf 1171471) (lf 14564270217) (lf 3277077) (lf 129753513033766)) (node (lf 17044242358287) (lf 5973401671) (lf 3359103) (lf 17044242358287)) (node (lf 59926403915789) (lf 1585318752055656528) (lf 1144027563506122787) (lf 59926403915789)) (node (lf 16845889723) (lf 1684415537855774774) (lf 137448349712396) (lf 16845889723))) (node (node (lf 79724190736521) (lf 59928551710733) (lf 3211559) (lf 1900648)) (node (lf 1315079681447600162) (lf 5973286937) (lf 783709901133471768) (lf 1315079681447600162)) (node (lf 12819226791) (lf 15503777959) (lf 127552476479496) (lf 12819226791)) (node (lf 1564735) (lf 2056315) (lf 1163278) (lf 1564735)))) (node (node (node (lf 11208417415) (lf 104466222612656) (lf 1139544861982818492) (lf 108861718052886)) (node (lf 7895918115861830975622) (lf 122609439694991) (lf 3293523) (lf 134156257230956)) (node (lf 22542605918217) (lf 1126021967399051418) (lf 1080950779503992862) (lf 22542605918217)) (node (lf 134702591025317) (lf 131957301805228) (lf 9076473701182937939980) (lf 134702591025317))) (node (node (lf 5033287691) (lf 1646665) (lf 3350935) (lf 108862657576996)) (node (lf 120407194820755) (lf 14027399313) (lf 3309941) (lf 120407194820755)) (node (lf 128105521160329) (lf 6376054815) (lf 1080962874132037667) (lf 128105521160329)) (node (lf 12416639145) (lf 139104664576213) (lf 135249326424076) (lf 12416639145))) (node (node (lf 25840603750411) (lf 58829979623499) (lf 3277079) (lf 127556637229126)) (node (lf 122608365592731) (lf 65426780905495) (lf 711647908310794256) (lf 122608365592731)) (node (lf 15906250925) (lf 1810649) (lf 1135039055815114787) (lf 15906250925)) (node (lf 8389107765) (lf 9372063017957162926262) (lf 9076473702282449567758) (lf 8389107765))) (node (node (lf 936845489248256136) (lf 15906480331) (lf 3424553) (lf 1933420)) (node (lf 12080971941) (lf 14564368585) (lf 1116976278524944408) (lf 12080971941)) (node (lf 855780697969049742) (lf 136905372803303) (lf 135249057988616) (lf 855780697969049742)) (node (lf 12819325111) (lf 139105067229403) (lf 8560181040999756775438) (lf 12819325111)))) (node (node (node (lf 22541666230281) (lf 1736904) (lf 1148555360443547838) (lf 127553684439066)) (node (lf 7896026205551422750854) (lf 999913480378728590) (lf 3539297) (lf 7896026205551422750854)) (node (lf 89462576903014139050622984) (lf 8389369885) (lf 1080956277062172707) (lf 89462576903014139050622984)) (node (lf 65424633159703) (lf 132506990543024) (lf 9002704739286475030540) (lf 65424633159703))) (node (node (lf 9887797121270329483274) (lf 15638012103) (lf 3178761) (lf 135250937036836)) (node (lf 981886983818403986) (lf 1744981) (lf 3424633) (lf 981886983818403986)) (node (lf 8560118009301034107016) (lf 14967070927) (lf 1080963973643681827) (lf 8560118009301034107016)) (node (lf 12416622745) (lf 1135043461982863540) (lf 9002902897670079692812) (lf 12416622745))) (node (node (lf 113811198828687) (lf 12175328513094859710474) (lf 3359007) (lf 135253218738246)) (node (lf 999903581552459926) (lf 122609976533143) (lf 819734300642795536) (lf 999903581552459926)) (node (lf 12684992653) (lf 23757406242) (lf 76974940848136) (lf 12684992653)) (node (lf 12685107381) (lf 136905775554777) (lf 8707556835206096961550) (lf 12685107381))) (node (node (lf 3557007385) (lf 130305886871693) (lf 3375425) (lf 2015350)) (node (lf 1324087979945549858) (lf 1794139) (lf 900805692213190684) (lf 1324087979945549858)) (node (lf 7583703057) (lf 1080992019110232232) (lf 111059801817096) (lf 7583703057)) (node (lf 12819292335) (lf 1144052860663316666) (lf 134149948997646) (lf 12819292335))))) (node (node (node (node (lf 9597689991) (lf 1441185969646010416) (lf 14020088513050675216444) (lf 111060741341206)) (node (lf 47832447049751) (lf 44535523139655) (lf 3244363) (lf 111063962566726)) (node (lf 819750800968704134) (lf 67626072629275) (lf 756691601501478942) (lf 819750800968704134)) (node (lf 11879686313) (lf 8255266891) (lf 7305550241306580729868) (lf 11879686313))) (node (node (lf 900812294115631238) (lf 179226167328839) (lf 3219847) (lf 137449289236506)) (node (lf 118759605084310) (lf 14027448521) (lf 3309923) (lf 118759605084310)) (node (lf 101716168335497) (lf 14832804045) (lf 981880382318559267) (lf 101716168335497)) (node (lf 135801968320663) (lf 16846348531) (lf 91268860657676) (lf 135801968320663))) (node (node (lf 112161729937549) (lf 15638077641) (lf 3326221) (lf 1359910)) (node (lf 990895282651873420) (lf 16443482325) (lf 3391869) (lf 990895282651873420)) (node (lf 1523884) (lf 17114587343) (lf 963883575726948387) (lf 1523884)) (node (lf 12685107355) (lf 69827109511223) (lf 127552744914956) (lf 12685107355))) (node (node (lf 927837191354310790) (lf 14631403723) (lf 3309861) (lf 135253487173706)) (node (lf 1351717) (lf 5973401673) (lf 1080943082922598416) (lf 1351717)) (node (lf 1360121175547961382) (lf 15638257831) (lf 91268592222216) (lf 1360121175547961382)) (node (lf 16980091061) (lf 1121531563521802424) (lf 111060204470286) (lf 16980091061)))) (node (node (node (lf 10134610055) (lf 1548473) (lf 1139548161054703804) (lf 134150485868566)) (node (lf 100615582834835) (lf 114912858267791) (lf 3195219) (lf 129755928952906)) (node (lf 1035927981531652230) (lf 122610245001371) (lf 900806791724818462) (lf 1035927981531652230)) (node (lf 16174686377) (lf 139104127393965) (lf 9002650696090946486284) (lf 16174686377))) (node (node (lf 1812045835) (lf 1035941177416278150) (lf 3293443) (lf 137449289236506)) (node (lf 50029859659787) (lf 16174948557) (lf 3482023) (lf 50029859659787)) (node (lf 101716168319113) (lf 14832738461) (lf 1144009971319816227) (lf 101716168319113)) (node (lf 3825639449) (lf 1675405039931916340) (lf 129751768203276) (lf 3825639449))) (node (node (lf 25840603766799) (lf 15638012041) (lf 3293461) (lf 134151559610406)) (node (lf 10551960982613777399830) (lf 7986667591) (lf 3383707) (lf 10551960982613777399830)) (node (lf 11068532865974057410572) (lf 1827037) (lf 1135024762163740707) (lf 11068532865974057410572)) (node (lf 16845856923) (lf 9372063017957968363702) (lf 5682272792713718054926) (lf 16845856923))) (node (node (lf 114908697059465) (lf 14027432139) (lf 3260711) (lf 134155988795496)) (node (lf 99517413531813) (lf 14564384981) (lf 810731499300347928) (lf 99517413531813)) (node (lf 11745419407) (lf 1108013067185733798) (lf 129751499767816) (lf 11745419407)) (node (lf 4228309039) (lf 69827377979483) (lf 134149948997646) (lf 4228309039)))) (node (node (node (lf 13355901063) (lf 14295867593) (lf 2089087) (lf 91269800181786)) (node (lf 7896026205551489900690) (lf 122609439662223) (lf 3342675) (lf 137454792163436)) (node (lf 57727112241189) (lf 1126020867820175514) (lf 1116979577059827742) (lf 57727112241189)) (node (lf 134153036562613) (lf 138554371571884) (lf 84671790792716) (lf 134153036562613))) (node (node (lf 5033385995) (lf 57729259986953) (lf 3449251) (lf 111061680865316)) (node (lf 120409073901723) (lf 22683500628) (lf 3252619) (lf 120409073901723)) (node (lf 6789194545579406164104) (lf 8523604047) (lf 1116991671687872547) (lf 6789194545579406164104)) (node (lf 12416639129) (lf 136905641074869) (lf 137448349712396) (lf 12416639129))) (node (node (lf 43433863667727) (lf 58829040082955) (lf 3293463) (lf 129755660517446)) (node (lf 105014031999119) (lf 135804250415303) (lf 756683904920084496) (lf 105014031999119)) (node (lf 12684992677) (lf 1810641) (lf 1144046255204073507) (lf 12684992677)) (node (lf 4094009373) (lf 13872496543863466033208) (lf 9224047654872394416142) (lf 4094009373))) (node (node (lf 936845489248239752) (lf 13758980237) (lf 3457325) (lf 134156257230956)) (node (lf 12081004709) (lf 16711885013) (lf 1134990677302861848) (lf 12081004709)) (node (lf 3288719377) (lf 132506789159081) (lf 137448081276936) (lf 3288719377)) (node (lf 12819325103) (lf 139105067032763) (lf 108861181181966) (lf 12819325103)))) (node (node (node (lf 1188989886728896521) (lf 1736908) (lf 140204511576254) (lf 129752707727386)) (node (lf 1677910025) (lf 999913480378695822) (lf 3162467) (lf 1677910025)) (node (lf 97318121824421) (lf 14832853205) (lf 810743593928343587) (lf 97318121824421)) (node (lf 101717107859607) (lf 132506722107568) (lf 90169349013516) (lf 101717107859607))) (node (node (lf 9887797121271134789642) (lf 13490512009) (lf 3211529) (lf 111061680865316)) (node (lf 981886983952621714) (lf 729173) (lf 3449251) (lf 981886983952621714)) (node (lf 12550791341) (lf 17114587355) (lf 1116992771199516707) (lf 12550791341)) (node (lf 16711622837) (lf 1117027414004367540) (lf 111060070252556) (lf 16711622837))) (node (node (lf 783713206245908614) (lf 12175328519691929477130) (lf 3522847) (lf 137452242026566)) (node (lf 999903581552459918) (lf 999917878962077846) (lf 900799095143424016) (lf 999903581552459918)) (node (lf 15906349229) (lf 1990887) (lf 78074452492296) (lf 15906349229)) (node (lf 12685107373) (lf 136905775554745) (lf 84671925010446) (lf 12685107373))) (node (node (lf 151738242203672) (lf 15906513101) (lf 3440961) (lf 2048122)) (node (lf 1324087980348203042) (lf 8255152219) (lf 927827290380066844) (lf 1324087980348203042)) (node (lf 11879702701) (lf 1117020816129196200) (lf 129751499767816) (lf 11879702701)) (node (lf 12819292319) (lf 1135045111048782010) (lf 135249460641806) (lf 12819292319))))))
set_option maxRecDepth 524288 in
private def p13298 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1ca607286468a7b0d1c21043c78a7a155c1e38552824f002c0938106840f0db43944021813e00820d8c14903be051208ec1690316051200ec0e301ca00740d8820702391b5e17886d68f03057c3bfc1c9028d02c600e84f280930584374804903c202c4062477d84e608ec1ad477b86da006408581b5029207d43bcc149028a1dde0c381df04291dd6071863a8ee704941b3837e88a30ae422884968ee3041c3b7c1f502911db60a881448ed7004438444d1813e01ac26840cd819a01ac26a470982de017a35dc2fd05a21aea235c11501f61c24235476987260e540f3832d08211d9e1b6822e8ecb0e5c3b1c3930ec30abc1cf40b783f20d0405b80dc860f0e1c18382608ebf01dc3aec18302891d6e0a4814503be06240b1475984ea099204dc1eb071e104a04bc0970006026a3abc28104350e660a281f7028d06161cf8399030a1d560aa81448ea700b4217475187620ae424a84b4894f129c15c474f850a088a3a6c27708f91d2e03680248d63073c0a3444981ca1ac202cc44900b11d2600c810c8e8f05940a240cb819605940334745802a042a3a1c27704c912ae005812300510e36255838c8e83045c07d473f824603ca39ec19301d51cee08b80e908e711cc07d4739839e1ba2240c481044d1bc637882688e6f00cc2174735801a08c2399c16102891cc604880dc89370c0415d4479805a126a0b3c47902cd118e07484630d3203f2397c27d04c91cb619581e1018d1cae0c2839c8e530064087472785ea0bbc115472580ce0184391c18300ed1c86167822688ab0b4c22a4211833a03f20cbc2110426065a38fc0dd00cd1c760f2817f04291c3620083fb06461c32257c4af031e086c15783a08e370be4053471983160e7225cc4b908dd1c561b387148dff0b4c37f4717859e089238ac12502151c4e14282cb045912be257818f031603ca098c1310e23065407a470f849e08721fcc40107f2078c20a470d83ce105212ec28904ba088a385c23d043512ae255845c8e13118437c470786ce04a40cf810c8e0b08d410c4703890e0ae2380c2c3056d1bfe0ce808a8dfb08fc10e46fb847208ba37cc11501d11bde0ce80fe882f12e420b46f584d61bce15e821e85e70bcc1f346f185fa0aea377c235057a0872267c30309870b0c15c449989320d72260c21b043e08d415e82250903120415b4455813e022422a86be897f065409080f4896f0ac403a44b385121a82258c11b01d112b616582850465129e24a8466893b07ac20a449b80d610a4221803c8933125415b425d84ba08d4135821a89230c0c15d441b8512089a20bc3cd0576105c17e840083e307c420d447b83761242074c0e301d103ae07180ea800311ec000445988f61162228c47b08a1111e23d844688af126422b444f8932113a222c499088911fe25684b2889b12b42264443896e110a21fc4c3087d11d626084b086bb129c1ae434d893a0d32219c49b06990006219800081fb039407e40fb81ca03ea19ac0e30669081e103847f097e11d2150c0d300c10a6e1508353053511e626784788ddb1a7c23146eb82de004403346e982c2051a21bc015086d1b9e0b78011021d1b960e781488dc7109c11146e1801a001236fc00b000912e625684b881db038c07646dd8d8203fa35ec3030d7900ee060803a813b003c03c80d301391b6e03c80d3017d1ac635880fc895312a41ae46c581ca1b1236cc18900e50cfe19f84208daf0ab4190835a8dab0ad403943b987720ca4208440983b61022369c3a7098d1b461a7835305051b3e17883430d9b0a9c1ad46cb801e017a34dc00f086d13360b7814889930e8c263c36306c112ee11f821a88bf08fc014443987460d82216c29304d1101e21c845e87af076c18e8407085a0f5a24fc15901e5124e008800488fb093c10d445d893e0d7222dc35d0d36097221ec13301e510ee03c8008886f01e4002442d89761324263441988b612ea1e4c001092612b421643c5898210f219ac19301d9033e19a83c503e6081c23e843b08ba13340678305083107be17481ad03de0f2410383d9086e11fa265c3a506c10a66153833d07aa0a641ad8263097b0bd410f44af85660e821eac31f0642087a14cc2a706b608ec14c4229845200121e8c3d106be0f5221bc437097911de23b84af0995106e0d583cb040e106c23e84cf09990c4e131831288a7130c22946c9874e0d8235cc36706c112460f28187042911b635c846c890f121c248445b8992116a262c4b709891b1e11e822a8957130425546c58d6203ea250c4a106b91b0e2378455895a1152241c499090511ce230846a886b10d423946c188e6089c21a84848893130c22446bf885a000235ec2cf0d77089c15d848189021ae6261848e890f12dc243442388460002234c43508d11ade13b821e8d6b00bc01f444b8982112a004c0090009125624c8494894b0d7415c84a50d6712b424946b186ba11b426184a08d5f09d41c846ad81820202355c4a506b9118626084608883130422046a9870a10aa34dc69b090d1a7634e82608913126424446a780260012215c25f090e10ac214c42900011a7634e848688630d74253842f886210bc00046a5801e001201fc0c1007d1a8e00380048d43089c213c481084e109621280008d3f130c240469d8856128e251835c8d3712dc2514699898611b207fc0e501fd) (ReplayFast.packedGroup 6 0x1c1a1c5c10d021e048408f84e087130014012807903830704053432983d60ca42094319854e086a18bc319069e0c5a1b9c2c309490dc61b581a7021d0cfe1918410867309bc10d8333854e09920a1c15b02850cc623a83b0864b0b3c260431b86d60d82176c3ff07fa0e9c29e42eb850a1a72174c27d04cd0b9e1ed8378823b0e0c08e42e5874a1002171c2770e86099c063829904350ace1678700819f033c1ad42a382fe058a14dc3c9057109860b7810a842f010c3cc41fb831201da0f9c033000107c616282c706b507be13a826681cb039400041ed81c60cd40c9835d07120ec20edc32105050756154839e83a708fc39a41af891609820d6c17102d608520d5c23b0439068e226846482fb1d6419e826682f30e9420583ff07f6080c19f4177841207343b7841c82cf0534074411d880a0e32068c33903e60342084c3db06fd03260dd81b3021902e605c832501910406122800d045d03be13b821a819f0bd41778230819b079c1dc40c785260992060c6cf04360c9c10e40b186d61b2200fc3c5003d02a600a81a3021d01c616882b680a30ad403a404f867a0a7a026c10d03fa06cc38e401d8eea1ca4027801d0ee602a43948775003a1dcc026816902de051c0ac804f010a01c408e80510cda16c42f6857100d6135c1b980f5037e13a2028c729009a05a40b78775003a051c0ac804f0ee60214038811d02b60e6c0288570810b002c04280a9837a03d2043c159028d021601186d50955013e394804d02da05a43ba8121009d01f62f680578cc60a2432c4053840a0d2c06f404d82920076394801d02d205b409f804d009f13f410a404d8f2a1dd200ec7290eea00740a28159009e004400a800b0099014627380b10a39013610980710e521dd409080f5037a0132027c7750e5200740908107036603d2026c5710bda16c4268860c803b051408e87290eea055c0a8815902b608540f681f5039a07e40e5820707ca01340838011002a002c038839b0bda0144027829f069e0d441a18413018e02a4128801c809f0144394810906d6041c00580150022081c1ab835306b20a9c20980c701520b9400ec0c100a605f400e8177009e1434283851909f2144c1b981db03dd0076296851b09f613b40ed801c80a714a40278514809b1dd40ab8151042a07d40e681f9039607ec1f2815b02b20474394812301de014c080804d0bda1c2403b82ab0dd501361cd8729040e08540f6804d00e2014402b834f06a60cc41a88343067a104c0638251018201f4027852d0a5e148428f852b0a521494293817903aa05f404380ce80fb142428a850f0a260b9c0b340578e52081c026805105360a7c1ab82a5062a099a029c7750e52048c0ab8151042a07d410381f902b21b9c038805306b20d4414f85ed00a3015c288805109a9015e03e84d900ae138a03ec04f00a2148a029c7290eea055c0a8821503ea043c00a815902461b9c03880ef039a07e40e581fb07ca07b40ad80a900a6103c03e80cd02ee06ac1d684eb0a32150404284f68357142c27784db010a14c20bbc4e90a2e14fc27a8085809e02142e840cd8ae616cc2f7860f019a188a03ec52d0a42142428f84ed0a5602141d6860e80a71ca40878361002a1dd409186e700e2081c08e83ab07460b8c1f483b50e5a0acc257838b0d9a085c137835b0662014c1998263018206ac0bb81670a3e13ec03e84ec82ef155428184f30a6a154c1e383ef035e0f5a0b3c1770546059c2ac85390a0a153c2a081d303e1059e0b3831d063614020d5c1ab0a8a0bb4278416781ca059c21941ab85d60ba427a4179835606b429b40c189ce136426e84d309be13ac27484e502f2076c1b881ee80a716c402980c087171ca4103829b07160cca159c729040e0d5c193831f0742099c14d82b30667153429184ff0a761524299854b0a8e0ccc0bc81db03e10fa61e183f1043d0f96394877502b6055c08e87a701de0f941b0855707d20e8c1f543e586be0dac1f483e506aa0bdc20983c08f4f1ca408e810906d6155c1f4411d8e521dd40928367023a0dec3d387730f1605143c2c1510f091e2e09f878a8ee7051c0a4815702a213860b68214871717b4029c05100a50ace33a85ed00a21384273838b09d504763ba8729023a1e2c0ab8785029205b410a87a702b61cac15987728f4f04940df80f48f0b055c1b38125027e04240fa80f5036608521ccc1590731127e0ad8394873305140a38399093d0fc619683f08edf080c0fd81488aaf0bec17b821c8aa307f43b74543840614f220ec3fd08020e9420a43f181361e1420943ef8aa215541f783f10aae150c1a381fb08391b3636682648f4b0cec1ad82f105de0872367c6cf06860874177835a8d9b087c133821b05ea0cf418f86cc8f470994134822f04661b5e19d86d68f430ac403b479b82b60e5a029c4d900ae1352028c05300a214223c1c39902e9127e0ac849f0f061e6c07b479f828e05143cec0f301ee1e540ee879c8f3707743cd479d83ee1e6e0c082148f330cbc0644797865603223cac0f7037603ca3c9c12f01e91e0e0ac849f037603da27ec77502ae1e0a060c5e90bb2157c2f28237018213f23b3c0190ecd1e46159839e8f1b048c3c6478f864e0d6a3c6c0f303ca03d23c5c12501e51e2600c82328f0f055c0a3478583c6051a3c1c0f703ba051a14ec2a50539)) (q (ReplayFast.packedGroup 6 0x64c2b946f1854a091c10d44d58602155211cc00300c508a613782648317004c11684d504d104ae13a80030eb208a410d40cb84ea086411e823b047205f40f7835b06460e441cb818b0f21029e1498758811f1bfc06586f6805304ac014808f014d07ee02081fa8db301cc36c875c886b0b4421a46c786ca1b1a376c3850a1d1b8e34e84e68daf0b4426f46d585a61a5a12fc3870602097a364c2d10d2d1afe15c8223057a1c1235dc46909511ab60c484fe8d57056c07946a9870a14b2350c18908e11a7634f84a08d2f170c15d461b853e09a22fcc2750435134608a84d081f7045407d45ef847a08722e1c51b092d1636088873c8b13088c28d8484803b00743a94549803a152224cc01d0931000600e8000815f00740574505803a141212bc01d04ad08ce00e823287df00741f74431803a10c20d7c01d035d142e00e850a8ab3007439b41f3803a07ca213c01d084d102600e8408895f007425744b3803a12ca1b9c01d06e5047600e811c84ab007412a438d803a0e321f2c01d07c9129600e84a48aab007434e442b803a10aa22ac01d08a9116e00e845a884b00742124423803a108a214c01d0851154e00e86be89530074254454f803a1aaa251c01d0945128600e84a089bf00743504479803a1aa2217c01d08f1062600e842e8277061c09d412d864e0b22015c12d031200aa23bc44b00fd029e17c80a688a3079c208431d82b205020c4c18901e507660d984de82f70b0c22886ac829f0b0c39e83350d5a02041d8817b03b2053c23b831c88e7069c00a810c81d7045423980ea819f033c14f454d85521caa18bc54d062d0c561ea83148a9b0c54190826481bb017c06e80628a9700440834549846e1b8a26ac31f05de0cec1ad4491836606e41de44878922121c26a4547843a086c177878e834305fc0d0454586920a7a200c4010a0515061b48438878f002c1e34029801600a2042c21301090a5e0098296848b0d9412241ed896a07b20d0c0bf040205d2087c36b002205bc0d0810e89b700cc2fc412b86ce04ac26d412986ce04a229fc13301e9043e130816f021e1de21d6c013075914f620583968a771b4c33e453788160e4a240c285090104a60b784cd04c205140e681290eed100e20185368a73067c093453782960e5a1e3c78d02461cfc0a883c689f30adc22cc4950a0110d600e84f8834b186403c8604821f06940b9810e873b0abc1ce43c7878e0852000c459086a0002112c235044914d61bf839d831e0e72299c2cf056d01361b3804c8a630e8c18d440188021b92057c0af085d14be1c3862e88af00d401685aa8537007414d41c7870e19fa0afc15f038e051a057c2d308ae125405743c188160f021aec09f011108ce1ae849509220c0c01b82328a5b1a3c1c386968a570c0c38184d485d700b42cd423385960bac119427984f20c2c1334433886a11a421945298c0601e430b40af815e1bfa207c6f705a6103a293c3990b85015631280790c21000637f86f700aa0002292c02f006616321f4c29307d2031a291c3830d210ca60ac80f684830efc19483bc824b09041ce404d8e2a049407a804d01e50326064871c8a4305bc1034431806e10c228fc3690d9101fe04f807e85b70e14325429785b60a5c119451d86220ba21c4c389004d146e00e80008a330c441334433822e10ca200c5430622100228bc02f0b7d145601785888a27052c0b2873a875b0a4c3d1426384d2098c13240af815e0aea131c2630ece1b5c1d642d785ae08c2288c1e90175143e00e843089ab00dc26a41af806e0a240f981ae8a1b181c03c861a8a170b441ae8483092a139c15d82590861109e2138224865f0cbc03140dd869203720ebc4b508ce075a284c1930ced141e0a6833480e30b0c0384505805e10ba281c31104d1140600e835c89ff045c2338471086703a4219874089fb059437241d7858607b2061c1d7018513ee14286ba8343068408744f9800213de242849708d913d631080790c1913ce0b7821689e305bc0a244ef8d3e1d3a0d1c1930586068a05ac00304c602d403044ed8632099c186829e89a30f2426844eb813e064c161811b034701fc0d1873c89670b4425944e980da000c274429b860600dc14d44e98e9607060e0802689cf0b44113432f80c2080406e422585a20892062c74304ee0c640278266808b0114023832f018912de02284b70095139623a845d803a1172271c6ed0445137e0fa821489bb078406243f787ee078c20844db80160432053c1b7014d136610080e089af060c03a441f8406107a26ac30304bd00a6095802881c7038c2548469022a1be421986c489330b3c24c44d38612099a268c46701d5130618f832704cd12ce2578497092112be01b80008957120c24a846d844e119614286f088bf045437c80fb0867052c3a3440f88da0ada122c00d048a08c2204c303006e10aa200c1cf08010fc601b85d884af0394254425584aa095c14d43ef86020e1c25243eb82ba1dfa1f4c6d704d1097601a825c87cb00d42594085824602121ebc2390ef90f26071842e86330a9418c417d84ea05f21e3c16d0ee10f160fd875e840f1dec10343b982d21db2173c36305cd09860088260876b056c3cf4307806e0c1a1b8c00d08bd0c7618e8408842f00541b841e983d2085a1d6c36d0f1104061b2810081370cb404d43a1802a) (q (ReplayFast.packedGroup 6 0x62423386d3004e19e40a68375004a15d2013c6d304ea05f40f784d305f60d6c17e824b098608641a48680804b11f4387824f000e1a8c1358273007a01a401382a5004a04d416b808d00c10c862da84c90b65059e052832102ce0f5c2c585250d590f5e01986ad0b8d0c860b3802f0d5a19b20b3c1670b0a059c36985b505b307cc22c4167805e039422c853a822f045c0b3428b882614ca052c0a505c61962121c1830289029632c80c7014a196409cc46f0271029632c80a50516090c20b866c85170d941ac80cf05b1090e292820d8d5a06242198560814b1964063865908de029409cc3c10515029632c80f9001a0d6412186d90202009401380a5020a04e2063c42d061a0c8414980c7002608341eb822c8493092410d44898b860ae2077c0ef04ee1c243a1446f8522079207ec6a101f9105e01986ac87b7067437b846f06be1acc20b433d870e142a10bc3a3042d0976241848904b9085e1ed821684c30b4419e41b58dce05bc13084cd036a051225cc38508ef081428043bb83e20eea224c01305cd042e01a810a804704d4011441f823211221e9c2cf0d2d0f3e0ce8448868b045422442df88ee123210bc36b079e0f4c1a2841f042e135416f854685ab0b3c16a44ad81ae1b2a1d8c11d080a09ac37983b088271bbc38b4017802e0b9a1aec2d3033a0d74361821087d31aec1ba4089813e0222124c24d04910bd62568696854b0be417a802483830a943c740bf83820092055c351015502e605c80be873708d42c443418d8203f219fc2bd0535023e16980030d3e114c34c8227050a023a154c2a90eb107ae35781ef03d60e5216bc28d05ad07ae0f5833e86770d940c241d583aa1d641cd432f869e0d4416442f78e2a086a066c15b01990a8600782a083cf10b41a082a70d4d026e04d841303ce03da16cc2f7065d08361148013085a0a4c06383e903160cec188874305b21bf4106432f86ca08f4117424984920d6a151c2a30291083619780770e46083438f444786ca132a1e0c27307810a2e132828b04cd0cce199821884ff09fc124821a8643031c190842c85b3005c149810304de0b6411642d589f21bbc16a42d985b20d6a1e6c19d0dee12e41e643d5888e125a06fc0df0dfd047e08f812104290c7e13a831f03de087c1ea8349059104b610e812d0435106e167841a89b30e142df41f583ea148c29644c189820bd41ad439382d605c438e8392897b00d4144858888b30b3c27b443388ce11c422f41e383ee078a1fbc00f00cd0e3e0f5838f05450bc63a1828d07ed0b7e17882de87ef1adc077874309820bd416bc29506b508ee11d82d6873b0c0c182866887271cb40a3426d870a09b4204437f886612a203ac4dd06ae01d21bdc26b0a550cf6180833c86330dfc1ce8378816f09a437580b7099908be29a837883ff07fc39841d382920fac0d640c180320db40e9823f06320304117431986321bea122c1570489062e149818a819b033407b4103802e040a07fc07901fd07d612986a8836b06d40fa437786460fda14bc369052d07b623381ec868b0f4c1a283ce82d305a43aa40cd843e03341cb435386ee086a177c00305cf0d9417742af84360d8c1a182e707b60d4c29a42a78006019c03082a7055e1c8a153c003054e1c921bac14d0df1060e0c18782867b116415d431385a21972157c2b1043507961868268837f0dec15783a508160eec0df81e502aa08540e683fb0292080c38e42af874a0abc1b0430986420cf418942af8a7a0e9420583bb07260dd4157818485170cf4184828b06b5129e126821d05f20092201c6cd04de09cc3d286cf04d10c7e13a84bd0bf108c600180c1046104ae15a8403094e0cd2067c3ad025608a40f7817d0eb2032c18f80ce893f09ac204440d867207c410f42f785ee1cda1bbc6ab06ee127a1fec40b081a0a0a1a6c3d7043d0d2e0a383fd065a1272177c23d05dd037e08d834a8133025c04c807901bd0cde19b834c89af04543814197832e03c226ac35306b20b7a1f3c0310a1d0f06137835a86f70e941e04229851608a21a4c17d03e20a343ac42b58586064c3a842a7854e0ad40304343843a0b9c15781f085f70a3413242ef846208bc37880c0821b0d2402e84d882170e1c14484d480b70aac02d40c986be043407a810b019203ca16ec1730151022e0ce808a840b00d40c440e18a96041c00a80e080a7081402941d983ba0762122c1510ede0852092c2fb07cd04461b2837f024a0dea082c181042608343bc4101848a1c3c25d810105de0c9c1a186f106b5040e16e8291045900a6127870f00521b7a03fc28108f9008607b80f30322044403f86ef0041029e053829880b7016c26b40c98206041406444e382ee1caa258c23709c612c2272c6b10a261b921d7c4e5075d01460c1805083eb07d43bb41e383c608520efc1df0e77073410a4377831e0ddc3c847378496087239ac0350aa90236046871a83f70ac40fd43f586c20fd419f472d83ba07dc10a41fd80320db4085874901ea03cc064c1fd01910a663ac81ef053217e2395c5030622073c1764729877208540e587728e2b0994384c29904cd1c1e13b86cc85ab1a7438b4089833a0b54044470580ba05240d881d08e07045c2b6434b832619ba07fc00f01a60252045c0ff0d86022a102c34b040a043c21044818d6e1d0c15e84808dff) (ReplayFast.packedGroup 6 0xc42c241ed876a0e640f6403f81f208fc0068501092a087425d82bd056e0b2c116829d06a20cbc1c4803f017d080636c81d3854a0e220d7c3b5035d04ee0e9845a817f08fc00682c5017e0ac409d41ed85060d64158838883d706b40a441d38e2613e20dbc1b70cc506fe10a816d015106de0d482a3038e03fc00083b50c7506a6060864681ff0e1433a409d81fe02740db8551035106be1c2864c834b00c437641a1815e0f9c2ad417182321b12092c1250c7d01fe03f864a82bb00c42d3406f802601ba0a9c02d0a1d04ee0398213031a1c6c1b84137833a107a09ac0f5027603da095c19d0cf104961c3864082231bb433a40eb8882108a072c27503d50346137833281370cb404d40a186d208ea047c36b08e50006073800081170b0c095407f870e1942037c28f0df5008e001802280ab000431d405187be0efa000c00104d9010625286f50855000600086ad09ca00dc3104001800219b2011c04109d1000600086d30046014402a84b30c421b940b280d10e1e0af4207867c80ab014401180550da6000403786210dca0594177865d0cb60b0c207406f81060282028c02300aa000427a80510da60c0c01b83d301ca125c267868080a3014417781a480a30c0c01b82ef0cb6064c0bd84d100fd008e36980010996008c02882d1096618840e786e502ca0f6c33e40518046111c26586d3000201bc310865d039e0144372402380aa111c000808b09ea0c0c01b83d30045022e0d2806f85360af40df821f0116127a011c4c90cf9000602a80250002008c369866707da0bbc32982cf0cca1c04037848f011e1432037c19305861c0424684950896118423a81ed029d014616980508047009401180eb0da615ac2198483092a096a028c16507b5008e02a80030002009423e870f049e0c9c162802300f20e24274806f00a20a0a011c0eb00aa000401286210da601ec12e80230a2e146a075c055004a0952057c3850afd015602a80010d4602ba068c5710cf6064c07540af8d62052c372816508d615c2028c6e502e202940bc813500a10226044860681170e14344405580aa18840458037060602841e986d309661842050c303006e1b4c17d86050daa1972046c24f055d022e02a80250c42000430386d30cce02bc2388211022a1a8c2b5405d831210ca02ac6a50001008e1f5800f00da01140a980550142008a02ac3eb0e76074a000c05d0c420004088808d0002009402e862100f2000c2e885e705ce1b942f286d302ca0b442f8808b079a067420780d10dba0afc1608407050e0cda000c02500ba18840468001026e00d40ae4001804a0174310808d0006015401a850d05ce1b4c09280010ccd0156177805482bb0624238851b090a01e435686e50c12059437b86710a3e195403e84e6826f13943304055831211c428d848500f21b943698165024a04dc20d83e50626015209bc6050dee1972092c25d0ca502e616883e4811b0174310808d0222017431084e5011a02e40128661097219aa088c4e50bd1023605c826d004a017431080f9011a088403e81a10bda0bf401a8675070a1552046c0b904da009402e862101f2073c37286b1011a06840bf815d05fa05d410582030222195c2f2807d070a1cd2088c3650dc2111c1fa813707f60e9c088812505e60df42a6822a8173017405c86208343073c37281a10d6105e60e781790dc902e607c81cf0dca1ac439c815f02fe05d410080b882031a7420d405d8202009410c805d006e06bc35685fa80bb0094080821900ba00dc35685f5006e0a6c15e86fd041908662f384170cc1040601281010642086401b830307a61b4c2ff43218bce086619081af897a08d414480330a36122c1818219035d0c86019851b0da6097624b848504b70a2c333425580060b9c343407f8b5215a403f847d0cae09ac23c410984ba1402028c3630211011e02880468433096c1358255057a08620d7c303035d0a8e25d83210df9040602e80250bce0bec2fb405d804a00cc0c4805d0202105c33082a30d250406012810105f609b2151c3850a0109b60128662820300cc0c4847108ce1a1c14d82bd0e1e087c1358409070a117c2bc405d80ba0094140821f057a0a6c331405d8546009402e833f020209b42e484d90a1d09b60c48467069209b433a43498d1e045c34641018312119c08082fb0b7d040608082fb0d1e0dd42be433f8546009402e833f0b761bb42dc433f8d0e09b434442a38b620a8c2f64321857a0dea151c02500ba0a8c33182430aa61acc17d801d099e13fc33742fb85360af42f742a380ba154c35986870486133c345417b832605ea121c33f037d017601b80330a29007e00f842280870c4428c850302ce073c37286b100ba010c05d40258e0e0092104c11508c5009601281678a3209d413983110a321b94358817702cd0096012862082cf0e3c39540a58f0208540d68754811b05240a3817f02ea082415140698a02125424182cf08d901861b283ac804b009431d404180da0a9201fc0410485009601282f1004a0294110827709da1d0a012c0250b61009e19085ac804b059c052802f0852110c28d84970312119c3568025004d00f613a81ef0eb20bf414286be804f00bc013866b029a141c01f866f04d6099c186840c804f09d40f782fb05fa06142618391081619ba012c02f0852110c28d8459092e)))) (q (q (ReplayFast.packedGroup 6 0xd6a060c5bd085e15ea05cc581085e172a059c0f501e606440a583b0810b0e0c331867b0d9a1e7c202826b02960e3202cc14902a2072c10a405586a2095200fc085003d008e12980228083010400f404b852a079a023c229019e0cec072402985021ba40b0821f00960e5c19581e10821007e31d85ed003e011c02c802900a9015e28d80c480530a6413f80290016088403e80b308ae0e6c05c405580b2011c060806b00aa015a060c01f00b2002c023843b05ee086c1378167017208d412680c1045613bc25040a5838e198a035c0ff0cc50166023806b00b2188406881090486071a035c059008e0154331853100d6029202cc04700b20a243108109038e02c435e867c80b30164068c2990cc50166023866301de034406f80b101de016433d802d031210d4233860d0b1a023a06fc5010a1e156417540d180d6188205cc201043902ce1408161030a0e52021c03305d5007e00f85ec807719fc1c18674803f00ec021801f017202cc05881788173007c02ac0ff08ed007e0238043003e15c43318169044209d402a875903aa0a141ca814b096219b200fc0430076011c05c801e818b12140db401f8a62007a02bc22100ae1b8c21b8606803f007c2b840c180b200b4213860b0706184a00fc01f0a1e00b406082d50ccd030611080c500d216d200fc22103ea031402c802d003e0304336828506ce0844115405980b216ba060c4df059e19f205cc04300760e9406086628167071c23b40438166011c021803b01a2057c01a82890ae202e42a4860d01c219b2068c67f0cea19ec2028301056902ce059804700860a2401a803b0d621b940b4815f029605b42b882150dae12c430683a10cd902ce0238043007603fc080850b086e02c430840438076011c11080430166096c33140b3844202cc35886e50e7205a40af856b00ae052c0b68457042a12c436b86610742181a054c7370781010e0688047007615c406f86630442031433d866d0b62063c1158285021e183402180a8821f00b410c40df8442198c062801f0b61034601d80b30cc5030618d8400816702cc28e81668167059c28c827b0a060c441f581cf02ee105417640a58a621894167845909020bac28d403b8c4217b4023803b016600cc0f984850916030414480a50ae21524068867308360d9c21c868481a30e9435c866c818308842b5805703e6121401982210e421524333866101620e740d386c90c0d02ce01d81f30cf6125c2678662807700ec023853100d70b6433e403b808e088401d817d0eb20a7c1ab83590592034201dc0330076062423384b503e6154c24b844d00d5007e11b801e80d719dc28484c3060a053a01dc571007600cc0c481d6807700cc2118441007603bc2d9403b806601ac0a6803a814b0a241834047808e196202ac36706c205f43ac829f01a2091c15483b306f1011e2f680470166029400c836d0cc6071c02a40a585c603042b880a50b6102ce023867e803f046c016801e814b0db400c820703a61e8a02cc3830b99007e035801e808f19642f6863b00b20bbc1b684cb0182029402386210d62052c06f8467040a19842b5866509d6143202cc0630cb1011e01f801906da198c11980ff008e16c402c867a814b0db41148263052208c4260834c80c700640024059860605ea021c16500b101062908041021e19f2020c659016605bc3728041014a0b3c031816f0dca188431d8733028a052c094804280c7018c03d40a581660104167816f0dca188431d8733028a052c09486a30087010c06f8467092a1c040e1404382de13340e680a5033206d41af81b10252102c24883bd027a152a020c493016605bc37280430c42198c18180ff008102be057857c8087010c05940ed85a2140427c84830375037e07480df01d9070e28285b28167148432c80b303860e7433181c7008300dc02041c38166124c33f8663038e098427a41bb857a089410e40b389260c7c05941b9859e0b442ca40b385e202ca0ccc1c30372152a0c7c367045a0d641f0824b045d04f60dd813d08f606640c78536833b067422a42498526062c17182a6831b062c0c6421b84ee099c185830f0491074e0b2828500b101561808054831708fc37e8229031506360068229087608fc171821d0436074c05f8073025a063417c837084db058437484dd009508e6375876b03df0aac1e241bf8a86017a070c16901c1060e174816104fa1ccc0c1804881530e841b380a90ef21d120b1c1ef09f61d62070c3a106ce06fa031c4cd02de073429c80a480bf0b941a5404385e2010c001816f099a05143ad81b100be018c0e68163052a04140ff80e08167000c0b784cd0eb6017c11c80b303f21c12023c2810eae0584023873284bb0f14150425b8eb205f407282a9053d0166016805884ab0e8c1ee83ba84770a341e2422d8d720d9c10883a884570994134830f078108662e1807080b301ac02c8424842f0b1416381f103cb0b5c0f2421186b2092c1f1822e834f069c10b420d86c6093c23e808d06320f8409641ed863e0a620dbc497051506a613e8161072d04ee280849505a211943714055806a0bd42aa403f8cc6008e011823f04360874193800d03da06dc3104023836e06a4370823f043a0af410d826b0c42003402a81c7004604ec1f780310419008e11f821d00f2008c01f420d8b3e00042db4203806a) (ReplayFast.packedGroup 6 0x1a5c26181b9018102a62c3858f00e2160a027c025008201940354019804a010405480190f3e0094020803b00d6021425f8099041e001c00d804f053e09cc1848351068e1074096878504a102a60358025008200ec042805301330094020803b00d60214090820b000e006c0b7801107321b942a5819f016e08ec06e4025807601ac04c802500b6073c0944025804a185c02a806b004a02ea04cc02500d6001c02c863b0e0e1e7c36685a7029609ac21785e2804b00340358025007501be1cc8040803f048c1e380f5003e06cc0b7854a80170ee40ad8145028e1e2c00581e3024203c40ca810e8017056c3b1879a800f001c052800703da00ea003c007008201bc0f6800b0e0e01ba005c00700de026400a800b00b61e7c366814b04d6157407585628133001c033806e810b0ee4057406787721e7c366826f04e6001402f83c5010a014c0ef877280a7001405884030416048425f80c901ea10040d981bd00f6025c04c805300cd02161dc808501c205bc3b581210dca07fc083405f824602a41e380f502de06cc093400780de028402f8567000e073c30b80bb8e0e01942d340078142021c2d3814702961b34003826b05fa0c34188814f0c2e0af435a83d50571017e02f806e81430034012406f80e601bc03983b9014202be05a8772814301cc09080a101521aac05740b583921cea054c3c70732007a050c07301420ee40b784cd028a056c04280af024e07643c940a180e601be00683b500dd01ce039863a813718cc039c00100b101be16d864c80db04fc3ce4067869e0c341fc40658f3e1b340a5806184d603aa02fc025002701643194007829205fc134827704e609d40bb805f05da150c24e838f02ea004c003405b8a320c4428181cf0dca1ac40868510809f099c027826480b3039c02ac0410c8d014601683c880931ccc0d4827d05d21cbc1918049030601b402d40478452011c0be81f1019500f624184950079012e180817a8063064c0b340238c7600361cc83b50019001e3cf815702a21b34139826f0746131c02880310136018402a8215000e0f02006c05900460034114804b08de04e40f881aa80970034011806504521b341e2804b007602ec2d84065845212ec37e823f0316040c05f4059801a008c3cf86cd03d2055c0a88059026208540398067029609ac032806f01fe16a2037c00d099216c4075862500de1762039c26f03e202a2032c79f02ae054409882150d9a09cc13781ad014205240fd81f900ca0a5416b81f10e6d016632c80230f3e052c366826b001a03e4039836f099600ec04d85b101d602d402c80bb82a617b205ac2d50c4901663cf81570d9a09bc068805903e20f040ca8557078501ce011879f02961b340f4826f04d600340628051016a073c28183110a8a02ea028c3a30d9a09bc10b8073032a0142062c0230f3e055c0a8814b0d9a07a4137826b001a03e404d8055078200c4030821500ce02d605a85b080cf0c3c06a81cb0175001e00382d701b606b403340318d9a09bc04d80550f3e055c0a88403018a09440ca821d048a08541db855107a1008e33183b50732008c00680310bde08f400b870b058a1b441a182e103821b1a018c3b50732031c08880370062080c34d8596818f008c01f80c7034201ac07285ad0c1219c4018819c81cb046407280310b2604dc2da40e58dda03f4095860a818f150400640c5874603dc0628134814310f4099853f0e1e093c38c80a080470e6401140c587be0902011c3b5004619d2050c3b7070101ce0398151020a03ca039c073010b055c0724073818a03da030c12f0e21008e01181a50cc5008e2d583850b52063c2d5400d8732008c07c8073001a056c0a28147018e05ac216806106ee1d92006c0a100e6008c366879f001a09ac0fd814b00960212063c145028e07dc0ba8181032d02d60758620809710b414980c70d4e012c05a831681ff03ac30c40b9841a15ca050c5b10cea008c366826b0f3e052c075862100461b34135879f02960474139849d02e219fa039c02303da01ca042c0b90bf901ce03985b10cee008c12986cd0f3e09cc135814b093a03ac3118171010a1a0a039c02303da16c401186cd0f3e09cc135814b093a03ac03981710c4101ce07582c30076140427c801d01fe01cc34d80a080e7187c08e80730a0105c618884e281d700bc07586b481ff17cc08e85ea80470e643318023076a06242d94023876a008c0188110804703fc2d485af004605e416183850ab616b41f7843102e216dc27e859681ff063c1da80fe831f143c01b80310406165c34d850b0b2506260d28694830b00d41f840738b6e1414313402b8c5200c42cd400d801a08a411f818b0dfa04b425382f9005601ca0bdc3050c5105e61b28449047a17bc385812d065e0a74393407185860b7c038416d865e1b4410f41698f2e1e6410f4167880a0e0c198845c8207040c0f8414f843e087412683c0827b111435a40d98d4e092434d80d9062a10b2094c3110db5046e132827104b90426297862881af06b410a80d70211043e3b4839f0ec20d5c228879a80b306b402c410987ee07bc365405980b20512080c03f0ad503960ef81ea8127034c007809281c30d440f240df870a0b52068c351052a08aa067c02f04ad03161c9814481431834168865880df00b402b4013852e004c1b480a100de)) (q (ReplayFast.packedGroup 6 0x6401e80430c8618d42b4811506ba027c32e81a30992196a01ec00300360b9c02180190e1e0af401e802b0c8618d4329800107de197a01ec01700a207b400d870f057a000c17380430032005c32186350cae028432f807100620b4c189808d0cb5006e00d8017010601ec01e802b0caa063401f403d8036005c01e801b00321914021863909ae005c2b6809f034619bc1ae85410ce1010e00b8019001a000c00d864505ce014432140198036005c0018041009a006401ec0510ca9006e00d802b0cb1006e00d80190c8d00ae02880168037003404d863a8033010400b808300f607f409080ba802f005c1cc80190079005e00b801b0a52006c0158017016900f600b801b0c6500ae00b801b003218cc015814b0f3d00ae27a80170036169c03086cc8033016400bc02b0c1a006405080d9014e0b8c00b80790052013c230803d0086146a01ec00d0c7617a42c281170bd500663068079007a0064310403d801a00ac31b8021020100ae01580590c7600ac27a801b00770e6402585a68057003431d84f5005600f4000803b05fa0c141ce826704ee00742db403b80ea00ec00e804500e61a7c15e821d046a088c14280570e86198a02bc09b004d00f600c84f48057183403c86190036019c015800d0f3e056403285a2805718ec02c863b0146019c05081ed0bca197c32b82f1060a16a4014814d00e6110437a86b480371834020801b06da07f4015804100f202942f6401b80820ed400d86570036183402b803d00be025c033c0190ca5017e32f805780820ed400180b10732021c04280670416048425f819f02da1084064810700da1c3201ec01b0c1a01e430c860d008201e41b681fd0056177c03c80a5008100ae020805f02de1b9c16e8091023e08e419481dd0639006e306804100f2088401e802b03da015c05480a50036025c26685dc8153015c306803d044200ac0578097808201e4052879f0d9a052c135801b0ee6133425f811d0bf9006e02083390f3e055c02f87070d9a0ee43d0840300f207440fc820b0aa2006c04b80ab015102be015870703da01043cf86cd029609ac07585c880af183401e802b0e0e010403c879f0d9a052c135862f004a04f42e6402b807a00ac02b80190d21015e020805f0082000c026802b060a088403982bd043e0874156825106aa01041da806f050500ae30680790c52183403c803d0c5e00ac085805709e6177a01ec60d0082000c03c803d015e0104058803d018200ec0258526815f02fc314408781ee03d40c38121015d00f6058803d00af183403c80190c5900f630682cf005600f4043402b84a601e402b832501be00ac140862a807b1bd401e40c18082000c05fc1ed0e0e019a05dc79f02ae1ca205ac0190c9502a618a861a814b0e64021800e814700cc00740078c96001c1f3409b800e0dfa04cc007079d025600383ae8127001c1a2408f800e0fa2045c0070dc5021e003848680ff001c2854075800e0dca039c007094901c600384f880d7001c2a74069800e128a02ec00707e50156003813a80a7001c0344051800e03b2027c0070951012e017800e8093001c12b4047800e11da022c007094100f600384988077001c16a4031858600c201bc4610053001c22e4025800e1402010c00701c5007600380ce8033001c218400f8a1e001e00c8021001e008400e809b000e00740d74021838e001a007c04102b6003c09080f2801f0ee405a8028800f007400c8025009e00dc318839902b61694003802f008a18a2003c025009e00dc00e86310032056c00e8007001e1804211844b084a10fc01040298772050c3c384e0804b016400ec023003a014c0008007001e00642198047007a185200ec053000200640b180470cb1003e0128073003a013c0078108803b00ec006801900520a04027801d0c7500ee01b804f00fd00de0128040805300a410f401d803a00dc28b4029809e0064014803b00fe0334020403b80e60d4c00c4029857a013c007800d00521884000829b0c7d00a600682bd009e003c0928109053600a4163801d009e003c0848019005e09b42df4029803a003400c8029005e00dc027800f003217142d085c10096022a00ec05d000d006e0b984ac801f00ec007814b00a203a4233801902c2006c00e85b08037006c2f6403b80a2001c08a802500a9006e0248051000e006c007814b0032057c0b0815504f2035c08d82d7014600ec0cd80590412001a024c04900a2014e00080a480a3009431d4049804a010403f802500e5003e3588145028e072c0288213004a01040ba80d3001e009402080790032001c00d80a50c8e18ec13c80490236045416b82850526028c04a803b0596066c1a0865880a305143588025008200640af8007035a18ec05280490c8e10cc2f680510b61013e0f68018808b1ac403f403b80f2024a012c3b5003301ac01d802500820214090801900b61b940e783110a06146404781be803302640128041007601ac042804500320054029404581320094020803b010a083c1dc80070036056404384b700ea011200cc06b067200ec03580250082021404c8121000e0064131826504d209ac17e879f01ea12fc0a58191009e02a421785db0bc201c42e740a98b3216740388590809f009401d80410162021425f812101ea06443cf814b0132001c02780a90066001c2a986b30036) (q (ReplayFast.packedGroup 5 0x7400380188017002c3128015003e006c32c401f80060024333800d0c7a0004342869b067a184200ac00b0be2011c00486668017002400a86210cb20b3c0018045004a012434f8453092a089c15d807d04b21a6c044800a802b006400f8025007e081400a801b0abd00560018069098a009424a804f08d2011434c8001022a024c07d86f9013205940a58141038a00842f980150c25008624d83010796017200fc0070201005e024804f08d2009424a844f032600dc39e807505860acc380811305fe025404082cd07b2106400b401d803a042c2af401d801a159400085768033008c001400983da002432c80138006003431d8029008a118434c845f003e15c2008c00300520114230869908be002e00885708013000c006863b0142002c004801300a6026c010801d00620064340401d8b6e19cc3a68576803302e433740138006003431d809b00a6008400c866a8013002c001800d0c76026c029805500920084014802d08c2004c00c85070c1e00242b940198cf208342b7400b8006003431d800b0006003431d86750006026c006808f00a601540248025003a00b425582cb002613243128611005617c2009c5e9002215b2005c7070756000c04d8053004d001e0108003801e001c0018040800b061426d86288007001c00184f1000a0e640054003800e000c0ac80050017115c10185e6800f004c1cc80050c9605740038039076a0014325851b0016122c15e821f043a09ac156825f03b600643284039800a00e4325400780b218ec003803b0c2d001e003803c80170014325848905fa0c0432886b1039e055c005403d8b4e193c1618059000a192c31981590d620fbc328400b82d2002a01bc037066900e602784af0c2d001e00280068007000c24940098006002200fc0030dc1005600186a48023000c351400b800602f2002c03900820044005806f000a029405d8121097e003c016806b08fe16cc2db80b30b5d00160018041000a0054249801100161e7c0a586cd04d6010c2fb801f0a6217f402a85d7023a174a00fc0030926010c2fb8005002a007a008c041008602140588011036a00f402d80a50bca007e02980550ba900460208085024202c4037801f07720d7c20080a50bda082c008816f0096152a01ec20f002a00f2025c19f016e037414680768087000c031403d833e0e2a01cc003007a00e4009879f0732052c32486a70dc2169c2f1842f0acd00f613586cc8073004c02a800300721a94301403980061e7c0a586cd04d60e642f185a70c0610bc00485668057010404e401b80061a9a00cc1cf07320e941fe83fe802f00e406140038056005c001801b05ce) (ReplayFast.packedGroup 2 0x6003431d8011000202b40078033005e001407785848003004c32c80030032000400580070c4e026c00b861d0992188a003c0070d36002433180130cb201fc306400780261964003800900fa022c00785d1006a181a003c43b0012198c00180130cb2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13298 : (runProg 5 (evenMask 217) (s13298,get4 s13298 0) p13298).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h25 h41 h50 h51 h55 h57 h66 h69 h74 h85 h89 h98 h105 h114 h117 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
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
  have u16 := (R (R (R (R Z6517 u25 25) u55 55) u89 89) u119 119)
  have u80 := (R (R (R (R Z6518 u25 25) u55 55) u89 89) u119 119)
  have u64 := (R (R (R (R Z6519 u25 25) u55 55) u89 89) u119 119)
  have u128 := (R (R (R (R Z6520 u25 25) u55 55) u89 89) u119 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u41 (R u1 Z1679 1) 41) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s13298 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R u96 Z1606 96),(R Z3157 u117 117),Z7324⟩,⟨(R u10 (R (R Z484 u2 2) u9 9) 10),(R u98 Z1969 98),Z3644,(R (R Z7730 u25 25) u89 89)⟩,⟨Z972,(R u41 Z2312 41),Z4169,Z972⟩,⟨(R u96 Z1232 96),(R Z2680 u114 114),(R (R Z6878 u55 55) u119 119),(R u96 Z1232 96)⟩⟩,⟨⟨(R (R Z165 u2 2) u3 3),Z1765,(R (R Z3262 u119 119) u128 128),(R (R (R (R Z7440 u25 25) u55 55) u89 89) u119 119)⟩,⟨Z599,(R Z2029 u119 119),Z3767,Z599⟩,⟨Z1017,(R u112 Z2376 112),Z4373,Z1017⟩,⟨Z1395,(R Z2892 u128 128),Z6951,Z1395⟩⟩,⟨⟨Z289,Z1850,Z3372,(R (R Z7563 u55 55) u119 119)⟩,⟨(R u10 Z676 10),(R u41 (R u10 Z2143 10) 41),Z3866,(R u10 Z676 10)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u112 Z2431 112),Z4505,(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u96 Z1456 96),(R Z2997 u114 114),Z7013,(R u96 Z1456 96)⟩⟩,⟨⟨(R Z348 u69 69),(R Z1897 u33 33),Z3488,(R (R Z7706 u25 25) u89 89)⟩,⟨(R Z775 u80 80),(R Z2238 u105 105),Z4013,(R Z775 u80 80)⟩,⟨(R u85 Z1131 85),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),Z6742,(R u85 Z1131 85)⟩,⟨(R u96 Z1548 96),Z3086,Z7079,(R u96 Z1548 96)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u96 Z1643 96),(R Z3182 u64 64),(R (R Z7347 u25 25) u89 89)⟩,⟨(R (R Z536 u3 3) u9 9),Z1990,Z3668,(R (R Z7787 u55 55) u119 119)⟩,⟨(R Z984 u81 81),Z2329,Z4197,(R Z984 u81 81)⟩,⟨(R u96 Z1241 96),Z2743,Z6893,(R u96 Z1241 96)⟩⟩,⟨⟨(R Z191 u66 66),Z1798,Z3321,(R (R Z7464 u55 55) u119 119)⟩,⟨(R Z616 u80 80),(R u112 Z2064 112),Z3774,(R Z616 u80 80)⟩,⟨Z1024,(R u112 Z2386 112),Z4405,Z1024⟩,⟨(R Z1408 u89 89),(R (R Z2942 u89 89) u105 105),(R (R Z6983 u25 25) u89 89),(R Z1408 u89 89)⟩⟩,⟨⟨(R Z297 u69 69),(R u98 Z1857 98),Z3384,(R (R Z7601 u55 55) u119 119)⟩,⟨(R (R Z723 u74 74) u80 80),(R (R Z2185 u74 74) u105 105),Z3875,(R (R Z723 u74 74) u80 80)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R u112 Z2436 112),Z4633,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u85 Z1501 85),Z3009,(R (R Z7027 u55 55) u119 119),(R u85 Z1501 85)⟩⟩,⟨⟨Z353,(R (R (R Z1923 u69 69) u97 97) u117 117),Z3496,(R (R Z7711 u25 25) u89 89)⟩,⟨(R (R Z906 u2 2) u50 50),(R u48 Z2248 48),Z4037,(R (R Z906 u2 2) u50 50)⟩,⟨(R u85 Z1175 85),(R u113 Z2615 113),(R (R Z6830 u25 25) u89 89),(R u85 Z1175 85)⟩,⟨(R u96 Z1559 96),(R Z3103 u128 128),(R (R Z7122 u25 25) u89 89),(R u96 Z1559 96)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u96 Z1649 96),(R Z3207 u128 128),(R (R Z7351 u25 25) u89 89)⟩,⟨Z550,Z2014,Z3701,(R (R Z7814 u55 55) u119 119)⟩,⟨Z989,Z2341,Z4221,Z989⟩,⟨Z1307,(R (R Z2781 u114 114) u117 117),Z6917,Z1307⟩⟩,⟨⟨(R u1 Z201 1),(R Z1815 u97 97),Z3326,Z7493⟩,⟨Z654,(R u112 Z2071 112),Z3842,Z654⟩,⟨Z1030,Z2401,Z4421,Z1030⟩,⟨(R u32 Z1430 32),(R (R Z2971 u50 50) u57 57),(R (R (R (R Z6988 u25 25) u55 55) u89 89) u119 119),(R u32 Z1430 32)⟩⟩,⟨⟨Z309,Z1869,Z3420,(R (R Z7629 u55 55) u119 119)⟩,⟨(R Z748 u16 16),(R u41 Z2204 41),Z3973,(R Z748 u16 16)⟩,⟨(R u85 Z1122 85),(R u112 Z2473 112),Z4693,(R u85 Z1122 85)⟩,⟨(R Z1515 u89 89),Z3048,(R (R Z7057 u25 25) u89 89),(R Z1515 u89 89)⟩⟩,⟨⟨(R Z400 u80 80),Z1953,Z3505,(R (R Z7721 u25 25) u89 89)⟩,⟨(R (R Z931 u81 81) u114 114),(R u112 Z2273 112),Z4097,(R (R Z931 u81 81) u114 114)⟩,⟨(R u85 Z1188 85),Z2645,(R (R (R (R Z6835 u25 25) u55 55) u89 89) u119 119),(R u85 Z1188 85)⟩,⟨(R u32 Z1579 32),Z3115,(R (R Z7126 u25 25) u89 89),(R u32 Z1579 32)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R Z3234 u64 64),(R (R Z7435 u25 25) u89 89)⟩,⟨Z562,Z2025,Z3756,Z562⟩,⟨Z999,(R Z2347 u105 105),Z4245,Z999⟩,⟨(R Z1359 u74 74),(R (R Z2887 u119 119) u128 128),Z6937,(R Z1359 u74 74)⟩⟩,⟨⟨Z255,(R u98 Z1845 98),Z3339,(R (R Z7516 u25 25) u89 89)⟩,⟨(R Z665 u69 69),(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),Z3855,(R Z665 u69 69)⟩,⟨Z1037,(R u48 Z2411 48),Z4461,Z1037⟩,⟨(R u96 Z1446 96),Z2991,Z7001,(R u96 Z1446 96)⟩⟩,⟨⟨(R Z323 u3 3),Z1886,Z3430,(R (R (R (R Z7701 u25 25) u55 55) u89 89) u119 119)⟩,⟨Z768,Z2224,Z3993,Z768⟩,⟨(R u85 Z1127 85),(R u112 Z2481 112),Z4729,(R u85 Z1127 85)⟩,⟨(R u32 Z1534 32),(R Z3077 u64 64),(R (R Z7071 u25 25) u89 89),(R u32 Z1534 32)⟩⟩,⟨⟨(R u65 Z443 65),Z1958,Z3536,(R (R Z7725 u25 25) u89 89)⟩,⟨Z936,(R u112 Z2281 112),Z4121,Z936⟩,⟨(R u32 Z1210 32),(R Z2675 u114 114),Z6851,(R u32 Z1210 32)⟩,⟨(R u96 Z1601 96),(R Z3152 u117 117),(R (R Z7148 u55 55) u119 119),(R u96 Z1601 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1607 96),Z3158,(R (R Z7328 u55 55) u119 119)⟩,⟨Z512,Z1974,Z3649,(R (R Z7731 u25 25) u89 89)⟩,⟨Z979,(R u41 Z2313 41),Z4173,Z979⟩,⟨(R u96 Z1235 96),(R u49 Z2686 49),Z6885,(R u96 Z1235 96)⟩⟩,⟨⟨(R Z188 u66 66),(R (R (R Z1788 u3 3) u33 33) u51 51),Z3317,(R (R Z7441 u25 25) u89 89)⟩,⟨Z601,(R u48 Z2050 48),Z3769,Z601⟩,⟨Z1018,(R u112 Z2377 112),Z4389,Z1018⟩,⟨Z1403,(R u113 Z2921 113),Z6962,Z1403⟩⟩,⟨⟨Z293,Z1853,Z3375,(R (R Z7579 u25 25) u89 89)⟩,⟨(R Z695 u16 16),(R u41 (R u10 Z2146 10) 41),Z3868,(R Z695 u16 16)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R u112 Z2432 112),Z4537,(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u96 Z1457 96),(R Z2998 u114 114),Z7014,(R u96 Z1457 96)⟩⟩,⟨⟨(R Z349 u69 69),Z1899,Z3489,(R (R (R (R Z7708 u25 25) u55 55) u89 89) u119 119)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z2239 u105 105),Z4017,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1147,(R u113 Z2603 113),(R (R Z6789 u55 55) u119 119),Z1147⟩,⟨(R u96 Z1549 96),Z3092,(R (R Z7103 u55 55) u119 119),(R u96 Z1549 96)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u96 Z1644 96),Z3189,(R (R Z7348 u25 25) u89 89)⟩,⟨(R (R Z538 u3 3) u9 9),Z2004,Z3670,(R (R Z7791 u55 55) u119 119)⟩,⟨(R Z985 u81 81),Z2330,Z4201,(R Z985 u81 81)⟩,⟨(R u96 Z1242 96),Z2748,Z6895,(R u96 Z1242 96)⟩⟩,⟨⟨(R Z193 u66 66),(R Z1812 u97 97),Z3322,(R (R Z7479 u55 55) u119 119)⟩,⟨(R (R Z617 u74 74) u80 80),(R u112 Z2065 112),Z3810,(R (R Z617 u74 74) u80 80)⟩,⟨Z1025,(R u112 Z2387 112),Z4409,Z1025⟩,⟨(R u32 Z1414 32),Z2946,(R (R Z6984 u25 25) u89 89),(R u32 Z1414 32)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u98 Z1858 98),Z3412,(R (R Z7608 u55 55) u119 119)⟩,⟨Z724,Z2189,Z3877,Z724⟩,⟨Z1095,(R u112 Z2437 112),Z4641,Z1095⟩,⟨(R u85 Z1506 85),Z3018,(R (R Z7031 u55 55) u119 119),(R u85 Z1506 85)⟩⟩,⟨⟨Z354,Z1924,Z3498,(R (R Z7718 u25 25) u89 89)⟩,⟨(R (R Z907 u2 2) u50 50),(R u48 Z2249 48),Z4041,(R (R Z907 u2 2) u50 50)⟩,⟨(R u85 Z1177 85),(R u113 Z2616 113),(R (R Z6831 u25 25) u89 89),(R u85 Z1177 85)⟩,⟨(R u96 Z1560 96),(R Z3104 u128 128),(R (R Z7123 u25 25) u89 89),(R u96 Z1560 96)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u96 Z1652 96),(R Z3208 u128 128),(R (R Z7352 u25 25) u89 89)⟩,⟨Z559,Z2016,Z3703,(R (R Z7833 u55 55) u119 119)⟩,⟨Z991,(R Z2343 u105 105),Z4229,Z991⟩,⟨(R u10 Z1327 10),(R (R Z2782 u114 114) u117 117),(R (R Z6921 u25 25) u89 89),(R u10 Z1327 10)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1817 u97 97),Z3327,(R (R Z7497 u55 55) u119 119)⟩,⟨Z656,(R u112 Z2073 112),Z3847,Z656⟩,⟨Z1031,(R u48 Z2407 48),Z4437,Z1031⟩,⟨(R u96 Z1440 96),Z2975,(R (R Z6989 u25 25) u89 89),(R u96 Z1440 96)⟩⟩,⟨⟨Z310,Z1871,Z3424,(R (R Z7697 u25 25) u89 89)⟩,⟨Z761,(R u41 Z2205 41),Z3977,Z761⟩,⟨(R u85 Z1124 85),(R u112 Z2474 112),Z4709,(R u85 Z1124 85)⟩,⟨(R u32 Z1531 32),Z3049,Z7063,(R u32 Z1531 32)⟩⟩,⟨⟨(R Z403 u80 80),(R u98 Z1955 98),Z3506,(R (R Z7722 u25 25) u89 89)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R u112 Z2274 112),Z4105,(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1191,Z2646,(R (R Z6836 u25 25) u89 89),Z1191⟩,⟨(R u32 Z1582 32),(R Z3131 u57 57),(R (R Z7127 u25 25) u89 89),(R u32 Z1582 32)⟩⟩⟩,⟨⟨⟨Z141,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R Z3236 u55 55) u64 64),(R (R Z7436 u25 25) u89 89)⟩,⟨Z563,(R Z2026 u119 119),Z3758,Z563⟩,⟨Z1005,(R u48 Z2351 48),Z4257,Z1005⟩,⟨Z1360,(R (R Z2888 u119 119) u128 128),(R (R Z6942 u55 55) u119 119),Z1360⟩⟩,⟨⟨(R Z268 u2 2),(R u98 Z1846 98),Z3341,(R (R (R (R Z7518 u25 25) u55 55) u89 89) u119 119)⟩,⟨(R Z668 u69 69),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),Z3859,(R Z668 u69 69)⟩,⟨Z1040,(R u112 Z2428 112),Z4481,Z1040⟩,⟨(R u96 Z1450 96),(R Z2993 u114 114),Z7004,(R u96 Z1450 96)⟩⟩,⟨⟨Z336,(R Z1893 u33 33),Z3452,(R (R Z7702 u25 25) u89 89)⟩,⟨Z770,Z2232,Z3997,Z770⟩,⟨(R u85 Z1128 85),(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R Z6720 u25 25) u89 89),(R u85 Z1128 85)⟩,⟨(R u32 Z1535 32),Z3080,Z7073,(R u32 Z1535 32)⟩⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z1959,Z3613,(R (R (R (R Z7727 u25 25) u55 55) u89 89) u119 119)⟩,⟨(R (R Z959 u3 3) u51 51),(R u112 Z2285 112),Z4133,(R (R Z959 u3 3) u51 51)⟩,⟨(R u32 Z1212 32),(R Z2676 u114 114),Z6853,(R u32 Z1212 32)⟩,⟨(R u96 Z1602 96),(R Z3153 u117 117),(R (R Z7159 u55 55) u119 119),(R u96 Z1602 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R u96 Z1608 96),Z3163,(R (R Z7344 u25 25) u89 89)⟩,⟨Z518,Z1977,Z3651,(R (R Z7732 u25 25) u89 89)⟩,⟨Z980,(R u41 Z2314 41),Z4181,Z980⟩,⟨(R u96 Z1236 96),(R u49 Z2687 49),(R (R Z6890 u25 25) u89 89),(R u96 Z1236 96)⟩⟩,⟨⟨(R Z189 u66 66),(R (R (R Z1789 u3 3) u33 33) u51 51),Z3319,(R (R Z7442 u25 25) u89 89)⟩,⟨Z611,(R u112 Z2058 112),Z3771,Z611⟩,⟨Z1019,(R u112 Z2378 112),Z4397,Z1019⟩,⟨Z1404,(R u113 Z2924 113),Z6963,Z1404⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z1854,Z3378,(R (R Z7582 u25 25) u89 89)⟩,⟨(R (R Z720 u74 74) u80 80),(R u98 Z2176 98),Z3869,(R (R Z720 u74 74) u80 80)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R u112 Z2433 112),Z4565,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1466,Z3005,Z7015,Z1466⟩⟩,⟨⟨(R Z350 u69 69),(R (R (R Z1920 u69 69) u97 97) u117 117),Z3493,(R (R Z7709 u25 25) u89 89)⟩,⟨(R u49 (R u1 Z846 1) 49),Z2240,Z4025,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1148,(R u113 Z2604 113),(R (R Z6795 u25 25) u89 89),Z1148⟩,⟨(R u96 Z1556 96),(R Z3100 u128 128),(R (R Z7119 u25 25) u89 89),(R u96 Z1556 96)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u96 Z1645 96),Z3190,(R (R (R (R Z7349 u25 25) u55 55) u89 89) u119 119)⟩,⟨Z539,Z2007,Z3697,(R (R Z7804 u55 55) u119 119)⟩,⟨(R Z986 u81 81),Z2335,Z4205,(R Z986 u81 81)⟩,⟨(R u96 Z1244 96),(R Z2759 u50 50),(R (R Z6897 u55 55) u119 119),(R u96 Z1244 96)⟩⟩,⟨⟨(R u1 Z195 1),(R Z1813 u97 97),Z3323,(R (R Z7484 u55 55) u119 119)⟩,⟨Z618,(R u112 Z2067 112),Z3823,Z618⟩,⟨Z1027,(R u112 Z2388 112),Z4413,Z1027⟩,⟨(R u32 Z1420 32),Z2959,(R (R Z6986 u25 25) u89 89),(R u32 Z1420 32)⟩⟩,⟨⟨Z300,(R u98 Z1859 98),Z3417,(R (R Z7623 u55 55) u119 119)⟩,⟨Z735,(R u41 Z2191 41),Z3880,Z735⟩,⟨Z1114,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z4645,Z1114⟩,⟨(R u85 Z1507 85),(R (R Z3025 u51 51) u57 57),(R (R Z7033 u55 55) u119 119),(R u85 Z1507 85)⟩⟩,⟨⟨Z380,Z1934,Z3500,(R (R (R (R Z7719 u25 25) u55 55) u89 89) u119 119)⟩,⟨(R (R Z908 u2 2) u50 50),(R u48 Z2260 48),Z4065,(R (R Z908 u2 2) u50 50)⟩,⟨(R u85 Z1185 85),(R u113 Z2617 113),(R (R Z6833 u25 25) u89 89),(R u85 Z1185 85)⟩,⟨Z1572,Z3105,(R (R (R (R Z7124 u25 25) u55 55) u89 89) u119 119),Z1572⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z3210 u128 128),(R (R Z7366 u55 55) u119 119)⟩,⟨Z560,Z2018,Z3704,(R (R Z7843 u55 55) u119 119)⟩,⟨Z992,(R Z2344 u105 105),Z4237,Z992⟩,⟨Z1348,(R (R Z2783 u114 114) u117 117),Z6930,Z1348⟩⟩,⟨⟨(R u1 Z207 1),Z1818,Z3328,(R (R Z7513 u25 25) u89 89)⟩,⟨Z657,(R u112 Z2074 112),Z3848,Z657⟩,⟨Z1035,(R u48 Z2408 48),Z4453,Z1035⟩,⟨(R u96 Z1444 96),Z2978,(R (R Z6990 u25 25) u89 89),(R u96 Z1444 96)⟩⟩,⟨⟨Z314,Z1879,Z3427,(R (R Z7699 u25 25) u89 89)⟩,⟨Z766,Z2209,Z3981,Z766⟩,⟨(R u85 Z1125 85),(R u112 Z2477 112),Z4713,(R u85 Z1125 85)⟩,⟨(R u32 Z1532 32),Z3050,Z7066,(R u32 Z1532 32)⟩⟩,⟨⟨(R Z404 u80 80),(R u98 Z1956 98),Z3510,(R (R (R (R Z7723 u25 25) u55 55) u89 89) u119 119)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R u112 Z2279 112),Z4109,(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R Z1199 u119 119),Z2659,(R (R Z6837 u25 25) u89 89),(R Z1199 u119 119)⟩,⟨(R u96 Z1599 96),Z3137,Z7139,(R u96 Z1599 96)⟩⟩⟩,⟨⟨⟨Z158,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R Z3260 u128 128),(R (R Z7438 u25 25) u89 89)⟩,⟨Z564,(R Z2027 u119 119),Z3764,Z564⟩,⟨Z1010,(R u48 Z2364 48),Z4297,Z1010⟩,⟨Z1380,(R (R Z2890 u119 119) u128 128),Z6943,Z1380⟩⟩,⟨⟨(R Z270 u2 2),(R u98 Z1847 98),Z3351,(R (R Z7520 u25 25) u89 89)⟩,⟨(R Z669 u69 69),Z2136,Z3860,(R Z669 u69 69)⟩,⟨Z1041,(R u112 Z2429 112),Z4497,Z1041⟩,⟨(R u96 Z1451 96),(R Z2994 u114 114),Z7006,(R u96 Z1451 96)⟩⟩,⟨⟨Z346,(R Z1894 u33 33),Z3460,(R (R Z7703 u25 25) u89 89)⟩,⟨(R Z773 u80 80),Z2233,Z4001,(R Z773 u80 80)⟩,⟨(R u85 Z1129 85),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R Z6727 u55 55) u119 119),(R u85 Z1129 85)⟩,⟨(R u96 Z1546 96),Z3081,Z7077,(R u96 Z1546 96)⟩⟩,⟨⟨(R u10 Z471 10),Z1960,Z3614,(R (R (R (R Z7728 u25 25) u55 55) u89 89) u119 119)⟩,⟨(R (R Z960 u3 3) u51 51),Z2295,Z4149,(R (R Z960 u3 3) u51 51)⟩,⟨(R u32 Z1221 32),(R Z2677 u114 114),(R (R Z6859 u55 55) u119 119),(R u32 Z1221 32)⟩,⟨(R u96 Z1603 96),(R Z3155 u117 117),(R (R Z7167 u55 55) u119 119),(R u96 Z1603 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R u32 (R Z1642 u16 16) 32) u64 64),(R Z3181 u64 64),(R (R Z7345 u25 25) u89 89)⟩,⟨Z531,Z1978,Z3665,(R (R Z7772 u55 55) u119 119)⟩,⟨(R Z983 u81 81),Z2315,Z4189,(R Z983 u81 81)⟩,⟨(R u96 Z1238 96),(R u49 Z2698 49),Z6892,(R u96 Z1238 96)⟩⟩,⟨⟨(R Z190 u66 66),(R (R (R Z1791 u3 3) u33 33) u51 51),Z3320,(R (R Z7443 u25 25) u89 89)⟩,⟨(R (R Z614 u74 74) u80 80),(R u112 Z2061 112),Z3773,(R (R Z614 u74 74) u80 80)⟩,⟨Z1023,(R u112 Z2385 112),Z4401,Z1023⟩,⟨Z1406,(R u113 Z2930 113),(R (R Z6967 u55 55) u119 119),Z1406⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u98 Z1856 98),Z3380,(R (R (R (R Z7584 u25 25) u55 55) u89 89) u119 119)⟩,⟨(R Z721 u80 80),(R u98 Z2179 98),Z3874,(R Z721 u80 80)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R u112 Z2435 112),Z4625,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u85 Z1500 85),Z3006,(R (R Z7023 u55 55) u119 119),(R u85 Z1500 85)⟩⟩,⟨⟨(R Z352 u69 69),(R (R (R Z1922 u69 69) u97 97) u117 117),Z3495,(R (R Z7710 u25 25) u89 89)⟩,⟨Z883,(R u48 Z2247 48),Z4033,Z883⟩,⟨(R (R Z1170 u21 21) u55 55),(R u113 Z2605 113),(R (R Z6814 u55 55) u119 119),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u96 Z1558 96),(R Z3101 u128 128),(R (R Z7120 u25 25) u89 89),(R u96 Z1558 96)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u96 Z1648 96),(R Z3206 u128 128),(R (R Z7350 u25 25) u89 89)⟩,⟨Z541,Z2010,Z3699,(R (R Z7808 u55 55) u119 119)⟩,⟨(R Z988 u81 81),Z2336,Z4213,(R Z988 u81 81)⟩,⟨(R u96 Z1245 96),Z2780,Z6898,(R u96 Z1245 96)⟩⟩,⟨⟨(R u1 Z199 1),(R Z1814 u97 97),Z3325,(R (R Z7485 u55 55) u119 119)⟩,⟨Z633,(R u112 Z2070 112),Z3830,Z633⟩,⟨Z1029,(R u112 Z2389 112),Z4417,Z1029⟩,⟨(R u32 Z1425 32),(R (R Z2970 u50 50) u57 57),(R (R Z6987 u25 25) u89 89),(R u32 Z1425 32)⟩⟩,⟨⟨Z308,(R u98 Z1860 98),Z3418,(R (R Z7627 u55 55) u119 119)⟩,⟨(R Z747 u16 16),(R u41 Z2203 41),Z3881,(R Z747 u16 16)⟩,⟨(R Z1119 u21 21),(R u112 Z2472 112),Z4685,(R Z1119 u21 21)⟩,⟨(R u85 Z1512 85),Z3047,Z7053,(R u85 Z1512 85)⟩⟩,⟨⟨Z386,(R u98 Z1951 98),Z3503,(R (R Z7720 u25 25) u89 89)⟩,⟨Z920,(R u112 Z2269 112),Z4069,Z920⟩,⟨(R u85 Z1186 85),(R Z2626 u119 119),(R (R Z6834 u25 25) u89 89),(R u85 Z1186 85)⟩,⟨(R u32 Z1577 32),Z3108,(R (R Z7125 u25 25) u89 89),(R u32 Z1577 32)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z1749 98),Z3211,(R (R Z7419 u55 55) u119 119)⟩,⟨Z561,Z2021,Z3706,(R (R Z7845 u55 55) u119 119)⟩,⟨Z993,(R Z2346 u105 105),Z4241,Z993⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R Z2785 u114 114) u117 117),(R (R Z6935 u25 25) u89 89),(R (R Z1356 u74 74) u89 89)⟩⟩,⟨⟨(R u1 Z212 1),Z1828,Z3333,(R (R Z7514 u25 25) u89 89)⟩,⟨Z660,(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),Z3854,Z660⟩,⟨Z1036,(R u48 Z2409 48),Z4457,Z1036⟩,⟨(R u96 Z1445 96),Z2988,(R (R Z6991 u25 25) u89 89),(R u96 Z1445 96)⟩⟩,⟨⟨Z320,Z1881,Z3428,(R (R Z7700 u25 25) u89 89)⟩,⟨Z767,Z2223,Z3985,Z767⟩,⟨(R u85 Z1126 85),(R u112 Z2478 112),Z4717,(R u85 Z1126 85)⟩,⟨(R u32 Z1533 32),(R Z3075 u64 64),Z7067,(R u32 Z1533 32)⟩⟩,⟨⟨(R Z405 u80 80),(R u98 Z1957 98),Z3531,(R (R Z7724 u25 25) u89 89)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R u112 Z2280 112),Z4113,(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1209 32),Z2673,(R (R Z6838 u25 25) u89 89),(R u32 Z1209 32)⟩,⟨(R u96 Z1600 96),Z3141,(R (R Z7141 u55 55) u119 119),(R u96 Z1600 96)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R Z3261 u119 119) u128 128),(R (R Z7439 u25 25) u89 89)⟩,⟨(R u10 Z567 10),(R Z2028 u119 119),Z3765,(R u10 Z567 10)⟩,⟨Z1016,(R u112 Z2375 112),Z4369,Z1016⟩,⟨Z1394,(R (R Z2891 u119 119) u128 128),(R (R Z6948 u25 25) u89 89),Z1394⟩⟩,⟨⟨(R Z272 u2 2),(R u98 Z1848 98),Z3352,(R (R Z7542 u55 55) u119 119)⟩,⟨(R Z670 u69 69),(R u41 (R u10 Z2140 10) 41),Z3861,(R Z670 u69 69)⟩,⟨(R u85 Z1070 85),(R u112 Z2430 112),Z4501,(R u85 Z1070 85)⟩,⟨(R u96 Z1452 96),(R Z2996 u114 114),(R (R Z7012 u55 55) u119 119),(R u96 Z1452 96)⟩⟩,⟨⟨(R Z347 u69 69),(R Z1896 u33 33),Z3467,(R (R Z7704 u25 25) u89 89)⟩,⟨(R Z774 u80 80),(R Z2237 u105 105),Z4009,(R Z774 u80 80)⟩,⟨(R u85 Z1130 85),(R u113 Z2512 113),(R (R Z6737 u25 25) u89 89),(R u85 Z1130 85)⟩,⟨(R u96 Z1547 96),Z3082,(R (R Z7078 u55 55) u119 119),(R u96 Z1547 96)⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),(R u98 Z1962 98),Z3616,(R (R (R (R Z7729 u25 25) u55 55) u89 89) u119 119)⟩,⟨(R (R Z962 u3 3) u51 51),(R u41 Z2301 41),Z4157,(R (R Z962 u3 3) u51 51)⟩,⟨(R u96 Z1229 96),(R Z2678 u114 114),(R (R Z6874 u55 55) u119 119),(R u96 Z1229 96)⟩,⟨(R u96 Z1604 96),(R Z3156 u117 117),(R (R Z7168 u55 55) u119 119),(R u96 Z1604 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13298 ok13298)
