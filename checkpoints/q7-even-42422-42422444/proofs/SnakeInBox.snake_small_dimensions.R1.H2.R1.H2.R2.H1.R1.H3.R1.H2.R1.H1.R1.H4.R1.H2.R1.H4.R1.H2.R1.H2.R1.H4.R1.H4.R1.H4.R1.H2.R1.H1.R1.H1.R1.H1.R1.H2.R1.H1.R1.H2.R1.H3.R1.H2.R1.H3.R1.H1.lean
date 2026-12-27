import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s29907 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3441009) (lf 286731) (lf 286731)) (node (lf 92919941079177) (lf 7379508364282998194206) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436416017) (lf 1044923633766301710) (lf 5436416017) (lf 5436416017)) (node (lf 139104933028053) (lf 1044943972181000212) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 112711552835717) (lf 1143997876692082712) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339638579237) (lf 9150666016837537234984) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777753) (lf 141303619682354) (lf 1777753) (lf 1777753)) (node (lf 13946297033705294348346) (lf 14093533234) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 12282224787) (lf 1144030862041055299) (lf 12282224787) (lf 12282224787)) (node (lf 4094124061) (lf 7896134305132256542774) (lf 4094124061) (lf 4094124061)) (node (lf 8523603999) (lf 7305649318299359805448) (lf 8523603999) (lf 8523603999)) (lf 3293449)) (node (node (lf 52231030431771) (lf 7379409283991684235292) (lf 52231030431771) (lf 52231030431771)) (node (lf 47834058006599) (lf 9150666042126304673878) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835915945) (lf 693632409685622798) (lf 136904835915945) (lf 136904835915945)) (lf 3440961))) (node (node (node (lf 11208351879) (lf 3449251) (lf 11208351879) (lf 11208351879)) (node (lf 8560118009301034107016) (lf 8043681222930297585694) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1522266157846519874) (lf 141302814277652) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1684412239320891446) (lf 91269800181786) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 96216999387271) (lf 927828389891956766) (lf 96216999387271) (lf 96216999387271)) (node (lf 31339772796967) (lf 9150404811357684154414) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564368537) (lf 17248993398) (lf 14564368537) (lf 14564368537)) (node (lf 114852675792889672658288700) (lf 135253218738246) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12416393353) (lf 6862891436130552741904) (lf 12416393353) (lf 12416393353)) (node (lf 16980091053) (lf 8043699252721969889338) (lf 16980091053) (lf 16980091053)) (node (lf 1056857) (lf 9224263824355973709832) (lf 1056857) (lf 1056857)) (lf 3375385)) (node (node (lf 1319071) (lf 9297933718055750565916) (lf 1319071) (lf 1319071)) (node (lf 1035945575865442438) (lf 1157502079175065608) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16175112365) (lf 9224119712466432475150) (lf 16175112365) (lf 16175112365)) (lf 3391821))) (node (node (node (lf 110511187370117) (lf 3473789) (lf 110511187370117) (lf 110511187370117)) (node (lf 1433647) (lf 7379481348182792060968) (lf 1433647) (lf 1433647)) (node (lf 12544308438262711230546) (lf 1157559254988521498) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9372063017957968363702) (lf 91270471270436) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 26939175854093) (lf 918829986596020270) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825655833) (lf 9150548926545760272430) (lf 3825655833) (lf 3825655833)) (node (lf 138003676356819) (lf 1157562558757945448) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445881521099733975230) (lf 9003056058540317540434) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10404369013426501156891) (lf 9371783738148436525072) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12819292335) (lf 9372080998813587701818) (lf 12819292335) (lf 12819292335)) (node (lf 1712289) (lf 1044912086343385100) (lf 1712289) (lf 1712289)) (lf 3490079)) (node (node (lf 99517145063557) (lf 7600896313666168111132) (lf 99517145063557) (lf 99517145063557)) (node (lf 14698537165) (lf 1157560353292206088) (lf 14698537165) (lf 14698537165)) (node (lf 8523751503) (lf 8560235084195285319694) (lf 8523751503) (lf 8523751503)) (lf 3424599))) (node (node (node (lf 15944059559947) (lf 819734301515366416) (lf 15944059559947) (lf 15944059559947)) (node (lf 7583703057) (lf 8855274917277769089064) (lf 7583703057) (lf 7583703057)) (node (lf 119311441748167) (lf 91270270042150) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302812229816) (lf 9002902910864219226148) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1269907) (lf 900822184887869498) (lf 1269907) (lf 1269907)) (node (lf 16711622825) (lf 9371873829932193398836) (lf 16711622825) (lf 16711622825)) (node (lf 6241755165) (lf 9076437670186895654920) (lf 6241755165) (lf 6241755165)) (lf 3227907)) (node (node (lf 1286173) (lf 6641584554839210524696) (lf 1286173) (lf 1286173)) (node (lf 1564833) (lf 9372062994310682837068) (lf 1564833) (lf 1564833)) (node (lf 15638257831) (lf 1098955282677383180) (lf 15638257831) (lf 15638257831)) (lf 3522857)) (node (node (lf 127005875364007) (lf 9371927859933582409756) (lf 127005875364007) (lf 127005875364007)) (node (lf 6375989263) (lf 1125988426924900364) (lf 6375989263) (lf 6375989263)) (node (lf 16577896691) (lf 11140382740) (lf 16577896691) (lf 16577896691)) (lf 3228003)))) (node (node (node (node (lf 1204357) (lf 3539313) (lf 1204357) (lf 1204357)) (node (lf 128105521160359) (lf 8043600158137004769310) (lf 128105521160359) (lf 128105521160359)) (node (lf 16174948559) (lf 1157562552718147598) (lf 16174948559) (lf 16174948559)) (node (lf 9298276040563618513076) (lf 1044950569250865172) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 918828892453732493) (lf 837755297094647836) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 64324987412501) (lf 9372080988917983051816) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973385289) (lf 13288874054) (lf 5973385289) (lf 5973385289)) (node (lf 139105067032763) (lf 16778215474) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 14429905031) (lf 1135024762163740739) (lf 14429905031) (lf 14429905031)) (node (lf 8389107765) (lf 9371900852629469298742) (lf 8389107765) (lf 8389107765)) (node (lf 14967070879) (lf 9224119709167897591816) (lf 14967070879) (lf 14967070879)) (lf 3162383)) (node (node (lf 86441664369572614550798350) (lf 7895918118056491204636) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1468220762757849154) (lf 9150666044325327929434) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 136905372803273) (lf 945833992576466958) (lf 136905372803273) (lf 136905372803273)) (lf 3547567))) (node (node (node (lf 13356032135) (lf 3162491) (lf 13356032135) (lf 13356032135)) (node (lf 1523884) (lf 8855364983772758523934) (lf 1523884) (lf 1523884)) (node (lf 120410819158163) (lf 137449758998548) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905775538359) (lf 891797393312727066) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 113811198713999) (lf 783718698635870248) (lf 113811198713999) (lf 113811198713999)) (node (lf 11437260579666835947558) (lf 7600959373956556062766) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 1794139) (lf 1157552660871446598) (lf 1794139) (lf 1794139)) (node (lf 139105067245789) (lf 135254024044626) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 972878685320454280) (lf 7379409277394614468624) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228341807) (lf 8043735281518988918842) (lf 4228341807) (lf 4228341807)) (node (lf 1827033) (lf 9224470989938833129480) (lf 1827033) (lf 1827033)) (lf 3490073)) (node (node (lf 303139) (lf 6715425576528734748700) (lf 303139) (lf 303139)) (node (lf 99135754527527676485877768) (lf 141296371138568) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16980418765) (lf 1044913185855258638) (lf 16980418765) (lf 16980418765)) (lf 3440975))) (node (node (node (lf 110512261177481) (lf 3383707) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702671) (lf 9150368779262130241576) (lf 11879702671) (lf 11879702671)) (node (lf 1098999269854716114) (lf 90170758414372) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9372058511608756486326) (lf 9224119724561060380708) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 44533509398537) (lf 981880382318731310) (lf 44533509398537) (lf 44533509398537)) (node (lf 8120639541) (lf 9298140893534214635566) (lf 8120639541) (lf 8120639541)) (node (lf 14698569883) (lf 1126035157578367094) (lf 14698569883) (lf 14698569883)) (lf 1056895)) (node (node (lf 102814874558611) (lf 7896134284241535614992) (lf 102814874558611) (lf 102814874558611)) (node (lf 17114325167) (lf 9298086864632337252424) (lf 17114325167) (lf 17114325167)) (node (lf 1892581) (lf 693631311784656908) (lf 1892581) (lf 1892581)) (lf 3260709)) (node (node (lf 1026919682362613892) (lf 9150422815860589019164) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1786062) (lf 88520081440780) (lf 1786062) (lf 1786062)) (node (lf 8523702319) (lf 84665750994964) (lf 8523702319) (lf 8523702319)) (lf 3490139))) (node (node (node (lf 42333143965709) (lf 918813493921603600) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686383) (lf 7896107275837910876200) (lf 16174686383) (lf 16174686383)) (node (lf 14564384967) (lf 1157533967026012198) (lf 14564384967) (lf 14564384967)) (node (lf 69827377979499) (lf 9076743930354720194596) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 46731190542357) (lf 981886979388497978) (lf 46731190542357) (lf 46731190542357)) (node (lf 67624059232307) (lf 9150548929844295155764) (lf 67624059232307) (lf 67624059232307)) (node (lf 16980353243) (lf 9126969352) (lf 16980353243) (lf 16980353243)) (lf 3293443)) (node (node (lf 33537051025421) (lf 9371765728147973521432) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548449) (lf 9298122896727891165262) (lf 1548449) (lf 1548449)) (node (lf 1108013067185733798) (lf 115458116829196) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3506477)) (node (node (lf 1035923583082487942) (lf 6420223629252828135454) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14966972615) (lf 725164211931660302) (lf 14966972615) (lf 14966972615)) (node (lf 16577880275) (lf 108856349179924) (lf 16577880275) (lf 16577880275)) (lf 3178857)))) (node (node (node (node (lf 11074084997) (lf 3211639) (lf 11074084997) (lf 11074084997)) (node (lf 101716168319113) (lf 7822257243650597011486) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027432081) (lf 91270269943828) (lf 14027432081) (lf 14027432081)) (node (lf 9298276040562678857908) (lf 1108013059601661972) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 43431850270731) (lf 927827290380328988) (lf 43431850270731) (lf 43431850270731)) (node (lf 134702859460773) (lf 9372080991117006307372) (lf 134702859460773) (lf 134702859460773)) (node (lf 5973286937) (lf 14094180434) (lf 5973286937) (lf 5973286937)) (node (lf 1144052860663513274) (lf 1126008766681628722) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 963870386017157254) (lf 1117024657037197379) (lf 963870386017157254) (lf 963870386017157254)) (node (lf 12685107381) (lf 9150666024534118629430) (lf 12685107381) (lf 12685107381)) (node (lf 17114587343) (lf 1125974681821003784) (lf 17114587343) (lf 17114587343)) (lf 3375377)) (node (node (lf 12819095695) (lf 9297870667660967264284) (lf 12819095695) (lf 12819095695)) (node (lf 127008023060679) (lf 9298276037806919712880) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150666052579048063176) (lf 693632411296284686) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3260743))) (node (node (node (lf 40134926016521) (lf 3244411) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879686309) (lf 8043744273325080887326) (lf 11879686309) (lf 11879686309)) (node (lf 133605361344659) (lf 1157516374034399258) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905775440055) (lf 127553684439066) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 113811198828687) (lf 963862685005930536) (lf 113811198828687) (lf 113811198828687)) (node (lf 16577405111) (lf 8855364992568851546158) (lf 16577405111) (lf 16577405111)) (node (lf 12765696389844770185298) (lf 1157562556476244038) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 9445872513900345000124) (lf 137454523727976) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 50029859676187) (lf 7822176171160722800656) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341879) (lf 9371909862027747311674) (lf 8523341879) (lf 8523341879)) (node (lf 1810649) (lf 78074720927756) (lf 1810649) (lf 1810649)) (lf 3277083)) (node (node (lf 29140078370853) (lf 9371756723147742019612) (lf 29140078370853) (lf 29140078370853)) (node (lf 128106595147913) (lf 141296371384328) (lf 128106595147913) (lf 128106595147913)) (node (lf 138554573095116) (lf 108861181181966) (lf 138554573095116) (lf 138554573095116)) (lf 3277139))) (node (node (node (lf 7379454313395251101828) (lf 684626312694005776) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 855780697969049742) (lf 7822230227550390878248) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 134155184283858) (lf 1157533966891794468) (lf 134155184283858) (lf 134155184283858)) (node (lf 113643749955258445145505848) (lf 108862657576996) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 79724190736521) (lf 837768491234181172) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639157) (lf 9372062977818008420398) (lf 12416639157) (lf 12416639157)) (node (lf 6241869909) (lf 76974940848136) (lf 6241869909) (lf 6241869909)) (lf 2105599)) (node (node (lf 120407194820755) (lf 9372080975723843518480) (lf 120407194820755) (lf 120407194820755)) (node (lf 516145) (lf 9371909869724328706120) (lf 516145) (lf 516145)) (node (lf 1908965) (lf 7305649320498383061004) (lf 1908965) (lf 1908965)) (lf 3211559)) (node (node (lf 1324083581899038754) (lf 8043699236229295472668) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1712333) (lf 88520081686540) (lf 1712333) (lf 1712333)) (node (lf 1648379043382935598) (lf 1044919782924828692) (lf 1648379043382935598) (lf 1648379043382935598)) (lf 3408225))) (node (node (node (lf 9887797121271134789642) (lf 963849490866397200) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 16174686377) (lf 8855364989270316662824) (lf 16174686377) (lf 16174686377)) (node (lf 14967038163) (lf 1157560355305472038) (lf 14967038163) (lf 14967038163)) (node (lf 68727732002875) (lf 115459861659686) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1243039680132513813) (lf 1117002666804314147) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12685107355) (lf 9372026952319524274228) (lf 12685107355) (lf 12685107355)) (node (lf 14832738461) (lf 1098953083653881864) (lf 14832738461) (lf 14832738461)) (lf 3416479)) (node (node (lf 846764701413228684) (lf 9372026936926361485336) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 2105529) (lf 9372026966613175435342) (lf 2105529) (lf 2105529)) (node (lf 62129453998121) (lf 137448349712396) (lf 62129453998121) (lf 62129453998121)) (lf 3277107)) (node (node (lf 22542605918217) (lf 6862963501421172195358) (lf 22542605918217) (lf 22542605918217)) (node (lf 999913480378695822) (lf 1157516373229092878) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 68727597867093) (lf 137447141163028) (lf 68727597867093) (lf 68727597867093)) (lf 3211631)))) (node (node (node (node (lf 1122439) (lf 3342711) (lf 1122439) (lf 1122439)) (node (lf 8560118009301034123428) (lf 9150422816960100646942) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1728595) (lf 1318932) (lf 1728595) (lf 1728595)) (node (lf 66528440148023) (lf 6125057707475405668378) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 43433863667727) (lf 1116978477548462108) (lf 43433863667727) (lf 43433863667727)) (node (lf 134152768102564) (lf 9371756733043346669614) (lf 134152768102564) (lf 134152768102564)) (node (lf 16711885015) (lf 17248878696) (lf 16711885015) (lf 16711885015)) (node (lf 2072701) (lf 1099005860212703282) (lf 2072701) (lf 2072701))) (node (node (lf 10330428900450345582600) (lf 7379382255796850196496) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12685058221) (lf 9372080996614564446262) (lf 12685058221) (lf 12685058221)) (node (lf 778329) (lf 134149546344456) (lf 778329) (lf 778329)) (lf 3522833)) (node (node (lf 270367) (lf 7379454319987958022172) (lf 270367) (lf 270367)) (node (lf 1035945575865450695) (lf 88519813898248) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 9150666052579047833768) (lf 90169483231246) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3424585))) (node (node (node (lf 110512261111943) (lf 3375485) (lf 110512261111943) (lf 110512261111943)) (node (lf 1417381) (lf 9371927861033094037534) (lf 1417381) (lf 1417381)) (node (lf 1089990970819895442) (lf 1157533966220705818) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 140204310323415) (lf 8560235090792355086362) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 927837191354318991) (lf 963864884029186092) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16577388711) (lf 9150539919346505515054) (lf 16577388711) (lf 16577388711)) (node (lf 138003542139091) (lf 1157560358258262098) (lf 138003542139091) (lf 138003542139091)) (node (lf 8523800671) (lf 8560235114981610897478) (lf 8523800671) (lf 8523800671))) (node (node (lf 32437673615371) (lf 8855220860888101011472) (lf 32437673615371) (lf 32437673615371)) (node (lf 12819325111) (lf 9371927876426256826426) (lf 12819325111) (lf 12819325111)) (node (lf 1777873) (lf 693631310173995020) (lf 1777873) (lf 1777873)) (lf 3473693)) (node (node (lf 1315079681447600162) (lf 8855256896282189807644) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1044949476249747592) (lf 1157552656710696968) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 138553767592108) (lf 135249460641806) (lf 138553767592108) (lf 138553767592108)) (lf 3424597))) (node (node (node (lf 1006739467) (lf 756683904920084496) (lf 1006739467) (lf 1006739467)) (node (lf 3288703017) (lf 9371765736944066543656) (lf 3288703017) (lf 3288703017)) (node (lf 65426781003847) (lf 1157559255659610148) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775554745) (lf 135250937036836) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 7674566190327676371080) (lf 1116991671687995444) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416622761) (lf 7822257255745224917044) (lf 12416622761) (lf 12416622761)) (node (lf 6241820749) (lf 639585917232857096) (lf 6241820749) (lf 6241820749)) (lf 3162371)) (node (node (lf 981871590655615122) (lf 8043483061248158040088) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1056825) (lf 9372062992111659581512) (lf 1056825) (lf 1056825)) (node (lf 1876133) (lf 9395650572) (lf 1876133) (lf 1876133)) (lf 3326247)) (node (node (lf 96218610196615) (lf 9298122869240100470812) (lf 96218610196615) (lf 96218610196615)) (node (lf 1679501) (lf 1157552656979132428) (lf 1679501) (lf 1679501)) (node (lf 7584161873) (lf 747687700647411732) (lf 7584161873) (lf 7584161873)) (lf 3514795))) (node (node (node (lf 112710479126669) (lf 1134986279256612880) (lf 112710479126669) (lf 112710479126669)) (node (lf 1378131176279400482) (lf 8855401018067335692328) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 135804653068487) (lf 141300532297778) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827243499579) (lf 137450094542886) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 12282224793) (lf 927853678659469347) (lf 12282224793) (lf 12282224793)) (node (lf 16845856923) (lf 9297996782744185028662) (lf 16845856923) (lf 16845856923)) (node (lf 6376087583) (lf 7748326140072920563720) (lf 6376087583) (lf 6376087583)) (lf 3547567)) (node (node (lf 990895282853224588) (lf 6420178592157042720796) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 9445588753034933305504) (lf 9372026969911710318676) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1621357445551554600) (lf 9002956940865608237068) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3522871)) (node (node (lf 57727649128457) (lf 7600842271570151194654) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436448841) (lf 17248141326) (lf 5436448841) (lf 5436448841)) (node (lf 1675405039931916340) (lf 16375513108) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3309935))))) (node (node (node (node (node (lf 548875) (lf 3457393) (lf 548875) (lf 548875)) (node (lf 128104447402149) (lf 7822230222052832739358) (lf 128104447402149) (lf 128104447402149)) (node (lf 7583965201) (lf 1157552657113350158) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028021) (lf 1098987168514752532) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 112711552966797) (lf 711654507528044572) (lf 112711552966797) (lf 112711552966797)) (node (lf 33538661834789) (lf 9298239969427482083368) (lf 33538661834789) (lf 33538661834789)) (node (lf 5973401673) (lf 141303753916466) (lf 5973401673) (lf 5973401673)) (node (lf 13946306040904549089338) (lf 15570108466) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 14429708435) (lf 981902372551442499) (lf 14429708435) (lf 14429708435)) (node (lf 8389107771) (lf 9150512902146787754038) (lf 8389107771) (lf 8389107771)) (node (lf 14967070935) (lf 9002749773083725561864) (lf 14967070935) (lf 14967070935)) (lf 3178765)) (node (node (lf 10551816850933027127310) (lf 7526983236581629083676) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 12027664488512367419458) (lf 9372026971011221946454) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 128108608430249) (lf 78068681179150) (lf 128108608430249) (lf 128108608430249)) (lf 3473729))) (node (node (node (lf 13355835527) (lf 3473785) (lf 13355835527) (lf 13355835527)) (node (lf 12550791341) (lf 8043699237328807100446) (lf 12550791341) (lf 12550791341)) (node (lf 120410953392339) (lf 141303619682324) (lf 120410953392339) (lf 120410953392339)) (node (lf 1684415537855774774) (lf 7305658335394219212826) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 113809185431687) (lf 963857187447791646) (lf 113809185431687) (lf 113809185431687)) (node (lf 34638307680295) (lf 9297978763947629002798) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711885001) (lf 16778535034) (lf 16711885001) (lf 16711885001)) (node (lf 14020102025499227422780) (lf 137452242026566) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14563877001) (lf 7379400270195359711248) (lf 14563877001) (lf 14563877001)) (node (lf 16980091037) (lf 7896134307331279798330) (lf 16980091037) (lf 16980091037)) (node (lf 1056849) (lf 8560235080896750436360) (lf 1056849) (lf 1056849)) (lf 3408153)) (node (node (lf 1319069) (lf 6862972507520915324956) (lf 1319069) (lf 1319069)) (node (lf 1646665) (lf 725157614459142152) (lf 1646665) (lf 1646665)) (node (lf 16980517069) (lf 9529868302) (lf 16980517069) (lf 16980517069)) (lf 3440973))) (node (node (node (lf 110512261111941) (lf 3506557) (lf 110512261111941) (lf 110512261111941)) (node (lf 3288719399) (lf 7600842277067709333544) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726248130400632852) (lf 1157560354500165658) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372063017957968232630) (lf 7305658340891777351716) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 44531361898509) (lf 927837185984978990) (lf 44531361898509) (lf 44531361898509)) (node (lf 8120639543) (lf 9298122879135705120814) (lf 8120639543) (lf 8120639543)) (node (lf 16846151899) (lf 1108019659557224564) (lf 16846151899) (lf 16846151899)) (node (lf 1153061709118423230) (lf 9076843034835289964626) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 10404369013426366930954) (lf 7600959357463881646096) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12819292319) (lf 9371864833728054919240) (lf 12819292319) (lf 12819292319)) (node (lf 9445732885817342951584) (lf 1098955282677137420) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3522847)) (node (node (lf 810742502202318980) (lf 7822257242551085383708) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 14631420108) (lf 1125988426656464904) (lf 14631420108) (lf 14631420108)) (node (lf 8523751471) (lf 9002956941965119864846) (lf 8523751471) (lf 8523751471)) (lf 3539287))) (node (node (node (lf 24740152582155) (lf 837748700024881168) (lf 24740152582155) (lf 24740152582155)) (node (lf 11879702701) (lf 9150422822457658785832) (lf 11879702701) (lf 11879702701)) (node (lf 135804250415315) (lf 141298384650278) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302006923448) (lf 9076689887159191650340) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1728659) (lf 918836583665786938) (lf 1728659) (lf 1728659)) (node (lf 16711622809) (lf 8855392017465150701620) (lf 16711622809) (lf 16711622809)) (node (lf 8389369885) (lf 693629111150739464) (lf 8389369885) (lf 8389369885)) (lf 3252619)) (node (node (lf 15944730714125) (lf 7379454317788934766616) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105535) (lf 9372081008709192351820) (lf 2105535) (lf 2105535)) (node (lf 16577781959) (lf 1107962482066341900) (lf 16577781959) (lf 16577781959)) (lf 3391789)) (node (node (lf 127005338427527) (lf 9372026939125384740892) (lf 127005338427527) (lf 127005338427527)) (node (lf 12322848423588720590862) (lf 1125976881314611212) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16846332147) (lf 1098969576328445972) (lf 16846332147) (lf 16846332147)) (lf 3260771)))) (node (node (node (node (lf 1204359) (lf 3178869) (lf 1204359) (lf 1204359)) (node (lf 128104447402121) (lf 7379535385880762466334) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027448465) (lf 88521021014036) (lf 14027448465) (lf 14027448465)) (node (lf 9298276040563618382004) (lf 1098993765584617492) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 918828892453707908) (lf 900805692213190684) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 33538661720085) (lf 8043618180232095678508) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120901717) (lf 13288611910) (lf 8120901717) (lf 8120901717)) (node (lf 140204578660539) (lf 945864778902454322) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 819742003801768070) (lf 1144031961552699459) (lf 819742003801768070) (lf 819742003801768070)) (node (lf 4094009373) (lf 8855401025763917086774) (lf 4094009373) (lf 4094009373)) (node (lf 14967038159) (lf 9127215112) (lf 14967038159) (lf 14967038159)) (lf 3211535)) (node (node (lf 10551960982613844549646) (lf 8043492070646436053020) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 118211393167559) (lf 9298239996915272777818) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803241) (lf 1044913185855012878) (lf 136905372803241) (lf 136905372803241)) (lf 3162439))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 1523886) (lf 9150512888952648220702) (lf 1523886) (lf 1523886)) (node (lf 133605361377491) (lf 141304022384660) (lf 133605361377491) (lf 133605361377491)) (node (lf 140204444672231) (lf 1098962979258777626) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 96217938911367) (lf 900812289283219496) (lf 96217938911367) (lf 96217938911367)) (node (lf 11437512784544570728486) (lf 8855337970971087274030) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 67626206978075) (lf 1098987171535028294) (lf 67626206978075) (lf 67626206978075)) (node (lf 16980549853) (lf 137453047332946) (lf 16980549853) (lf 16980549853))) (node (node (lf 1269787) (lf 7895918111459421437968) (lf 1269787) (lf 1269787)) (node (lf 4228341791) (lf 9371900854828492554298) (lf 4228341791) (lf 4228341791)) (node (lf 1827025) (lf 9224479997138087886856) (lf 1827025) (lf 1827025)) (lf 3522841)) (node (node (lf 319523) (lf 6862999529118679597084) (lf 319523) (lf 319523)) (node (lf 12101532535098593320968) (lf 725164211529007112) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 16980418733) (lf 1098956382189010958) (lf 16980418733) (lf 16980418733)) (lf 3162451))) (node (node (node (lf 110512261243017) (lf 3506559) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819226791) (lf 9371729708147047514152) (lf 12819226791) (lf 12819226791)) (node (lf 120960776315090) (lf 141298250432548) (lf 120960776315090) (lf 120960776315090)) (node (lf 2039929) (lf 11006263332) (lf 2039929) (lf 2039929))) (node (node (lf 82209907429036952849072140) (lf 1080959575597277230) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825541145) (lf 9371927869829187059758) (lf 3825541145) (lf 3825541145)) (node (lf 16846119067) (lf 1157562559697469558) (lf 16846119067) (lf 16846119067)) (lf 1056893)) (node (node (lf 120407060603027) (lf 9150512881256066826256) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325151) (lf 9371873840927309676616) (lf 17114325151) (lf 17114325151)) (node (lf 1990885) (lf 84671790792716) (lf 1990885) (lf 1990885)) (lf 3309861)) (node (node (lf 1026919682631049348) (lf 9297996768450533867548) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1679437) (lf 141296639574028) (lf 1679437) (lf 1679437)) (node (lf 8523472943) (lf 10334978068) (lf 8523472943) (lf 8523472943)) (lf 3539291))) (node (node (node (lf 42334217707533) (lf 927820693310562320) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879686313) (lf 8855337967672552390696) (lf 11879686313) (lf 11879686313)) (node (lf 16577667287) (lf 1157540564095877158) (lf 16577667287) (lf 16577667287)) (node (lf 69827377979483) (lf 11140481062) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 46732801155093) (lf 954873077803057219) (lf 46732801155093) (lf 46732801155093)) (node (lf 67624193450035) (lf 9298122882434240004148) (lf 67624193450035) (lf 67624193450035)) (node (lf 14832853149) (lf 891787497707831304) (lf 14832853149) (lf 14832853149)) (lf 3318163)) (node (node (lf 51129237069837) (lf 7379535382582227583000) (lf 51129237069837) (lf 51129237069837)) (node (lf 2105533) (lf 9371909873022863589454) (lf 2105533) (lf 2105533)) (node (lf 1908841) (lf 127552744914956) (lf 1908841) (lf 1908841)) (lf 3522861)) (node (node (lf 1035927981128999046) (lf 6862945487022662680606) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 13893165199) (lf 738678859104550926) (lf 13893165199) (lf 13893165199)) (node (lf 16846315731) (lf 115454224252948) (lf 16846315731) (lf 16846315731)) (lf 3211625)))) (node (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (node (lf 128105521160357) (lf 7896044219945569435678) (lf 128105521160357) (lf 128105521160357)) (node (lf 16174948553) (lf 141298384551956) (lf 16174948553) (lf 16174948553)) (node (lf 2023543) (lf 1126027458379579412) (lf 2023543) (lf 2023543))) (node (node (lf 25840603766799) (lf 954848888547205148) (lf 25840603766799) (lf 25840603766799)) (node (lf 103366442524836) (lf 7379508373079091216430) (lf 103366442524836) (lf 103366442524836)) (node (lf 8120901657) (lf 14093918290) (lf 8120901657) (lf 8120901657)) (node (lf 1144052860663316666) (lf 1044950569250865202) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 963870386419859590) (lf 1144046255204073507) (lf 963870386419859590) (lf 963870386419859590)) (node (lf 12685107373) (lf 9372026953419035902006) (lf 12685107373) (lf 12685107373)) (node (lf 14966972575) (lf 108860778528776) (lf 14966972575) (lf 14966972575)) (lf 3440913)) (node (node (lf 14966579343) (lf 9371657643955939688476) (lf 14966579343) (lf 14966579343)) (node (lf 127007083520135) (lf 9372063014101892137072) (lf 127007083520135) (lf 127007083520135)) (node (lf 9150666052579048063144) (lf 84671925010446) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3293511))) (node (node (node (lf 40134926082057) (lf 3277179) (lf 40134926082057) (lf 40134926082057)) (node (lf 1450157) (lf 8855419026968287068190) (lf 1450157) (lf 1450157)) (node (lf 1089990970954121427) (lf 88521021210650) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 136905775308983) (lf 134150754304026) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 783713206245908614) (lf 1080956277062393896) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12819292327) (lf 9150512897748741242926) (lf 12819292327) (lf 12819292327)) (node (lf 104576584825608357357961242) (lf 1157552661676752978) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2089087) (lf 135256305746036) (lf 2089087) (lf 2089087))) (node (node (lf 32437539397643) (lf 8855193839290336739344) (lf 32437539397643) (lf 32437539397643)) (node (lf 4228243487) (lf 8855419042361449857082) (lf 4228243487) (lf 4228243487)) (node (lf 1810641) (lf 7748272099076415275020) (lf 1810641) (lf 1810641)) (lf 3293467)) (node (node (lf 10773132750418941878306) (lf 6863008536317934354460) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 128107668906121) (lf 10805641224) (lf 128107668906121) (lf 128107668906121)) (node (lf 138554573095084) (lf 115458251046926) (lf 138554573095084) (lf 138554573095084)) (lf 3293523))) (node (node (node (lf 7379454317793297612932) (lf 702640709056036880) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1450033) (lf 7379517376979811090472) (lf 1450033) (lf 1450033)) (node (lf 134155184308437) (lf 1157540563961659428) (lf 134155184308437) (lf 134155184308437)) (node (lf 113643749955257345633878072) (lf 115459727441956) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 97316511015049) (lf 900818886352986164) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416639145) (lf 9372080992216517935150) (lf 12416639145) (lf 12416639145)) (node (lf 6241869901) (lf 9002641686692668473352) (lf 6241869901) (lf 6241869901)) (lf 2105597)) (node (node (lf 120409073901723) (lf 5829873772398985314328) (lf 120409073901723) (lf 120409073901723)) (node (lf 499769) (lf 8855419050058031251528) (lf 499769) (lf 499769)) (node (lf 16443580645) (lf 9224110704167666089996) (lf 16443580645) (lf 16443580645)) (lf 3227943)) (node (node (lf 1324087979945549858) (lf 8043708243428550230044) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 14027432077) (lf 141296639819788) (lf 14027432077) (lf 14027432077)) (node (lf 1648386740366983214) (lf 1098962979258581012) (lf 1648386740366983214) (lf 1648386740366983214)) (lf 3440993))) (node (node (node (lf 86321394720901) (lf 981863889644314640) (lf 86321394720901) (lf 86321394720901)) (node (lf 16174686353) (lf 9150512894450206359592) (lf 16174686353) (lf 16174686353)) (node (lf 135804116164807) (lf 1157562554328760358) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727731871803) (lf 127554489745446) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10671562899) (lf 1117002666804314179) (lf 10671562899) (lf 10671562899)) (node (lf 16845873339) (lf 9372062981116543303732) (lf 16845873339) (lf 16845873339)) (node (lf 16980353181) (lf 1107960283042840584) (lf 16980353181) (lf 16980353181)) (lf 3449251)) (node (node (lf 990879889489084556) (lf 9372080980121890029592) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1450145) (lf 9372062995410194464846) (lf 1450145) (lf 1450145)) (node (lf 66527500509225) (lf 7748524300655548481548) (lf 66527500509225) (lf 66527500509225)) (lf 3309875)) (node (node (lf 57727112241189) (lf 8043555122140730982430) (lf 57727112241189) (lf 57727112241189)) (node (lf 1712209) (lf 88520215904270) (lf 1712209) (lf 1712209)) (node (lf 68727597867061) (lf 13288128532) (lf 68727597867061) (lf 68727597867061)) (lf 3244399)))) (node (node (node (node (lf 11208302727) (lf 3375481) (lf 11208302727) (lf 11208302727)) (node (lf 8560081976655523119240) (lf 9297996769550045495326) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 50033618231379) (lf 2105364) (lf 50033618231379) (lf 50033618231379)) (node (lf 69826975031351) (lf 90170288537626) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 9961448981879765196810) (lf 1144000075715338268) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 134153036538020) (lf 7600878309163263246382) (lf 134153036538020) (lf 134153036538020)) (node (lf 14564384921) (lf 16375881844) (lf 14564384921) (lf 14564384921)) (node (lf 68727732084829) (lf 115462009143366) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10330573028833030774804) (lf 7822104113566684741648) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12685058205) (lf 8043681238323460374586) (lf 12685058205) (lf 12685058205)) (node (lf 761945) (lf 135249057988616) (lf 761945) (lf 761945)) (lf 3178773)) (node (node (lf 270365) (lf 8043537106642709839900) (lf 270365) (lf 270365)) (node (lf 963883583378350214) (lf 88520082333708) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 9150666052578913616040) (lf 7305649321597894688782) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3457353))) (node (node (node (lf 84122371432581) (lf 3391869) (lf 84122371432581) (lf 84122371432581)) (node (lf 12684992653) (lf 9372026940224896368670) (lf 12684992653) (lf 12684992653)) (node (lf 1089990970954113170) (lf 945844442769276954) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 140204310323383) (lf 9002956948562189631514) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 927837191354310790) (lf 819750794189783086) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1107989974287311014) (lf 9298113871936450363438) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16846135515) (lf 1157562557281550418) (lf 16846135515) (lf 16846135515)) (node (lf 115457138711704186634616894) (lf 9002956972751445442630) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 50029859659787) (lf 7822230214356251344912) (lf 50029859659787) (lf 50029859659787)) (node (lf 12819325103) (lf 9150666026733141884986) (lf 12819325103) (lf 12819325103)) (node (lf 2105561) (lf 9395404812) (lf 2105561) (lf 2105561)) (lf 3490077)) (node (node (lf 99517413531813) (lf 9371765730346996776988) (lf 99517413531813) (lf 99517413531813)) (node (lf 1044953874296258696) (lf 1098966828892192776) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8523751531) (lf 137448483930126) (lf 8523751531) (lf 8523751531)) (lf 3539285))) (node (node (node (lf 1812045835) (lf 756683906732064784) (lf 1812045835) (lf 1812045835)) (node (lf 3288702993) (lf 7379535391378320605224) (lf 3288702993) (lf 3288702993)) (node (lf 103367511432038939215151174) (lf 1157560355171254308) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905641238745) (lf 137449960325156) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 7674638256168252850316) (lf 1144013269854871604) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416622745) (lf 8043618184630142189620) (lf 12416622745) (lf 12416622745)) (node (lf 8389369941) (lf 78074452492296) (lf 8389369941) (lf 8389369941)) (lf 3187075)) (node (node (lf 981886983952629915) (lf 6862900447727854010392) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 96718788214909369626001440) (lf 9372081006510169096264) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16443547813) (lf 891789696731332620) (lf 16443547813) (lf 16443547813)) (lf 3375401)) (node (node (lf 127005338443943) (lf 8855419025868775440412) (lf 127005338443943) (lf 127005338443943)) (node (lf 1695823) (lf 1157559254048997388) (lf 1695823) (lf 1695823)) (node (lf 13577380161131920359472) (lf 11006148628) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3539297))) (node (node (node (lf 112711552868493) (lf 1143993478645571600) (lf 112711552868493) (lf 112711552868493)) (node (lf 1378133375302656034) (lf 9150548923247225389096) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 14967038151) (lf 115459526115378) (lf 14967038151) (lf 14967038151)) (node (lf 67627146502203) (lf 9224317884044176670758) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 14429708441) (lf 1144026463994478659) (lf 14429708441) (lf 14429708441)) (node (lf 1126004373065261210) (lf 8855337975369133785142) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6376054863) (lf 9224065665972369047560) (lf 6376054863) (lf 6376054863)) (lf 3383707)) (node (node (lf 1302559) (lf 6641539521041959993372) (lf 1302559) (lf 1302559)) (node (lf 581699) (lf 9372081013107238862932) (lf 581699) (lf 581699)) (node (lf 1621361843598065704) (lf 9076842996352382992396) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3350935)) (node (node (lf 89464347826477860678582280) (lf 8043564129339985739806) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7583965261) (lf 1157533965415399438) (lf 7583965261) (lf 7583965261)) (node (lf 1675407238955171892) (lf 16509747220) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3342703))))) (node (node (node (node (node (lf 141841429446666) (lf 3482023) (lf 141841429446666) (lf 141841429446666)) (node (lf 97318121824393) (lf 8043591150937750011934) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027448525) (lf 1157559254183215118) (lf 14027448525) (lf 14027448525)) (node (lf 136905641074869) (lf 1107994367903711252) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 774704907479523460) (lf 756690503801831452) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 29140480991253) (lf 9372026945722454507560) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120901719) (lf 141304022384690) (lf 8120901719) (lf 8120901719)) (node (lf 140204713140467) (lf 16375513138) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 14429905043) (lf 1080981565829988419) (lf 14429905043) (lf 14429905043)) (node (lf 4094074925) (lf 9371873831031705026614) (lf 4094074925) (lf 4094074925)) (node (lf 14967070927) (lf 9224110701968642834440) (lf 14967070927) (lf 14967070927)) (lf 3244301)) (node (node (lf 10551960966121102983182) (lf 7600770212876601507868) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 1468216364308684866) (lf 9298276023513268551766) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 136904835899561) (lf 9529622542) (lf 136904835899561) (lf 136904835899561)) (lf 3506497))) (node (node (node (lf 1368199) (lf 3506553) (lf 1368199) (lf 1368199)) (node (lf 12483674284) (lf 7896134291938117009438) (lf 12483674284) (lf 12483674284)) (node (lf 118211795902611) (lf 135250735710228) (lf 118211795902611) (lf 118211795902611)) (node (lf 140204444672243) (lf 9224119719063502241818) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 96217938927759) (lf 1080950779504255006) (lf 96217938927759) (lf 96217938927759)) (node (lf 65425170161715) (lf 9371765740242601426990) (lf 65425170161715) (lf 65425170161715)) (node (lf 14564270233) (lf 17249026170) (lf 14564270233) (lf 14564270233)) (node (lf 14020102025498824769596) (lf 127557442535506) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 14564139161) (lf 8043483056850111528976) (lf 14564139161) (lf 14564139161)) (node (lf 1564735) (lf 9150512904345811009594) (lf 1564735) (lf 1564735)) (node (lf 106390194915959185433296928) (lf 9224317867551502254088) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3424537)) (node (node (lf 1319065) (lf 7379481341585722294300) (lf 1319065) (lf 1319065)) (node (lf 57729259986953) (lf 1157503178686709768) (lf 57729259986953) (lf 57729259986953)) (node (lf 16980517037) (lf 891790796242960398) (lf 16980517037) (lf 16980517037)) (lf 3457357))) (node (node (node (lf 92919001391241) (lf 3539325) (lf 92919001391241) (lf 92919001391241)) (node (lf 3154436111) (lf 7895990182247599030312) (lf 3154436111) (lf 3154436111)) (node (lf 134704738771155) (lf 1157562553523453978) (lf 134704738771155) (lf 134704738771155)) (node (lf 9150697582724241866934) (lf 7748380198661611896868) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 26939175854089) (lf 954858784151855150) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825639465) (lf 9371909855430677545006) (lf 3825639465) (lf 3825639465)) (node (lf 14967070875) (lf 1157560360539963508) (lf 14967070875) (lf 14967070875)) (node (lf 1153061708849987774) (lf 9076897078030818508882) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 10404369013426501148682) (lf 7822320286348798918672) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 17114325175) (lf 8855365006862502707272) (lf 17114325175) (lf 17114325175)) (node (lf 876611) (lf 1107962482066096140) (lf 876611) (lf 876611)) (lf 3178789)) (node (node (lf 1026919682631073957) (lf 8043618171436002656284) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1687756) (lf 1157562552315494408) (lf 1687756) (lf 1687756)) (node (lf 7583948847) (lf 9076743918260092289038) (lf 7583948847) (lf 7583948847)) (lf 3359067))) (node (node (node (lf 24740957888523) (lf 900799095143424016) (lf 24740957888523) (lf 24740957888523)) (node (lf 11879702697) (lf 7600959370658021179432) (lf 11879702697) (lf 11879702697)) (node (lf 14564384979) (lf 11141390374) (lf 14564384979) (lf 14564384979)) (node (lf 9445854496202495295672) (lf 9224263839749136498724) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14161240211) (lf 927843783054745658) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 9150539922645040398388) (lf 1531963) (lf 1531963)) (node (lf 14832853205) (lf 738665108095533064) (lf 14832853205) (lf 14832853205)) (lf 3260675)) (node (node (lf 33537051025429) (lf 7822176175558769311768) (lf 33537051025429) (lf 33537051025429)) (node (lf 1548473) (lf 8855401038958056620110) (lf 1548473) (lf 1548473)) (node (lf 16577781927) (lf 1125976880844259340) (lf 16577781927) (lf 16577781927)) (lf 3440941)) (node (node (lf 819750800968704134) (lf 9372062967922403770396) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14027448519) (lf 1157562552583929868) (lf 14027448519) (lf 14027448519)) (node (lf 16443662547) (lf 1125991174495322132) (lf 16443662547) (lf 16443662547)) (lf 3309923)))) (node (node (node (node (lf 9798992004) (lf 3277173) (lf 9798992004) (lf 9798992004)) (node (lf 97318121808009) (lf 7527109338470707314718) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027432137) (lf 90170758299668) (lf 14027432137) (lf 14027432137)) (node (lf 9150688575524852891828) (lf 1108000964973576212) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1171471) (lf 900805692213452828) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 7822320301741961707564) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973385241) (lf 17248600134) (lf 5973385241) (lf 5973385241)) (node (lf 138005018534075) (lf 1098987168514752562) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 963857191877623942) (lf 1117012562409111619) (lf 963857191877623942) (lf 963857191877623942)) (node (lf 8389107757) (lf 9371909859828724056118) (lf 8389107757) (lf 8389107757)) (node (lf 17114587351) (lf 1044909887320375304) (lf 17114587351) (lf 17114587351)) (lf 3244303)) (node (node (lf 10671579279) (lf 8855148809891132719132) (lf 10671579279) (lf 10671579279)) (node (lf 127007486189767) (lf 9372026973210245202010) (lf 127007486189767) (lf 127007486189767)) (node (lf 132506789159081) (lf 1107963581577723918) (lf 132506789159081) (lf 132506789159081)) (lf 3211591))) (node (node (node (lf 22541666230281) (lf 3195259) (lf 22541666230281) (lf 22541666230281)) (node (lf 1417261) (lf 9371873817837565493278) (lf 1417261) (lf 1417261)) (node (lf 120410953375891) (lf 738678859909857306) (lf 120410953375891) (lf 120410953375891)) (node (lf 140204444672215) (lf 108861986488346) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 113810124955783) (lf 927833887450095656) (lf 113810124955783) (lf 113810124955783)) (node (lf 12416639143) (lf 9150485876150976970798) (lf 12416639143) (lf 12416639143)) (node (lf 67626341195803) (lf 1157559257941311558) (lf 67626341195803) (lf 67626341195803)) (node (lf 16980549821) (lf 134155988795496) (lf 16980549821) (lf 16980549821))) (node (node (lf 17044376608779) (lf 8043492064049366286352) (lf 17044376608779) (lf 17044376608779)) (node (lf 8523341883) (lf 8043744288718243676218) (lf 8523341883) (lf 8523341883)) (node (lf 2105567) (lf 6051171644292049518604) (lf 2105567) (lf 2105567)) (lf 3162395)) (node (node (lf 417827) (lf 7822230220953321111580) (lf 417827) (lf 417827)) (node (lf 128107668906183) (lf 738678858701897736) (lf 128107668906183) (lf 128107668906183)) (node (lf 15369609389) (lf 1107963581577969678) (lf 15369609389) (lf 15369609389)) (lf 3195219))) (node (node (node (lf 6198790635083801870468) (lf 3539327) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11745419407) (lf 6715425583125804515368) (lf 11745419407) (lf 11745419407)) (node (lf 1098999269854716114) (lf 11007172644) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 66528440393833) (lf 891802890870865956) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 82209907429036952849072136) (lf 1116988373153112110) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639529) (lf 9150666020136072118318) (lf 8120639529) (lf 8120639529)) (node (lf 9224371956933029675162) (lf 5239505895649074839560) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1056889)) (node (node (lf 120409073885339) (lf 9371873810140984098832) (lf 120409073885339) (lf 120409073885339)) (node (lf 516157) (lf 8855401035659521736776) (lf 516157) (lf 516157)) (node (lf 1990887) (lf 7748326142271943819276) (lf 1990887) (lf 1990887)) (lf 3326245)) (node (node (lf 1368103) (lf 9371783744745506291740) (lf 1368103) (lf 1368103)) (node (lf 182525104881741) (lf 725164211797442572) (lf 182525104881741) (lf 182525104881741)) (node (lf 1648386740367212622) (lf 891797393312530452) (lf 1648386740367212622) (lf 1648386740367212622)) (lf 3318163))) (node (node (node (lf 9887652997286160605194) (lf 954842291477176336) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11879686289) (lf 9371846801737359360040) (lf 11879686289) (lf 11879686289)) (node (lf 122609976631495) (lf 1157552658723962918) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827377979451) (lf 1125991174495420454) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 46732801187861) (lf 963880277192015939) (lf 46732801187861) (lf 46732801187861)) (node (lf 67624193450011) (lf 9150666023434607001652) (lf 67624193450011) (lf 67624193450011)) (node (lf 14832804045) (lf 945830694041583624) (lf 14832804045) (lf 14832804045)) (lf 3326211)) (node (node (lf 85837127663781805736280076) (lf 8043618169236979400728) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1515697) (lf 9150666037728258162766) (lf 1515697) (lf 1515697)) (node (lf 66528037642313) (lf 134149814779916) (lf 66528037642313) (lf 66528037642313)) (lf 3162419)) (node (node (lf 1035927981531652230) (lf 7379454321087469649950) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14966972559) (lf 1157515273717448718) (lf 14966972559) (lf 14966972559)) (node (lf 1126035163149394130) (lf 127550328553492) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3309929)))) (node (node (node (node (lf 90169349832837) (lf 3277175) (lf 90169349832837) (lf 90169349832837)) (node (lf 128104447385737) (lf 8043618172535514284062) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027399313) (lf 10804936724) (lf 14027399313) (lf 14027399313)) (node (lf 69827109511255) (lf 1108019656671526932) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 43432789811215) (lf 963856087936163868) (lf 43432789811215) (lf 43432789811215)) (node (lf 1098981675520925860) (lf 7600869301964008489006) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14564384981) (lf 17248698450) (lf 14564384981) (lf 14564384981)) (node (lf 1135045111048782010) (lf 1098993765584617522) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 963870386419810438) (lf 1144046255204073539) (lf 963870386419810438) (lf 963870386419810438)) (node (lf 12685107357) (lf 9298276005921082507318) (lf 12685107357) (lf 12685107357)) (node (lf 17114587295) (lf 115457848393736) (lf 17114587295) (lf 17114587295)) (lf 3457297)) (node (node (lf 8191210140627843104910) (lf 6641584557038233780252) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 127008023109831) (lf 9372081028500401651824) (lf 127008023109831) (lf 127008023109831)) (node (lf 8855486620552901755048) (lf 7748326143371455447054) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342663))) (node (node (node (lf 1188989886728896521) (lf 3309947) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12684992677) (lf 9150566932148176764958) (lf 12684992677) (lf 12684992677)) (node (lf 981902380739747986) (lf 141297579343898) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 140204310421719) (lf 135250265948186) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 927828394321764486) (lf 1116985074618228776) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 135802505322663) (lf 9298086850338686091310) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765696389844770185242) (lf 1098993768604794962) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 8523833463) (lf 137455329034356) (lf 8523833463) (lf 8523833463))) (node (node (lf 50029725442059) (lf 7822194185559232315408) (lf 50029725442059) (lf 50029725442059)) (node (lf 8523341871) (lf 9150566947541339553850) (lf 8523341871) (lf 8523341871)) (node (lf 2105565) (lf 9076437672385918910476) (lf 2105565) (lf 2105565)) (lf 3391773)) (node (node (lf 1315075283132653602) (lf 7896026204447548293148) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1044953874766045382) (lf 17248092168) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 131956697825452) (lf 127552879132686) (lf 131956697825452) (lf 131956697825452)) (lf 3342675))) (node (node (node (lf 7379454317793767399558) (lf 702640711203520528) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3288719377) (lf 8855256902879259574312) (lf 3288719377) (lf 3288719377)) (node (lf 1761367) (lf 1157552658589745188) (lf 1761367) (lf 1761367)) (node (lf 136905775554793) (lf 127554355527716) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 114908697059465) (lf 927840484519862324) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416639129) (lf 7822239241346715402292) (lf 12416639129) (lf 12416639129)) (node (lf 8389369947) (lf 9076428662987640897544) (lf 8389369947) (lf 8389369947)) (lf 2105593)) (node (node (lf 120409073868947) (lf 6862891440528599253016) (lf 120409073868947) (lf 120409073868947)) (node (lf 499761) (lf 9298239987019668127816) (lf 499761) (lf 499761)) (node (lf 15638241445) (lf 91268860657676) (lf 15638241445) (lf 15638241445)) (lf 3260711)) (node (node (lf 1324087980348203042) (lf 8043735265026314502172) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1810637) (lf 10805673996) (lf 1810637) (lf 1810637)) (node (lf 1648386739964330030) (lf 1107970178647539732) (lf 1648386739964330030) (lf 1648386739964330030)) (lf 3473761))) (node (node (node (lf 95117487743109) (lf 1080943082922860560) (lf 95117487743109) (lf 95117487743109)) (node (lf 32439284441139) (lf 9298086847040151207976) (lf 32439284441139) (lf 32439284441139)) (node (lf 14430134471) (lf 1318962) (lf 14430134471) (lf 14430134471)) (node (lf 69827243630683) (lf 134151559610406) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 12282175635) (lf 1135017065582231619) (lf 12282175635) (lf 12282175635)) (node (lf 12819325083) (lf 9372080995515052818484) (lf 12819325083) (lf 12819325083)) (node (lf 6376087639) (lf 1125974681820758024) (lf 6376087639) (lf 6376087639)) (lf 3482023)) (node (node (lf 990895282853224602) (lf 6198817663272125448220) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 2105521) (lf 9372081009808703979598) (lf 2105521) (lf 2105521)) (node (lf 1621361844068098120) (lf 9224263826554996965388) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3326259)) (node (node (lf 57727112241161) (lf 6862972508620426952734) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465225) (lf 141296774037518) (lf 5436465225) (lf 5436465225)) (node (lf 66528305913909) (lf 14093533204) (lf 66528305913909) (lf 66528305913909)) (lf 3260783)))) (node (node (node (node (lf 13355786375) (lf 3408249) (lf 13355786375) (lf 13355786375)) (node (lf 8560118005452542083208) (lf 9371783745845017919518) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1522263958689046594) (lf 141300532297748) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 1684415537923154006) (lf 7305649328194964455450) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 9961593105863934074890) (lf 756691603313459230) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 1098981675520925860) (lf 7822239238048180518958) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14564368585) (lf 17248977012) (lf 14564368585) (lf 14564368585)) (node (lf 14020102025499227619420) (lf 127556637229126) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10330573028833030774792) (lf 5829873768000938803216) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16980091061) (lf 8855337977568157040698) (lf 16980091061) (lf 16980091061)) (node (lf 761937) (lf 137448081276936) (lf 761937) (lf 761937)) (lf 3277077)) (node (node (lf 270361) (lf 6862963500321660567580) (lf 270361) (lf 270361)) (node (lf 1035941177416278150) (lf 134151224172660) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1007723) (lf 7748371179367729233934) (lf 1007723) (lf 1007723)) (lf 3490121))) (node (node (node (lf 92918464454789) (lf 3416479) (lf 92918464454789) (lf 92918464454789)) (node (lf 1548461) (lf 9372062969021915398174) (lf 1548461) (lf 1548461)) (node (lf 1744981) (lf 1044923634571608090) (lf 1744981) (lf 1744981)) (node (lf 135805189939383) (lf 9076897047244492931098) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1187857) (lf 837765192699297838) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 9371900848231422787630) (lf 1515577) (lf 1515577)) (node (lf 14832853147) (lf 1157559260223012968) (lf 14832853147) (lf 14832853147)) (node (lf 1153061709118619870) (lf 9076743949046417866822) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 50031738740763) (lf 9371765723749927010320) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325087) (lf 9372026955618059157562) (lf 12819325087) (lf 12819325087)) (node (lf 1777825) (lf 891789696731086860) (lf 1777825) (lf 1777825)) (lf 3359007)) (node (node (lf 95119098552453) (lf 7379535384781250838556) (lf 95119098552453) (lf 95119098552453)) (node (lf 8560262142083443769480) (lf 1157559253780561928) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7584178255) (lf 7748524301755060109326) (lf 7584178255) (lf 7584178255)) (lf 3359063))) (node (node (node (lf 1812062219) (lf 783705504496336912) (lf 1812062219) (lf 1812062219)) (node (lf 3288670225) (lf 7600896320263237877800) (lf 3288670225) (lf 3288670225)) (node (lf 12617996333166656897094) (lf 1125990077601628196) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 136905641107641) (lf 7748524313849688014884) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 7674638256168252850312) (lf 1116992771199623222) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16711622837) (lf 7822320306140008218676) (lf 16711622837) (lf 16711622837)) (node (lf 6241820701) (lf 7748272096877392019464) (lf 6241820701) (lf 6241820701)) (lf 3195139)) (node (node (lf 981886983818403986) (lf 7379409281792660979736) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564861) (lf 9371900864724097204300) (lf 1564861) (lf 1564861)) (node (lf 16577798375) (lf 945832893065084940) (lf 16577798375) (lf 16577798375)) (lf 3424553)) (node (node (lf 127005875314855) (lf 9150566931048665137180) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436465223) (lf 1157560353560641548) (lf 5436465223) (lf 5436465223)) (node (lf 16175145137) (lf 891802890870751252) (lf 16175145137) (lf 16175145137)) (lf 3162467))) (node (node (node (lf 95118293049477) (lf 756688304778575896) (lf 95118293049477) (lf 95118293049477)) (node (lf 1378133375436873762) (lf 9371909852132142661672) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 16577650887) (lf 141301337702450) (lf 16577650887) (lf 16577650887)) (node (lf 13946306041455445885018) (lf 9224471006431507546150) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 14429659271) (lf 963883575726948419) (lf 14429659271) (lf 14429659271)) (node (lf 4094124085) (lf 9150485880549023481910) (lf 4094124085) (lf 4094124085)) (node (lf 8523604055) (lf 738665109035188232) (lf 8523604055) (lf 8523604055)) (lf 3178761)) (node (node (lf 34636696870927) (lf 6715326497336932417564) (lf 34636696870927) (lf 34636696870927)) (node (lf 680003) (lf 9298140915524447191126) (lf 680003) (lf 680003)) (node (lf 136905372803303) (lf 9224416948942327840780) (lf 136905372803303) (lf 136905372803303)) (lf 3375425)) (node (node (lf 89464347826477860678565896) (lf 8855220868584682405918) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 5436448785) (lf 945844441963970574) (lf 5436448785) (lf 5436448785)) (node (lf 139104664576213) (lf 16778215444) (lf 139104664576213) (lf 139104664576213)) (lf 3375473))))) (node (node (node (node (node (lf 1106053) (lf 3506545) (lf 1106053) (lf 1106053)) (node (lf 101716168335497) (lf 6863008537417445982238) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027448521) (lf 1157560353694859278) (lf 14027448521) (lf 14027448521)) (node (lf 9298276040563618513108) (lf 1126008766681628692) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 918820095555379332) (lf 783712101566103580) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 64324987412517) (lf 9372062974519473537064) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973401625) (lf 13288128545) (lf 5973401625) (lf 5973401625)) (node (lf 139105067229371) (lf 16509747250) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 14429905055) (lf 1117010363385823299) (lf 14429905055) (lf 14429905055)) (node (lf 4094074909) (lf 8855392018564662329398) (lf 4094074909) (lf 4094074909)) (node (lf 17114587355) (lf 91268592222216) (lf 17114587355) (lf 17114587355)) (lf 3293453)) (node (node (lf 10551960982613844549658) (lf 7822131141761518780444) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1468220762355195970) (lf 9372062999808240975958) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 128108474212521) (lf 891790796242714638) (lf 128108474212521) (lf 128108474212521)) (lf 3522881))) (node (node (node (lf 1630343) (lf 3539321) (lf 1630343) (lf 1630343)) (node (lf 1425580) (lf 8043708244528061857822) (lf 1425580) (lf 1425580)) (node (lf 133605361361107) (lf 141303753916436) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905775538391) (lf 10335174682) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 113810124972175) (lf 1144001175226966046) (lf 113810124972175) (lf 113810124972175)) (node (lf 65424633258023) (lf 8043618181331607306286) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711884953) (lf 1157540566243360838) (lf 16711884953) (lf 16711884953)) (node (lf 16980599029) (lf 134154512400466) (lf 16980599029) (lf 16980599029))) (node (node (lf 119309428007049) (lf 6862900443329807499280) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228341815) (lf 9371873833230728282170) (lf 4228341815) (lf 4228341815)) (node (lf 1827037) (lf 9224416946743304585224) (lf 1827037) (lf 1827037)) (lf 3473689)) (node (node (lf 1319057) (lf 8043564128240474112028) (lf 1319057) (lf 1319057)) (node (lf 12101460473106039095304) (lf 88519813005320) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16174915757) (lf 945833992576712718) (lf 16174915757) (lf 16174915757)) (lf 3539277))) (node (node (node (lf 110511187435657) (lf 3359103) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702695) (lf 8855220874082240544808) (lf 11879702695) (lf 11879702695)) (node (lf 134705007206611) (lf 1157516374705487908) (lf 134705007206611) (lf 134705007206611)) (node (lf 9372063017957162926262) (lf 9002758795676143108132) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 44531361882121) (lf 963865983540813870) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825639449) (lf 9150566940944269787182) (lf 3825639449) (lf 3825639449)) (node (lf 16846119123) (lf 1157562559563251828) (lf 16846119123) (lf 16846119123)) (node (lf 2105473) (lf 9224480049914646020200) (lf 2105473) (lf 2105473))) (node (node (lf 87421711769747) (lf 8043681215233716191248) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819226783) (lf 9150512912042392404040) (lf 12819226783) (lf 12819226783)) (node (lf 194620672196642) (lf 1125976880844013580) (lf 194620672196642) (lf 194620672196642)) (lf 3195173)) (node (node (lf 1026915284316102788) (lf 8855274910680699322396) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1786060) (lf 725157614727577612) (lf 1786060) (lf 1786060)) (node (lf 8523702351) (lf 9076842997451894620174) (lf 8523702351) (lf 8523702351)) (lf 3391835))) (node (node (node (lf 24740957921293) (lf 900799095143686160) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702673) (lf 7822320299542938452008) (lf 11879702673) (lf 11879702673)) (node (lf 135804250415303) (lf 17248337958) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056315) (lf 8560235096289913225252) (lf 2056315) (lf 2056315))) (node (node (lf 29139004497941) (lf 963872580610580538) (lf 29139004497941) (lf 29139004497941)) (node (lf 33539064487963) (lf 9371900851529957670964) (lf 33539064487963) (lf 33539064487963)) (node (lf 14832853197) (lf 74770146295816) (lf 14832853197) (lf 14832853197)) (lf 3285391)) (node (node (lf 51129237069845) (lf 6715425574329711493144) (lf 51129237069845) (lf 51129237069845)) (node (lf 1548465) (lf 9150548944137946316878) (lf 1548465) (lf 1548465)) (node (lf 15503777959) (lf 108861046964236) (lf 15503777959) (lf 15503777959)) (lf 3457325)) (node (node (lf 1035927981531660455) (lf 9372080982320913285148) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 14027448463) (lf 141296773791758) (lf 14027448463) (lf 14027448463)) (node (lf 16846348531) (lf 409620) (lf 16846348531) (lf 16846348531)) (lf 3342691)))) (node (node (node (node (lf 9463472261) (lf 3342709) (lf 9463472261) (lf 9463472261)) (node (lf 128104984289445) (lf 7600896314765679738910) (lf 128104984289445) (lf 128104984289445)) (node (lf 16174948557) (lf 141298250317844) (lf 16174948557) (lf 16174948557)) (node (lf 9298262528114529304756) (lf 1126015363751493652) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 17043571204107) (lf 918820090991370268) (lf 17043571204107) (lf 17043571204107)) (node (lf 134702591025317) (lf 9372026947921477763116) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120901705) (lf 14093533217) (lf 8120901705) (lf 8120901705)) (node (lf 1144052860663513306) (lf 1107994367903711282) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 963870386419859602) (lf 1144034160575987779) (lf 963870386419859602) (lf 963870386419859602)) (node (lf 8389107741) (lf 9298140897932261146678) (lf 8389107741) (lf 8389107741)) (node (lf 14967038111) (lf 1098953083654127624) (lf 14967038111) (lf 14967038111)) (lf 3293455)) (node (node (lf 12819095707) (lf 9150296715071022415900) (lf 12819095707) (lf 12819095707)) (node (lf 113812943986823) (lf 9372081016405773746266) (lf 113812943986823) (lf 113812943986823)) (node (lf 136904835670185) (lf 1125977980355641358) (lf 136904835670185) (lf 136904835670185)) (lf 3227975))) (node (node (node (lf 40133852274697) (lf 3219847) (lf 40133852274697) (lf 40133852274697)) (node (lf 1351112876781576204) (lf 8043735266125826129950) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 133605092909203) (lf 747686059164614682) (lf 133605092909203) (lf 133605092909203)) (node (lf 140204444672183) (lf 115459056353306) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 113811198697607) (lf 954855485616971816) (lf 113811198697607) (lf 113811198697607)) (node (lf 135802102669479) (lf 7896134300734210031662) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626072694811) (lf 1157560357452955718) (lf 67626072694811) (lf 67626072694811)) (node (lf 16980353213) (lf 135255500439656) (lf 16980353213) (lf 16980353213))) (node (node (lf 32437673631771) (lf 6420223621556246741008) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228309023) (lf 9298122885732774887482) (lf 4228309023) (lf 4228309023)) (node (lf 1826977) (lf 639588116256112652) (lf 1826977) (lf 1826977)) (lf 3244315)) (node (node (lf 1351717) (lf 8043591149838238384156) (lf 1351717) (lf 1351717)) (node (lf 119310502125705) (lf 88519813251080) (lf 119310502125705) (lf 119310502125705)) (node (lf 16980222125) (lf 1125977980355887118) (lf 16980222125) (lf 16980222125)) (lf 3227987))) (node (node (node (lf 7379382255801213173892) (lf 684626310546522128) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12819226767) (lf 7379508369780556333096) (lf 12819226767) (lf 12819226767)) (node (lf 134154915848402) (lf 17248321572) (lf 134154915848402) (lf 134154915848402)) (node (lf 113643749955258445950812216) (lf 1125990074983792676) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 82209907429036952849055752) (lf 1144009971319988270) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639513) (lf 9298276001523035996206) (lf 8120639513) (lf 8120639513)) (node (lf 1810525) (lf 630578717978099720) (lf 1810525) (lf 1810525)) (lf 1056881)) (node (node (lf 102815008776339) (lf 9372026932528314974224) (lf 102815008776339) (lf 102815008776339)) (node (lf 516153) (lf 9150548940839411433544) (lf 516153) (lf 516153)) (node (lf 16242229476) (lf 90169349013516) (lf 16242229476) (lf 16242229476)) (lf 3162407)) (node (node (lf 10846928735012546469922) (lf 8043681221830785957916) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1495245659191222284) (lf 1157516373094875148) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 1648386740367212590) (lf 945840589646282772) (lf 1648386740367212590) (lf 1648386740367212590)) (lf 3375457))) (node (node (node (lf 9887797121270329483274) (lf 954842291477438480) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 16174686381) (lf 7896134297435675148328) (lf 16174686381) (lf 16174686381)) (node (lf 135804653068499) (lf 1157559255793827878) (lf 135804653068499) (lf 135804653068499)) (node (lf 68727732002907) (lf 108862791794726) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 1243039680132481045) (lf 1080973869248479299) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 67623924949019) (lf 9298239976024551850036) (lf 67623924949019) (lf 67623924949019)) (node (lf 16980353229) (lf 1044909887320129544) (lf 16980353229) (lf 16980353229)) (lf 3350935)) (node (node (lf 85837127663781805736230924) (lf 7822320290746845429784) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1515681) (lf 9298239990318203011150) (lf 1515681) (lf 1515681)) (node (lf 66528037642281) (lf 135249326424076) (lf 66528037642281) (lf 66528037642281)) (lf 3195187)) (node (node (lf 1384489) (lf 8043537107742221467678) (lf 1384489) (lf 1384489)) (node (lf 122609439662223) (lf 747686058359308302) (lf 122609439662223) (lf 122609439662223)) (node (lf 2007157) (lf 135247849472020) (lf 2007157) (lf 2007157)) (lf 3342697)))) (node (node (node (node (lf 9597689991) (lf 3309943) (lf 9597689991) (lf 9597689991)) (node (lf 6789194545579406164104) (lf 8855274911780210950174) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 16174948497) (lf 17247387668) (lf 16174948497) (lf 16174948497)) (node (lf 69827109511223) (lf 1126034055449444372) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 43433863553039) (lf 981870486714081308) (lf 43433863553039) (lf 43433863553039)) (node (lf 134153036562613) (lf 9150395804158429397038) (lf 134153036562613) (lf 134153036562613)) (node (lf 14564384969) (lf 15570575464) (lf 14564384969) (lf 14564384969)) (node (lf 1144052310303523002) (lf 1108000964973576242) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 1253401) (lf 1144050653250650179) (lf 1253401) (lf 1253401)) (node (lf 16980091067) (lf 9372062982216054931510) (lf 16980091067) (lf 16980091067)) (node (lf 778333) (lf 127552476479496) (lf 778333) (lf 778333)) (lf 3490065)) (node (node (lf 1318945) (lf 6862945485923151052828) (lf 1318945) (lf 1318945)) (node (lf 127007486173319) (lf 9372081032898448162936) (lf 127007486173319) (lf 127007486173319)) (node (lf 9150634525732254580904) (lf 9224065669270903930894) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3375433))) (node (node (node (lf 1188989886728962057) (lf 3342715) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11611185293) (lf 9298140884738121613342) (lf 11611185293) (lf 11611185293)) (node (lf 1089988771796639890) (lf 10805788698) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 135805995245751) (lf 137449289236506) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 927837190414786694) (lf 1144006672785104936) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16577454263) (lf 9371873826633658515502) (lf 16577454263) (lf 16577454263)) (node (lf 14832853203) (lf 1157559258746617938) (lf 14832853203) (lf 14832853203)) (node (lf 8523833439) (lf 137455463252086) (lf 8523833439) (lf 8523833439))) (node (node (lf 50031738724379) (lf 7379481334988652527632) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341855) (lf 9298140900131284402234) (lf 8523341855) (lf 8523341855)) (node (lf 1810593) (lf 9224011624975863758860) (lf 1810593) (lf 1810593)) (lf 3440925)) (node (node (lf 1315079681179164706) (lf 8043600157037493141532) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 972891882211819656) (lf 1157533965012746248) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 138554572898476) (lf 134149948997646) (lf 138554572898476) (lf 138554572898476)) (lf 3391829))) (node (node (node (lf 7379454317793767399556) (lf 711647910458277904) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7583703087) (lf 9150404808059149271080) (lf 7583703087) (lf 7583703087)) (node (lf 52232641470535) (lf 1098968479837356068) (lf 52232641470535) (lf 52232641470535)) (node (lf 136905775554777) (lf 134151425392676) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 6493974569610265067656) (lf 963869282075697204) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16711622839) (lf 9371765743541136310324) (lf 16711622839) (lf 16711622839)) (node (lf 6241869853) (lf 9224002615577585745928) (lf 6241869853) (lf 6241869853)) (lf 2105585)) (node (node (lf 837756402579759250) (lf 7379400274593406222360) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 466993) (lf 9372026963314640552008) (lf 466993) (lf 466993)) (node (lf 2007269) (lf 9224119711366920847372) (lf 2007269) (lf 2007269)) (lf 3309863)) (node (node (lf 100617059377319) (lf 9150548916650155622428) (lf 100617059377319) (lf 100617059377319)) (node (lf 14832738445) (lf 17248124940) (lf 14832738445) (lf 14832738445)) (node (lf 1974385) (lf 1125984577425457172) (lf 1974385) (lf 1974385)) (lf 3490145))) (node (node (node (lf 112709673787525) (lf 1116971880478695440) (lf 112709673787525) (lf 112709673787525)) (node (lf 11289668611578937106466) (lf 9371873823335123632168) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 16577650899) (lf 2105394) (lf 16577650899) (lf 16577650899)) (node (lf 69827243630651) (lf 135251071254566) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 14429659283) (lf 1144024264971190339) (lf 14429659283) (lf 14429659283)) (node (lf 16845889723) (lf 8043618185729653817398) (lf 16845889723) (lf 16845889723)) (node (lf 8523604059) (lf 84671522357256) (lf 8523604059) (lf 8523604059)) (lf 3514795)) (node (node (lf 8117414157133615939724) (lf 6346391615862070296604) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105505) (lf 9298239993616737894484) (lf 2105505) (lf 2105505)) (node (lf 1621361844068098088) (lf 8560235083095773691916) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3359031)) (node (node (lf 57727112224777) (lf 7379481342685233922078) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465169) (lf 10805690382) (lf 5436465169) (lf 5436465169)) (node (lf 68727329169461) (lf 15570108436) (lf 68727329169461) (lf 68727329169461)) (lf 3285391)))) (node (node (node (node (lf 1171591) (lf 3424633) (lf 1171591) (lf 1171591)) (node (lf 8560118009301034123400) (lf 7600959365160463040542) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1522266157712302146) (lf 115459526115348) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 1684415537923153974) (lf 747682203894595610) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 9961593105864873598986) (lf 783713201077731358) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1499191) (lf 7896026214343152943150) (lf 1499191) (lf 1499191)) (node (lf 16711885013) (lf 16510099574) (lf 16711885013) (lf 16711885013)) (node (lf 14020102025499227619388) (lf 134153707094086) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 84628054252200188107194376) (lf 6641530507245635469328) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12684992669) (lf 9150485882748046737466) (lf 12684992669) (lf 12684992669)) (node (lf 729169) (lf 7748524298456525225992) (lf 729169) (lf 729169)) (lf 3293461)) (node (node (lf 270353) (lf 8043555121041219354652) (lf 270353) (lf 270353)) (node (lf 1035945575462789254) (lf 137449759055994) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16980517093) (lf 91268994875406) (lf 16980517093) (lf 16980517093)) (lf 3539273))) (node (node (node (lf 92919001325701) (lf 3441021) (lf 92919001325701) (lf 92919001325701)) (node (lf 1417357) (lf 9372080983420424912926) (lf 1417357) (lf 1417357)) (node (lf 64327135158293) (lf 1157552657918656538) (lf 64327135158293) (lf 64327135158293)) (node (lf 9372063017957968363734) (lf 9224480007033692536858) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 9346855575561) (lf 900815587818102830) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825655849) (lf 8855401021365870575662) (lf 3825655849) (lf 3825655849)) (node (lf 14967070931) (lf 1157560359734657128) (lf 14967070931) (lf 14967070931)) (node (lf 1153061709118619838) (lf 9076897071433748742214) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 50031738707979) (lf 8043618164838932889616) (lf 50031738707979) (lf 50031738707979)) (node (lf 17114325179) (lf 9372062984415078187066) (lf 17114325179) (lf 17114325179)) (node (lf 2105553) (lf 945832893064839180) (lf 2105553) (lf 2105553)) (lf 3408159)) (node (node (lf 125905692598437) (lf 7527109337371195686940) (lf 125905692598437) (lf 125905692598437)) (node (lf 1044953874766045320) (lf 1107974028146950152) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 7584178223) (lf 9224263827654508593166) (lf 7584178223) (lf 7584178223)) (lf 3408215))) (node (node (node (lf 1155085) (lf 810727102260609040) (lf 1155085) (lf 1155085)) (node (lf 7583703081) (lf 8043618178033072422952) (lf 7583703081) (lf 7583703081)) (node (lf 12618104422856248672326) (lf 1157562554194542628) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9445854497302812360920) (lf 8560181053094384680996) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 7674638256168252833928) (lf 1144014369366499382) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416524441) (lf 8855364995867386429492) (lf 12416524441) (lf 12416524441)) (node (lf 8389369933) (lf 8559928836122088685576) (lf 8389369933) (lf 8389369933)) (lf 3219847)) (node (node (lf 981886983952621714) (lf 8043492068447412797464) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564857) (lf 9372026965513663807564) (lf 1564857) (lf 1564857)) (node (lf 15638257863) (lf 1044912086343630860) (lf 15638257863) (lf 15638257863)) (lf 3506473)) (node (node (lf 100617059360903) (lf 9298140883638609985564) (lf 100617059360903) (lf 100617059360903)) (node (lf 5302181903) (lf 1125976880844120076) (lf 5302181903) (lf 5302181903)) (node (lf 1153054011328954544) (lf 945846087204503572) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3195235))) (node (node (node (lf 112710479093893) (lf 900803493190197272) (lf 112710479093893) (lf 112710479093893)) (node (lf 1482805) (lf 8855419032465845207080) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 141302814277682) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13946306041455445884986) (lf 13288128562) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 14429905049) (lf 963886874261880899) (lf 14429905049) (lf 14429905049)) (node (lf 4094124077) (lf 9371846809433940754486) (lf 4094124077) (lf 4094124077)) (node (lf 6376054815) (lf 90169080578056) (lf 6376054815) (lf 6376054815)) (lf 3211529)) (node (node (lf 52228882915343) (lf 6862900449926877265948) (lf 52228882915343) (lf 52228882915343)) (node (lf 1630279) (lf 9371927891819419615318) (lf 1630279) (lf 1630279)) (node (lf 132506789404841) (lf 9076897039547911536652) (lf 132506789404841) (lf 132506789404841)) (lf 3408193)) (node (node (lf 101716168335525) (lf 6862999530218191224862) (lf 101716168335525) (lf 101716168335525)) (node (lf 7583965257) (lf 1157540562485264398) (lf 7583965257) (lf 7583965257)) (node (lf 139104664576181) (lf 945864778902454292) (lf 139104664576181) (lf 139104664576181)) (lf 3408241))))))
set_option maxRecDepth 524288 in
private def p29907 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xddc1b5815900e605e27cec6d30da23e6e263868e9f3311d41d04f9781ca00327cac28d03713e4e36b86d30b613e4636885110a853e3e2c586649f1b09ac0dd821693433e3418182ff13413e364ce830d13953e2e20683b69f1314b41f84f8786c614b40ca4f85829200327c1c1a302e93e0629286bb108e1f3a7bfc5e30a9d3df624e844c9ef72f545eb8378943f1dfc1ad49f7943e025c04a89f6943f287c0498aa88c87190c2a686469ef3179c31f4f778df21f6a7bac6f3103d1d8e41e87628faf068c278808302ed1ede41e87b68def1bdc3eb85249ee71d9c4028840908f2124423472f90261cba7b8cc4f189a0de262fc58f0cc9317662e8c5f06f13dbe2f3854e9edb06ec18c82949ed715442a74f69863209ac1bc4c13893a10341df4c119822304c1bc4f678e661f3441a4f65813e3d8e3a9870d90261c327b0c35b100620143c147af8f5e3d7e40988309e4708dc0424b6f8ab6153a3dec8490f79298e79881d08dbf1b7c530c7df0a8d19ee36b86d30da22dd42e18b6e8ce314fc1bb837500f6036a334c6d30da219a433886770cf62e3a52dc6d70daa298c52d856d14c119d62f48f228cd31b4c3688669167219bc5a046698cea19a459b4f5d8f9a1e4a3acc455053e0452377c75908421bbc3da4f5b9e1a1d3a5c0c6d70daa2e027acc6ef0eb13d5e3ac83890dde1e527aac37d14991c2e417870a9ea711d401381149e4306ac79081d49e3306ac1538f191e253d461bd81ab0dae1b542c88593074607bc1c281d11e9f1e4c3e687569e9b1b940024f498dae1b542b8857316213be61be8ef8970315c42b98b809e2b038c0064ef988b229361c484210f1a20bc3d646db8da61b4452686930d1e152c2a685e30bce1b6c63b46d98db2001236dc2e503561b5c36a86d30b662c141168f491e2a31643b686db0e8a06d40f785931df13d260d58c4f1e0e3c3c0d58f489e9717247824f49850e06e2789c1ab1e253c560d58f1519013ba62268b088e9b1bbc3a64a4d949a31da20fc37d083d3b9e02d8ee6962b0dc41b58296960b1b5c3698b1495df001477481b88e5b016c0b1814301e21cb438dc82b0e35293626384a90da61b44526854d0d220b9457786e719291bae02d816302851b9e2a6854903561b54369837106d60df43758421083e115421e86071e8e09f43b787710dbe1b9c3a887e31e563014582855d197a074c0f78ef903ea2ef40088f35852e0722582c37d039a06ac36b86d106e20d8c15d8cc508b232b41f58f350c2a2c4c58285bd0a8d3cae0d58f2a9e8f1b54368829f054e190c66246eb8a9a15240d586d50da61ecc375877304f609fc3048c9c9e8b11542104f4388b23cba79bc01900193b8e1be85f30be209ec796841e96ef1f343d94aef992a0df42a484a90dae1b5436986d116ee1dc43b986e70dd61f8c3d9841f1dc62bbc7a18b930b7a3cdc5b94f4395de17bc36986d106e20dac2fa85f11e830a5c57a4aef8bde1b5c369837106d616ec2e38f410bea17c414b8aee9e831b5c36a86d31e6e2db25bbc2e5095206ac36b86d50da61b4413d8b771e823d0c5c88b970b863ce45674f4386fa17d479f4f3d9e7a151a7a0c37d0bee3cfe2a3841f1e7b1f8c79dc7f70f612dde36b86d50da61b445bb8f3b0b7e3cf479c8ad09e7b17bc36986d10a7614d42fa85f3089a2dea79dc6d70daa1b4c3688b930be62e525bbc5ef0dae1b4c29d85350b76172479d85f50be611345bb4f3b8dae1b543698acd1e73088c2d94b15847216ca526c4c7149a178c2f3868d162a325279bc3c10b613cd636b86d50da22c5c58885c116053cce013839c962b2c5464e4f29804e0e8258acf29039a0d8c1b882bb035612a458a86e70eaa08ac12081d4962b0df436a86d30ee21ec413c8b15083d3cc62a38751105e1f7a794c2a71941293626384a90daa1b4c368869105ca153c526829f054e19046504a4d949a3ca41be8c949e5f0df4210827d1e5b1ecc3e68772949b06ac36a86d10a8a09f43b687730db61bac3a287b31e5a108452684550c7d3cb60d585570ab2154465b8c5319660a1c0f981b6949b06ac13e87730dd61ecc2a28421039a0d8c1b882bb149a3282795c24503a929360e686d50da20dd41b8836b0aae15642a882950432293477c8a570c2a2962526c37106ea073410c8c4f1dfa0a1c5264f2983563c12793c82f0edd3c960d582a71e0b151c782827c9e471b5436884770c7d2c562fa85f716293c863a886df0ede09f278fc0eb18453c7629d853508a53c6e0b180f084ef06ac13b8f1983aa3c5e768876e9e2b3314789c2a704f93c463f185469e1f1db4786c82b0e893c2e7838f050a8d3c2636a86d306e20dac14986089e0f0a1c13d4f058fc63c0e3fb87709e03186c5684eff8c322dca77ecc4f03e6326277dc02300193be662c81f319792a0636b86d50da22a1c54085c314911b8637080049def1b5436884730c7d3bd6088800d1de701040944ef183aa3b7676e87509ddf151c3f28eed8dd61ba40024eeb803e0032774c74510561b62773c16300e13b9600b800c9dc706ac2a34ee187123b7e3c68edd8dbe3b6e36e80049db3151c1c48ed78fbe3b56417878c8dc71b8c3f0c7e10a8d2a5636a86d3152a2acc2f98ab49da7204c3f04ed1905e1d42767c6d70daa15cc2b88aec9d9b06ac0ea4ecb835a09da764c1ad04f1) (q (ReplayFast.packedGroup 6 0x1bec378877710760aac35083270cce0bec59e416d96e21b5c36886d517262ef400680e102da28ec080810300722e0c3218619188631c464186db1f56332c1778b3c82db1b4c36886d7172a0dac5de8b71001a038429a837702ea278c187877912e226c42f786d517260b3c249819d0d8e0dd41b8836302da1bc4391877f103a0474329864f005615ac309821f05762a1401c81f91f9d05b636986d10dae2e541b58bbd16e20034070853506ee05d44f1830f09c61de44b889b10bde038c0ce805f0d8e14b439a883b02da1a840988667099a2e324d8c6d30da21b5c5ca86d5172614ec29a837706e20dac07180e1052e11340ba8af116f226c42f98c22977b1b4436b877912e21b4c5ca86d5172614fc29d853506ea0dc41b58013001e085c76b8fa3076e157c2c98553176f114c14e8ba596f22ef45784b7196e22e9405080a3044e01ec1e24ba58a7e0ddc1ba801901b92dc600c86d10dae253c3bc8971004e3f845ab802f003e2e945db86d70da214fc29683f107be2dc27f0c0270a7614fc1db4fdf83b209427ecc19d023e033c489c72510421c4a3bccfad1fbe1b5c36889130da62e5436a8b930d8e03cc7ec80f701ea038c0708a3b13c62e0c01c8643090a1864161832f188632e46418131025e3b8c59e864f1f56209c15586f90ef13f7e7ed800c9fbb21243bb4fdb8a760ddc1b8800f02513f6629a837706d603840ba4fd7904a1ca63ec87289fab32847e9c45919292ee62b88bb89fa300840064fcf865e0d6a7e6c30f02dd24f62f9893c9f970b243294f1f976a32341d28c989dd31b5c3688ee90ada3c7a774c6d70da23ba45ab4fc39f861f3a7e4c5251f8f1c9441087d28deb1bd438a4fc58df21f2a7e1c8490e793ef608f8ad702dd3eee41788109f730bbc7824fb1835206b46254fa98ab618227c9c6d50da20dc41b182bb0bc2158c23e863e9e3f15cc5424ee98ade29b25dcc03117713b5e36b86d50b321b445c98971150a2d5c2b98033177131661b5836303ae310607082fb04552ef62f98f1e96c31b5c36a85610416164a5afc6f90e312d7676b854696871b54369853b0a6a182430585e508952c6615386db19952c5e2aa86d70daa1584101859296270dc41b185610aba31bc66282bb161b0a9c01c4b098fba151a57fcaff0da61b5c36886d516c22d8c5af853f0a7614d464e85f116ba3e4c2a4854b0aa2112464c864d0ada2d0c1da8ef719412bfe36b86d30aae16c256bc735107a1c8a552c6f510051e6e36b86d50b26012c2c8459b8dae1b5465e8c59042a16662cd85490b311846402879a8c1718442a5860a936303ac07489b094b30dd41b88219043e004477249bb8df21d82245c215038d020e070800c80731b4436a8b170da62c6429d85351f5200e42a88557197a17c42298b0880731b4436a8b170a7614d401c80830916112c584496984c2100c2ed493d86121a92041c0390dae1b4c2d885b30da214d41bb836b127a25a44dd808302f125a67d486d10daa2c5c36b8b130da62c64363853b06ee0dc4271830f0d4a207c41d8357059a0b3c3788a5912d21ffc09485db00960ffc57f493d8da21b5458b86d3163214ec29a85ef0be23ba240fc30f09c6194c352881d084b20f441d40398dae1b4c2d885b31f521b4436a8b1716262c64363853506ee0dac01c8a59059a097c55284250ca6207440f86f10de620ec40085db0a3a100c352893d061e01ec7d844258da21b5458b853b06ee0dc4242848b091e124c5868b0915fe25a421281291f5a01040064aa58da61b4436a8b1716320dc41b585ef0be62b5c582829c848714fc1bb837500f6037a01cc6d70da616cc36a837106d600e42f28fb90c1100e636880390dae1b4c2d9837106d6090c7df8ad684871b4436a8b1715fe123c36b8b1307fe1b4c2d885b31f522c64363837506c617cc18482c9197a194c2c88561103a207c63786f10de620ec40086a50bb6138c121826113762a9449e808304a2028462040398dae1b4c2d986d10daa2c5c58c83711f763db456b85f30dae1b4c2d9837506e22c1411f8c4117b600e45de8021042d3eee29f853b0bca153c2c18fbc9f531b4436a8b170dae2c4c369853f0a7615ac2b7856d14b22bfc7dd8fa90aae17942d98fbd9f7a0ed27d4c6d10daa2c5c3698b190dae2c4c2b78a5906e23f0c2d98f6d15ae17cc6408b050da21b5458b86d316322b5c2f98fa89f871b4436a8b170da62c641b8836b0ab20a5456b85f31f8332047d4cfa918b13efe0dd829c9f773eec36886d5162e1b4c58c853b0a6a112458485f119391cae37c872a9f771b5c36985571f7616ca7dec6d50da60dd41b8854f0c12159c0dd82189f7714ec29a844b0da21b5458b86d7162615bc52c86d306e20dac3088fb983760a4a7dbc04300193ed641587dc9f5f15642d94fad8a760ddc1b8801902513106368853506ee0dc41b58c41001a308c0bc89bb1f5a316414e8fae98832f6c3688fb3188226ea7d9c53506ee0dac0bc4fb182f226ea620c0e11882058c6114faf95ae0a146404fad8da214ec1bb83711e3a0044584812901d225a25decc050da214fc1bb8375177a037405f893c9f570dac1b186db05f53ea61428c229f4f17ac7ce46e5884200143d887f70dc93e960c681589f4714fc29d800f077d3e8601a874f0dfb20ac37e4f9f9e620752039c0090a6a) (ReplayFast.packedGroup 6 0xdc41b5829d08a62bd42fa8b7a95af0fc45ba4ad388a62dea547c52d06c62a3c00d801d0a7e0dd451dc3f104a228ea547c02715a614fc1ba8a8f0dae1b5429683630b320fc47ef8a3b8da61b445ba8a3b00812b4e36886d3151e3c7c5ad4a8f951e1b443698ad316e91c5e3ec871695a71b4c368804106ea0d8c2e28ad3004a0942547c53f0a5a0e3c1f84a8584c2100c0654a3b8b8a2b4a08ec19d0239278e1bb853f06ea037c00b80da81831b44369897306ee14ec29a836b010605d44f380e901822dea4f0c00f001926c616682cf1512012c4b94715819e1c5440287270239264e2f28f0892e317842a9894f8aba153a2c1c5830a9d20762718fcd103a1a9237cc475021905b637c816c907701a457f481d90861cee3ec873a8eff320c7978cb88ef314fc29d877787420e6c2af83be8df308e437c473f8bc2153a37cc5570df11bee0c682508df30dc41b587768de3159c164c5570a9d03ee07d89e1139a04f44c940fb81f628740988b3885872f6461f816318410aae2b3825083f30fac1e441858da61b4434941838df21d0a0b6c6d70da6040e2ab85b281fb3d842ed40fb826e04bc51c40f598da32fc1538c7e80831b5c368853506ee0dac081804102f2278a061c4230895030678a844a8083010437880c30bde1b5c36880c11e3a2de2061c6d70da20104378883b0da62e5418784e30d8e1a92060c6d10dae20ec3698b95061e138c36a8b930d8e17c435240418da21b5c0cd81030daa2e4c363853f0a7614d41bb83750e462074020897109260b3c08e811b005603a406f8b79129e00bc5ab83bf08a617bc2b586528083207408186d10daa1b5c5c986c70a7e0ddc1ba80fb17061214020894f01be06140228047150a16641668bd9184219440b180c280831b4436a86d7172603ec5c18041059a03f454240418da21b5c0608af101f62e0c36886d70d8e207436a8b93090a14ec1bb837106d604a407a801100820a742f7865281eb3eb41b886d10daa1b5c5c984850d8e0dac00680f5052e17bc32740fd86ee0dc429d81291f5a1b4436a86d7172612143e886d3172a138c0cd86c7009600fc5ab84010a4a13fc51d80f3001903ee36886d70efe1b4c5ca830f03361b545c986c701f603dc07f80fd147600e4161832f06b61b4436b873f0336040c36a8b930a7e14ec1bb837506e204a40b681f9129e011406d81850b3202346108bd902c6060a0fcc6d70da20974542803f001905b636b86d1008e012c4a7825d150903063bf873f0e461b4c36886d7172a0c3c0cd81030daa2e4c363853f06ee0dd4164816d12e207e428c8485170603ec07f8a3b00720cbc1ad818b011a036c4a782ab0dae1b441a880c1031603ec51d42ab8da21b5c36a8b9303f2123c5ab848517061464391816d12e20b243bf873f0da62e54187819b02061b1c07d80ff147600e4197835b031609740628a8500962e820c2c045008e3ba2061c7d10e7e1b4c36886d7172a138c0cd81030daa2e4c363853f06ee0dd430c803901f228ec27f8525030a023406180db129d03d636886d50dae03d45c941f98da21b5436b8b9305921b4c5ca85f30d8e207432786530e4605b44b8853b06ee0dc4094804103f203d607b80f51706186401c4041808200fc77441f99f5a00320b6c2c90336124c073811a82071b4c36886d7172a1b545c9805f0ef225c40ce8493059e05b457882ab03f21b4436b810314762dc43bc8971033a14d41bb836b02ea04ac7c289b1001a2cf441c814b06561bec5c6873d09f2061a4d8c6d30da21b5c5ca86d5172605b457885f3061207e45b886c71f0a003459e814b171a135433986a09037067427180e71f9905b60b681f906e20dac58a82930ab608dc0e346f3833a3ef20b6c16d06e20dac1498b17040206ec36886d7151e07e40b68b710a7e14ec1df8b571e3e159c1ce839f0de6041400646f38da61b4436b8b95061a040c51d816d16e21b545c9877912e20b3c249819d0d8e00e40f6832f0de6253c12d802f0f030d6c08e87810e4b208439246f38a7e0ddc1ba80a901b907e636886d70ef225c41ba837106d6004c00786f303f208842a9877785262d0a379c6d30da21b5c5ca86d5172614ec29a837106d62eda0fcc00f0ef21b5c36a853f0a763b5c7d183b70abe154c2c9410396e21de436b86d10da62e5436a8b9306ea0dc41b5810302020034009800f05262bc42f98fc11686154c7d182211dad040e0b686d10dae1de44b886d50206159432085e10bd21b4c36886d7172a1b545c9853b0a6a0dc41b58297089a2e92081c03916e21b4436a86d717261de44b882cf0926067402f86d3172a14d41bb837106d6040c006801305262bc40fc81750557278c27180e71f9a2b5c08d41f98da61b4436b8b9506d62dc4081800d06e2004c1498af106120aac00786d517261de44b882cf09260674363853f06ee0dd40c680dd129e07e408d8c1717ce2ea439282a5018a1bcc39ac78106b507e636b86d116e2040c006836b06e2004c1498af10ef225c436980e713c601f403f85b682071b4436a86d7172607e430c8103170507e607081f8828f14d41bb836b028e05d2155cc830dae1b441b8836b00260a4c62d8c27050a2bc20fcc16d039a1b4436a86d717261de44b882cf09261b4c5ca86c70a6a0ddc1b58363136205d42f789e30c9e138c187881b103a))) (q (q (ReplayFast.packedGroup 6 0x3c12522cac1148a15bc55f4b3d88aa2c561bd8ee08dbb1e3441786dc95fb3cf42104afb8076037a529c6d70daa294c7a48afb0ade2bf2582c7cd15ff1ecc2104af986f6332c6428cbb054e116437781d495eb2bd41538c4b00222ec257acc5b00222f02578cccb1e32321252bcc6d01ea29567908c7e94a71b5c36a8a5514ae15b45294ad79e62074a569c00d14e70ddc29d8371021600ec0944a7194e229cc2b68a64950f1b543688ee9150d2aa635a85d487771b5436883ba953f1b5c36a8ab3156215b45544a9196d6170c5b243bb87762a4430b8615153d2a4636886d5077600e430c8ac4951f007c0c680ba8fe320bc3f84a8986e20d8c15d80f5007129ee2b68a7a95070a9c63e4a6396fa19b45bf47e78fce151a51fc011001928ee5c88a830ae62d52514c53f0a760ed24fec6d300722bdc3358af893f319e433980789273170449c809513f9279e2e585c5008126c60d58a6292e71b5c3688a2d1452170c4fc494395522d2c2e18b4480af27dc4a1405580ae001c02a4951833603a4165811e904700bc12d80671fb11e7e13680da8ec3141c36243bb95423c0456043b9877214e41dd4743881a139c2a1473d882a036a38cc6d305ba180c3304179834605e2388c30f0d451bce2f3894e85570db41af82aa8b37007c05944b38a4a3f0c0c5448f89120e9a0c3c19b09f204c40c384b31f8a1d0a0c4c19b0616019c0b7414b850e0a346f44147859e124c2928fc7023501e636886d30de6166c03c808d0da61b4402083770a6a0dac38c802b002e03440068951091e067c1308403019a279c38881751f0a051c0a5884902562d0451f8b8f0e7a0cac27c81888e3305b41b8836b0da21b4c29d853508a62dec36a8b9713621b44369837706e214ec094897302da14d42298b7b0b3601e41b58c2301d2279c0ba8715803e020a2cdc00f0026166a379cfb3091e279a363c5e70d21123e0b686d30da214ec29a837106d6114c5bd848f01da3d02247c6d30da205b429d853508a62dec36a8b9706e20dac4d88c2287ff093411540c18ac61bca03cc16d00f230140608af080f3030403c83ff091e0ec42cdc16d0da61b441bb853b0a6a0dc41b5829d02522bc42298af512e6166c611448f87fe03040b686d30da21b545cb80410a7614d41ba837106d60a742478af50ade2a24110804b0ec2114c4b9859b81d62dea1ffc59b07fd123e0b68cbd18aa1b4c368837106d62cf21ffc0410da61b445ad83ff0daa2e5c247807906fe15b41d4879d0fb22094060816d0d8e0dc41b5829d15e23f2c57a459b8da61b445ad83770a7e0dd401580dd12a202fc41142158ab22c12060c1af00f205b436986d10daa2e5c02083770a7e0dd4060895101ba08545ad856d0e2a166a28fc297039508560b686d30da21b545cb80410762012438a8a890ade32f2060c07902da1b4c36886d5172e01041bb853b0a6a0dac28f8011018205e44f382150762114c38a8b7b197a308c5ed80ed0ade019c57a8a8903762a4210ac6d30da20dac29a83770a3e0044060817913ce010405e8a8f0daa2e5c5ad80510ada085404182c2818300ac020840304c2067c03c837f0da61b4436a8b9700be033c38c87890f3e03045ad856d091e0ea2060c079151e05b436986d10daa2e5c02083b118361c5465e856f1512012c06047158da61b4436a8b9702da14ec29a845316f60dc41b589b08a3f05b436986d10daa2e5c29d853506e20dac38a80130a3e308c2298b7b136317d47a046f38bd23bda28fc6d30da2017c4118b5b06ee0dc429d812912e62a3c0b685350de6147a411c6d10da60ddc1b8853b025225cc36a8b971046010238ac6d10da60ddc1b8853b025225cc0b6853506d605e438a851f95a6279a03cc16d0da61b441bb853f0a7614d41ba837106d601e406e89510a3e04a40bc897313ce1c540738f408e2b2f2c5d480bf17cd147e36986d10a3e279c29f837506ee01e406e871512a1208e249840304c2067c2b6802f019e0eac38c87890f3d1c5636886d306ee0dc429d812912e605b429f8535076e114c5ad8b7b005e03a45d4451f951e1b4c3688715001a01fc03e851f15211c56547800906ee14d41b5808302e91bce0b686d30da20ddc29d853506e20dac094817512e600340728f7d052e2dec0758af480f31b4c36886d5172e010401580790ada15bc5ad8a89162a012c024897312a20674167849308061c5436886d300821b545cb80790ade2a24379820114751bce02f80410da21b4c36a8b9700f215b45ad856f1512012c4b986f30ec305b436986d106e20dac611829d181e2bd41438c168de705b436986d106ee14d41b8836b02f20a744f380e715e901e636986d10daa2e5c57f89b115fe2c5456b80790da21b4c0158b4310121e243b08803100a208c36a8b970d8e1bcc544804b042a25cc2498af10ca52d0e02086c70bb51bce0fd81cd1475147e36986d7045a16da166c0e909ba1bca03cc02b02da1b4c36886d5172e01041bb853f0a7614d41ba851f0a3a100c1fd895116c6036c024804700f601e402f8a8912e62a444f382cd06161bcc569c0e915a52cf6610829d051a2bd258ac0410da61b4412f8261151201244a84aff95fe2b5e6018ca90da61b4429f852d07be2b5a57fc6d50dae16641058a3b8a7e14b41ba836314752bc60b686d30da21b545cb853b0a6a) (ReplayFast.packedGroup 6 0xdec0d685b3042a08b45f6877904fe0a1c3048c0494d301f41b58363049a31023c9ca79169e15bc53447798372151c7da874480fb2bf403e85630a9a2c3c5a68023001a29cc23a84370ef20fac1cd47798a9214ec29a838d0f261de2539c023001a158c1b18371057614d429683eb079213340c68a7301692c3e03e8563169a07e407185350a5a038426649fd93fa27e4369803913fa19b45874b1f8dae1b4c0208b8b0cda2cca03ec07d15fb1b6c6334a75820202e24f1ca750ae22d2205cc5490dae1b4c2d885b3047e0f0411180bb13c602e2569c5c30b82298e1bd8f571d99264e36b86d112851b8e36986d10dc627e4598866b165d20c640987f28f1f1ad434147038ae62db2371c6d30da2298c59642798d061b8c418407d8daa1b445ab807d0f1e007c13c8cb118d231e4653859d03560df43818643053e264c070818d001a0434374815713730b94782499398f2329c1be8cb11f7230e2381ccb10356167400f85490dae1b4c22a863d132603840c68ad30e0600324c9cca706fa32c461c84af15f909e600f86d50da20dec13c80e1031a00344dc89930c86043414f86e914b6055c2cd82e504822cac631859d15f706b47824a7f8b3a151a52dcfdb06ee14fc1ba8afa9373007c13c80e1001a15745148a59031a0dec36a86d118e6321466081ab150e264c321810d053e1ba40ab82e51e963c824c9c01f01c200340c685490dae1b4c31e8ad30e07042c3748f3902ad1ba67ed8fb284f30dec3c7855d0dae1b5436885350a5a0dac1b182fb099a09e414f864308aa1ba43818c6d18c631ac61884af05de10845998b3516721eb42b685c1105e1e341c147038cd226e40d5837b1db11ba622a836b06c60bec114822d0a5a14d4266837b003e14fc29d8c73198232ec6228993001203dc6158a7f0dd21c0c0298a5b03ea2f1253fc375148f0dc44a046e999820dec29f853b0dd21c0e1d183bd070e01343c580bd01a220ac5f2870300b6058c0364993998231cc1ba837106d60d8c52c8a29001a1ba452d81f303ea31740088bc48dd32a1c0d586e9132604fc58a89b987b60f224c9c6d70daa2d4c5c4857314fd1ba60d585bb0b822dd409f8b1484f30dac1b182fb045609042968535099a0dec13c8669163e318c3748c3084f30dac1b182fb045609042a685490daa1b4c1ba837104f11e3e2ae86d50da21e3c4dc8cb118f232a41b5836305f630e417780e313251e3e36a86d10f1e26e64dc8b50939b1b5c36a8a46937303945ad478f8aba153436a86d106d60d8c17d82290456090423b8643053e038c21b878f139a2cac6368c63137230c2595c59d163f0dec0d58f9e96270bbc61f49cd86f631cc6228be50356016c778478f8a9214ec29a82370f1d26e617789938daa29645148a5b147615c42b78b1e9283085410c46e9835a3ee203ecb570a7614b41b88363057601f423f86e91077007c5a146e78cd61b9a374c53b0a5a11fc09986d10a6a1334374883b13260a9c6398c6b128230c24c9c52d0a6a13343688c85186a31f44a0c6b508b212bc5bf483b8a5a14d4266836b06c60bec36a86d3199631c46418cb9188606ac25782ef166e1b9c59a46e986d60d8c17d822b04820dc415d86e916f501f62b4836306e20aec03e80e506ee14ec1b8801f031a0034085883b007e04a241dc6d70daa0ddc29d83711de6166203ec13306c60dc415d854d0a920ddc29d853500fa007c0718111001a10dc094879380221e3e4c984528dd315342a486d50da60dd41b8836b06c600e435a827998e632140d581d50ea220bc3b7827904fe18246638287042a3172099c36306e20aec6588caf18d22d5463c407d81c6007c006845506d60d8c17d822916f209042b4837105761b441bb853500fa04cc37483db016202a40858fdb02ee1e3c6398c6318622f3c35a82ef01f627344a083c110751e3e1bd82a7071232143c7859d0d6a204c3f985d48dd30dac1b182fb0a9a152436a86d30da21ba46398c6318621ad41778079167e0f242118607165617c458946e9854e31da099c0e3003e003422a836306e20aec6388c43035604cc1ed80b1162a042c02d8fdb17b904ce665859d06f6310c1e2808117ba016c777407d86f60d8c1b882bb0dae00e45bd86b518e631140d581d515e21d5c3e687930dd20e2400285c100b604cc5f2807d13712dee6658c711906310c1778f2096f30d8c1b882bb06d608ac17d80e515a52d5e36a86d10a7e14b41ba836b06c630245f88bfb17ea06ac1bd8b4d04a20fc4115859d05ca0bec5ab8bff16e22dd422a8ac19582190a5bac37b03562bf25b8c4a907912d5e0728b5716b718f45ad4b598b862db2548c6d70da22a445574b578daa1b445a8c4770c852d365ab8c08967709047904b1d8daa1b440208b870ada2d42580cb010c2e2d9a522ca87148a170c53cc6d714f12b3663f8ca9197e03d47a18cb294772a1c36b86d5147619b452d8b3b0ae62c7251dc6d70daa1b4c51d4a7994f22e045a64a878daa1b440208ee9150e15c45ac47af8d061ebc2104a458dae1b545224aab8ade15c45564a47959a291c2b98aaa80e713240394b638cd629325adc54d099210ea569c18d003e2b4c2cd4b5786c60dc415d8bf1180e2fd45aac6b516192d0e070818d022929f636a86d100822e1c2b78a7c8dcf3b8c3734b4181c206340af4ac1853e)) (q (ReplayFast.packedGroup 6 0xbea07bc6130456025c039808d06ee0dc41b18a3b0576290c63689e701ee07743c982f907260e447c386e781c6045207bc38d01ee1b9a521c24500e528ee3098568944b025c2a68f9c902b1fdc40a41b9835206e2419c7f71065252630d8a5292570ddc29f837500ea036a3bfc6d70daa290c559856f1561053e36a86d1156e185455940f580822b442b78a4a812f025c2b383750abe0dc44a08073011a025c2b3836306ea09441158a55012e158c1b1856706e20aec0a7839300e602341ba8251045603d422a83770a760dac17d80e11de9077636a86d113ce09146368c7118e61ad40208b730ade29da0a7c073011a025c2b3836306ea094407a84550ac6157c1b880f7048a0b0c0ee8cbe81ef0dc41b18c6d18e22a1c30d82bb14a503d6039808d012e159c1b1837504a2157c1bb853f06e2089c115894901ea086410f8237037a007406d800d029e03dc1ed892a829f0ddc2968363029e065207ac94907b601cc04680970ace0d8c1ba825104560b942b1855f0efe0e444f382c318da32cc1e481ab095231fc07a8f2e8eff2524039808d012e159c1b1837504a21b5c36889e70efd252604b8a25129103de1c880f7009d28961ba85670abe291a4a4c073011a025c2b3836306ea09442b1855f0da21b9c54883910f2631b465f8245156e1ad436d8cc08f27264c36b86d50f262a1a373c073011a159c1b1837504a2158c2af8371071a0e5403e8c6d197e09140eec2bb0775025e2968073011a1b9c368854d0da6077434882f90aca14ec23f83771f0e29a404b4793948a29c454f40978a5a14fc039808d07e20f142a486d70da63ce4039808d044e1e4c3388097144a024c4a441dd8a5a14fc039808d0dce0fc42b2856103ba08ac0ed8a6f149202e451489e394762a1c2e089e294df1b9c0ee822b03b614ec296856508fe14fc039808d07e215845378a2900fa29ee1ef8ca894df1b5c36a86d30da22c8c5b28b6b16ce2da4537856f0cda330253ac3f107911c0e5808b6a83bb14ec29686e70aca11fc29f8073011a0fc42b085490dae1b4c1b5836305f629ec52480e114523ce4012800d0ac21b5c36a822714ea077454382c313ce170c4c98703148929d60128a7494f7152436b86d31e720dac1b182fb0a7614b4373856508fe14fc039808d07e2089c54883c5079219c40a9892b8f26025e04b809912551b9e039808d06c60dd4128822b0dce295617c8fab18cd1b9e36886d50dce2abc22a8643053e01cc046836306ea094411582e50aba0dac17d80e1145229ec55682c314aa31b2556c6e70aba29ec5148aad00e52abe039808d06c60dd4128822b0a9a1b4c3688aaf0d1e0be42548fab18d231ac4e68f54955f01cc046836306ea1b9c128822b0a5a14fc1f8855d0da61b441b582fb01c228a453d8aaf058632a46608cb306f60f7c55b8b6315690b0e36a82c2955f01cc2ae8aad848a2aae046836306ea0944296853f07e21b5c36a8c6d139a264c5438a4514e3170c3814a458dae1b5453846e780e602341b1837504a214b429f83f106e20aec29d847f0daa1b4c368822b05ca29140998a5d029602e41ef81ab048a0eec55b8ab3156a320c3738cb8948b01cc046836306ea094411582f9148a3eac4e64a5d811a0d8c1ba82510a5a14fc1f8853b08fe04cc1ef8a9093c728ec36a86d313c619b452e856f164902e665880b91995052e0a58c7095032c646424a7b86ea0dc410c821f14f3004479b4a49995232fc22c8cb2948b153436986d10d1e0be42548fab18d2050463849cd87be31a23c9c6d70da22abc3bfcabf0b822b12161c9cd155629242b68a40829731a422c8c6a80fb1b5403e879282833be463540b988b232ea03ec6d514f22e0453d40738a9a1b4c36880730d1e131c03986d10a9a1b4c34880b917ea01f42b28c07035a159c5fd837b0d1e12a417285490daa2ffc22c84210f661f343b9827b04fe18245f38289180902e6368854d0da601cc34784c7042a2c3c14f80730da2153436986910d1e01f42b384a905ca15947d880b9195e3f543bf40b9828201f401080b9001a0934113823f0029050603986d10a9a1b4c34882f900fa15842b3824d017228a42b2853b0a5a11fc58781dd05ca1a3c254829f1f622cac1b88021001a2bf407c817b0a921b541b5800f00aa0a4c053860904fa1dcc3e68733029630fc161814082970dc41b582930a7614b423f8a87148a18545408aad1faa3b3c656814b18a12ab636a899313ce2ab2595cc7918fe31f422c8a44961f14b403e85650ace14ec23f80210172003412682270ac229d61ba837103ca06f4110803f022102e603986d10a9a1b4c34784c70da2153436980730d1e1a4453a80b894e706b413e40f386f60e1205cc07d049a00840f280b9042a01cc368854d0da61a4403e8565190606b40f7824d044e08b41728c5b184e0a140da8f0f04f502e603e824d004207942b385650a5a14ec23f83bb13ce085403e85670aca0934296853b08fe002401085610a7e0dd41b88221017203cc1da804f014e2a44534cfd5191902e6368854d0da601cc34780b90d2101ce03e836b06c629cc126802114d208ac00682fb161e063403980b2961f0dac1b1807d14e6093411582fb14d2008400685650ace14ec296847f031a2bf60868a5b016529ce03e85670a9a152436b86d50da630245fd8bf50b3a) (ReplayFast.packedGroup 6 0xdec0d5859d0fba0e4c1c447dd8b3a0dec0d58b5c84f3167435a82788eff073429f852d07920fc45148a591932328435a8a868e8b32a40e6853f0a760dd41b88caf0c8f1ad410a8219076a2a1a1c9c9e71f3d025e03985350a5a025c33a854f0bce191c6608393079213340708a7b039a025c03986750a5a14d42a785e70c8e33041c983c9099a0384658853f0a760dd41b18251181209141ef8a9f0efe295c1de439380e6153c2f38cb10bc2331c642867501ea14fc296837506e20dac1b183db07e21d14114822b045a09041c9882f0e8e085452a8c5c8e8b007c2f38c850bc2331c0d58fab01c206340068a7714b602cc1208a531e4e0e4a323c09700e6153c2f0867501ea06ac3238ca9195a16742a387dd0fc620ac3fb87450ee231e436f8229045a08546288a5583e6273236fcc7903560b9452a4647812e01cc2a785e7039a19d407a85350a5a0dd41b186470456094436f83c9099a038453dc18d15051b7e115824103560f6c36f4647812e01cc2a7867501ea06ac36a86d105ca3eac070859d14f60f242548153150624e41ef8bff17ea3c143238b74927306ac36a86d10a8e1f7c417878d07260e241228455127129ee04b80730cea3eac2a780f507b629ea541c01f001a02d453fca5b14ed29ee07081ab0a7e14b41f8801f031a003453b8a5b0166090436fc3930b3a1b7a53bc10b0c6e043237dc37506c603840af86fb04551b1e36986d10d8d24e65608bf4812f26d449c80e5039a14fc296837106c60aec51d84c907e2007c0c6800d012e056249ccfab039a1b6c099836306e20aec4da80730dae1b541ba854f0bca08ac1208251127229bc2ce8c851996331c153864d007216ec5884a6f86f606ac2a389b10fbe07cc0fa882f0ea23b34071801f15ea003251fc1cd06c60dc415d853b0a5a11fc1ba8a6e936b14ec296847f039a0dd41b8836314d20aec3348a6f045519a60e6836306e20aec29d852d08fe03d40d5853506d61b6c26681330456090449c82290cd232146228ccb15e202e457c83c7054e04dc3eb89b48cd314b429a86db099a07341b1837105761b5c36a86690dc627f451f8c431972320c17784af166a2ccc2b789b094e3063400f8157021a1ba40064a698a7614b423f81cd06ea0dc41b182bb1f5629a4537c83b04a129a60e68fab05f214ec296847f02660d8c1b882bb05ca06ac53483c90952054c0aa8acd14de0f7c41d8b4c94df073429d852d08fe29a41b1837105760dd45478115169a0064122821f0efd29a60e6836306e20aec29d852d08fe14fc41d8f8894af00647db49cd835a273252ac27b05123072529c2e504f60a246154647853e115432343938daa1b443c6875107120e4c7664a4b98e206b4634837b0da61b4429d852d08fe31ac0a583890f1a20bc3b787ad084210742548a4b04f60b944fc869318e5292e21e86d50da609fc3058c6f0c9a17dc5c24a4780e615447a84a4586f63f541c44a439eca3b3251fc459150517d62fa85f115d528f60398f6a945b1b5436985350a5a06ac36d8fab099a264c6588c79187232b46538a2b85de12bc512cb351dc62cda4c9c0731ea2152c4c943859dbe0e123cdc79b02512796039867518c631ac6188c6d0daa14fc29d85350a5a0dac1b182fb18e6133417784af163e2cd42b683b51635273614381b2932701cc36a86d10c8218fc14f845514c525ce7d586d50da20a9c30d8619186a279459f812f147924e6660893918fd1c3e3e6870e929b06a43bc41dd80e61b5c36a85510b2501f603e8a8681eb0dec1be8ca680e701cc1b8856701ea0dd42af8940812f1ba408540738a5a14fc039808d129a0fc407a81db012e08ac51d81dc929b01cc046852d0a7e0fc404b8a3b06c601cc046837504a20774115494b803a28fa4a4ca2d012625320f1ca2b0126252a0f0c6d50da2078477f803883c3185430d8b0281f30ddc29f837501ba003c06d40f5812e01cc046853f0a5a03d42b0856707e227346548a7b18fe289407c81e103c628ec0d68073011a0ddc7c38c3f00ba2c54495c455022903e607a85610ace14b429f8073011a0fc44e68565197e29ec51289490da2089c115899303ba0be466086b5008229dc55b8025001a0794495894d01262ee44b980f900a928960718096939b03d42b3852d0a7e01cc04683f10aca273465783df129203da4e6c0f50ace14b429f8073011a0fc44e68a8701ee28941ef86b51961273607a89498ace158451440f580e602341ba836304a203d249ccb1314ad0e46326862081ef1b5c52280f70ae615bc5a240f78dae1b545b68571168d01f64a4807c81eb025c039808d0dae1b543688377044e03dc1c8855f0ac631c465f824505860e343bf83c5147619c47c3893901e90e4607b8073011a14fc2968391148e31c42ae83f1139a1dfc636439388aa0a7c321439181ee08ac0398a4318d231c41bd855d139a2aac1d183850f1a20bc3ef8c6303ba06b41c840f781ee0e4c525861306e20d8c15d4a4b812e11d41dd439381ee184c039808d0a7e14b41b88363148e0fc44e682bb0725291e115809700e6023429f852d1f560fc451dc4c907910e4e1c98a9a8f2717c455e43938daa1b4455b8617156503de11580730dae1b5407b855f0b320e8c5218c69139a318c1bd8385035a1e3441787df03ba0e4617c8a7f18e507761b58363144a)))) (q (q (q (ReplayFast.packedGroup 6 0x2d3452e83df0296091452340398a7614b423f86470a7614b423f86d706e20d8c15d81bd18e6321466580b9054e00e45698b0a837b0d8c1b882bb0a7614b423f803d0a6a0dac00f8b43099a0bec1e3822b04521b8c3eb814b079206ac12089fd0dc6007c5a180730daa1b4c1ed80b112e63d4465c8c831886152c2a984af05de28947a3410783ba041c2a88590820f14fc29d8a57076d0126172822d045101062e385bd008100f66468049007a01cc33a407d842a311a024c03d00fa01cc36a86d30da201242f386c70d1e190431f82e509520a7c22a82b918c631ac07cc1ad1e5d012602480f908aa14b429f83f106f606f465d8c0907be041a0dec52d0a7e0fc41bd859d079212a40de81ad0a8e1f7c3f2882f0f9a1e343d9838907be10845ff41bd86f631f44a08bf481f303e401e86d50da20ae432140f98a5a14fc02483f1007a0dec03e837506c631cc6318c6b04a22fc42ce83df04560b9407c8455020f2dc452640f9835a1b543688ac0809300f403980490572025a07bc3c902a602ea024c03d06f601f44f28c7318c631ac2ce818d01c206b400f800d0092115403a8a770dd2151c0ac87e509522c1203ac1ad00e61b543688641053e19a2024c1ad01c21b54368864314e20a7c4dc403d8da61b4401e80490bd63e6a024c03d01f201f429f853b0a5a0dac1b18ccb198231cc6428107035a311417d822b049a0fc460483df00ba0ed459e80f6807b01241e484a9007a01d465f8cb3180605d61ef8ef880eb01241e484a9007a14ec296847f06f601d41ef8bf517fe301c0d68459037901d602481e10a5a14ec23f8ca10a7e14ec1da80f6807b01241e4853b0a5a11fc07c807d00e605d40f08075007a1a342a741e180920f24254853b0a5a11fc1bd807d18da318c0a58c6b03c206b40dec4210f621fdc3f18a290a8e171c58e41758c8e31ca024c53b0a5a11fc1bd80730da614fc1b883db07e207841268021012e07a41158227053e0b9432387030bc63db40248c7f197e29246598cbd035a09f43b78773105e1f3440887b30c4217d420e40498a7614b423f853f07e20f6c0f08647049a08ac381868d078e178c0398097053e0b9417c8227045a00840f481ef02ea01246418cc5035a09f43b887f70e9208544e68c5a80930dec22c804882eb31f465b81ad04fa1dc43fb8749042a27346294049853e1b5c024800d145206f40408b1d1f6217240ba4049853e1b5c08080b300f6090c0248175163a06b42e4cf050b76172455f470380e614b429f83f107b6078404b829f049a08ac172853b08fe191c17c8227004207a436986d106ea0dc4347854f095206fc7d8822119421c0c63f8a491e5e32ca381cfb105ca0a7c29d852d08fe01cc3d6800d001e1c0a3d6cfb105ca0a7c29d852d08fe01cc08080b301a21c0e1648fd302ea3cbc64a417586d60ddc29a81750daa320461a8c1717a619340b189d68c8f0934115836b06c61eb417d41e180fa31b45258c6281ef078436b86d501ee1f740eb8a91153e18545ac403d80e60dd41b8824d0042025c05d80b7044e07a408081bf001a00f411041e183c21b54368870281f301cc36883770a7e14ec296836b06c6199c07c8647020e0bec1158229049a0fc40ca83c9078a038c1da80250b5a153c215811503ae278c63f8cbf187e300c35a82ef07be2c9a3eec6d50da201045b9856d1695191e03e853f0a760dd41b88c6d0c8e31c203ac073049a008404b80bb020201d23bfc1790dbb08fc114410780e614fc296837506e2039451d83f1049a008404b87ad044e07a40068107037a088401e80b280eb01cc1bb853f06ea093401080b7044a07a40068075029f00f406f40f98cce0dec29f85350a5a1dfc3ee8a49004a03e41158229049a0fc41e483c5099a03840068a2901021b7435a8459150e2ffc0eb83df03c103e63bf87dd004a292429d852d08fe199c1bd853f06d60d8c17d87ad01c20fc400683c901f228a40a98115021a3f6c0a786dd9906301c5ee81ad07be016400286dd1489053e36886b508b22a1c5ff81d707be25240a747dd8efe14ec296847f06f614fc3ee86e3045612a412683f1136a1b4429f853b16d60f7c60183b516391f7629d852d08fe199c1bd853f06d60d8c17282fb0f5a0fc41e484a90fba26d635a8cb9180e25061ef8a4c8fbb16741bd86d116d60f7c3d78bfe8f5b01cc1268021012e07a462c818d15fa00323bfc53b0a5a11fc03e837506e231b4638814b0d6a250453e4393849a2a3a0eac0250229025e126802103d901f61c9807d0db632c203ec07d00e606ac04b839306f61b6c36a854b0da2190414f863f08aa0754417876f0f5a19d42a586d50da201cc31f84550c820a7c6428cbb04fa108417284a9078e16b4114407d86f60e4c0e681ab06e20d8c15d89b51f4e332c540803901c601f422a81d5105e1f7c2a385c70b92298a03ec393012e3e9c660854b039a0dd41b8843b099228a47d5807d045206fc10c474585f208aa1c9c0970a9606ac03986d50da20e4c3a2859d0c8218fc14f845518f219d407a8ca70cd3151c3f28f050f9a27e457f4393812e152c03986d50da20e4c33441d586f606ac0ea4669839a0dd41b1877f0456090412886690b3a29bc65f86b5151119a651f86688eff3eac53480e509921dfa0eac78d0ea20e244f381d48727190431f8455053e) (ReplayFast.packedGroup 6 0x1e60398039077600a40f486d70da6152c2d986d50da201e4568879302db05b464e47938bde17cc32f8a98877700e436a86d10a7614d41dd807915a227e406085e10f2527e665083bb13f11e4e64e84490f2527e6633837106c60aec5868c7687771b5c36a86d30a7614d41b883630776178c2f585e70576319c63b8ca1089232741538a4b154217c455143bb8a961b4c36b85b1007201cc1b8836307760a7c7c98a470576030401383a1194a319c63b8c95193a0f043ce89f91e410eee01c83bb08fa294e5298ca487771b5436883bb0c863282529c6b5194129365bb8a4494972c1c2e18a9c949311d41cf4a478c6e11d42f6406f80b201ba522c5bb0a8d28fe796841e8f3b1b5436986d115962b1c564866d0f3928f60da8a2d8e8e3b440e94a2b87b20f12514c01b03d128962e18a6a93fb0b5c31049e7862a05da4f2c0b113ad278e01481ec93af0d1c0ca49cd80960b7c09449b997ee2fe42a145778c9a15da4dac26701bd264e22c838892e7109450f4969853e07aa4a8c36706da0a5a4a4c31904c60de20e7c2a7039d25061538ec8905f1584417493d8216126c23f4939874a03ca424c459070d20f6204839c905f080c0f4482b88221af2411c2bb0215208616b85f4903f090476644c183ea074a25cc4b90982150a40ec5eb0875204e2b08209055a07aa408cf5d070d203621f841c9017178c402c5530a9d200e21e841e8fef07c40da47f3895210823f5c28703711fa61438ec88fcb0e941c347e38402070a3efc64d0bf11ec63d885468fbb3bb43b98ec88fb70a2476447d98d0a153a3ebc5f90dda1db23eac43f1bb51f4e0fb81b48fa311541ed83a08f9f2ddc3a547cd850a1f123e4c43f051210747968ec880df02fc370870300dd1f1e14387c59d921f0678781b88f73193421f85f88f670df400247b196ee10723d7c5e316dd1bbe1be86ee8f5b0df43d747a58802208a3d0c0730591051e0ce8146830f135c0c3419b833620723cfc6cb103d1e760d68ee2859b1234166479b891a2542247c3f9091d1c4636587108f331b3449e478d8daa3e3a3c4c2d91ed11e1e36a8c5e8ca71b3432946518d9a19420b7c19b02dd1aee36486ba8c9f1b34327469f8d961a7a0dac1a903690e1e1bd8386836f06a40db41b3835206ca067c19f019d032e0cf80ca8bb71b3c2ed411f833a047a08dc19d023504660ce81188d431b2c35046a58d961a9234ec6cb0d391a8e36586a28ed71e243b547858fb21f223bdc7d90f391d063ec8740800b1dec00247758ef61dd2399c7cd0e651c7e3e6871e8e0f1f3438347018f9a1c023c1c8050f491d9e40287668efb20843e0477190421ee23b0c8210f311d7641e87c68ea320f43d0473d90921f12398c7f710191c763fb87308e0b1fdc38e470390261c1237fc82f0fd51bee41786fe8ddb20ac40546e990561fa22a3c7e50a8d14963ed85248dc71f5429246df8fa61492363c7d10a491b163e7852486b71e141ad46c38f060d6a002c6ed000910761be841c88430df421040cd833e0332360c1ad1e0d09ee0d6827a83a706ac0e941cf8356073a0e8c1ab03a10e261bd8388831706640c546bf8da21d8235ec1a70f3d1ac60d3873c8cf7067c54246758d9e25a2338c1a91f2919a60138f988ccb12747c5466385b23e32330c0131e45197e16c8f6c81bf069c06f40d9834e036206bc1a701ad03760d380dc81b7069c06d4173834605ca0b8c1a302e105de0d181768bbf1b5c2ef4129834a04a2323c6d50cc9190636886c48c431b5433145f58daa19822e4c6d50cbd06560d0819487071b4436143778da21b0213ec6d10d7d090e36886bc83c71b4c35841e1863e1f5a0eec8210eb9053e1ad85251eee1e1a0a5c77d06b505061ad87890f0d04ce0c680b4820f008c1d040f58a8e3b4c3f9407d8bd63daa01ec59d155100e601c803d00e61b5c36a80e3020d00e601e803900fa179c51e407d83c201f205cced50e8d01f601c807d0db631a203ec03901ea00f436d8c71029631ac63181ad00fa12a421087b10fee1f8c0a080410a8d01f663181ad00e61b5c36a86d30da21a4c34783c905ca152c2f183db0b2231bc1d183830f1a20bc3b78f0700f900e601e80b9007231e40d68cb10b3a03d401e8c690a8e1f7c417875102662fec12281d103de0772099c0391962167465380f5026631e40d68c69007a25c465685470fc61fdc3b887e50f9a1ecc0a782430dbe0f6c1208a2d0df603842548f4514e104ce01e80b9026600e601c81e1817200f201cc039007a078c639827d18120f7c0f0427d83c631cc01c803d029e090c1ed82411325078e01c803d12e203d429f85350a5a0dd41b8836304fa0fc412883c5079208ac113867109521334172815303ba07bc7b6859d03c60f7c4f389b117e1078e36a893918d62fc46318c6f035a2a5433d8ee303c509f601c803d00e60ddc29d8371003e09f4070818d147a152c3cd8a7684fb00e40a783db007a25c436a86d30a6a14b41b58363099a0bec1158241132631ac6318c6f186206b4515414f803e00f41bb853f0a6a14b41ba83c507921334070818d001a077405a8077029d090e00f803d06d60d8c11582fb01c2063451e800d14fe166a0f0c245132500e601e80b9007106f620185250faa20144018968817301cc36b86d50a7e14ec2a8859116c20eda01cc039007a)) (q (ReplayFast.packedGroup 6 0x16ca0edc1db15f12c3e11a8afd03892a460148a90961b2a1c1e244138826177a583c01104022c1a585c55915712c1e0e3831903912c161018561038e2c0e00381ea960300a41d048f9957206b40d582350ab22c041888317038a16e42d983cb159e23e41018e6a960308d41144aff83962bf6188822895f308d41134af5830a0804578c54903d51f8e00887e295d70c5411448f9952e295420788f895c311f41cf458585c216141104ac78a2219023bfc0290ace0e843bf8ac695bf0b7c0854ad78036081c0f249e38ace278a54ac64d152a15ea4e6c4a513992b4e2b0880a95a3131c40e4acf84560c4c113426f848e09bc1134acd8a220e0a565c2f102ae0c7e18f8228958f2b1c1e44ac98d6a188a563c029078a2a44562c4970e852b0e2f282c88eff140c28583c886430be4349822902b60c843bf4ac185ae27f4323862905912afe11e8abd85e608a255dc23f0dba02240a6c315029a3e0a55cc1ad0352392a55ac56700522ad255bc22706720b4c5584ab583d20b4c1158339156708ac1138ab184d60c4c14d4aad83ca2a7619c822a90a708c41134661835a06ac0d181a1034e318454e866115562f445d78853017e2fcc436c0211545214e55681ad0356318460a853d034e06840d18537034a214c42780e910da00940708aaf821a030c0ac4aad835a06ac6308a9d15562ebc0d181a70cc22f4460a8c33004a058c5548853017e2fca555c1a7034a006c008820100992aa60d381a1154709340594a5b8ac6296a550c02307d602d254fc23f17a12a760d681a918912a6e2d985b5063a2a6627781e2952f102413485de952b3d743f64a918ace0e72544c5490b722a1e2d98a85881e177a541c4951503142c1bc46fb8012001c76a86fb1da20e1c01b81d308aa045c14f811094ff037c53ec267044d29ee16b88210c8e18a43188f6a94e3038c23b85e9086d1e1e170878694df039c243811a94d31d8c1174a63894e0b8c0944a5d894e126c3214587892e129408845838b0e160a52dc02708fa0e824cac4a70c8d25864b08a5101d22652089c5550389043e087800b0225296626383c694af089c19d82289293139c27684388f13022c043826d01b900e601c8948897300e425c474380721d0a2a1c0390f110de601c8542853700e41bc429985360d9414c4a558bbe09a4529c233044d293601c822703d207b411982d306f1292e172822a8fe71fcc51b49cb8262272a523c0591dd927ce28083371f011f2614f84550f9127c64e88a23025e2c824bbc97713e604dc4f84a3f85f208a2514c1ef0af528760d58ad693f307d40e849e1801e3e5a4efc47d05751fce59b812f13bd1c2e385809c8fd73dd436f40f581ea00f21b1c02903d503de07b83628fa33c443d6cf031d911e8612082268ef300940f446ff83563cc479546d78d6a1eb236ac01b00191b4e26483c68da319ac50e461d80520e7a296c2370026071a1b8c01b002208040294185802206121b5c5eb0a9d0d8e35a861c842b07cc0e841858402071a0b6c28d036d030651f827a80f307cc0da80759eb60742039c2230d21010600e89e0807300e410a80c1192a0df40208ca50b3a05b462781a90dae1b4c3f3874d00e6152c0c24073808232942ce8c4f018232541be807906c6090403986d50da20dac35a8ca10c7e115403a8c7686d706a41be8a610fe2151c5bb80730baa0f6c1d0845505871fcc1e442958c9a1872060c041194a16740b68c4f035201e41b1824100e61b5436880c119421ad414a852d0aa23264326891714c21fc47dd803d0fa2187214ac16d189e06a42f786d70da61b441b8836b0a9616cc14a8c77045a0a1c46d8778808301041618fa719290b0e0b68c4f03521b4c368837d1e222c247818f0d0586152c34882e50d8231da161c16d189e1b5c36981858b6608b43f58c76808305b462781a900f20d8c2f780730dae1b441b8836b0a8a0104161818509520f04263829518ee0e8464a828708aa108456f8a4d15c116b623a843a8a7f05e40ac453b87d628aa29acf5d01e50dd611681b486c70dd41b1802300520942296c0730a9d0b0e03c86d70da61b442db85b10446152c348418580f21b5c36986d10d1e06142a58f3880f30dd41b8836b06c608547b880790f4232741ba86db0a7e00e403c80730a9e089c2d683c507d6036c1e384a9045a08ac1728551042a14ec29a852d193226e45eb82c3003a28a40da87471da21bfc7dd879d13f2319c1cf89e308aa0a7c1c88ca10182325407c8c76945301cc0f78efd1452319a4fcc0730daa1b441d1838b0af618fc3268ca08f3b09140e842c399321b5c29f853b06ea0dc411083bf176a2a1c16181f7017e170c499479380ba3bb236dc23f044d18de2ac854e8837109436340f7902a3c4203cc073007201e401481e903de278c14f816d0dae1b4c2a585b3045a08e4627822b036a0b943a48c771e060a1c765407980f200e429f853b0a6a14b41b5836318ce09144dc86db07d6008c11580f705f50eee0d587e080f300e403983bb13c60a7c01481e90dae1b4c2a585b3045a16c436a853b0a6a01e43c98c9d0836328435a89f9194a2b3c2f584490cbe2ae42fb8a968837327403986d30a7614d406085e70c6e32542248ca518ee0e841e0879d0cd62b0c20d8aba93f31e4c64e864d19322c5c63b87c7189d1e4e2f185e114a5) (ReplayFast.packedGroup 6 0xa6a549c60705ba183a0a4c0090292022a3bbc5290a561dda541c285149f06e44d2c04904f525961728228929310142f589490bd6207454184388fbb003c77246bf8bc61a9c34a869106921afa0aac37d1e7d030e17280c08003030c25487dd134a0f040008a4f000226941ed87dd03420694254815512c9293e1ed81a703463d5422a89e9010e2f524f4c1a1034a001c004810c92cb016c38a8c3682ab001c00481551ea9030e2a0852f134a00041bf83f0811f090401e40018002023c52781a7034221b2000c08f134a0f040d381a3010e001c55480c3011e31d42a0852f134a0fc402e83c10346069c0438009000e02243ee81a1095200041118157186d00064f18a4b053e06840d280011e5e055622a810c811f322463289a5078220f41b9836104a205541b9836104a20dbc0d381a3010e004c0078217011d24be7ad879c811f313404781a7018609145d981f1125d023e0d080c3048a023c5d981f113d124c6498802f12c905561158a9302aa277e1b781a106c20694013810b13be0432549ca9300b201745e64a93978e016c5f449a5934a2a4a5aacecd14e62a8e1208a4a952728ac527c0c300b22f52500c10b021e009c23f46d78b3a1b5a377c6ef03a127b60d081a5004a038415c810a93730a7c08749a5834e06844b547dd8fba2f54648805b099230da4b5c01f016925767a780f292af14f40d38541034a0ed402a4923834e068455049198f8209ea37cc1a1034a038c37c487f8bd2153a061c53d0a5e150429b89b88167069c0d081a3034a001c00480b312462464494887f01d225144ab80c302b2251c0988c3692af06840d2810c90ff02cc004887f034e068449481a3124605644a38131181521fe3ee8bd4816702cc60c47dd834e14dc1ec8aba81672f5400780070a7a14bc0d381a10a8214dc0d280b312ba1f7404789ed154626e23eec0070012004c00787dc900b158440247dd834a21fc3308bb3189a1f741728eed0ee61b6437e803703de07c40fb8c65192e15840f5829f18ea0a1476547dd834a06844ae81a312ae055c4b5812f186d02ce5ea800f0026002400389a501661f741428c748fbb06940d0810b053e19841b7836918ea0a4c46987dc8167001c00481a503422f540078bb3021600b400989a50a7a14bc1b781a706d2150429b89ed18ea0a4c1428a01149e023c0eb80b3137126961b781a70342068c1b981a5175a00b40858a931302266410b81d701662d5c4d24a93834a06845d6810b005a0dbc0d3837301ce2d545278a01042e075c0598a9316af024c5f54b5586de0da414940c38a7a14dc0614aaf88ee0aea4f6c009000e14f41b781a103460da429b837306c206947bd8c651766004c6268217183207c44cc89ed12c604b40748c37155e299a5a9c3d90b6e1a241e34b518036081c02a8b3f85aa07aa57fc40b167d049e103812700a908d616c82d103d508462a48211053608d457f4b25895e108258bc18d16820384587c15709d605e2585c3b1003a0e72489c2cf0926047448980cc8dbf0ff426c86de96070b4c13281d7043d2bd6167864e95e3006408a4471867a0654238850908752ae6257841e91e3127424a839e907b0fac1e24413882620f42ef486584d22a5c2098a9090b315842ca484f8aca3dba3f1c6fd00691ac601282b303d9105620a80dc89e713cc7c1452d83d60d04168803883b72ae40ed8b3c86e3006c008837105b60b5457881c886e30134358837084df0efc1cf41e7869614540ca41db961e2ae43308b25048e092c126822303ce0a6c0ed831103ae15640e241e7961e2ae40ff81e70a5a09bc06b452d80361f8c1688af483cf2ae458781c303fe079c00d80110099079e55c8b0f03fe079c137c5590a59079e55c81e70cc209bc2c9c559162d09be55c8b0f038607fc0d68b0b038a0b4416e828f03d6159c2b283b90b2634346af826f1b51164e0d685931a1606b4137884e8b2706b46678d5b1ac6164c6b041c383fe0b6c16a81c3038a001c578484f9b4a36b46d58593874a1934478426f817e213c432803310b1079e5878ab90cc21554101856104de164c5818b4f163e089c11881e6963f091c1118b1e969f08a411582350462092c14d426f95722c3c330826f04722c7a581c5610406155416e82d7160607220f3c2350ac2080c2aa8223105e079c003833903920b4414d4b1f840615541138229160a044c12582d1163d222e11b888a969b2a5c5914b4b847215642da4b498bce18da5a3c5550de52d1659c838294af156c39f488b844e08a452b888a9687157452a4b3f84ce02a406d4b3d847208a259cc349067e08aa54ec34115392cc61a48ac6965f0cfc1bb4b2d81c2387a595c3c507920e741d08ac58a062b12593c2390ab216e2287c50f13ad2c9655c8b238472089a589ca5704a1222e00982370a5a222c58981ca963f0c4414d4b17800e2be61148227038e072c57c8311162d2c4e1888b12963b0be40ae4b198452089c58bc33b1627099414d4b1189e205e2587c1ad035639aa57cc1cb05b2071a47cc0110422071a445c237002614b416c81ca83b706b40d58e6b157208d45858aff15722c2c58781db012e08d458288f9157208d4583801307b60d9c0d68229062a0bc418b8af915222c4444583df1cfd222e0d68da91b2233646c18da5074a058c4454b119ab60f7c6974af98826))) (q (q (ReplayFast.packedGroup 6 0x2ee407d86c903122ccc13081810282146c246884516521a943008b36831306840d1815b16ce2ee45e380fa82df059409681a7127e06944b681a1142a056c0cb81a306b20b0416782c70fb226cc56d862f01f614040b786030c0a1fcc59484e3091a03a4352819b1086019c03486f7151627c420185a7166505be0d2896d059e26cc16087d90a7a29ea0b2c1a512da14f42f7816505820b3c3ec8a7b136505961b485ef034a25b41b7816501ce0a5c56d4165834e24fc0b28a8b04b604b40d2896d02b6065c0b785210a36124c0c489b30e762ed41ad416f86d214dc2f7816f166e078c0d3893f02ca2a2c033825b034a25b429e85410f4a2c6c183851d09ba3f64594802b005a297c1df84490bd6160a183c1a7127e06944b681651516062439b8725023505be183816f136517c629e853708a50c1e2f781a7127e0594545825b060e2ccc365812d034a25b40ad853d06de065c3238bb50f1a162452f8b1b05962e941ad416f8bde14f429b85f108a62ca20b2c5ef034e24fc29e836f06d205bc3f9816504ba098452f8b330f1a26cc2f98fbf15b505960b787f309c6069c49f83071666169c59083fd00d205940d3893f02de1fcc1838b330b4e2c8403481a512da0dbc1b4873910362f0456d430789c61b2c09681a7127e06944b681a1142a056c29e836f032e068c33d84031366191c5da856b0cea201c4048aa50e2e05045e582c114be1f643c3862f163603ec24885010dc505be09681a7127e06944b685a50b5e2ccc590806909c20c1c39c816f0bfe039c56d45ff86de0da45e04307834e24fc20181658f060f3a096c15b0342285409681a7127e06944b6835306aa0c2c0b4830702ca0c3c5458adb166e169459987bb005a17fc52f85ef0cbd1eee0d3893f080606944b6853d019e3f6438b848d0926201c59489b30bb615ac5bc45ff95162b6c0d3893f034a25b4474866106de0dcc015802d005e297c58d8eed03761d2c11081b30b0617fc62b441b8d4a0ff420d40fd84c2100c07e47b78346069c49289c502b6096c130899f0b4a251a2fec1a5034625642fe85ff13aa26bc0758c148ea3168c50d469d87fa01a43638751079d031e0d081a302b62d9c34f844302622bdc07d84f70d92069c49384d712aa17bc0cb86010c0628444ff848d01d20b1c063444382b61a7c4aa8b670bde069c0d08197034624844bf8af709f203ec364869d0c02180c4e189ab09a2123416380eb018f30a42578443177a1eec3db8bc90e561b1c063811e8d3b06840d1897f066e13e40d3892112aa14f41b781a51396286c26a869d107221044238aa50d76184c310856b0cea271c2c585891786265a34fcb670bde056c29e836f034e06840d181a5026e04f448e895315ee03ec33c84f7065a261c4c883030d3e20e44208847154a1aec30986210ad619d44c6858b0b122f0c4ba4987834206940d189530c02180c4c3897b13b703ac61449478342068c4ed812f14650dde0d081a302b614bc1b0837701f614f41b786210fd6069c0d2858b0b1201545e68bbf005a00cc4a34bcd8342068c4cd812f13dd2f1e59a8bc6979700b416580cf02d205025e3c53d06de18840d3893f034a25b42c5858914be2f0e02a802d177f2f0c35a8bbe966b15041b986550bbd2bde297836106ee18ac16449b382b626cc59a47f382b606840d187f295b30cb435d4a078a7a0dbc1b4853701d2039c14b844d15b1277678b81d28e373c6c38d86d8936706840d189dc8fb3056c0d081a315ee281c09889b28b5316a43ec4bc58aca153a563c6950d26179c5634bc184720a720adc1a10346056c61b4bbd87b20f1a5dcc52f06c20e0a5dbc36f06d20a5a51cc3830da31b44339866d14711b463688a149743068c0d081a512a6121c24989890c5a263a51ac72b16be2e820c0c181080609840a7835b02ce1ca408d418184c2060233dc26109260b3c187867b030306040bf835b0e2e1ca451a467b861e138c201826109260b3c0a7852502fa2d7c33d8163028d2ed60d08a1503460cdc19780fb0c5e2bda5d2c7290e2e12445d24bb18a7a068416582c713de28143028786975314f41b781a1109a211435d86130bea17bc3008ba88c5b14bc1b0862d0c8120860d081a3064e0cb450486b98c5e03ea350c1a1034604bc31780fb034e24b420183010a7a065c38c882112be28dc34985ef19921a8442186b90ded18be29783610c5e19025d7c52f06c22eb63208b9707052ea63508a36974b00bc2008ba1823e058c0674b978bce1a525cac1a70342249c1308a16972706840d18a19026227224e5c1a10346272a4aac1a1034606944aa813112b528d633d8163023527764ee812f1469257e09784e3146d1fae0d081a3034a257c09789588ca31b3416784930fd619425c7c1a1034619e433687f2943706840d1866b1397272c50d4b8d88b220325c5c00b098e296421984ed171323c41bc4b87869209442b28640970b1f5472b4b8386fa34525c0c37d1d4909be5b8826e96ff12840944b7d849a07a25bdc4eb02ed2de616e86050c8d037e13680de96eb01740024b73835600125b8c39f080e0e825b7c31905250b262f082c896db179c34b4b6b878e10141e44b6987a21b4a5b3c5e30d4e1a525b2c4090bbd2d8e2f2863696c33d343828f0301e22d7609b827a96b700247d24b598a2a0dda5abc24f0492) (ReplayFast.packedGroup 6 0x23404989a7079e04e41a982ff05ce0bf44cf89af02ca26cc249814b023a00ac016802f1336273c0dd8221053a17f42c1414b8346032c0c482ed011a06844c581a7124a024c4d383cf138a04e417e89af02ca26cc0ad82ff133e16944a380fb07c205fc0b7832b0e421c9c4238aa50892176c2b78bcc827306840d1815b01960624176808d1316069c4928093134e0f3c07d86c907c205fc4e2832b034a256429e836f032e04e428089b30336052c39a88470e4a1aec08e8613091a17d430089d48a03124c1678780879f14bc1b98361170e0e0c180c5a9078d04e61f081a3019606844c581a7124a0bb404989a702b605fc0468189138a04e419581a512b2225c330852f06de065c1b9802b005a00bc4cd89cf1dda0c044d986cd059e052c39a88471eea0f3c22480fb0d0a2e1c2c18637044111260d1837306c21aec30b89b703ae09421f0c1a3019606844c5815b138a04e444b866107c10bb60d180cb138a056c0d0898b0272225c33082ed07c3199c5dc80fb0cee3bba176c1a3019627140ad81a1131604e40d28959034e249444b866105da00ac016899b1dda1d2c1f082ff05fa267c0da89af0cc606ec1ff8bea87c306940d180cb12b206240d3892505da00b44cd802f139e0c044d982cf0d9a27140ad81a11316198409c88971dda00ac195853d06de065c2a0837306b61cd43a08f75079e0f843428583077a087c11085670c6d0f860d180cb138a06844c5832b02b603ec0c5c50103150f3e0d281a3019625644cd89cf060226cc16784930fda068444b815b0cc20da429b81e30bde2ee432980fb065329142bc4301834a068c06589590a7a1e1c5b386030c0226bc4ed89d485db06240b781a3019627140d0898b0656069c492853d06de065c066871705da0c044d985f503361c645b389af173e0bf41ad43018346069c065892502de0694489895885db068c0d380cb124a05bc0668717034a2564176891313650bb60c481a3019627140d0898b0656065c0cd830106b60bfc17e899f135e16ac0b2862505d90c060d180cb138a056c0d086cf0d922e7c4a380fb0d0a167c176c62b0a9d066e0d281a30196256416082c7136e26bc31781648313059c5d786931945059e333852f06c206840d1815b0fe6032c0b389c482df068c06589c50342262c19581a512b2069c492815b032e0dcc291851d07fa100c1fb89f1128e274c2d385a30fe626840b786a3108a050416582cf133626cc2c58b6482df056c29781a103460d8433381678cda04b61c180fa8197056c0d0812d0fd604bc0b3816f01960d3c17688211366124c0c487f312be1c4441f8725023a056c096812f0342069c49687eb02ce05bc065834f05da06244af87f30e22210c5d28a2110822a9419489fb064e2824015802d13de2c0c2b5858d0cea251a0c4c15b025a1fac097816702de032c0d081a3065a03ec19489fb064e28240d3892d060206244a3819b12ee16ac297836106ef0e0c320863b1edd066e2018067045e1da43b187170ffe033c2ed802b005a15ac58189ee831314bc2a0837306c2167c2ef83830de619020b7c1a70342056c096812f125a068c36786cb128e28dc2d185a5144602240348b9a82cf069c0d0815b025a04bc496852f03460d8412d826112ee251c2d28bad034e06840ad812d025e24b413089470346096c4bb85a7144601a42d287f30d261b4436e8be0819706840ad812d025e0c043f5819703460da429b80cb0a32146c243848d092612445188a2f136628843168bb101f605045d48667171e18040f140cb8342056c096812f0fd6068c06582c1059e0b1c50489b3140a18bc07d81650fe6257c3498b8f0e22210c41c884702ce13f4518863306ee1a844a34167834e06840ad812d025e24b40cb86f708061aec4a3861306ed059629e83690a6e1c643018b6d03c5032e0d381a102b604b4097892d06021fac29e8197034615043618a1f06b61e0c3948ba514420594065816f029e257c270816713e2047c2d1802b128e0efc2b580fc82df056c096812f034205bc51041818b1a177a0b7c517011a06840ad812d025e069c496852f034615041b083e1144e0fc41c5838d146213f407d83830c82179c34a85a9144601a41e740cb832e04b41808a1f02ca050442286c30dea069c0d0815b025e24b429781a306c217fc065851700ce01a44bb89f10b5e1fcc3518667147105960d381a102b604b4097892d0602068c1fe840313e2251c2d3897700ce29a2096c15b034e06840cb81a30a820dcc0d28a1512da24fc096816502de06244d986cd092611245b38bb901f60cdc0c0819b166517fe361814f0dea05ac0654449834a25b40c489b309261b340b7812d034e24fc0d08a1502b6065c0d183690a6e1124599867b04c2100c0c08b37066e05f4199832f03c603ec4898aa70fb21a14015802d005e297c58d8583160511260d08a1502b614bc0d1854106e60d84224833701f6177c1c186410be71574290c5e71ed511260d2896d031226cc249816f02ca04b40d3893f032e15041b9819b83360d662b585de860f138c352419b8d9a1e7c3298b37104e16940a0825b151506260b78165025a069c49f81a512da056c29e836f032e2ed40c48b9d0c8e15ac07e8b330f1a162452f8055005a2eea0c4c15b176a05bc0b2812d034e24fc0d2896d034228540cb81a316ce)) (q (ReplayFast.packedGroup 6 0x5f4199832f019a268c3ec802b1605031e0d180cb02b6019c09884f900e2255424986cd0a5e06840cb8361030204744cb80c70a4a1bdc5af88430336267406789bf0b46062409689ca833706040d1836f06d216944e587991f7e26aa067c1a70346248429e854104b601ac067802b005e26f42c683be831306040d185a70b46268435189ca818f032c0ad80670262068c08e8997034e248420089bd0b1a031a08ec15b019604c40c081a70346248427c807112aa0b3c24986cd0a5e06840cb836102ce0ff44df85a313960474096c6670cd604b208ec1310346069c490819712aa13e40c0816707fa26fc2d189cb0b4e268401686a3107e1c9408e41818346135426989cb0b4626fa0b3c02d04ba051e0b7852516be0332073c1a7034624840cb851d07fa26fc2d385a31342272c0a088450d45019e038815b01962554167853d034e06840d18537124e25fc07389eb005a059c0a383fd0806283450b85a712ee0c2c03382cd08a628420b3c1a101ce27ac0d3892700e2032c0ad852f06c2059c1fe8403141a285c32083830b462e5a0b3c9550342069c493802d04ba068c4bf84d7059e124c366852f032e0da429b8361146a21144048525095a1c444e581e30d0a047c50b80c71ed61574320411f8ade19d2073c1a1034e249c0ad81a30a820dcc0738b9504b625dc2d38a0d07fa051c08f85de81cf032c0d081a312fe135c0d3892700e2056c4aa82cf09261b340cb80e701f613dc0a58a0b0272059c0a383fd08060fdc5068a17141e169c2d18a9712ee272c4fa830b0d460cd44b9414782b6032c0d081a301f6059c27b897f09ae01c44aa84930d9a065c1b485370dee210c38889cb03c61a5c2f58a07028d059e1b485370cce078c50d41398342069c49381970ad6163409c414b805e100408cca350a49039e06581a1034625fc26b81a7124e01c40ad8955059e124c366819701ce04642b5811f027306f450b411f8a5e0d842bf86410a420e0a08cc1a1034625fc0d389270a820dcc08c85df142d0466297836f032e0dcc1b084030a4a28d432083830056179c10f82210aca18da073c1a1019614bc1b084f5142619041c186350c720c0434a40c78a820dcc2ef40718196056c29e836f034e06840cb81a3034a01c409884d7026e249c4ad8a1901ce031c3c386470f1a282c2b58119142e2e5424886cf0cea201c5d286f7058213dc35c87d8818f039c065815b00e204c40d08137143215041b980c7172a162c2ef40c78bde01c40ad80cb026e04c40d08a19018e272c18784d70d4a21045528839108e068c5b38bb901f6286c27b80e7034e249c29e836f023e0d3c35d86130c4215ac2c581190bb6285a08fc5ef00e2056c06581370262068450c80c713960c3c26b86a5108a210c0d18b67177203ec36480e7032e050408f83310fb1047e0d081a512b6069c493853d06de2e94505858f0c4218c456040e78196056c0388131034204dc50c81a512b6069c49384d7034627ac016811f0bde2d9c5dc80c701f6272c50d830f0d4a20fc392879b142218144ff80e71851047e0ad80cb00e204dc0d281a10262286429e836f0bea191c2ae8f6b0c52189c08741198806100450b8589141501c6065815b0a7a0dbc0d381a302ce110c0a58647027201c44aa89210232047c2018401138e16244de411f834e068c4908997005a097408f80cc8233069c0d18921132e00b412e82cb034225fc1b7853d0c8e15ac0cb8369011a024c04a817d134627040c089c70d9e19d407e880710121ca44dd811903fa06bc145829d135506062ae852f0a820dcc1b0858904a20fc423e861c823f069c0d18921132e00b412e81a112fe13e41b7853d0c8e15ac0cb8537034a1c5c5af88070bb6271c2c48055137a2e64248852509a2114c4e1407186de14f406584430c8e15ac0a5861302b6069c0d081a306d2069409e891d12a606044ba82cb04ba00b4038898d0b1201544c08bbb092210040c4875f03fa07ec0d7819b019a1c4c392811f051a0a744bd419b839a06840d1837306c20234122825112f106260d181a70342247420081a512a6124429785410e2e1dec06683a9011a0dfc1ef83f1130901c60d081a50346056c065813d12a6069c48e802d04ba0b2c441813f0cc2065c36784030cea1ff44038809108e1c5c4dd80cf03fa3d3437087050e0601c45d080fb0cf22b62038c72905961bdc08f84d309a23c6c0d880708273056c065816706de14f422186470ad604e43c3819b034e068c4aa8921138e06244de419b86de14f406584430c8e15ac0ad81a70342068c0d2813d123a254c4c689810313100c33a8491005e201c3bd83aa8303032c0ad81a1034613dc27a80fb0c5a26220b3c1a103462e4c09e898e8297032c29e836f088617d209cc0cb0a7a0dbc0d181391392110c3c641398196056c29e836f0342068c09e898f0d3e1e32065c15b0a7a0dbc0d381a301962714492813904ba09844cd8947029626cc3c6858b166a18820a5c0cb0272056c0d189c5034e2494130894702960d5c0d289590926047406581390f6e1fcc0d181a7124a096c4cf815b138a09844a385a713a2137c1aa8723084a059c351416f82fe05967e4811c8297068c0d3892504ba266c0d289590a820dcc0178181139d04e60d081a30196262c0d28959034e24944e2815b06de0da41b9818905da) (ReplayFast.packedGroup 6 0x2dd20ddc20106e106c60cf86de833706a47764187865e061a0cbc37b16e506261638a6e8303092c55640df81be29fa0becab513c505be123885282cf00845be4165843a0db410d415b8472164a0aac49315e9052e07185ac828f1554582413d89c61c42065c025019501ae19f806a8277009c37c41398ace2c0209bc55f161504b61a58b58823f159c30e411d89461e1a08cc2e3132903f6012881281f7102c06d40e78ab60a440e240cf887e0552066c8310ea5032e2b282b903d9032618b868703c5031e138857f16c901c61b68367052501ae34580678a0e0e0a017c52f0342068c1b0815b005e03ec5d681a10346056c01780fb0196019c09e813700e201ac27a8989018e2ee4342854f0b5608a2063c52f06c218e432040718cce2ee2035c1a10346056c01780fb00e2032c0338137034a04f44a98493034e2474366852f032e0d84066834d064e25f4067806b13221a8c42186f707ee2614563838280d701c4366815b0196019c09b813d034206940d18953092603341a6802f01f60c9c4be80cf01921dac1a881a7123a14bc1b080c7130601ac4bb85ab06ed01ae035822e819f06840d184d509a626444c1852f06c20e0c320863b0b5103360d081a302b600bc07d80710196019c09b81a5027a254c1678493034e2474366853d0a5e065c2a08361019a033c4bb82ff0192135426989911306168c4c680fd0ad615b44c083830c8216a42b183b4819321140d081970346149435180c91321033e0d181a7034224740cb80cf0a4a0ff420189830b4e2632067c1a10346039a066c07102b6032c0338137034206940d1813d12a60b3c0d3891d0d9a065c0678977019a039e26a84d3132216bc4c140cd82b6068c0d080cb00ce04f40cb80710d9a04dc0d3891d034a254c16780cf12ee00bc07d84930a5e0dbc1b98361019a264406486e3154a16942d5898d04c206f408f814f0ad625d417e83830c8225ec34281bb0a9e159410c40cf85fe096c0a040cd80e2056c0658067026e06840d281a3027a254c1678493034e2474366819706061a8c0a0884304c2096c37b898d12ee0ff42d38982805f01c40ad80cb00ce04dc0d081a5034604f44a982cf0926069c48e86cd032e19e427b832d005e264426a83030d46210c42286f702820ff4201825b130626342d38976805f019c19680cb09ee19e4038815b026e06840d281a3027a254c16781a7123a1b3429e81970a8200bc26989830b4616bc4c6897704c20bfc07e81410ad615b442689810d76170430a83b5130a0e2c4c4402f82b6032c0338137027a032419684f70cf201c40d081a50346254c249813f0d9a065c01789810d8a211c39e86bb0c2618544c480cd083212c2066c1a10346220c330853d0a5e11fc1c589850b8e3bba064c1a3034e068448e83fd0806260c2d1898c805f019c06584f700e2056c09b81a1034a068c09e8953059e124c0d3891d0d9a065c017840102c9019e03886cd0196056c0d381a1032e068c4aa8493059e019c2f78b67019204c426b8927177203ec27b80cd005e10040a580cf0dee0d5412d88430d4a25dc2d289ca819b032c0d081a302b6019c5b380c902622ee407d84f7034e249c26b807112aa124c36681970d3a032c0ad80c9026206840d1806716ce2ee407d84f709ae17bc0388955059e124c366854106e6283406680cf0b46272c1ac879e819f06840d38927032e285c5ca8403023103360d08a0b034e249c24986cd0a7a1504015802d13d604e41df40c980ce2d9c0ad80cb019212ac65140c98196056c0d081a312fe19840d3892112aa033409d88891dda00bc016806716ce2ee407d833709f217bc03882cf09261b340cb80c9019e209441386f702820ff420189bf138e169c2d189a0819f1fb416784930cc20ca432940c98346069c490815b01962554066802f137a00b44cb81a112fe019c5b38bb901f60cdc27c807109261b340cb826104b6095406489c7133a268c36286f70b1a16947ee884313961e6408e40cd8342068c0ad806716ce2ee407d80cb12fe13e40d389210bde01c44aa82cf09261b340cb80cd019e271c073835504b626742d385a5137e106c4e540e78346065c4aa81a7124206844bf84f9019e271c19b814707fa039c3a889be819f09842018146819b068c0ad80cb09aa134c4e589bf018f16bc114406780e2056c0658955059e124c36681a7032e068c03384f90262248406389c704c2100c066899d019e051c26a84d3139616bc4df40cf8346032c0ad8067026203344ce81a71242031c4e384f900e2255424986cd0a7a065c2a0802b005e26f406789cb0b5e26fc26981bd0ad60efa067c0cb02b6019c09881a312aa069c490802d132e00ac066899d018e271c201826109f201c416784930d9a0dbc0cb837309aa06f429280cf0ad605041108309037626aa066c15b019603340338131034613442f889c2819b069c0d180cb02b6019c0988921018e271c2018261111213e409d807112aa0b3c24986cd0cc2065c0b381bd0d8a149437b89970ad63f745af80cf06b60c14066811d134616fc77740cd82de033208ec1a30196056c0988889027601c44aa82cf0cc20dbc1b9802b043e2c0c77681cd0fb21dcc13d82a8819f01c40ad80cb12aa124c0d381a300ce04c449080c7138e100c36684f9032e14945af81bd0ad60b3c0b3899704c2))))) (q (q (q (ReplayFast.packedGroup 6 0x16743c047d981c2386219fc6a7067e2d9a3e8c469075e0e6a3e2c6a70c1d1eee1538f2a8f6f3b7479547b18b3a341228fc0090f5608e41b4836f0a3d1eb62ce8cfa8f57002411c8af88f4b0f941f4879f06f10a461b0853706d20bec14847258ac6002c07087248f4308e40e5479f87aa12f41e3479b8b3a37923ccc28905151e4e34c85b28f1b127c22547879eb21d343164375845207cc1ba46f98eea1d3400583e08c7f1be431f478381c237523c0cf11102a2b2239dc47d0e750b360d582cc8ef7195431f4105820a07aa3b5c70d0139089614d8b5705ea0892296c82f0406072429681c68d2b1a5419fc68f067e1902042c88b046e021239bc2a70b8d18ee0d5863a8e4b1cdc065872514b6144c4eb4769869e10ca3afc69904fe183a3a8c2891cc11c9652d87370162032a0d4c1a903e61c923a0c54b0a9211f4322473d86922b3239dc1e70c911236156848c8e6f0ae423e873706051ce61728a728e6f07ac4e6810e8e271b6c38986dc8e6b0a2412d44b986f212e422384328e5307dc329472785262dbc57e47259dba1e72391c00b0a920e845b8854b07d22e2a390c4cb078d18b60f9862c86570cac0da42fd9662132c17e40f58b3a03d238dc54900161c0a38cc711098612ec1544717844e1c4e1728b3a8e230f2429283c688cf119c1d7839e84c3248c130470387d6248c59546f78a92002c37b46f98c8a0d1456646f7869e2e22130c83d07d62a4413081388deb038c74046e5887e107a36fc0e11c4d1b460718e528d73038470d46a58f061b8a351c0e31be91a860718e2e8d3f155c73a45ad8aa237da0d6c1ad0b591a7614385fe83f7038c73340ef83f603ba343c5591a9d1a162ac8e1a8cf73d643ba8b548cc3155c72b408b81c6022a080c28904f5022e2ac81010116394a271c05d1a99022e07181011d0219ec04581a906f6198427181010cdd19ee045867b0d0a016c2c94685820203842ab8e3a8cf704042ab8e0a8b270a140d4837b0b25022e071808b020235a233cc5571d0919de2ab8e328ceb1d3c78686528cdf038471746378aae3a9a2c9ceed0c6d040620c81010b2619b62ac8e4a8b271064080808b06f635640708de71c4e155c742843f079f016c0d4828d0e350c7e0b88163135905c60b88315063d04062ac859302020dec6ed855701c206b472b8b851c360a241e745c78eae1dcc5aa45938202022c6a743cf80b6164a1d5c5590b8d04061d581af035a022c2a58549079e17bc143866105320bfc2ff871f16ee203c336843f171a03c420f85f9083a3c6c098864b08aa35bc50181010c8919b61bd84e31a750f3e0d6808b06f60f3c2ab8d6d09c7016c77643cf8c56155c6fc43ab8aae19b414281ad06f60eac31583cf101e1f9c38f80e11c6610fc2fd841f083a03c433784e3027a115c41c873d096919b60708dca8cc71dcc13d44f3898e0f220a4ca2d0ca5022e04580e509e5022e2a883d914562ef411f86dd0db605242828a9701162d4c26642cd859a1f9a279c0090aa20f64515823f0dba1b6c54b84f28cc30a1c31b45ad850e16b232fc4cb0791194e14281b68ca328b40db463b80ba3bba31bc74b0ee6293a28cc2850a3113ae34a86451d6d022e00483d7078e13ac04546358e8e1d247688f03042a2a8c13d463386f61e4a318c5570aa23ab2317c1f30e961d5c316c1b506560852315c7730e962a0a314cdf90aa637da313c37b16e9189625480c08c3b03846e440f9895203e230bc7950f6a0b0a302c0e11ba118061ef80f2812f2aa42a4824d012e059c55b83fe8bff1d343ba8a4e8bfb093406545f1849a089a2e3c5511ca90eae3a683aa8b7f0ae40f545ad9e220b1c58445a98a0208a22d1c28901dd054600583c102a202d22cfc775106d164e0028b610f6a107a2c6c1f706ab066c1aa4135826a03c22c4c49508950aa6154837907ca0f122c1c3c9078a140c27384cc8a4b0fa415440858346069c0424453887210ec24a84528a471c043a5451d86322bf228dc0b901e5146676487c50ede08b4768881f044d0e1e3ca83868a2f0ce414d42a987a60aa227cc54b0a9213e2280c3151f0513d634484f489e716dc045831709e513e623088f1086d13d618b81e289ab0f245b58a8089a700941568adf03d51346293852908a512b600d81ea8923006c246c20703d5114600d89e0862710dc189843a81bb099c06e431389ca114a044c3130111113e0db87ad0e9111261a4838288870a1c1f0441b8e961dcc1f0c1b703de25a476443cf8f561ed478683ab8eea2a0a1d4c59d1b1d0dde0d487e70e9a07c43fb832b13610dc628883f086b72aec1e3435989760f1a1abc027075a11a41cf43558e9606da1a9c3d914562ef428283f10a66102c55d435184c609421a7c4e509da0f1a1a6c2a701f10cd62328436865f3d745bb82c387120f6c161400f801e3cda196c1f10fee0744195c22d0f410ca61ed8136864f131c52c894907910c262728378860b00741d8839e860711f4180c027073d0bfe2288531089d0bf617c869685db090436d42e7832e1f9a166cf5915f60b2e5518ecc858f3c347818a4e858317e422a829f0c961912154c3d706f10a46266802e85170bbc25780c084c32b141e442118022084212dc1ad0fa109561be87b081ef167407b421d835a1b9210dc1a91e1506660cc89f283f7067432841bd835a) (q (ReplayFast.packedGroup 6 0x3e2378c54106e6177c1b7821f06c2094402b8bef174630044a181f514d6170453640b3852207241bf853d0a5e06840d286f10166210e4cb8a00816707241bf853d0a5e0dbc2a0837306c2210c1da80b3004a007c00c8987043e177c1f8825100ae2fbc5d18c0103ea29ac52085c514c902ce2a0853d03920dfc42183b505221bc41b781a703420dcc0d2810b057225042ad805f843201544c3800d034e069402a80b300be00524a0c1a1034a0a44378810b021a18f47b748438aba154c4c446f183920dfc04586f11086248c2ae8f7e924714f4297836f03420d840d2847f0576043a421c5611efd1bc629b853d0896072404585e306de1bc431088428de30dfc00581a7001206942a0853d076a013c4c385370896022c1b781a306e63dfc2b2821f1832325c5d98c6503ea26644b180e914cd07264c6899501c20a4464481c90ac621120e4cc89132a03844c686f112ce0dbc14885e3001214f429b844b193e3194491827f132218340e486210b02202a491c2a712821dbc7688f2b12462fda4b3c36f06c20aec29e83690a6e156c2258c9f183231941498991054e259a4cac9951911265e29e852f06de06841b081a508fe0aec012810c91d302644744995931a32440d081a5004e277c085810d08aa0a7c07c86f18de20a424c8cc19050a313207cc1a10346055c0ac82e501f1263660c898d1322038464881a1034606943128cab004e042c086829f08aa3b243b98b77084212a40ac462581c206840d1843f02ae056417286248f9306840d2810b0f9204324c6cc37192226344c8c2891935263e00287b4931b0da41b782970a6e14f4226812f087e326a097c1a1034626b45018131025e030248fc0bf02c6247a4c5c0990ee526267bf82918a5e0a424b3c1a3034a2b544b380e913510e1e0028386930f322464b83a5176526160d081a51daa3b441c48ecd08aa26e24c1c0f3000a1e524c0c019009d25fe1b7836900123cd2040c02512fe06844c081a710da324409d808106f632224c0c37d034e06844368081845a0f2c0068bf7010201bc5ea497f834e0684436822d0796038c4bf8c7b17e60df40378a9e92ff038407181a7034221b41168c3717ee3064648805d050a0df44bd41db83b6291a12cc1db04b10e160ed83848f03076c3c042e783b60b9a4bec1db16e925ee0ed8aee8c67076c319462783b6189a364c1db0d91033e0ed80ce92f3076c77740f583b603d207bc1db01ed09e60ed827892ef076c76d46d983b61b62370c1db0dc125d60ed8f4c8fcf076c3f3497383b63c4249bc1db16111f860ed87e09253076c530400583b6001248dc1db162901be0ed806e872f14bc2a0839707e100ce019891a80af069c0d080568133076c776405793ee015c49b80991251015e0d381a100ad014e07f805292db1ad42e64969891607b41a3829a92bf1284087448b83d609940f643438aaa122a18ec3430221078e18e81e28ebb0654363c01f022112d600c810a882f1b1c3ae84b4838f15640e34273882e09ca106c231041a071a28bc4c70d2d0c6e18d8178861b0b4428b425986fa3bb209ec43f02da19c478d80f10bf60964186822f1ee604f23ccc43f0f3124fe01e86b5127d256e15c802503d525662af854e80eb07c403a81b692ab2d7420f4953848e294a4a4cb8907e1251e012810a92270d3c489493f8d0620cc3fa492d9ce239d421f8de0924f1334492c4e70789248601081e484e709cc06d47898bca10e2051c4a30b91021e043840b01461e2248ec54d078e10e421d84ed1227125426a4385874a0e12272c4e5092a140c1bc48f196d63e441e447b785a20b5c30441ab835601643db48e98eae3caa17ec2fd0cbd225e2b18a568cf7155c33d47ff84721c5a25cc5eb097108461068210830b006c0c2451f8ab2147a391c72315a11b261bd8eec843b0df410e41998d9206623d9c54b0ffd1a8607086a083770db40dd47ab83561eca246c01909191c462ac87aa88cf158c23343578abe0d5a182c55f06090c0e2b1830286b70f641ad42a985521314388488b875a1d0a154c711097a0aa2378c5e30de1214e2b182c8909b1a9c34748458aae3dfa421c6a70c0d0216009808490830ec42cb40978042025a41fc561041612b20b3c0210ac2059a083c3eb020d1c0e01187028f5f1a9c2dc452d80160024296478d8d4e2a22296c52d0406158407e836903921ebc14b475f84721a9c2d9467b8bc61e3209fc13f08410826786829f0ebe06d20b3caa9049a0ffc0b3822705ee0824558420188b20a9c33d8616830b2c1c5558201030a08c441f425583b609522a3c1db0a8d20fe0c0829a907303846e646d788b21b5a3ffc7ff0dba2ef427480c88fff08fc3ff452d8ac214b2340cf0310661a0413d475f83de0792340c75f0d0120be2f08bc4904f0ce417d482588b22c92410c59d1c9d207e2ce8e6c85fb0bf43a2462d9da23c34316467d8d6a19f240dc23d05e208a2286c50d0485204e113824915111c5e38b822890130c5c2d9478d8d4e1e32403c43d1e351ffe1ec85b8865708fc36e8bbd07b21a242dc42cb85963c4a0e7c32b1e260b94114822b045a09040da8f5b039d0cae3b7876d1da23c3419581ce86970d2c32046bf8d7e08aa3c6c60f0c120d3c3c647fd847e0f642da478f8b3a1e3a3f9cae30b762b9a3f5c6ab0b61182e356860a8f03) (ReplayFast.packedGroup 6 0xc26184843a9283152c264800108711aee2a5843b004e0c2220ac267082913f627e86ba904f0c44413493b8a72126408f83f081b7099c06d427d848a1ad445d88df069209f2491c2fb0676089a0a4c2a702911dde18b829a8ec30b8414d448f85ee0a6a183c30f060d0fbe1db83ef0eed06c60d88761091d24765ad8714923713b42fac40d06e5022618a808885c7129c17185f48d77186c35d491386220cec14d465f8cbe132c17c8ac691e306440c680b1111708ac56782fa908718945b58475004e0fac1f48435069e1802411c4a3080e0dca40ec18d0215205e74183a51cfd0c7618e81948f930a246ed47af970a394a3d2cdd3050a38aa3d0cdf1050e385a3bfc3b106051d0e1a080388e7314143bb4355821a045425083548e47007c0c6810c8e33009c52447118116153a021c2b908fa010a37fc59d0dfd010e2b18139023e00a40f68363001a010c388826f0b1e071c39e86428e2314a425181c70892190a13bc5410019081e1538276840b0814103829a8def1bc467e8d0305123392378c6f11a1e0a3467346f1850e0a1467846bd9e9e0e22000c001122518f600088f089ab000426a462580022472272c00109c90c36000830c8c0300044a44575800225a22a9c00111150aa600082a88a8700043d2454180021c42112c001044914f6000877e8973000425c453780021bda297c0010e3114b60008722864f0004193452580021492108c0010421147e0008b4e82b700040ad44f980022d5a260c001158911360008b1e877b000455943b580022c621cbc001165505f6000817c872300045264039800200e21c3c0010e850e0e0008f9086f300042a1437380020de214dc00105350c260008549074214145b8843709f20c221b4c567102e1fb432683690b7615dc2ba81ef07460d8c08f829f06df11541c843698c9a00a42b388170fda0a5430f8455053e0e7c1b183a314510d8606d86bd14f90d5616a8128868717ac219431380220d0a064c0c90b650a462ab87ae843b15442cb42178aca0b220e4c2410101071e2f38644834f157c7b541a58472071a0d1c25116450686116897a82af3c340b6413b80b60262084c6fd0db1015e02e84af00ad02ce31387950c0100060008c7481030dec0e880990ead015e1be898f084100be375872f0dc10006000805702763222000c5410a7a015c09d80b3076a02040ab8109004a00bc000837b034206940d18455021e0a7c04c875718ca325c2608bb28347150429e8057027602cc1da808102ae261c0178001025d04262a0853d00ae04ec05983b50102055c4c3802f0002038c0844157834e06944c04109834206940ab810c810306840d2805701c6001c085829f005e27a422a813b016600041bd84c90102261c1c3408186f60202059c057005e042405989e9085615847b5408180220202084c05701c6003401781a1034a007c084810f08aa00040d14109804a015c29e80e306de0d8408482bb0bd225c418941a392360f7c5fb402f86d200bc1b081a300ae038c17d881d08ee072409d852f0a8229d20e4c05701c60dbc0d381a106c2069400f886d1045068e02b80e30342068c0ac415788aa04be1bd83868103262c04040f987be246a059c05701c60dbc0d08361034a001c4f48aaf021502067648a7305ca00bc2638081050a30a41778c0a81030dbc1b4837306c231741778c2c80bf02747b181d080af324402f81c906fe0dec29e836f0342068c1b4853706e60d841c180b30016009400c8057089a0a5c04082e5005e055c00080f9025e30445d38c0d050e07c41aa412f86e60dbc10b843f051204bc5288c2f175607c461640f98a7a15042aa8c19076a261c21f828915b90206059801f004a0e0c02f81c90a7a0dbc0d381a106d214dc2268297183210fc14480f9025e24ec13d8a03185e2fa43b780950126261202bc0b30032007c012800b000e0e0c040805f03920dfc1bd81a10346015c0ab815905ca00045db80f9043a1e84606421d93161b0207cc2890c49015e29e854106e60d8410e855d072e09441de898700ae2fda059c3830102017c0e4853d06de068c1b485410a6e0dcc0d280f901c2022c148844d052e02cc10e855d0bbe191c60c843f051204bc5728ae3187a15bc4b0851f043108767b7829081f307241c187c90342069408580f9021a0a7c22a837b18160874000805b177a2f2207cc1a1034a03e210ec21d013212a43b98739005d0e0e02f8c9a816706840d282b9128e022c427408183920dfc491808106fe14bc0d381a10a8221b41f8408180be14f40e4837f034a0684297847f021e265c070829f124600940d380b5010230ec5fe8cb5183e1f6c3198772810307241bf8923010206940d0853d0a5e11fc087899701c20a44045829f00be14b41e484a901661ed43ba89911d9102061e481c906fe06940d0853d0a5e11fc087899701160a7c491805f09520f141c182e5045608a40eb897f12ae31340408bb2870729cc3b98b77192202ce210841f08b2330c21f8c2480bf07241bf853d0a5e06840d280b301c2210c05980e10342068c0ab82f90166017c00c801f13da07242ab89710a7a0dfc2a083bd0bc214bc1b0854f072e0e0c4c386f080bf02cc4f685e101c207241bf81a1034a042c086863d0a9e038429e836f034e15041b981a50ab6154c1da805e81f3042c0868455053e))) (q (q (ReplayFast.packedGroup 6 0x1f6c3b787730eda3b4438f8f0d0dda3cac12d859d0ab20384720813d1c410a562a58549052a0a7c21f8289037e152c2a4800b0b3a0c0c3da880f0dca10742fd85f90952115434c864b0c320e843228eb707d21a52181c4190bde0bfc21f8289037e04743a6877504f60b941ce83e5150608ac11483ab04c615ac2ef825106ba0d7c1a482970fe50a5614f843f05120df406787e712e6095425487750e62115413d85fb0bf20b9434c86730c96186427541bf8116155c74f8053009a0a242a4800b052a39bc181874d0eea1f6c13d8a83053e0b9472881eb037e08a2181c08b0a96013402985571d3e10fc144837d023a1ed440787e70dca17ec2ce84a90d323a8c1e48b6b06e21a3a14ac37d023a028c14a805d060606a428b430381160c0a248c5590cc10efe2ac8e52852b022c14a411d8e36022c08e83038ab2394208ec08b023a0a560708e2c823b014c14a8551009a0a140458e9d012e17fc73787b503e6194c3e2811c852b022c0d0c0e31d3504762ab8e9e8147022c6d880a30ab23662051c71b01461aec6d940a3835e145c02980a30e361524021804d1b720a1437c880f0aae1ee46db40a38e36367c2a881a103e61c6c2ab8db7073a0f941f4853700a60a1c4aa829f054e36e4026829906061d0421f811d14a1014e37a867900a6368c0708e2700ba10641be866d011639fc2a4800b009a0554146898f083a11545b8839f01460d5c1d781a10b1a342a07bc19b0e95028e336804d051a17bc0d782990832055417f80e11c4e028c0458e7f0dca2ae42548e890a5e0fa41e38d5906e6058c27889ac8147022c1ce8e7e80a7022c38d8e7e809b379c0298dfb0aa20132029cde70d4615642ab85ad1bb637e414380531bc20a9c0f9895480a717bc0d7856b05320df40458df302fa01344328dfb0c9a014c0518aed01ee0e2c5988ae915e6186c2dd825a81ef022c1ce8df280a715ac0268dfb0c9a022c6f9817d0496091c1be8549001600241cf845501ee37f455f829b052a12441028052852b15ac0268dfb06fa33a42ff81f70fde20643f385770b760a52026c08b1be615240058ae10a920b242ac8ddb0342022c6f9804d00863782026cdf9011637cc2a58549001600240f98a5b08fa101c4aa829f0e8219242518647023a046428883bf06be043c4b780a7009925564ee87e88f8b1d24781874b0e3e10fc4aa80f08a2f15440d0c1a10f8a0b94115808b1d3a152c5c080e5073a3a0c718852d16620bbc28b8eb0834306840708e30834306842ac8e5483431f1417282291bee26ec74189b71b6a01740d049bb81161c6c74e47c581163a743e2871b1b691f160708e3100ba038c7528e831bee26dc3e2827a936f0a241428ead0ab639521cec54900160e742a4800b07420f2426083c4935707d43ce477b924608a232ac4b706e5019e32a877b0c8a0d14033499d850e14aa332c6090c1e127c4fe43ef8a2a199401183ee83ab0ae40ea452b83ee06da1f7c52b07dd210e071884293070dec4c1493b894624ea19bc59d0cf9010e392804283170cdc0c542b58e4a0ad24a0c01913391dee2f0877a8e47038439144fd866213f2106c0110419246e07289408d77038c35d4515893a246a27ac4e909e90d2e28a834a88cf007423342e786f60b9a19fc5e3067d26a643289aa84ef056c13b49879f420742167c267162506c624481b082ab379c21f8e808237124c167811b02a91d463a88285050e380a3a8c7511bb91f1612c87728bb7142419e8153032912ce119829a8707097c2ed4319880a261c1c1884c85bb130c1e4419d833a13ec25942918f8a0a442f185570d4e181c16e831904660a6c17b869104560d2401c457d89ce140c1b942918aae178c2a782910bc6155c35386070b6615f449fc40f14a9136e26e84db13b114164a28d1703e6341a25dc505097620461f2837282373f5c08d47c18ac611cc1cc47698f821b022dfc8111345163e0138b70856b0c0c23e855f004e0ae406585bf022a163c1a389a8855f0ad4157829a81b72324439841101b518fe2ce893e8a5b158c2f484730a9e14b431f89b7096e1da24dbc47307d20f942b183731046127c1cf800b130126ce2f4843a935f15640424535874a14d44d149ab8052159c0f449a994b611f42b181c7159a190a1c2c37b0709040e353810292df043c08880e103290fe626c83f907990296052850e928b33fc72a81f51c8100ce1bd8e50805b00b40198944805b00c4016896e92a325440e249a79bbe382c1438dea8f8b178c2ab87c4909b178c42649a386f6151a184c54b061100be02d802e80e301c418649a18a921534306499f87ce0f124cec0e308ca048c088499b923a2d0418a8178932f04445318644820b009c2b38105023d02a620580a8932b15945a449258a12264426680b11249264628489d6931b016c1bd802e931705ec49543118b3a151a186c3110619262636287bd08b9261e282840506e51dee2ae877a930b1b6c3fe8a97145526062f48439086e12dc231837292ff144c51d496982be056418a8b10815302a406e474385a208ac3a1822886c7159c1b1451b874a146c3e945238a4600d24b3c9d7022919461538650929308a411382f505e225224b1c247055a0a6a4b0c4cb1639255e72e82871d7525062a584c9128210ea35dc4750d752526123829a928f17e44a1c6ed126d) (ReplayFast.packedGroup 6 0xc19088a71146186c521444185ca0df46d98e71048a2254220889a88cb0b941be8db31ce20914481890f0883186c7908e8086430df4755813182620c84717418786fa0cec19e8339030d10b61be834b0c822cc41a28187913e232444381871175108e1f48576880f1ad41be8e7103de36cc122879d119e1d4c132825110620d741af8347007a0ed445383db012a0f1403d887a84eb237c13a88da87f303942fc43c387862444479857111690f0e1e188ab0ada22ca1e1c5730ade23ba1c5c2451ce105fe0f9814881d711941e1817f08ca03ac0d8c3c509760f1a0bfc46501d610b41c5856b01d611941be83c302fe06c423e8ea883630df47538eab0716119430981b087870f541e8857d09a905fe2ab817f078a0f1c2a183e5099a29543f5438b81d611941be83c30bde101c7558ea50abe214c2868ea90d6a009c23d83970aee0a2c1f2838b11f6108c27288f71202122422083f8885b11b42bb841d878a0f1c1f285aa87871074075847d078510ae1818e70878703ac232842b0aee0df47548eaf0786069a215c0eb06fa11e42368ea8884705fc0758465099e20441e2441d81d60df430984071d4a15442f68958880f11d407543f38d6a3a221e1c42b078d06c628686b50ad619342e4891681d70df41bd80eb1d3505fe281850b078503ae1bd8c87191603ac29983f316d20f44716899f1b620f141e38a59080e1024205842b085a108c7518abb1ace107432a866108e206c4434885710de219c42a84e102fe122435283f883630dec64580bf0cda223c4498883111a05fc0d8466d86f6191a330c8e310c601a4444465586f607a61778e7e81d711942d581e901d5191e0b18df281d711942d583c681d3240407580e911b60c6c44d46458d6a058c44d446982c6221a232c46908c918de0fc836110e511063d18771088111961bd837d08ca3a6a2ffc83d09ce07e20a5c14b08ea153479444958abe2dc424a839e8bf313243124517897a0f22282c505128a145c0fb8e728beb355466881f51ad516b61e485ab897e19522bbc3d507a20dca29bc05900ba34e228bc1f1128912b67998f2908f617d224ac3ad06e5123636786cb0d9a2e421a0c49512bd0866135876084230b4c58182650682084410c444f9cd627e4685441d82ee0c8c11e85b681470d3c24e837280730924127803901450dbe28580b4838f14ac05cc0b90fc906de22a81c6827b35642a88d6b009a1a1c2468287036e1fa43e3844f0ede1dcc3ba822d03ee07cc7dd8cd11aaa006c2568d67027a0df46b4841d06120dbc6b7413d891a1a1c14381b70fd21dcc3e3822d0eda1bb4786871f1e0601344b9859d1ae20c9c51f8d3b1ad204f46a544ad86f61f9c04b8d310c6616746a58a3f1ae106de343848d050e15446b584ad1aaa07cc0db87470e923b4478186c115460742256c29f091a1a1c2a88d6b0a2e359c2568537012e34c2256c2870a9226740db8cd103de12b229bc37b0e961d2478686331e0624dc6a586c105ca08a411585ab049614da28bc29f0d0e1234143802913c60d8c27581ef036e1d247868f030d820b9428b8d310aee0df435d8d688aef026402e8d4b049608a42d589370a6f197c297c59d1ae1145e2a4870289d7152420d4491809a004436a441d809a1072246c5571ad9120e22a883a88e711644d18b77164910be22c8616883b11cc18443bf809a01021d5c285134a25ea1cec74b0eae0cb20ecc1d90732008c2af801d0556087a1c0c33b0eed02ee00f80ba808b011425a407b80f620aa1b4c2db02510b0627d83810906262204dc08d0256017404d870d0dc2215c4eb885c85172dac14583c6837f06fc3688e511caa0b042ae8e59073a11641ed83c9095210845bb8368873b11641c48f5d06d31cdc725431f87be260a165c3ed06e50b0672a85611c810a5615382ca83f711142318432837f06fc0fd855f009a394c005854f086210bc1e48b6b078e0e7c1f483ad05170f541b941bf8d7206fc72b8e550abe202c72d84af05160f6c1f58d9912e2396472582ef0c7e0904122817d1c810a2e2af800b072d06fe0df87c91c9506fe3ea85ef0256106472a8e4b0516396c1ab8ddb05320bfc297831f1a9d06ce1be854b0a920a2421f873505822032084c109006d05b60b687cf1019047616f8b3e81ef1ef422d408b83e603da026c08b009a038c31b408b81c6022a051c9130451022e045804d077d022e0d785ef009a047404586a30dea0a3414c81bf01c63a6c1ce83e90a2e15ac0518e7100863aa432688d912761722051c28d023a028c12281f3042a3b440d941e987aa13520dfc517009a022c0718e9b0dea1a8c146811d01461a8402e8549035239c437c80430fce3aa40cd836880a7123414d404d8a9206fc14a80530a2e038402186df009a38d433b8685051210fc3ef86f9101d014e28b81e90ad60a540df841906fa15642ab8491073a0f941f4853702fa0a6452a8053008601343d78e5916620a245718ae70fbe16ec4a141e9809a152414a805306fa0a1437c87e70b3a155c08e80a300ba0df40f481ef01ef03dc32941e98a920a1437c880f001607ac0f4829f05660ab476487730eda1c7c786813d1d6a091c1b8cabf053506ce3b7874704f601240d94303848205f214ac053009a047405182950c62124434f824503e619d410a429586fa04740518289052a)) (q (ReplayFast.packedGroup 6 0x17c075809b09e60dec07b8ea3147638b406c824101ba036c20683b70792129473f899105de05844dc8f2110c2038c08681df1cdd058602f80d901ee0dec6d88d13017e28ac6b340db80be026c06d84bf0791036e02f809b1476275c06c80db01bb104406e40db80be28ac075805f01ee0dec6d8816101b2344c04d84f31d4628ec7168c8b190e09041be8d67017e219c43583f5058212ac0b580db10aa2dec0f08aea81ef036402f80eb013613cc1e484bf089203dc29c840d081e10441e9839907361f042af802303b20aac31083c31a2e36d46b580bf030d03de04d80eb00be036407b8107004615342af839b182604e6071843681ef03ac02f80f7004e0e6a07bc05f01d604e404d83c9097e28ec4eb85ab090213cc22480d9048214542a984a3094a105452a81a101ee0b94114823904c616bc0f0850502ca0944246885b1166221445788b1115a227443e83250806137404a819c8343368c6858187017e28ac6ac40f7830e26e47908d9f1a0e02fc5158d5481b300ac02f80eb01b206541e880f6832b00741cd40f780be03ac04d84f306f63a8c51d8e2d1916321c12083d907aa06542948481089203dc1e48e7f09520bbc0d0863f11ca3a8419d82fb0bd2260428e8317009a150446a860f0ea1068612188e111d623b419d82fb03420c5428e83170f7e223446988f5084a17dc183424386f60fd41d387970c221ef40d0890b11fe239c35b833b05f61b8c18a831709b506861be837b09f6117207bc48106f6359c716837d093e37cc0b9816311222254446825f09f60fd407b83a6832b017c2d6809a81b3017c04d840d01b20f641ea83c900be03ac04d84f31476103425f85ab0a2a128c071837b1cfe26040ca40d9875e16b204dc05f1456036420681a106fa0dec74d805f01d604e473882431b66041c0fc85490a9a158c2af84e71d522e0413780df00be0df4075837b1d3604e473881a101b210341218db303f2041c2a4854d09ce158c754855f170209bc1d780470aee141c2618eab013637d2137c4a906f60df474d80230746151455080b70a1209041b983af09462e0c0fa89f90e9e1d4c3748f5f0af6193475382910c0e3aac34c867c84870df402f80eb06f63a6c6b480d907aa090c68a801d075e0e842bb85631d520f2428384c3098a3aac7178df502e61912121c37d00be03ac1bd8e9b027239c46b480d9074602fc1218ea50abe0eb42564243935607d47d040d986fa0dec74d805f01d604e473883990736157c00e802317022e0c6d981f5048a0f441ec8d6901b202fc42e885b03b309940ec41a186fa13b41bd8e9b00be03ac0d0801d0736069624e844a83430df402f80eb06f63a6c79480270abe304c1cd418790d621d42e0887a82c321c447e8095114504b67038dcd05de37a202fc12d00be0f04075837b06fa3a6c0c3815d887610d42f284d0825b017c1e083db01d60df41bd85451d3639fc1ec83d50aee061c56889b30c4a10ec21a8ea31d42152c2f2843d0a2a127c74f8df3051206544b4812d034205840ae82e504f61dbc3b687f10dda1f7c74e85910bae25b20d0c28901e2097c38f831b0ee6236446b86190fb506561bd8df31d423a8c6b38e2d02e6058c177825f165e22220c3c37b06fa0682027c0a7015a013a04dc6b50135017e1e0884300bd03a635a81871216186446f409b81d2220202fc3e901d6017c08f809b075e15da04dc3e901d6017c08f809b17020df41f58db306060e8c0148567080a0f6c001826f170624ec1ec8d6901b202fc42e809d10ee2a5c38488750dfa15bc01a409b86fa0fa4075805f07d636cc18180290136199c1e08405060a12545c183d709de06546b4405f87d2017c2bb419581b202fc31b885d10f21124335887a80bf026c33383eb07d20df41ed80eb0a6236cc738824507b235a40ca8b8100be34541d784671d521ad40d28243119d069635a8b810cce112454b840711ee22dc2b8891480bf000c05f81f500bd06561be8d691b6639c41228003060a12545c18007017e017c0f781f1034a394a07bc0f70f2d061e48b89070c36237204dc3c11086026a0bcc22b044e0bdc32085af0d1d04c66dd8241048a05f473c409b88460fac1be8eab1b66026c0988245085504c6298813103c216a2098c3db00060fac1be8db30a8a04c435985d50ff21c3c04f817b07820be4070815e82630f0409882f90d260c8c1ec817882630f04280869306462ef40bb409b81360df4755813101c22582098c0eb0782108c298818706fa3aac1f583e903ce0c0401384a5021e04341a2804d1ede190204dc0eb0782108c29881870136128c180409b857e03ac1e084230a62061c1be8eab1ef20654754809b0262097a04dc09b11050afe07583c1084614c40c3837d1d560fa40bd830110463de40ca8ea90136097e44a889b0c2a22620cac90f12060df44868f790c2a3aa204dc3eb06fa36cc6498c8f084612041f4840507b603ac001854509ae0654738811f06060eb41d7809f17022e0c38787f90baa17441ec84f70bb235a406c8417017e026a0cac4d706fa324c64780030a8a0914521809f0e1a1c3c3a987f903a217542e882bf09ee0cc412f84b10f961e140a0884b06160c3c27e88b90b5e24220c3c3eb06fa36cc75583e907b615342b385631ce23aa4122842d0d2e061c232844106420bf40ca4321848a) (ReplayFast.packedGroup 6 0x10e400089b280bf0e944ae89f880972134288833e806725e4001c37d06f600cc74d805f107a021c1be803300be323c6498db31d560f141e383db07d212a45a2807b1ce2159c0be804b053e075c740800312b63aa2001c06b00be000c35a803d0c7e23ec45b87f90ff61fd417582e90e1e1dd440a8833013a027c76486230c3e0cdc12e83fd058a13fc24284df029d012e019837d1d0200cc1be807b1ce2021c755805f078a0fa45a2802702fa092c1e384a907b6159c0f580eb073e01ac1be804312de3aa4252804b0d6a18fc1b4827480f700cc1be80871d56017c1e283e9168a0f1c25483db00d63a0403d82e50bb618fc7908ea9053e158c23e86490c86043c2f08a63060a046203dc03306fa3a040e680871d5636cc115822904c609441ae835f153a01ec2b1809b009a153c2f08ea70d461a8414482ef052e234203dc37d1d5601ec754409b84560734114826304a22a741a38027012b11f408a408780be0f1401383e507d203ac02f8359092a29540d880870e4202540be824b048e047c4eb84a5021e0ab41b8409580660df47408b810902017c1e3866700d639c404a88c1118a08ac46584d905ca1a2c2ed83fb1e42233c44f82a70331025602f872113ae025425284a7024604941e18265043d0256075810f053e2a741a88716810f017c39080eb00660f141e3834f07ca0fa425d80a3093e047c04389d7004e12543008a5517020f0c1088340810f017c1e383c50976127c1f483e501460d3c39080eb006601ac45f88cd01360254003801d010e05341154095806603ac02f83c5069e0f941f4806b014622fc1e384bb093e233424a8601012a2e0204dc02700d60df424a8601012a35dc71c817308d2382204ac06b0ada15cc46580c7115101e62dc80e90b6d00ce02f8033107a296402f83c7013602ac03c803300be12fc1e2841d012a111427a8228815701e402f8033078e1074115844509e9026e03c805f00661b4c035809b149622f41e38acf0852176c17d8a9d1ea5026e02f83c500660fa403c805f078e025421385b7034e2a5a04ac05f00661b4c4eb826307ca01e420e80ab0146047c1288a9d068101e602f83c500be025425f803307ca16ac369883d00f2026a050c36704a1026e23083010a9a04e203cc461071a0e3c25280a10a9e10c4034c31d021900ce06e805f078e12dc36983c500d60dec04d84f5164e00cc06d85b70b6208b411e8233047e088c2a88d6702ee23044438e9d00d201e442e8e6f012e03ea06dc05f078e037404d84f5078a036c2dc822701d3154454b40db80be026c369837b1c5a0f1c25b806b047a08fc1118d6702ee191c443409b80be1b4c1bd8e2d01363a8c1e384b7078a08ac11486dd15fe08f46b3817701b50376075805f078e12fc25483c507b6026c035837b0bca155c2a78b451d4603742048b430b56295475084450cb618fc074860d05ca1d0a06ec37b00be0f146f986d31c5a026c751855700d61ff42da8d6702e2058c443822315fe036e0f4866081b30bbc13d409387ce0b2a035c24100be000c1be837b0a8a0f141e3822b044e12a4172806b0126184c06c8c8719163a6c04d86d30bd23a8c71680db133e16ac240846311e203dc06e890b11f61a0c4538915106a13fc1fd873308b6050c3de84e10d8903de2d08b430a9d037606c837b06fa3a6c04d8ea30d6e170c02f83c5078e024c06d88f1133e16ac2318481011a184c48288a508b61f0c0c1818a81b703641bd8093048236c412280cb1cdd0366049805f078a09041be817d107a14b406e40938482017c1be80d902fa20f406d80930d6a04c452c80dd871636ca049c05f107a024a06dcdb9048a39da049c24114a6017c1e286db01f608ac1e385db00d62b3c1be88fb114e21ec0498db31a621b4c0348b7b113503661208227045a017c1e3822b00d60b9425483c507b6000c1be837b0a8a321c6458e9b1d42026c3698ea31c5a1ad447d8683105a20d441487f10e663c342e681450286095c1fd833309c208e436d83cd0066359c3d381b5037205a416281408157118420e40a1809a0c2204dc05f14b1025602f83c680f70a9c13e4077803e04ca02fc07700be03ac04d84f314760dec05080ab04562b3c11382fb00f62ce419c80d91186231c467889f1176217430d80951b72296c6d840d981d6017c03b80a10156026c51d84f304562b3c17d8339044e01ec1bd80d910d622840498db1004e1b9a06cc05f013613cc51d807704562b3c17d8b39044e169c2e585c5122902ae050807700be08ac2ed83c8814301dc02f80bb00ee017c04d84f31476064444540778136036406d80ab082226d405080771e2902ae06d80f700be03ac04d84f3147602ac1bd8ea31c5a39fc177816b053e038c36340ab8156036c046805f01d6026c279837b01ee3a8c51d8e2d01b239fc06e82ef11ca239c27d83f707c61ea43be816b02c20df41bd82a708bd05ae120837b1e4205861268e6e81bb13cc1bd8e7f0792093411184bf089239bc38b82a7053e3a8453186428157036c02f809b09e60dec07b8ea3147638b406e80ab1cfe0f241268223097e112473781870e2e0a9c207829f1d4229742d640dd86f607a443140ab81b6017c075887110a225ac055848710d613ec04d84f314760df41bd845d01c604443e1800d104e1cac42f818910aa13c403f89e681b7)))) (q (q (q (ReplayFast.packedGroup 6 0x5940df8d4f1bb633fc4a28163074a2662027c419006201cc063809f039e013c02d8d4e809f005c0cb80990f2a1ed430b85c7083e115414f84a907920f1c1ed83ed0aee03cc09183a30222043c004804e827f04fc72c409f8062031c039809f00e63964039832b1a9d027e72880958ac61c0a028c3af070d00c6199807306360254063819704b21d5c2e386170542199c6cc8455053e068438681970ff607343ce83df048a07bc4c1809f013a0e8c200817b017a00c412e81ab0ad6014428241ab83fa1d6c0ee8847100213f41c185d2812b0ccc06380731ca2353c0398d99025606ac14f82a71cb2009c2f3856308fa153c324804d03ce025218dc05b00ba34b2161c9a304c72ddc7ae8459058508562af870283f702fc4c341cf887a0a443d741bf837e1c4209ac197085d031e0398e4a81171f746744073866601ca03ec1350dc901ce03e807305da35a2039c07d00e6031c045413f827e0c62063c0c71a760a146b5813183e604c2063c1cf027e031c6b7413f885e116415387370eea29cc5bb813e839f096402483190e961dcc0e7897104c6350a045cd5900fb01cc02d808b06fe0734184807d1d06012475284c70bd60c9c52c83c916d61c442b481fb1d5901f602d808b042a0c6402d8049033a1c142a886f30636131c03e83211d650c6e7628e0d05220a1440342158636016c0ce870504290c6e37a8326842b37ac10a867b052209fc403408b80e6016c12c87730e960c24045831b15063a0a18dc08b00b60c246fb408b8636016c12c87730e962a0c02d8005085e022a18dc05b000a10bc2a886f31bf5073e5418d4482db189c217404981321dcc14380490d81014600c805100122bc2063c13d0de5022e2f98e8680e70ccc063808b039a05b40e78703004620f41f581f90abe12a42828073081a10441cd80b70482115437740738e06157c2b1854d03f20fac41e802301be2a8405b834b063601cc409431b8b5e1a2411441cf839e031c16e81b0839f031c0b6808b06ae0c8c0e785631ede0c6c02d813c839f0c9402d8ccd1a5e34d40f881ce864b0c246d483191b8d0c8e02e8311062a345a18dc30904b20e7466f416d818e0b740b6883d0aee0fac00e87d082db031c16e81b10116031c29c836102da14e41b083231a620c6c6da4323875e0c8c137416d875e157c405830508aa126c02a81ef04de36140b68db684df0174137432383de048c02a41b18aee06c2063c3310666031c09e805b0645031e19980c700b6359a063c08b064a3dbc0634333977a0f6451586dd0db608fc344807886630c94198880b0f663daa198c3250a42022c6b3805b018d0c961928d6700b60c8c2ae8e7f06323a82191c3091d39031e12c8e7f0e6e3a82045c0c705da022c2af8563064a0c8c198831b1ad10b761f482dc866335dc761832b80b60c62191ce9306363572045c2ed1d160bb4063832b1ae6016c1918eb9011637fa195c0c7064b1524195432380b6157475e831981321cda0fdc54d03f60c6429386a9097218e4347432187921574025431d88de0c3e268843285db038c19340c7818e0c3c1768e9b0e063dbc405832b042a36cc02e80990eae1eec75442ed8aa2031a10acd5d1d2a05540ec8dea818f0c3c0638eb903e608542a78f6f0bc63af474589570ca1085618780c71d72013474583111b7a0c6c6b987dd1a3e0bb403a884512ad031e38180c71ede08546e08dc51b4e07cc0a48d88842b3dbc2a785e3048a0c7410a875700ba026218ecec31d263b0415387bb1e2e1fa2063c703018e37046d3831b1a660efc66e82ed00ea0a146c4431b80b60c22063c05d048a031c1df831b042a066c3ab431b80ba348c18ac1f104df09bc3ce40c7848a0174026854b018e08543ab81db1aba022c69f40c780ba1c0c0958e93018e0a7c15380271d861cec04a431180ba0c22187c36b009a0c9a185c2e503a50c2604c862e860f38842b28e3486032a0c6e8417383160c040b94303848a00f2163c189050a0b1c0c543019e062692165c2cb1ba50bae08e8220809301240ef42e984960812166c0cb057200943928a5b012a144c4f240dd850e037205cc0b90fa50b2e14382c58336106a160c0990ee50afe012824d0d622b3c1c842ab83321d340c58f0308850a5e105884084fb08b40ef42798132198a13acf3b10061a02137c0990ead04260bb862d0311000e001810884c7000c1d5408b8006022a12fc0030b1900be001802e84b7000c188425780061bfa09dc0030275076e00181da8487000c16641ab800606aa10dc0030f0106a600181a88423000c31d41e980061cd20f0c00312f9077e001897a83b3000c1e741bd800606f207ac00301e9075e00183ba83a7000c13c419b8006066a0d6c00312ed069e00186d88343000c370419d800625d20ccc0030fcd062e00189728313000c49b418780061f820c1c0030a8d05de0018928800b000c002406f800601ba0b9c003129905ae0018afa82d3000c7924161800606b20a7c00306ed02660018098829b000c10d411583e204520a0c43d052104ce085850f022104c631a8652823f2a544244117822e044208cc455060904560018a1c81f71d7408740f78bd203ae2aa894e81d3179440240dd8006096a06dc003128d031e00188e88157156c04240a3874a359a04dc0031361021e587815e80f71af40e9406b8bd2) (ReplayFast.packedGroup 6 0x10841bd8e44824f206c0be853d12a6092c57f854305360ebc093408384b60cd40a88083055214c40d54083802a009c041415187d628ac0fc883d002a3bec0a8841101bd0cd6130817d0a7a090405483db016e0be6154853106b502de6cc80b719fd057e1c3815e84b7059472841f396ee096a09bc13703e60be42a142eb86fe0d4a0acc81b147613243698b69162205644bf83f080ff007c006824d07fe0afc36d8acf002a01fc31282fb096e12fc54e894107150b3e0718eea82cb00fc1768164856f102c06f429581ca1324035416586fe0a5472d8d990b3a0d4c0b24295807e396c2ce80e300fe386c13683910696353a136c0e30bca2b0c31284b7097e0cd41c5415d81ca132451d8b6b07e2142c0ae426b81ca01fa07ec24101f907562b2802503aa044408e8574836f254c05a41ab977a08fc1ec86db059e2aea0c9c0fd048e206c05a40fd81fa158435883bd0ef104d614f82b1056e12cc38b4107832623c449383c880770934567822707fe00ec54e82ad05f60a6c0c6826d10d900ee15f8561049a2b3c11383ff0bfa3f441c9892105f609ac1af833d0076088207cc005085d032e02c8134807f392c01f80cb1cb601341b783ab0062390435c8abf0666254c05a8d4f1caa016c07c812f1b320f3467f40cb9ca6013435c84af05de1b5c6ed8e590f32395c4b88985131a353a05ac0fd0ac2041a03bc0df00ed00fe1e180b50062063c1b78e411c36152404b82b901960a540128d99091604cc006805d007e03e42c281b68247159415c80cb052a009424582eb026502d672983c31cb6167405a8d990246003c0b2c3451a9d048e6cc83df0b3a33fc0918e41048a0e3472a855d12e23dac3d980b6824736641ef837f019609041a980b7873e353a05ace5b078602d43ee8d4f1bb600bc70d818d016e0f9c1f680d506e612f44b483c681ab048c2358722816f0f2454780770a2e13140d580d508d60dca05ac3c30bfa3bac05a83db07ce0fb45a280b70aba25c47b587b3002902de67f8e4106fe39540b285050772295402f83a5144a29b205ac01f078a0f2451583d101be01dc05b892501690d761ae836704a22b3a1cfc059073d0f4e5a2864287870f0c1d5818f1c360f4c6cc805d01f10f4e0188e41031e386c0b38e5507a633fc097805b0666353a1e9c0311c820f361ff82f7049a2b3c1028921055a013a1e1ce5b1cb20f34729439387260fb41e143cf895e0bbc36b43cd84c6096a1b7c031109e3902066c7bb019a0c0a03fc07f06dd0cd622283348003000421d436f899206344b486d280ff132403f86d28077006425a8af1024600ec1b7847e8787007c0c6893d10750eee14f84828757394c22c8e58874f15942f48025057211dc4cb43a1853e262a1cfc0bf0e1606b2017c2ef005d0e6e22c8ac886070f7c181439987be264a1c8c3910db90e5602d819c80f328ac36d83d9047e01e21c8ca2b07b21b6c5de823f071f13d403c402f895e00ba1c6c1991eb236644d58cfe8717024c2bb83c4825f0e94097438785e214fa1c1c0290ace0df614282c483bf066c3b989a503bd0dee73482a704350dde1558db686931e347bf43018fae09ea083c29b04961ac2034c0e308ea01a4011834907d6041c41e839b0a9a0c0421b434988ea01a401183eb03f20d2441e42d58e4620ec16a8a9d05750dae1638de086c70abc102836286b307d404d43258b3a39e2191c323050a0c921a8ced113f107ce2a881f28697016c01940a1844e08a419d80a112450d261cd84bf00a10d1e02c81dc868b0164019433785823c4a0a5c5191bad01a619b8009000e11d40a5854d07f2189421b84bf00d2128420e85ab078210341cd431d82fa0d141cb414b8012001c23a858f0e3219a41f4814b09920c742d5434584820f6c07a433781c60cda1a0c28501b10ce6781818a866f009c006433187f2246c2a741e18b3a07840cc43258512391a191cdd9050e378a190c01104ed0c76252806880cf1574033413f80b204fa18dc5e90639052e421814a860312741f742f98a5224ea150c5030e710a5e2ab875e830b12440c242958aca256a12ec1af006107f60248e7483e7157c14b41e7850a1e820eec09904b5022e0458d3a839f026431541bf8df606b20d5c18d0e462b2c09084f88353012468c41a781320e720d0c2870ed101b6383806c82933d643ba8294828305046db40318062038c0a441978a160e541f84149864e00c2039c1f5130d00c603980311ca504fe05f83a503ea031e3f181a680e7063c1768073006238ba03fc71500fe2472018c333031e00c40638e1a826307c451e40c7831e00c40638e271b9638c41428130818f00c40638e270402065a063c0c7006204fc0638031034238b404a8e3103e6389c0a48e34834300c46e5413f842a38b2063c18f0062352c0c7813f018e00c40d080591b250686100809906121d2c3b98301032f17cc71a413f827e063e265872105f21d1451f85af0cbe0d24349413f8062389a063c031027e063c07080c6831f364c7168d4b00b202643ab831503521eec67b8e310efe38d20bdc059062904fe01881cd0dbe389c39084cb12d2063c3a28351147d031e39084cb12d2063c51f85af0cbd00c61998030813f0a9c121404f957e0a6c27c8a52806300c400f804f013e0dfc06380730256073400a8171027e17cc00685e70772)) (q (ReplayFast.packedGroup 6 0x10c02080b700d600a42b3808902fa0e5c18e824b048e0f941f48e8708ce0d8c1b9823d0aee1abc2db40898052159c6ac8d0b00b205f41cb80bf0b3a09041ed876b030d010e0058e890083002c0218dbb0ace00a42ce831d1b720b24020407f85de12bc592808914e501b60fb806c808701fc02180b5860a1544105883f0762041407f805510b2003c139404380fe002c021408987420512021c0c70112159c014839707b605f412080f50086159c014839702fa02a431580b505f2066c02e82b51c6902d615a8d6e8113159c014839702fa02a41238d7106ae02d4292823b011208a2063c56700520e5c1ed817d048201641cf8d1d063a346c4b881a880db0164036407f801601fc0058103020e167405b80c7024e05341778d4a820f02dc6b84103801601641c183471bf9010e0218dfa80ff01fc0be82410ace00a41cb83db073e02dc01485671ae2031c2ce82aa818f00a42b3813d1ae235b4417831d1add01fe03f8059017a159c014831d0b3a0aac05b8cd30592335205eccd7016f26142ab839080ff00cc038c59d1a3901b605f80c6808300a42b383768017010473f806d0082368c0be82410ace01347bf800b072e0f6c1f2807f1a160e7c1998d5880db010473f818f05ba05f44eb82470496159c269837080830074020806d1b6202dc569818f00e102de026884f0016254c55f818f00e2178c35f86a706920bdc111829b0f6e079416c82190c1101c674f80711c59025e1638d3c80db01340be82410ace3dfc034800b072e0f6c1f2806d1b6601fc68a839f066635a2036c56700160e5c1f2804d1efe01b403fc39106c202f2036c04d0ace3dfc0368db7072234c40c780971b2501b6026884f02fa092c16e86410ace002c1208f7f053201b40708567072e0f6c1cf807f00ba0ccc6a5407f86fa01246fc406d80d20bfc0be856719d21bc468c843f15ce0aac2dd8ae300da2192020c01d00fe00a42b3839702fa02dc0208aff017b05f4123824b05ba159c55f829b16a20ebc0d840b980b2138a05bc029001a0ccc00a409f80b2012204bc05b009101fe0c78df31b6238b402e81ce80e30174024406d957e06da029c5fd0077008401d85eb098e29641e483ed049a05e201dc02101c600ea01fc59d033100ee03f802184c2014c01f803b00423a041268227045a0ffc17281a11d4d014e036824d0076089c11683ff05ca17f401080531d1e398c0d08ebe80a709340108227045a0ffc17285fd02ca3a1c0d08eb280430084029406d8076093403883ff05ee013c15f854d044e08b417280971ca239fc0d08e9f05221a9c1a7806d089501c622c8165049a00ec113822d02ce02dc01d83cd02ca0934113822d07fe0b940d0805300e1008612682bf0a9a0ffc17b8acf0bfa025c0b386a70041014e12683ff05ee013c04f82bf0a9a2b3c04b81670d4e1edc3048053124102de74180b9079a342a038c167049a089c1168ead01720f3468c406d855a197449082d90c110086010820503ca01c4332403b84c201b47558e8100760bbc2ce803f049a0084113822d016d00ee036866f007501b6130803b00420074126822b044e0b94116806d020602f473f41038bfa040c743859d08e61b7a081c24d044e08b411582e5004202f62ce80b680db0afc2b0824d044e08b400e803b009a3a244c28d7101c2041c6fe8e3710da058c315805b017a01b201fc03f1cb902de0c4820902d5027e17082d7124100ee130803a810704b40e94067874a16fa029c2d904420de414e82710205014607183a6803b0074028825b006239040be82470496159c55f805280a3019c12d801d00a205f429e824107b60ccc05b406b8052159c4d482710825019e12d801d04c201460188e40808b02c44b4401d803a019c022816500d2366c0b280691c3a0784732404582ca00740348e4d1cca019c70e80510b3a011472180e305de01a43ee8d5100d237740b48e6314e201ac21e84a90e5a09b43a84045802e05940348e4d1cca0bbc2ce824d02d60a7c0f28ad7077a0ffc19e886d01c60112033c01d026e00740b280691cca16747268ddd00ce390c034891b052a0fe4731854f054e17940a1406787f20afa028c165003a01a47328e4d1a02020c72180511b3604dc70e82ef00ba09bc19b819d03ea398c0718f031cbe17a423b806b01b2019c3a8405182ca00740348e4d1cca020c721809f1c3a0bbc2ce805102d2398c071801f14e211dc1aa88f11455027e0b2809e828707a4730409f8b3a01a414a809f1cc5020e0b2801d00d239940418d9b026e078470e413780d20572041c01d049a1b6c028c015059d0076725825b0106050c0a88e5b0b3a007402881371b3901466ed8d990f320bbc7208e57048a00bc7908d4f054e0efc72c85630e7d00760a18e5b04b6020c00e80510ace05f41cb824107b606f4166831d1cd106f617784af0c7e0b3472c41518286096c1f583c9012a09842548e5b1c8239641778f130b3e1e3a041ce4b0106394a09bc2111c89020e09b8e5b0286376c6cc805d05de12bc0de8259033a1ed43b9871d01062ae20a1c0511c3504de12d80510047008c1f581f90542249a076c6eb1ece1e3a041c14301da0362028c08304b6396c028859d026e1e7c0d581831a9e076c6cc4137826e049c1df898480a30fac41e826103f2025425484c500a20654725845503e6) (ReplayFast.packedGroup 6 0x38c2038c0711d363a04144823904ee08a400882e51a2a09ec0fa83a50df61dba074c3c90ab208e41138229014213d41248b0c80e303a414482390a8209dc1138229064e004412082e504f61dbc7818ed1031627e403840e98472150413b8227064e00441208e891a1616741ac40e5827e368a06bc239018e09fc0e281ef0392089a063c23912ca09e2062ccd503b6338204fc09f072900de01b8cd0817b12bc13a40bb8e0e3b9a05cc455069902de0c6883b14ee126c1b440b38012001c0c68a7680e73a0c40b807280ef01dc1e240a392e234aa03bc3d100ed027e3828f1a812f13e414d81910111024654d85df150a14cc0f18b2680a713e4029408981760adc2cd405380a6089a021c18d0eb100f6021803d1a6101f60c6801f021501b60fa83a503f501ae118820f12a1017602d82e680ab165c171805480a708ac11882f50535008e0348022809706ec0054003835e000a01fc053001500ee01d800a80430084005403d80b6364a01bc0a31ad5002e0058165000700f46d18003007a00da001c00b0096000a00dc0891231000e0058003007a368c00d803d1b4636140c7806b1b75006e6d98d93003636ec177859d079e05346dc82171b6d006e6d9837f06a62afc4a98d31003636e46c282850c561c7c5bb8f1b171a050201ec00b0006017401e845101ca0dfc0ac403d801600fc02e837f06a60bb4744859d00790176001803f00ba002c740837f06a6206c4a98d590036016407c8e8680bb00fc00580031c4e01b455f805d03ba3a22036c9530172006e2b282af003607ac17481ec807f002c1bf8353007e04dc025804300d9012e1bf85eb098e01041e48b6b0aca012c1f88197061d01b60ef828503ba37f201fc00b06fe0d4c01f404380ba01646a5403f807e017402c8d4b1a76063c0358d70807f077c0028049050a1e546fc8df50732155c4178dfa807b060c0198633016d000e0018da3007a00fc0018d0b01ca002c1bf804316d20f7c51d83f10a6a25fc7418acb036d00fe001803d0086002c74083df0256060c36f8f5d0712264c22a803f1d0d010e2ce818f1d1100fe15c881b03a9000e0598003006f00dc1638d84806f16746dd4003807e000c01e80358bca0cc2001c0b3007e002c0018033006a010c03689711d523aac1ef803680db060c7ae870100da3a92021c04312e2060c16382631bf5010e2f78183058e3d74380826300da3abc314882e806f03f407a4035858e33a2001c03d0326002c01e803f000601642f7807d00b20dfc1ef859d006a0d4c6be403580b207dc1d2804301e608b43c58791129208a437e8f0d0dd23c0c15e82e5006a00dc29585790af629cc0cf80c509260a0c367822f0eca1d8c7ba8a1f054a193a03ec59d0179000e001897100fa1674755407d800a10bc2ce8eb68007077c1428097000a17bc217807d000618c4417859d1d8d01f603e859d1a4d01f61ef859d00f901b60fb83a5006a024407940438a361f4c0fb83a50122148a001c1ad1daa1b243f6874b000500fe01e8043031e36dc34e803f1b75010e059806d0722010c04f8d7080db002c01e83911a3235b440d806d036e3ab2059c18f007b00f40598e26816f01646a440b3816600f46d140b3801600f41bf80b7018e03a4059803d1a15031e005803d042e02e6743816d1d0102ce40b80b2816f002c01e8d0b1d0a0dfc14c8de7051a0d4c4a98d5902e2035c48f406d874a01b2001c729074a07dc42483a50af6046c00140b5850e0362044c2851b1d00f6012803c80fb0e1468e403d80160dfc03e803d011236041a98536811301746c2403d83ba00f203ec06b007b00f46fe803d00160dfc03e80891b2e016c1a98d368113017471b407d8b26002a01ec03d1b0a00f4005807d016e0dfc0e780b50a9a022205bc285058a010405ac2eb1b2a016c699407d807a364c01e800b00fa159405a862a80fb0df403e8285007a002c6db85e315a63dfc388812309d602d61318db880fb0a1421f862b0e3e2ddc03e403d80160dfc01e80b505da373c67c8285016e0d4c05c40b78092097c71d8ad31c7102d601e80b5016d025e67680971c1102de1768df4816b02dc0054089898e0f245b583f1032e14441a1868f0d4e1342020c5eb0e220c9a01ec00b039a022401e85650ac201046718dd51ba211640ba83a503ee071c254811f0f4a012c1e440418c56098c183403d807a02d41728229045a18ac3e68263053e01040268f6f1c6902d605a803d8666211401e40b5850a09ec3b68f0d050a194c0dc81ef045a06043bc81eb157a258a044c05d0c4e1e5404485650ac202d405bc6330c55022605b82e50c661dcc3a586270f2a01741be83e1050e022415682b3045208ac123823d053502de31987730c4e1e5402e827b14e61b04142829f011215942b080b587323844679809787be0e12044c041009a213c7bf83991c2901060f68133023a04a4294849b12cd00f629b82ca8017007401e8e7f001600f40208d8700d636fa021c287008500062f280010f11010601e8353008101ae14280438b3a05ca020c00b007a3a8c2ce8345012d00f60208da300d6010c02080290ace01a401e831d056a3a5a01ec06b0086022405a80410052159c0be839704820f6c05482f91c4e017412c87f9007a0ad4743408980d602d40208d0b0ace00a41cb83db02fa09041cf8d5880d7))) (q (q (ReplayFast.packedGroup 6 0x39c2036c59d035e00ec039806b0f360a140508e7b04d601ac036805b009209b473e40a18b3a39ec6d0813700b209f40504073835e00ec0398333064901ce0d7803b08320c940c78abf00c6178c14886a70cf610f41a7844b04fe0a4c294835f067e190425480c30d2101c61c8853b03561aac03c406d8b3a3892035c59d1aad018e0d78323125a3784315871f1aaa3c6c710405f871612dc145403984ba00de00e802f806e02ac11c822905ca01c401b855b044e00bc0e6833b0196030407480df04a209940e2827f112e09ec3b78ed10ee609040318207018e074406281f500bd00be01b802f12e2156c11c8227045201cc0e6833b0576018c0ad8541016e073401b80cb005e25c411c855b044e08a4039833b0576018c2a0824909f200e41c080e705e22c9c2d9858b07aa182c225858916fe14a407d402f839a00dc11c80cb00e200bc2ad806300da01ac38b82a71c0a035c706406b819603042ad823900c615040358077031a1e7c5a6815f07822d2a036c02f006e073406580c10472089c120855b00c603940368df2805f01c411c80b3039a00dc06580c10ab6018c017405f9af601646e3402f844e090438b82a71d5e35bc7508d1b005e017c09f83db00ee36e2059c037039a032c0608239044e08a419d855b01ca094413281c504fe01c401b81cd047208a417282270482156c03180c704f61dbc76881d10bea01646da89f919b501c601b81cd01960304059807101d308e411382290676056c2ad855f042a01cc1cb80a106ba09441da85430bba0eb42ca4071839a00dc06580c10166225c11c822704520b94120855b00c601c206fc55b0472018c11481f9107a01ac0a983d101be2a82038ce871d120fcc741859d00e23d6422740b3806e073406580b3018308e41148227052e19ec134828f122502de1ae8251076a17740e28b4b0b660f4430185990b0e0eda059c0e9039a00dc0658239044e39fc05b80b301820924039881b044903a601b8971016503964b885e10196156c11c8063044e01ac124879f1036089414786590c1a0714225858905a614a41e940b3839a00dc11c82270482156c0318d0b1d0639fc6ac805f01660f6c03b806a8197156c11c8063045215042f28ac3064e032c491836706ca147435680e71f52160410f408185221a9c2638081088e18f442640d7840235146798e11027e363205ec2ef0179032e1fc8b62805f3aa471a802f1d6d014e0c68acb0112021c029822300e502de05b8d5881833a046ac8e871c4e10bc02d87aa816f3a0474380cb1b4502062f08657088a181a035c2270ef60924035406d9a7637dc6c2806d19d101ce2ad828f04260712038c7fb106e173c33f85d70f2501ae1b2821f01cd01860c68088806f073403089af0ab200dc6f9832100d600dc69d854102b6035c3ff805900b60a7c6c28dcb103a1e7c03b881b00a60494049406b806e379a032c59d1bf9018e1068011044e08a447c8913039500de1c881cd006e01862ac8239044e08a402282490e0607e410a84f5151101161138229067609441328950806f01c40e680370aaa01ac11c822704520cec12880611d3e08e411482e5044e150421f8e7f051203046b384a9013e0f241e380451c59018611c80370aaa01c40308e8504021ffc06b829f1ada016c03186f3147e38f2031c239044e07342aa806b04520cec12880730472056c2a085551036014c10980b70389018611c8227006e07342aa806b04520cec12882e500e2106417f843f00c6020414480d704f603043b984a90e3e0f240788aff00c2019449a4081887e08e411381cd0aaa01ac114833b04a2020451f804f0426071413f809f1c4d020611c8227039a155403582290676094412080e5124614740e281ef0102016c71340e58472056c2a085551036014c10981c505a202de16d881c80c710fc11c822905ca056c2a08d59051208043ff827b01820a7c6b7877309522d1c19783c911e224aa01bc03700c63a7c11c82290ab23a1406b805b016e13d418b83c7153228fc71940b78472089c2ac8b270b6609a454240739d6a00bc7194063806e01c420c823904ee0bfc11382290022090417280631cfe0a2413d8e9d1a260d443b74063847208a41728227048209dc008815b0a8210fc03182891e4209ec14f87730e3e0cbc2d18455022d018e1dc843f1a163a0c40b81f500e62a3403181be8167342c0728e82806f35b40388419039a10fc13b82ff00220ee46ac85f5006e0a2453381c115b901c603880e90aaa01ac07b8d791d763a5411c854102b609dc3ff80d706260a7c153805900b63b146e18e3b01d602dc059881b044a03fe16f81c481ef155407b82390a82089c114832704820cec07c82e505f614740e281ef03a21d5c3aa8f0301fe04ec7158f131c7903fe6b08f131afd03a603881cd1d4e08e411482270a82156419380f901d21dec5a6880881f303f409b4071839a01c42aa806b0472089c11483130676094407c822905ca089c1208d691d020a2413c8f21040e016c14f8ea91c5e20ec03b879f08d6024a07cc55500d608e411381cd04520cec128854101ee0c9c07c40fd89921b4c0228a3a81f308a41728227048203e41448279040e35bc135805b1c6903e673f8d591d121674135805d1c4d01c60388ea5047235ac741822704520a2412082e5018e081c02d8eaf052a) (ReplayFast.packedGroup 6 0x2362ac8085011a00f601e801a816f000c2a0801c802f005c08440b1802e02f2054c017058d029600b80da8147005c08a409d802e06ca04dc0170485026600b8210812f005c0f4408f802e033a040c017029901f600b825480f7005c0eb4077802e062a03ac017058501b600b816080d7005c06e4067802e05ca030c0170671017600b819880b3016400d404b800605947214029802e16fa012c0170135002e01282ed00150096012837f0096002e048800a804b36c40148567001615640b782390452089c01280b9070207fc11a81c480a3005c0bb404b9b6201446d98db900161564012801708b2002c6da80670096336a028c9950015013e7868045802e0622019c017030500c600b814e805b005c02e402b80b60b02012c20302de08e41148147061a071200dc033002f00c413b80250036011400b802b004a0184039803104ee006c011801d007a00b4001404580c20c94022859d1c6d011604c802d00c201cc022805b0b3a35d2022c06100e60594016805b0a5d00c6012806100e6005c0158015005e0c92016c1a7002d009601c8003004a08e400e4025804a0bb4113822906760b940188559018201140278051005a0ac416982d102260202028c2db01fd00b611380250072006c1768229006215640ad80c1008a092449682ff0a82005c088810b016202941e283c909821a34344802d0a9e02e47d7857f0145009600d803f004a02dc2a08239055a070c113824d0265006e0c7859d00fa014403a822d00f606d43a38ed103a2090411582e500ee01ac00d80c280d701d403e8051045a01ec49781b480a301d4116801700f601f40da874b047e01dc015806d00a201ac2ce808f1b4101f603a823f00ee005c03d802b00da01440f8859d013a207a03bc07b002e00ac03a822d103608fc119879f012e01dc049812500fa0a7c0018131002d02662ce809880f701b400e40518042014401d4075947e089c11482e505ea01ec03a409d9b4202a46ab407b86da0904036803f002e00ac128807b0b3a1e7c039807701260fac092809900fa0a7c790800280f7063400f806d007e038400b802b103e20843cf807300ee07c404983db07d607440928753021a01f4418845508d60a7c03d8e8f01123a4203ac22905ea089c1208a3f00da00fc40d801709f20a6c00e826504d2099c0398075103e0e740f8870f018616746b28059017e02742de8932818716746d7407580da00fc40d8227147e090427c801d04520bd414d807304a60b9400b800300ea030c14283a902f6005a061c01700d601d40f88283050207443a787551e1a3c0c3fb822f0ece16745f18bdf0d860a8c539406d80da030c11c8948818700bc11c8a3f064901b603682d305be01f40ff836d06be068a03ec0e100f9028e4988a6680db1564070815b047228fc0e2828f05a20b6c40e82390ab20244022401780da005c030c091007d005e039801700c2028c036859d1a11005e190801680c301840368021012305bc11c8559044e08a422680b9070207fc0e2828f012102e62ac8239150e2c9a054c059039e3792030c0a300c201b42a082390ab2089c11480f906760bec28e8317038a2c9c7d783d114aa080c19240a3805e005a032c38f045101560f7805480c3007401f806d0082207a00bc59d002d012601f80410039005e024806d00c2005c02c8d70802f01b400b8dba80c300fc0394049803a01b4032806d039e3a2200bc06d0b3a3a24024859d00c2028c00e80a901c20a1400b87dd031a2b2c58b82e504f61db478681b9045a089c27c8121103a0a7c38b40a9807e1674051806100e609ac036879f103601242ce803f1c1e2c5c4cd82e5095213141c580d5018602e416a40a3807e01b405140618b3a00fc03680610147000c72440618b3a01b4744803f00e6167400e80610b3a02a405140c38b3a01b475b40a98b3a01b475b859d00da0a9c18c805b0151028e0368e3f054e052a030c06d012a02640308e3681330594732406180da018402d8d7080c301b404c83090e961dcc0308a831c250186036897103ce077a024c03f00da1ec42ce8d111a1201cc66b80610f5a016c18480490632349c0518d2880c301b4030826b1a490186036879f103604ac0618d2104020184695801f01c2063409a80770e7a042c52e8092818701b41f58077004501b6036803f00da02ee05b81ff1646056c11c85410ab2093451f81c3038a0b4409940b782de02da036c03900da09dc0088d06816f147c179848e809712440c28085009502ce2ae887e80c3018467d40a9805e02a438b8713045a1f346a940a98e26351a050c02f1ca209747514081805e39ac017892d1cea39dc6f08e730c9a0a241804031806201b600e800380da018c2fe800280c739ac020c04100da214c2b1870300e601e40fe4041814201b42f98e6f00da02840398041031e018c0d78073031e2afc16485570d4e0a4433d834f089609fc149853906da2d0c1a485b1045a0f2c0dc874b1aaa388405d8de08083063c02084c70a92020418d828b08c60d0c21e8e751aaa38840ec8de081430c941b5407f80b601fa036c1af007601b4735408f80b2066a036c06d035e00ec1b5408980ee06341ed808f011101e66aa80591b3d01b60d7803b1cd606bc01d806d00e71b6c03c83d9177a28ac2748abb03560344054406d80da0bb403981af0076)) (q (ReplayFast.packedGroup 6 0x111400d86070272147439382d9092e1dec2d28598800b000c003801f0012005c0e68073005e01743a6800b0f3e246c51d86d309920fe4021802b0126089c05380ad0f0e08b4002804b036a00540118e98801700240018007003e009c01c801700ba1d340288ed1065a0734039802f001a08b4113800b0ef609041278365057600641ea83c90042024c0578aff002200142a58013002a0094011c3b300a9006625f805f000600bc020894100290036025800d1d19005e003801912e2005a00cc6130012001c00f8027002e1544059855d00323a1473f80450dda00cc38f8f5d0ad60a340aa80a5004617ec32581ef0d3608741d1802901e63a0422b83dd01dd009e05481f90952000c04a8215001e01743a680191d0602f40e9401f8012000c0e680731b4601646ac4019800600e4744400d808a3c3401781b90ce21bdc3d2800d005a358200bc0030152005c741400f81523a1a004c0a9000f379c0018007009200dc017801d04ba01ec03b803300621cbc7818f3b004e384c6778019001e350400481db1ba2362c04a801f1c01009e4b8806d1bf1007e19783bb0135001e024803d000600bc00e80570006097403d804500ee01443978f0d1e063cec768832d003e013c0038cf31baa37bc00c800f00123512003c01f0006014476a8077102a3cec03d8f5f000e157c10a8027072e0f6c02380f5095e09146c0400780a6001c2578825025a1e3a00fc00300a23b4403b881500f620c402e803b003e37c410087bb009900ee0198003005e33cc0078d4503b6363410a803b1c0a1154197401f8006007c0a48ce6803f000c00f803f054e360c122830301ea0ca46f4403f87363cac10d81191b0d007e006818d003e00fc17281d3095200ac1e34057800600bc00e825d006e384c7088ded00ee01441538f031da229cc795821b05de362c22a803b1ba1001e6ea8dcd08b20e6c1c4829f07b60f242c189270a12001a029ccf319c62094675404f800609746eb800304ba014476880451e1a0cb467a800f1a8e0264016804d9b1e08547034049807a00dc001802f003a38240248971000600bc6f589a700cd012601e8003005e00740018e0d1bd60a9c12e8e0f005e028c12b821b19da362422a800f1a7e00ec1958dce807b379c024804d006e000c017801d04ba013c6fb8dfd1bf200044b884c91bf6372c066832b007a3612027c0691c02381c701800112e212a426480831c0901266f38003005e007412e8dfd00ee3c0c05a80491b950136001802f003a00c40014037806e000a025c04f0ce1012613581368013002403f4043801203f2020c0091dd500fe004808680030024000403d8012022a015c00912d100860048624803f0024565400d80121f72003c00915e10016004800c8007000c0028006803700242f284450c1a126421b400b80160f1a009c22907aa24fc064400b878a01941134005800a002c034804a802300242988452801700240028239135e089c11482e50016032c73a80f91cd637846aa8e2100560402005c003000f39c4002c03f01760242001c41900060084002818f0121001620c8021011a002a001ce6b001201240018e6f000e00340088e750156004c4b88e77085e007c03c80048027002402480031cde001c0068e7300663d7453c801f1a0e367c1ef89388023002402480031cde001c00680751cee0214019801f00f21b22003c0490832001c00980111a0e378401e892d0012355473a8289013e388400d809700fa010c03c403d809200f4710809d003500f601e8e73074a012400980411cee01346cf8079063d0136024818f01c901060248013031e39e4739845904c604bc3fc808900f100f60048049002625c473b842f000a027403c80531c41003e004800e807700ec16a4003801200f425483c9078e07e41ed83cb1b3e000c720894b1a0e01041138241073e01c46aa4041845a08dc0378d54807b00f400189af1c8100f602087030079011e07a8aa303a501060238d55008238840348e710ac639dc6f0808f1cea2cf417280ed018239e2020ce6b0082390459e85630a9a0bf473c830b1ced011e031801c807b01e400d402382ae0112004c0e3001202dc01786f50d421a8c368825d050a01847554009816202dc017800901c2038c0268039003a00f47138de71ab23a2402d84af011e3a144298e8701da0b945258229047a011c6d183eb0e0620f42ff802309f2160c2a685af032a0694549404786220c5402b8e830232342a01ec0b70012038401e80e3007200bc00e80e107d61c0c0fc85ff042a02540118583032a249c28481a5075e2a840698047021e0a7c05c89fd00d626847568df902fe3aca004c009000602842a08164801302840178165017e028400482010162097401680a9010235c2058c0c300e502061778081009a00b403b8d450162350a05fc25d014200247448de7095e023c00b8e851d0625c403a8e8680130284004802f003a01d400480e1017e18743c18067002e0a1c30289711ba502fe05486de8013030c00480bf04ee1f6205fc0c300822cb2050c0c301c2028471188391c5200bc0548e1c8143030c73f8df31cde00bc05080bf1ca102c62f080b08187150401f406180c2036205fc061068102f61728374806f005c01b409d80b602ac6aa408580ee1cc479d8085013a3782005c2390be2002a05cc30d0e85) (ReplayFast.packedGroup 1 0xc017801d0002001c00f80270012005c0078e7f00ea3a02000c003000e007c0138017007200bc0e680050aae2b0c2f28001006a15a425f805f0cb6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29907 : (runProg 6 (evenMask 217) (s29907,get4 s29907 0) p29907).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 60] [15] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 60] [63] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h34 h37 h50 h51 h55 h57 h69 h74 h75 h85 h89 h98 h101 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s29907 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3828,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1018,Z5237,Z1018,Z1018⟩,⟨(R u48 Z2048 48),Z6146,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2984,(R Z7259 u74 74),Z2984,Z2984⟩⟩,⟨⟨Z292,Z4119,Z292,Z292⟩,⟨Z1309,Z5412,Z1309,Z1309⟩,⟨Z2242,(R Z6524 u89 89),Z2242,Z2242⟩,⟨(R Z3130 u57 57),(R (R (R Z7690 u34 34) u89 89) u98 98),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u75 Z550 75),Z4671,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u32 Z1522 32),Z5681,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2411 48),Z6797,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3357⟩,⟨⟨Z740,Z5063,Z740,Z740⟩,⟨Z1770,Z5857,Z1770,Z1770⟩,⟨Z2663,(R Z7038 u74 74),Z2663,Z2663⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1041,Z5272,Z1041,Z1041⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z6212 u74 74),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7413 u34 34) u98 98),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z332,Z4223,Z332,Z332⟩,⟨Z1362,Z5529,Z1362,Z1362⟩,⟨(R u112 Z2281 112),(R (R Z6564 u34 34) u98 98),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3181,(R (R Z7739 u34 34) u98 98),Z3181,Z3181⟩⟩,⟨⟨(R u75 Z599 75),Z4757,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u96 Z1560 96),Z5720,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2466 48),Z6855,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3432⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5100,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1817 u97 97),Z5956,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u118 Z2773 118),Z7106,(R u118 Z2773 118),(R u118 Z2773 118)⟩,Z3672⟩⟩,⟨⟨⟨Z182,Z3877,Z182,Z182⟩,⟨Z1148,Z5330,Z1148,Z1148⟩,⟨(R Z2157 u34 34),Z6340,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3047,(R (R Z7491 u34 34) u98 98),Z3047,Z3047⟩⟩,⟨⟨Z356,Z4387,Z356,Z356⟩,⟨(R u32 Z1419 32),Z5574,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2333,Z6672,Z2333,Z2333⟩,⟨Z3260,Z7820,Z3260,Z3260⟩⟩,⟨⟨(R Z641 u9 9),Z4858,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u96 Z1603 96),Z5752,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2485 112),(R Z6911 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3465⟩,⟨⟨Z923,Z5140,Z923,Z923⟩,⟨(R u101 Z1899 101),Z6024,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u55 Z2795 55),Z7152,(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z3719⟩⟩,⟨⟨⟨Z249,Z4003,Z249,Z249⟩,⟨(R u32 Z1221 32),Z5369,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2217,(R Z6406 u89 89),Z2217,Z2217⟩,⟨Z3101,Z7536,Z3101,Z3101⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4515,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨(R u96 Z1457 96),Z5631,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2363 48),Z6746,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3321⟩,⟨⟨Z671,Z4939,Z671,Z671⟩,⟨(R u96 Z1646 96),Z5815,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2605 113),(R Z6989 u89 89),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3515⟩,⟨⟨Z980,Z5186,Z980,Z980⟩,⟨(R u55 Z1997 55),Z6098,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R u113 Z2921 113),(R (R (R Z7217 u34 34) u74 74) u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3832,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1024,Z5253,Z1024,Z1024⟩,⟨(R u112 Z2064 112),Z6168,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2994,(R Z7272 u74 74),Z2994,Z2994⟩⟩,⟨⟨(R Z297 u69 69),Z4147,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1317,Z5417,Z1317,Z1317⟩,⟨(R u48 Z2253 48),(R (R Z6534 u34 34) u98 98),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3141,(R (R (R Z7696 u34 34) u89 89) u98 98),Z3141,Z3141⟩⟩,⟨⟨(R u75 Z558 75),Z4687,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u32 Z1532 32),Z5692,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2431 112),Z6817,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3382⟩,⟨⟨Z748,Z5067,Z748,Z748⟩,⟨(R (R Z1791 u3 3) u51 51),Z5863,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2671,(R Z7046 u74 74),Z2671,Z2671⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3865,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5288,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z2116,(R Z6230 u74 74),Z2116,Z2116⟩,⟨Z3029,(R Z7435 u89 89),Z3029,Z3029⟩⟩,⟨⟨Z336,Z4259,Z336,Z336⟩,⟨(R Z1381 u11 11),Z5543,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨Z2295,Z6580,Z2295,Z2295⟩,⟨Z3190,(R (R Z7752 u34 34) u98 98),Z3190,Z3190⟩⟩,⟨⟨(R Z617 u74 74),Z4774,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1574 32),Z5733,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2473 112),Z6882,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3437⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5115,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1843,(R Z5964 u74 74),Z1843,Z1843⟩,⟨(R u118 Z2777 118),(R Z7122 u89 89),(R u118 Z2777 118),(R u118 Z2777 118)⟩,Z3683⟩⟩,⟨⟨⟨Z186,Z3881,Z186,Z186⟩,⟨(R u85 Z1177 85),Z5337,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2183 u98 98),(R Z6358 u89 89),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3051,Z7500,Z3051,Z3051⟩⟩,⟨⟨Z372,Z4403,Z372,Z372⟩,⟨(R u32 Z1426 32),Z5579,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u101 Z2339 101),Z6710,(R u101 Z2339 101),(R u101 Z2339 101)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z650,Z4877,Z650,Z650⟩,⟨(R u96 Z1607 96),Z5766,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2506 113),(R Z6935 u89 89),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3493⟩,⟨⟨(R Z933 u81 81),Z5145,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R Z6034 u74 74),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨(R u55 Z2802 55),(R (R Z7191 u74 74) u89 89),(R u55 Z2802 55),(R u55 Z2802 55)⟩,Z3739⟩⟩,⟨⟨⟨Z262,Z4015,Z262,Z262⟩,⟨(R u96 Z1236 96),Z5376,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u75 Z2224 75),Z6416,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3107,Z7550,Z3107,Z3107⟩⟩,⟨⟨Z472,Z4535,Z472,Z472⟩,⟨Z1473,Z5640,Z1473,Z1473⟩,⟨(R u112 Z2377 112),(R (R (R Z6754 u34 34) u74 74) u98 98),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3325⟩,⟨⟨Z679,Z5001,Z679,Z679⟩,⟨(R u96 Z1650 96),Z5826,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2626 u119 119),(R (R Z6994 u34 34) u98 98),(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3533⟩,⟨⟨(R Z985 u81 81),Z5194,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u101 Z2014 101),Z6110,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨(R u113 Z2933 113),(R (R Z7239 u74 74) u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3852,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1029,Z5261,Z1029,Z1029⟩,⟨(R u112 Z2071 112),(R Z6182 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2998,(R Z7281 u74 74),Z2998,Z2998⟩⟩,⟨⟨Z304,Z4159,Z304,Z304⟩,⟨Z1351,Z5508,Z1351,Z1351⟩,⟨(R u48 Z2260 48),(R (R Z6542 u34 34) u98 98),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3153 u117 117),(R Z7704 u89 89),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u75 Z562 75),Z4711,(R u75 Z562 75),(R u75 Z562 75)⟩,⟨(R u96 Z1546 96),Z5702,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2435 112),(R Z6838 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3392⟩,⟨⟨(R u75 Z767 75),Z5071,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1799,Z5869,Z1799,Z1799⟩,⟨Z2675,(R Z7071 u89 89),Z2675,Z2675⟩,Z3647⟩⟩,⟨⟨⟨Z160,Z3869,Z160,Z160⟩,⟨(R u85 Z1122 85),Z5298,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2128,Z6300,Z2128,Z2128⟩,⟨Z3034,(R (R Z7447 u34 34) u98 98),Z3034,Z3034⟩⟩,⟨⟨Z346,Z4291,Z346,Z346⟩,⟨(R u75 Z1396 75),Z5562,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R Z2316 u37 37),Z6600,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3207,(R (R Z7758 u34 34) u98 98),Z3207,Z3207⟩⟩,⟨⟨Z622,Z4792,Z622,Z622⟩,⟨(R u32 Z1579 32),Z5742,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2477 112),(R (R Z6891 u34 34) u98 98),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3446⟩,⟨⟨Z894,Z5126,Z894,Z894⟩,⟨Z1854,(R Z5988 u89 89),Z1854,Z1854⟩,⟨(R u118 (R Z2781 u117 117) 118),(R (R Z7128 u34 34) u98 98),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,Z3703⟩⟩,⟨⟨⟨Z190,Z3975,Z190,Z190⟩,⟨(R Z1199 u119 119),Z5345,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R Z2187 u74 74) u98 98),Z6368,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z3077,(R (R Z7522 u34 34) u98 98),Z3077,Z3077⟩⟩,⟨⟨Z380,Z4427,Z380,Z380⟩,⟨(R u96 Z1440 96),Z5585,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2349 48),(R (R Z6721 u34 34) u98 98),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z657,Z4903,Z657,Z657⟩,⟨(R u32 Z1629 32),Z5778,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6950,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3500⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5160,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u118 (R u101 Z1953 101) 118),(R Z6058 u89 89),(R u118 (R u101 Z1953 101) 118),(R u118 (R u101 Z1953 101) 118)⟩,⟨(R u55 (R Z2810 u51 51) 55),(R Z7196 u74 74),(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩,Z3759⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4027,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u96 Z1245 96),Z5393,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u75 Z2228 75),Z6444,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3114,(R (R Z7590 u34 34) u98 98),Z3114,Z3114⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4577,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u85 Z1500 85),Z5649,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2389 112),(R Z6761 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3331⟩,⟨⟨(R Z718 u74 74),Z5053,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1654 96),Z5834,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2647,(R (R Z7000 u34 34) u98 98),Z2647,Z2647⟩,Z3559⟩,⟨⟨Z992,Z5211,Z992,Z992⟩,⟨(R Z2028 u119 119),Z6120,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2958,(R (R Z7247 u74 74) u89 89),Z2958,Z2958⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3857,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨Z1037,Z5265,Z1037,Z1037⟩,⟨Z2083,(R (R (R Z6194 u34 34) u74 74) u98 98),Z2083,Z2083⟩,⟨Z3009,Z7398,Z3009,Z3009⟩⟩,⟨⟨Z320,Z4179,Z320,Z320⟩,⟨(R (R Z1357 u74 74) u89 89),Z5520,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u112 Z2274 112),(R (R Z6548 u34 34) u98 98),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3158,(R Z7720 u89 89),Z3158,Z3158⟩⟩,⟨⟨(R Z586 u11 11),Z4741,(R Z586 u11 11),(R Z586 u11 11)⟩,⟨(R u96 Z1556 96),Z5707,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2457 48),(R (R Z6845 u34 34) u98 98),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3399⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5078,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1812 u97 97),Z5875,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2679,(R (R Z7085 u34 34) u98 98),Z2679,Z2679⟩,Z3654⟩⟩,⟨⟨⟨Z177,Z3873,Z177,Z177⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5306,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R Z2134 u97 97),Z6316,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3042,Z7468,Z3042,Z3042⟩⟩,⟨⟨(R Z350 u69 69),Z4347,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u75 Z1406 75),Z5569,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2327,Z6648,Z2327,Z2327⟩,⟨(R u55 Z3228 55),Z7776,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z632,Z4822,Z632,Z632⟩,⟨(R u96 Z1599 96),Z5746,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2481 112),(R Z6902 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3455⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5134,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R Z1867 u98 98),Z6008,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u118 (R Z2785 u117 117) 118),(R (R Z7135 u34 34) u98 98),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3985,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1212 32),Z5362,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2203,Z6392,Z2203,Z2203⟩,⟨Z3082,(R (R Z7529 u34 34) u98 98),Z3082,Z3082⟩⟩,⟨⟨Z401,Z4459,Z401,Z401⟩,⟨(R u96 Z1450 96),Z5601,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2359 48),(R Z6737 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3317⟩,⟨⟨(R Z666 u69 69),Z4916,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u32 Z1638 32),Z5787,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R (R (R Z6982 u34 34) u89 89) u98 98),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3506⟩,⟨⟨Z968,Z5181,Z968,Z968⟩,⟨(R u118 (R u101 Z1960 101) 118),Z6080,(R u118 (R u101 Z1960 101) 118),(R u118 (R u101 Z1960 101) 118)⟩,⟨(R u55 Z2846 55),(R Z7202 u74 74),(R u55 Z2846 55),(R u55 Z2846 55)⟩,Z3763⟩⟩,⟨⟨⟨Z288,Z4043,Z288,Z288⟩,⟨(R (R Z1278 u9 9) u57 57),Z5404,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2232,(R Z6500 u89 89),Z2232,Z2232⟩,⟨Z3121,(R (R Z7596 u34 34) u98 98),Z3121,Z3121⟩⟩,⟨⟨(R u75 Z544 75),Z4589,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u85 Z1512 85),Z5661,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2405 48),Z6786,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3339⟩,⟨⟨(R Z723 u74 74),Z5059,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1658 96),Z5849,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7019,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3579⟩,⟨⟨Z1008,Z5227,Z1008,Z1008⟩,⟨(R u48 Z2041 48),(R (R Z6132 u34 34) u98 98),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z7254 u34 34) u74 74) u98 98),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3829,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1019,Z5240,Z1019,Z1019⟩,⟨(R u48 Z2050 48),Z6148,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2985,(R Z7262 u74 74),Z2985,Z2985⟩⟩,⟨⟨Z293,Z4123,Z293,Z293⟩,⟨Z1312,Z5413,Z1312,Z1312⟩,⟨(R u48 Z2247 48),(R Z6528 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3131 u57 57),(R (R (R Z7691 u34 34) u89 89) u98 98),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R u75 Z551 75),Z4675,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R u32 Z1523 32),Z5684,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2428 112),Z6803,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3372⟩,⟨⟨(R Z745 u11 11),Z5064,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R Z1786 u51 51),Z5859,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨Z2664,(R (R Z7042 u74 74) u89 89),Z2664,Z2664⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3862,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1070 85),Z5280,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2110,(R Z6224 u74 74),Z2110,Z2110⟩,⟨(R (R Z3025 u51 51) u57 57),Z7414,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z333,Z4231,Z333,Z333⟩,⟨Z1371,Z5530,Z1371,Z1371⟩,⟨(R u112 Z2285 112),(R (R Z6566 u34 34) u98 98),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3182 u54 54),(R (R Z7740 u34 34) u98 98),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u75 Z600 75),Z4758,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1561 96),Z5726,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2468 48),Z6863,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3433⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5104,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1818,Z5958,Z1818,Z1818⟩,⟨(R u118 Z2774 118),(R (R (R Z7118 u34 34) u89 89) u98 98),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3674⟩⟩,⟨⟨⟨Z183,Z3878,Z183,Z183⟩,⟨(R u55 Z1155 55),Z5332,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨Z2159,Z6344,Z2159,Z2159⟩,⟨Z3048,Z7492,Z3048,Z3048⟩⟩,⟨⟨Z357,Z4391,Z357,Z357⟩,⟨(R u32 Z1420 32),Z5575,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u101 Z2335 101),Z6702,(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨(R Z3261 u119 119),Z7821,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R Z643 u9 9),Z4860,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1604 96),Z5760,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2487 112),(R Z6914 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3467⟩,⟨⟨(R Z930 u81 81),Z5141,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z6026,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨(R u55 Z2796 55),Z7155,(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z3724⟩⟩,⟨⟨⟨Z250,Z4007,Z250,Z250⟩,⟨(R u96 Z1229 96),Z5370,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2218,(R Z6408 u89 89),Z2218,Z2218⟩,⟨Z3103,Z7537,Z3103,Z3103⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4519,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u96 Z1458 96),Z5634,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2364 48),(R Z6749 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3322⟩,⟨⟨Z676,Z4942,Z676,Z676⟩,⟨(R u96 Z1647 96),Z5816,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2615 113),(R Z6990 u89 89),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3528⟩,⟨⟨Z981,Z5189,Z981,Z981⟩,⟨(R Z1999 u37 37),Z6099,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R u113 Z2924 113),(R Z7224 u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3842,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1025,Z5258,Z1025,Z1025⟩,⟨(R u112 Z2065 112),(R Z6174 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2995,(R Z7275 u74 74),Z2995,Z2995⟩⟩,⟨⟨(R Z298 u69 69),Z4149,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1324,Z5459,Z1324,Z1324⟩,⟨(R u48 Z2254 48),(R (R Z6535 u34 34) u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3147,(R Z7698 u89 89),Z3147,Z3147⟩⟩,⟨⟨(R u75 Z559 75),Z4691,(R u75 Z559 75),(R u75 Z559 75)⟩,⟨(R u32 Z1533 32),Z5694,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2432 112),(R (R (R Z6829 u34 34) u89 89) u98 98),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3384⟩,⟨⟨(R Z749 u11 11),Z5068,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1796,Z5864,Z1796,Z1796⟩,⟨Z2672,(R Z7047 u74 74),Z2672,Z2672⟩,Z3642⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5289,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z2121,(R Z6232 u74 74),Z2121,Z2121⟩,⟨Z3030,(R Z7441 u89 89),Z3030,Z3030⟩⟩,⟨⟨Z343,Z4275,Z343,Z343⟩,⟨(R Z1385 u11 11),Z5547,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2305,Z6590,Z2305,Z2305⟩,⟨(R u118 Z3201 118),(R (R Z7753 u34 34) u98 98),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z618,Z4778,Z618,Z618⟩,⟨(R u32 Z1575 32),Z5737,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2474 112),Z6883,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3439⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5116,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1844 u34 34),Z5970,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u118 Z2778 118),(R Z7125 u89 89),(R u118 Z2778 118),(R u118 Z2778 118)⟩,Z3697⟩⟩,⟨⟨⟨Z187,Z3885,Z187,Z187⟩,⟨(R u85 Z1185 85),Z5339,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R (R Z2184 u74 74) u98 98),(R Z6360 u89 89),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3052,(R (R (R Z7512 u34 34) u89 89) u98 98),Z3052,Z3052⟩⟩,⟨⟨Z377,Z4407,Z377,Z377⟩,⟨(R u32 Z1430 32),Z5580,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u101 Z2341 101),Z6712,(R u101 Z2341 101),(R u101 Z2341 101)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z651,Z4880,Z651,Z651⟩,⟨(R u96 Z1608 96),Z5767,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2508 113),(R (R Z6936 u34 34) u98 98),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3495⟩,⟨⟨(R Z934 u81 81),Z5146,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1924,(R Z6036 u74 74),Z1924,Z1924⟩,⟨(R u55 Z2807 55),(R (R (R Z7192 u34 34) u74 74) u98 98),(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z3741⟩⟩,⟨⟨⟨Z263,Z4019,Z263,Z263⟩,⟨(R u96 Z1238 96),Z5378,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u75 Z2225 75),Z6424,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3108,(R (R (R Z7578 u34 34) u89 89) u98 98),Z3108,Z3108⟩⟩,⟨⟨Z475,Z4563,Z475,Z475⟩,⟨Z1479,Z5641,Z1479,Z1479⟩,⟨(R u112 Z2378 112),(R Z6755 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3326⟩,⟨⟨Z680,Z5002,Z680,Z680⟩,⟨(R u96 Z1651 96),Z5827,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2628,(R (R Z6995 u34 34) u98 98),Z2628,Z2628⟩,Z3534⟩,⟨⟨(R Z986 u81 81),Z5197,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u101 Z2016 101),Z6114,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R u113 Z2936 113),(R (R Z7241 u74 74) u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1030,Z5262,Z1030,Z1030⟩,⟨(R u112 Z2073 112),(R Z6184 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2999,(R Z7282 u74 74),Z2999,Z2999⟩⟩,⟨⟨Z308,Z4163,Z308,Z308⟩,⟨(R (R Z1354 u74 74) u89 89),Z5511,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u48 Z2261 48),(R (R Z6543 u34 34) u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3155 u117 117),(R Z7712 u89 89),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u75 Z563 75),Z4717,(R u75 Z563 75),(R u75 Z563 75)⟩,⟨(R u96 Z1547 96),Z5704,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2436 112),(R (R Z6839 u34 34) u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3394⟩,⟨⟨(R u75 Z768 75),Z5072,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1801,Z5870,Z1801,Z1801⟩,⟨Z2676,(R (R Z7072 u34 34) u98 98),Z2676,Z2676⟩,Z3649⟩⟩,⟨⟨⟨Z161,Z3870,Z161,Z161⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5303,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R Z2130 u97 97),(R Z6306 u89 89),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3035,(R (R Z7450 u34 34) u98 98),Z3035,Z3035⟩⟩,⟨⟨(R Z347 u69 69),Z4299,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u75 Z1403 75),Z5563,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2318,Z6632,Z2318,Z2318⟩,⟨Z3211,(R (R Z7766 u34 34) u98 98),Z3211,Z3211⟩⟩,⟨⟨Z626,Z4795,Z626,Z626⟩,⟨(R u32 Z1580 32),Z5743,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2478 112),Z6894,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3447⟩,⟨⟨(R Z905 u50 50),Z5127,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1864,(R (R Z5990 u34 34) u98 98),Z1864,Z1864⟩,⟨(R u118 (R Z2782 u117 117) 118),(R (R Z7130 u34 34) u98 98),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,Z3704⟩⟩,⟨⟨⟨Z191,Z3977,Z191,Z191⟩,⟨Z1201,Z5353,Z1201,Z1201⟩,⟨(R (R Z2188 u74 74) u98 98),Z6376,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3078,(R (R Z7524 u34 34) u98 98),Z3078,Z3078⟩⟩,⟨⟨Z385,Z4431,Z385,Z385⟩,⟨(R u96 Z1444 96),Z5586,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2350 48),Z6728,(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z660,Z4904,Z660,Z660⟩,⟨(R u32 Z1632 32),Z5779,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u113 Z2550 113),Z6958,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3501⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5167,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u101 Z1954 101),(R Z6060 u89 89),(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R u55 (R Z2812 u51 51) 55),(R Z7199 u74 74),(R u55 (R Z2812 u51 51) 55),(R u55 (R Z2812 u51 51) 55)⟩,Z3760⟩⟩,⟨⟨⟨Z284,Z4031,Z284,Z284⟩,⟨(R u96 Z1247 96),Z5394,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2229,Z6448,Z2229,Z2229⟩,⟨Z3115,(R (R Z7591 u34 34) u98 98),Z3115,Z3115⟩⟩,⟨⟨(R u75 Z539 75),Z4579,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R u85 Z1501 85),Z5651,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2390 112),(R Z6762 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3333⟩,⟨⟨(R Z719 u74 74),Z5056,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1655 96),Z5836,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2648,Z7002,Z2648,Z2648⟩,Z3560⟩,⟨⟨Z993,Z5217,Z993,Z993⟩,⟨Z2030,(R Z6126 u89 89),Z2030,Z2030⟩,⟨Z2959,(R (R (R Z7248 u34 34) u74 74) u98 98),Z2959,Z2959⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3858,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1038,Z5266,Z1038,Z1038⟩,⟨Z2084,(R (R (R Z6196 u34 34) u74 74) u98 98),Z2084,Z2084⟩,⟨Z3018,(R (R Z7401 u34 34) u98 98),Z3018,Z3018⟩⟩,⟨⟨(R Z321 u3 3),Z4187,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5524,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u112 Z2275 112),(R (R Z6558 u34 34) u98 98),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3164,(R (R Z7734 u34 34) u98 98),Z3164,Z3164⟩⟩,⟨⟨(R Z588 u11 11),Z4744,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1557 96),Z5712,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2461 48),(R (R Z6846 u34 34) u98 98),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3412⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5083,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1813 u97 97),Z5879,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2680,Z7086,Z2680,Z2680⟩,Z3656⟩⟩,⟨⟨⟨Z178,Z3874,Z178,Z178⟩,⟨(R u85 Z1129 85),Z5309,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z2135 u97 97),Z6322,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3043,Z7471,Z3043,Z3043⟩⟩,⟨⟨(R Z352 u69 69),Z4375,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1408 u89 89),Z5570,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u101 Z2329 101),Z6652,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3234,Z7779,Z3234,Z3234⟩⟩,⟨⟨Z633,Z4831,Z633,Z633⟩,⟨(R u96 Z1600 96),Z5747,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2482 112),(R (R (R Z6907 u34 34) u74 74) u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3456⟩,⟨⟨Z920,Z5137,Z920,Z920⟩,⟨(R Z1868 u98 98),Z6018,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u55 Z2789 55),(R (R Z7136 u34 34) u98 98),(R u55 Z2789 55),(R u55 Z2789 55)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3987,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1215 32),Z5363,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2210,Z6396,Z2210,Z2210⟩,⟨Z3092,(R (R Z7530 u34 34) u98 98),Z3092,Z3092⟩⟩,⟨⟨Z403,Z4467,Z403,Z403⟩,⟨(R u96 Z1451 96),Z5603,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2360 48),(R (R Z6738 u34 34) u98 98),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3318⟩,⟨⟨(R Z668 u69 69),Z4926,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1642 32),Z5788,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2557 113),(R Z6983 u89 89),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3508⟩,⟨⟨Z969,Z5183,Z969,Z969⟩,⟨Z1977,Z6092,Z1977,Z1977⟩,⟨(R Z2866 u54 54),(R (R (R Z7205 u34 34) u74 74) u98 98),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3764⟩⟩,⟨⟨⟨Z289,Z4047,Z289,Z289⟩,⟨(R (R Z1279 u9 9) u57 57),Z5405,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u75 Z2233 75),(R Z6506 u89 89),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3125,Z7617,Z3125,Z3125⟩⟩,⟨⟨(R u75 Z545 75),Z4619,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R Z1515 u89 89),Z5668,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2406 48),Z6792,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3341⟩,⟨⟨Z724,Z5060,Z724,Z724⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5852,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7025,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3613⟩,⟨⟨Z1014,Z5230,Z1014,Z1014⟩,⟨(R u48 Z2044 48),Z6136,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z7255 u34 34) u74 74) u98 98),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3830,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1021,Z5242,Z1021,Z1021⟩,⟨(R u112 Z2058 112),Z6160,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2988,(R Z7263 u74 74),Z2988,Z2988⟩⟩,⟨⟨(R Z294 u69 69),Z4127,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1315,Z5414,Z1315,Z1315⟩,⟨(R u48 Z2248 48),(R Z6532 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3132,(R (R (R Z7694 u34 34) u89 89) u98 98),Z3132,Z3132⟩⟩,⟨⟨(R u75 Z554 75),Z4679,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R u32 Z1530 32),Z5686,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2429 112),Z6805,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3375⟩,⟨⟨(R Z746 u11 11),Z5065,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5860,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2669,(R (R (R Z7043 u34 34) u74 74) u98 98),Z2669,Z2669⟩,Z3618⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3863,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5286,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z2113,(R Z6226 u74 74),Z2113,Z2113⟩,⟨Z3026,Z7422,Z3026,Z3026⟩⟩,⟨⟨Z334,Z4239,Z334,Z334⟩,⟨Z1373,Z5531,Z1373,Z1373⟩,⟨(R u112 Z2286 112),(R (R Z6568 u34 34) u98 98),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3184 u54 54),(R (R Z7748 u34 34) u98 98),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u75 Z601 75),Z4763,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨Z1572,Z5729,Z1572,Z1572⟩,⟨(R u48 Z2471 48),Z6868,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3434⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5105,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1828,Z5960,Z1828,Z1828⟩,⟨(R u118 Z2775 118),(R Z7119 u89 89),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3675⟩⟩,⟨⟨⟨Z184,Z3879,Z184,Z184⟩,⟨(R u55 Z1167 55),Z5334,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2165,Z6348,Z2165,Z2165⟩,⟨Z3049,Z7494,Z3049,Z3049⟩⟩,⟨⟨Z359,Z4395,Z359,Z359⟩,⟨(R u32 Z1424 32),Z5576,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u101 Z2336 101),Z6704,(R u101 Z2336 101),(R u101 Z2336 101)⟩,⟨(R Z3262 u119 119),Z7830,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R Z644 u9 9),Z4861,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1605 96),Z5764,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u49 Z2500 49),(R Z6915 u74 74),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3488⟩,⟨⟨(R Z931 u81 81),Z5143,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z6028,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨(R u55 Z2797 55),Z7156,(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z3733⟩⟩,⟨⟨⟨Z255,Z4009,Z255,Z255⟩,⟨(R u96 Z1232 96),Z5374,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u75 Z2219 75),(R (R Z6410 u34 34) u98 98),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3104,Z7538,Z3104,Z3104⟩⟩,⟨⟨(R u65 Z450 65),Z4523,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1466,Z5635,Z1466,Z1466⟩,⟨(R u112 Z2375 112),(R Z6750 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3323⟩,⟨⟨Z677,Z4945,Z677,Z677⟩,⟨(R u96 Z1648 96),Z5824,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2616 113),(R Z6991 u89 89),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3530⟩,⟨⟨(R Z983 u81 81),Z5191,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u101 Z2004 101),Z6100,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R u113 Z2927 113),(R Z7226 u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3847,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z1027,Z5259,Z1027,Z1027⟩,⟨(R u112 Z2067 112),(R Z6178 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2996,(R Z7276 u74 74),Z2996,Z2996⟩⟩,⟨⟨Z300,Z4151,Z300,Z300⟩,⟨Z1327,Z5466,Z1327,Z1327⟩,⟨(R u48 Z2255 48),(R (R Z6536 u34 34) u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3150,(R Z7702 u89 89),Z3150,Z3150⟩⟩,⟨⟨(R u75 Z560 75),Z4699,(R u75 Z560 75),(R u75 Z560 75)⟩,⟨(R u32 Z1534 32),Z5697,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2433 112),(R Z6833 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3385⟩,⟨⟨(R u75 Z761 75),Z5069,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1797,Z5865,Z1797,Z1797⟩,⟨Z2673,(R Z7051 u74 74),Z2673,Z2673⟩,Z3644⟩⟩,⟨⟨⟨Z158,Z3867,Z158,Z158⟩,⟨Z1095,Z5291,Z1095,Z1095⟩,⟨Z2122,Z6294,Z2122,Z2122⟩,⟨Z3031,(R (R Z7444 u34 34) u98 98),Z3031,Z3031⟩⟩,⟨⟨Z344,Z4283,Z344,Z344⟩,⟨(R u75 Z1394 75),Z5548,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2311,Z6592,Z2311,Z2311⟩,⟨(R u118 Z3202 118),(R (R Z7756 u34 34) u98 98),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z620,Z4779,Z620,Z620⟩,⟨(R u32 Z1576 32),Z5738,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2475 112),Z6887,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3441⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5120,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1852,Z5974,Z1852,Z1852⟩,⟨(R u118 Z2779 118),(R Z7126 u89 89),(R u118 Z2779 118),(R u118 Z2779 118)⟩,Z3699⟩⟩,⟨⟨⟨Z188,Z3886,Z188,Z188⟩,⟨(R u85 Z1186 85),Z5340,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2185 u74 74),(R (R Z6362 u34 34) u98 98),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3054,(R Z7513 u89 89),Z3054,Z3054⟩⟩,⟨⟨Z378,Z4411,Z378,Z378⟩,⟨(R u32 Z1431 32),Z5581,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2344,Z6713,Z2344,Z2344⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z654,Z4882,Z654,Z654⟩,⟨(R u32 Z1627 32),Z5775,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u113 Z2512 113),Z6939,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3496⟩,⟨⟨Z936,Z5147,Z936,Z936⟩,⟨(R (R (R Z1945 u34 34) u37 37) u54 54),Z6042,(R (R (R Z1945 u34 34) u37 37) u54 54),(R (R (R Z1945 u34 34) u37 37) u54 54)⟩,⟨(R u55 (R Z2808 u51 51) 55),(R Z7193 u74 74),(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩,Z3756⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4021,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u96 Z1241 96),Z5381,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2226,Z6428,Z2226,Z2226⟩,⟨Z3109,(R Z7587 u89 89),Z3109,Z3109⟩⟩,⟨⟨Z478,Z4567,Z478,Z478⟩,⟨Z1482,Z5647,Z1482,Z1482⟩,⟨(R u112 Z2385 112),(R Z6757 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3327⟩,⟨⟨Z695,Z5007,Z695,Z695⟩,⟨(R u96 Z1652 96),Z5832,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2645,(R (R Z6998 u34 34) u98 98),Z2645,Z2645⟩,Z3553⟩,⟨⟨(R Z988 u81 81),Z5198,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u101 Z2018 101),Z6116,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨(R Z2942 u89 89),(R (R Z7242 u74 74) u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3855,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z1031,Z5263,Z1031,Z1031⟩,⟨(R u112 Z2074 112),(R (R Z6190 u74 74) u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3005,(R Z7290 u74 74),Z3005,Z3005⟩⟩,⟨⟨Z309,Z4167,Z309,Z309⟩,⟨(R Z1355 u89 89),Z5513,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2269 112),(R (R Z6544 u34 34) u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3156 u117 117),(R Z7715 u89 89),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u75 Z564 75),Z4719,(R u75 Z564 75),(R u75 Z564 75)⟩,⟨(R u96 Z1548 96),Z5705,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2437 112),(R (R Z6841 u34 34) u98 98),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3395⟩,⟨⟨Z774,Z5075,Z774,Z774⟩,⟨Z1808,Z5871,Z1808,Z1808⟩,⟨Z2677,Z7075,Z2677,Z2677⟩,Z3651⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3871,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u85 Z1126 85),Z5304,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z2131 u97 97),(R Z6308 u89 89),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3037,(R (R Z7451 u34 34) u98 98),Z3037,Z3037⟩⟩,⟨⟨(R Z348 u69 69),Z4303,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1404,Z5564,Z1404,Z1404⟩,⟨(R Z2319 u37 37),Z6642,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨(R u55 Z3222 55),(R (R Z7767 u34 34) u98 98),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z627,Z4806,Z627,Z627⟩,⟨(R u32 Z1581 32),Z5744,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2479 112),Z6899,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3452⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5132,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R Z1865 u98 98),(R (R Z5992 u34 34) u98 98),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u118 (R Z2783 u117 117) 118),(R (R Z7131 u34 34) u98 98),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,Z3706⟩⟩,⟨⟨⟨Z192,Z3979,Z192,Z192⟩,⟨(R u32 Z1209 32),Z5359,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2189,Z6380,Z2189,Z2189⟩,⟨Z3080,(R (R Z7525 u34 34) u98 98),Z3080,Z3080⟩⟩,⟨⟨Z386,Z4439,Z386,Z386⟩,⟨(R u96 Z1445 96),Z5591,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2351 48),Z6729,(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z663,Z4910,Z663,Z663⟩,⟨(R u32 Z1633 32),Z5784,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u113 Z2552 113),(R (R Z6961 u34 34) u98 98),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3503⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5173,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u118 (R u101 Z1958 101) 118),(R (R Z6062 u34 34) u98 98),(R u118 (R u101 Z1958 101) 118),(R u118 (R u101 Z1958 101) 118)⟩,⟨(R u55 (R Z2813 u51 51) 55),(R Z7200 u74 74),(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩,Z3761⟩⟩,⟨⟨⟨Z285,Z4035,Z285,Z285⟩,⟨Z1255,Z5395,Z1255,Z1255⟩,⟨(R u75 Z2230 75),(R (R (R Z6494 u34 34) u89 89) u98 98),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3119,(R (R Z7594 u34 34) u98 98),Z3119,Z3119⟩⟩,⟨⟨(R u75 Z541 75),Z4583,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨(R u85 Z1506 85),Z5652,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2402 48),(R Z6763 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3335⟩,⟨⟨(R Z720 u74 74),Z5057,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1656 96),Z5837,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R Z2649 u50 50) u51 51),Z7008,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3561⟩,⟨⟨Z999,Z5224,Z999,Z999⟩,⟨(R u48 Z2035 48),(R Z6128 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2962,(R (R (R Z7250 u34 34) u74 74) u98 98),Z2962,Z2962⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3859,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1039,Z5267,Z1039,Z1039⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6200 u74 74),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7402,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z323 u3 3),Z4191,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R Z1359 u74 74),Z5525,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2279 112),(R (R Z6560 u34 34) u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3179 u54 54),(R (R Z7735 u34 34) u98 98),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R Z590 u11 11),Z4751,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1558 96),Z5713,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2462 48),(R (R Z6847 u34 34) u98 98),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3417⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5091,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1814 u97 97),Z5943,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u55 (R u49 Z2692 49) 55),Z7088,(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,Z3658⟩⟩,⟨⟨⟨Z179,Z3875,Z179,Z179⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5311,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z2136,Z6326,Z2136,Z2136⟩,⟨Z3045,Z7486,Z3045,Z3045⟩⟩,⟨⟨Z353,Z4379,Z353,Z353⟩,⟨Z1413,Z5571,Z1413,Z1413⟩,⟨(R u101 Z2330 101),Z6664,(R u101 Z2330 101),(R u101 Z2330 101)⟩,⟨(R Z3258 u119 119),Z7780,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z634,Z4848,Z634,Z634⟩,⟨(R u96 Z1601 96),Z5749,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2483 112),(R Z6908 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3460⟩,⟨⟨Z921,Z5138,Z921,Z921⟩,⟨Z1869,Z6020,Z1869,Z1869⟩,⟨(R u55 Z2790 55),Z7138,(R u55 Z2790 55),(R u55 Z2790 55)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3995,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1218 32),Z5365,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2211 u11 11),Z6398,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3094,Z7532,Z3094,Z3094⟩⟩,⟨⟨Z404,Z4503,Z404,Z404⟩,⟨(R u96 Z1452 96),Z5610,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2361 48),Z6741,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3319⟩,⟨⟨(R Z669 u69 69),Z4927,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1643 96),Z5801,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2603 113),(R Z6985 u89 89),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3510⟩,⟨⟨Z971,Z5184,Z971,Z971⟩,⟨(R u55 Z1983 55),Z6096,(R u55 Z1983 55),(R u55 Z1983 55)⟩,⟨(R u118 Z2879 118),(R Z7206 u74 74),(R u118 Z2879 118),(R u118 Z2879 118)⟩,Z3765⟩⟩,⟨⟨⟨Z290,Z4059,Z290,Z290⟩,⟨(R (R Z1280 u9 9) u57 57),Z5407,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u75 Z2235 75),(R Z6508 u89 89),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R Z3126 u57 57),Z7631,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R u75 Z547 75),Z4627,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u32 Z1520 32),Z5669,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2407 48),(R Z6795 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3351⟩,⟨⟨Z738,Z5061,Z738,Z738⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5855,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2659,Z7026,Z2659,Z2659⟩,Z3614⟩,⟨⟨Z1015,Z5231,Z1015,Z1015⟩,⟨(R u48 Z2045 48),Z6142,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2978,(R (R (R Z7256 u34 34) u74 74) u98 98),Z2978,Z2978⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3831,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,Z5247,Z1023,Z1023⟩,⟨(R u112 Z2061 112),Z6164,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2993,(R Z7264 u74 74),Z2993,Z2993⟩⟩,⟨⟨(R Z295 u69 69),Z4135,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1316,Z5416,Z1316,Z1316⟩,⟨(R u48 Z2249 48),(R (R Z6533 u34 34) u98 98),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3138,(R (R (R Z7695 u34 34) u89 89) u98 98),Z3138,Z3138⟩⟩,⟨⟨(R u75 Z557 75),Z4683,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1531 32),Z5689,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2430 112),(R (R Z6808 u34 34) u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3378⟩,⟨⟨(R Z747 u11 11),Z5066,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5861,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z2670,(R Z7044 u74 74),Z2670,Z2670⟩,Z3619⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3864,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5287,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z2115,(R Z6228 u74 74),Z2115,Z2115⟩,⟨Z3028,(R (R (R Z7434 u34 34) u89 89) u98 98),Z3028,Z3028⟩⟩,⟨⟨Z335,Z4251,Z335,Z335⟩,⟨Z1375,Z5537,Z1375,Z1375⟩,⟨(R u112 Z2287 112),Z6576,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u118 Z3189 118),(R (R Z7751 u34 34) u98 98),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z611,Z4773,Z611,Z611⟩,⟨(R u32 Z1573 32),Z5731,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2472 112),Z6873,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3436⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5110,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1840 u34 34),(R Z5962 u74 74),(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u118 Z2776 118),(R Z7121 u89 89),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3679⟩⟩,⟨⟨⟨Z185,Z3880,Z185,Z185⟩,⟨(R u85 Z1175 85),Z5336,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2168,Z6352,Z2168,Z2168⟩,⟨Z3050,Z7498,Z3050,Z3050⟩⟩,⟨⟨Z366,Z4399,Z366,Z366⟩,⟨(R u32 Z1425 32),Z5578,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u101 Z2338 101),Z6708,(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3264,Z7842,Z3264,Z3264⟩⟩,⟨⟨Z645,Z4863,Z645,Z645⟩,⟨(R u96 Z1606 96),Z5765,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z6916 u74 74),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3489⟩,⟨⟨(R Z932 u81 81),Z5144,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z6030,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨(R u55 Z2801 55),Z7161,(R u55 Z2801 55),(R u55 Z2801 55)⟩,Z3735⟩⟩,⟨⟨⟨Z261,Z4011,Z261,Z261⟩,⟨(R u96 Z1235 96),Z5375,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2223,(R (R Z6412 u34 34) u98 98),Z2223,Z2223⟩,⟨Z3105,Z7546,Z3105,Z3105⟩⟩,⟨⟨Z471,Z4531,Z471,Z471⟩,⟨Z1472,Z5637,Z1472,Z1472⟩,⟨(R u112 Z2376 112),(R (R Z6753 u74 74) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3324⟩,⟨⟨Z678,Z4979,Z678,Z678⟩,⟨(R u96 Z1649 96),Z5825,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2617 113),(R (R Z6992 u34 34) u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3531⟩,⟨⟨(R Z984 u81 81),Z5192,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u101 Z2007 101),(R Z6104 u74 74),(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨(R u113 Z2930 113),(R (R (R (R Z7238 u34 34) u74 74) u89 89) u98 98),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3849,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1028,Z5260,Z1028,Z1028⟩,⟨(R u112 Z2070 112),(R Z6180 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2997,(R Z7277 u74 74),Z2997,Z2997⟩⟩,⟨⟨Z302,Z4155,Z302,Z302⟩,⟨Z1348,Z5505,Z1348,Z1348⟩,⟨(R u48 Z2259 48),(R (R Z6541 u34 34) u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3152 u117 117),(R Z7703 u89 89),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u75 Z561 75),Z4707,(R u75 Z561 75),(R u75 Z561 75)⟩,⟨(R u32 Z1535 32),Z5700,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2434 112),(R Z6836 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3388⟩,⟨⟨(R u75 Z762 75),Z5070,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1798,Z5868,Z1798,Z1798⟩,⟨Z2674,(R Z7052 u74 74),Z2674,Z2674⟩,Z3645⟩⟩,⟨⟨⟨Z159,Z3868,Z159,Z159⟩,⟨(R (R Z1119 u21 21) u54 54),Z5293,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z2125,Z6298,Z2125,Z2125⟩,⟨Z3032,(R (R Z7446 u34 34) u98 98),Z3032,Z3032⟩⟩,⟨⟨Z345,Z4287,Z345,Z345⟩,⟨Z1395,Z5560,Z1395,Z1395⟩,⟨Z2314,Z6596,Z2314,Z2314⟩,⟨(R u118 Z3204 118),(R (R Z7757 u34 34) u98 98),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨Z621,Z4785,Z621,Z621⟩,⟨(R u32 Z1578 32),Z5741,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2476 112),(R Z6890 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3445⟩,⟨⟨Z883,Z5122,Z883,Z883⟩,⟨Z1853,(R Z5986 u89 89),Z1853,Z1853⟩,⟨(R u118 Z2780 118),(R Z7127 u89 89),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3701⟩⟩,⟨⟨⟨Z189,Z3973,Z189,Z189⟩,⟨(R u85 Z1188 85),Z5342,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z2186 u74 74) u98 98),(R (R Z6364 u34 34) u98 98),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z3075,(R Z7521 u89 89),Z3075,Z3075⟩⟩,⟨⟨Z379,Z4419,Z379,Z379⟩,⟨(R u32 Z1432 32),Z5584,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2348,(R Z6720 u89 89),Z2348,Z2348⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z656,Z4900,Z656,Z656⟩,⟨(R u32 Z1628 32),Z5776,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R Z6949 u34 34) u98 98),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,Z3498⟩,⟨⟨(R Z958 u51 51),Z5152,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R (R Z1948 u37 37) u54 54),Z6052,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨(R u55 (R Z2809 u51 51) 55),(R Z7195 u74 74),(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩,Z3758⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4023,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1242 96),Z5391,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2227,Z6440,Z2227,Z2227⟩,⟨Z3113,(R (R Z7588 u34 34) u98 98),Z3113,Z3113⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4575,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1485,Z5648,Z1485,Z1485⟩,⟨(R u112 Z2388 112),(R Z6758 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3328⟩,⟨⟨Z697,Z5014,Z697,Z697⟩,⟨(R u96 Z1653 96),Z5833,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2646,(R (R Z6999 u34 34) u98 98),Z2646,Z2646⟩,Z3555⟩,⟨⟨Z989,Z5203,Z989,Z989⟩,⟨Z2021,Z6118,Z2021,Z2021⟩,⟨Z2946,(R (R Z7246 u74 74) u89 89),Z2946,Z2946⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3856,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1036,Z5264,Z1036,Z1036⟩,⟨(R u112 Z2076 112),(R (R Z6192 u74 74) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3006,(R Z7291 u74 74),Z3006,Z3006⟩⟩,⟨⟨Z310,Z4171,Z310,Z310⟩,⟨(R (R Z1356 u74 74) u89 89),Z5518,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2273 112),(R (R Z6546 u34 34) u98 98),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3157 u117 117),(R Z7716 u89 89),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z565,Z4727,Z565,Z565⟩,⟨(R u96 Z1549 96),Z5706,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2456 48),(R (R Z6842 u34 34) u98 98),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3397⟩,⟨⟨Z777,Z5077,Z777,Z777⟩,⟨Z1810,Z5872,Z1810,Z1810⟩,⟨Z2678,Z7081,Z2678,Z2678⟩,Z3652⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3872,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u85 Z1127 85),Z5305,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z2133 u97 97),(R (R Z6310 u34 34) u98 98),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3041,(R (R Z7452 u34 34) u98 98),Z3041,Z3041⟩⟩,⟨⟨(R Z349 u69 69),Z4311,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u75 Z1405 75),Z5565,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u101 Z2326 101),Z6644,(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨(R u55 Z3225 55),(R (R Z7768 u34 34) u98 98),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨Z628,Z4816,Z628,Z628⟩,⟨(R u32 Z1582 32),Z5745,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2480 112),Z6900,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3454⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5133,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R Z1866 u98 98),Z5996,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R (R Z7134 u34 34) u98 98),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z3708⟩⟩,⟨⟨⟨Z193,Z3983,Z193,Z193⟩,⟨(R u32 Z1210 32),Z5360,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2200,Z6390,Z2200,Z2200⟩,⟨Z3081,(R (R Z7528 u34 34) u98 98),Z3081,Z3081⟩⟩,⟨⟨Z400,Z4447,Z400,Z400⟩,⟨(R u96 Z1446 96),Z5597,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2352 48),Z6730,(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z665 u69 69),Z4911,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u32 Z1636 32),Z5785,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6970,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3505⟩,⟨⟨Z967,Z5180,Z967,Z967⟩,⟨(R u101 Z1959 101),(R (R Z6064 u34 34) u98 98),(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z2840,(R Z7201 u74 74),Z2840,Z2840⟩,Z3762⟩⟩,⟨⟨⟨Z286,Z4039,Z286,Z286⟩,⟨(R Z1275 u9 9),Z5396,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u75 Z2231 75),(R (R (R Z6496 u34 34) u89 89) u98 98),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3120,(R (R Z7595 u34 34) u98 98),Z3120,Z3120⟩⟩,⟨⟨(R u75 Z542 75),Z4587,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R u85 Z1507 85),Z5658,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2404 48),(R (R Z6783 u34 34) u98 98),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3337⟩,⟨⟨Z721,Z5058,Z721,Z721⟩,⟨(R u96 Z1657 96),Z5848,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7016,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3572⟩,⟨⟨Z1005,Z5225,Z1005,Z1005⟩,⟨(R u48 Z2039 48),(R (R Z6130 u34 34) u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2965,(R (R (R Z7251 u34 34) u74 74) u98 98),Z2965,Z2965⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3860,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨Z1040,Z5269,Z1040,Z1040⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6206 u74 74),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7412 u89 89),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z326 u3 3),Z4199,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1360,Z5526,Z1360,Z1360⟩,⟨(R u112 Z2280 112),(R (R Z6562 u34 34) u98 98),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3180 u54 54),(R (R Z7738 u34 34) u98 98),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z591,Z4755,Z591,Z591⟩,⟨(R u96 Z1559 96),Z5714,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2465 48),Z6849,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3418⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5097,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1815 u97 97),Z5951,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u118 Z2771 118),(R (R Z7097 u34 34) u98 98),(R u118 Z2771 118),(R u118 Z2771 118)⟩,Z3660⟩⟩,⟨⟨⟨Z181,Z3876,Z181,Z181⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5312,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z2146,Z6328,Z2146,Z2146⟩,⟨Z3046,Z7488,Z3046,Z3046⟩⟩,⟨⟨Z354,Z4383,Z354,Z354⟩,⟨(R u32 Z1418 32),Z5573,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u101 Z2332 101),Z6668,(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨(R Z3259 u119 119),Z7794,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z638,Z4854,Z638,Z638⟩,⟨(R u96 Z1602 96),Z5751,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2484 112),(R Z6910 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3462⟩,⟨⟨Z922,Z5139,Z922,Z922⟩,⟨(R Z1870 u98 98),Z6022,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u55 Z2791 55),Z7144,(R u55 Z2791 55),(R u55 Z2791 55)⟩,Z3718⟩⟩,⟨⟨⟨Z247,Z3999,Z247,Z247⟩,⟨(R u32 Z1219 32),Z5368,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2215 u11 11),Z6400,(R Z2215 u11 11),(R Z2215 u11 11)⟩,⟨Z3099,Z7533,Z3099,Z3099⟩⟩,⟨⟨Z405,Z4511,Z405,Z405⟩,⟨(R u96 Z1456 96),Z5628,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2362 48),Z6742,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3320⟩,⟨⟨(R Z670 u69 69),Z4932,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1644 96),Z5813,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2604 113),(R Z6986 u89 89),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3514⟩,⟨⟨Z979,Z5185,Z979,Z979⟩,⟨(R u55 Z1996 55),Z6097,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R Z2891 u119 119),(R Z7208 u74 74),(R Z2891 u119 119),(R Z2891 u119 119)⟩,Z3767⟩⟩,⟨⟨⟨Z291,Z4083,Z291,Z291⟩,⟨Z1307,Z5408,Z1307,Z1307⟩,⟨Z2236,(R Z6512 u89 89),Z2236,Z2236⟩,⟨(R Z3127 u57 57),(R (R (R Z7688 u34 34) u89 89) u98 98),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R u75 Z548 75),Z4651,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1521 32),Z5671,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2408 48),(R (R Z6796 u34 34) u98 98),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3352⟩,⟨⟨Z739,Z5062,Z739,Z739⟩,⟨Z1765,Z5856,Z1765,Z1765⟩,⟨Z2661,Z7034,Z2661,Z2661⟩,Z3615⟩,⟨⟨Z1017,Z5236,Z1017,Z1017⟩,⟨(R u48 Z2047 48),Z6144,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2979,(R Z7258 u74 74),Z2979,Z2979⟩,Z3827⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29907 ok29907)
