import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s29365 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3506553) (lf 548875) (lf 548875)) (node (lf 57727112224777) (lf 7527109338470707314718) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832738445) (lf 1107963581577723918) (lf 14832738445) (lf 14832738445)) (lf 68727329169461)) (node (node (lf 112711552835723) (lf 878297595452440606) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879686289) (lf 891790796242821134) (lf 11879686289) (lf 11879686289)) (node (lf 1098999269854716100) (lf 107756703334420) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 114852675792889672658288700)) (node (node (lf 1237015) (lf 6641602564839673528336) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 1056850) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 90170288537626) (lf 8389369941) (lf 8389369941)) (lf 3162391)) (node (node (lf 33537051025429) (lf 9297870667660967264284) (lf 33537051025429) (lf 33537051025429)) (node (lf 1459208065542299714) (lf 9127477256) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1621361844068098120) (lf 15972810802) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3424585))) (node (node (node (lf 1122313) (lf 702640711203520528) (lf 1122313) (lf 1122313)) (node (lf 128105521160357) (lf 9150566932148176764958) (lf 128105521160357) (lf 128105521160357)) (node (lf 131406606491791) (lf 882783596854001678) (lf 131406606491791) (lf 131406606491791)) (lf 1135043461982617780)) (node (node (lf 17043571204107) (lf 900827140340645946) (lf 17043571204107) (lf 17043571204107)) (node (lf 134702859460773) (lf 127554154201108) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804653068439) (lf 671764) (lf 135804653068439) (lf 135804653068439)) (lf 16846282943)) (node (node (lf 963857191877664914) (lf 6346382606463792283672) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 16980091061) (lf 134148203888673) (lf 16980091061) (lf 16980091061)) (node (lf 6376087631) (lf 9002902905366661087258) (lf 6376087631) (lf 6376087631)) (lf 3490077)) (node (node (lf 17044242358287) (lf 7600896313666168111132) (lf 17044242358287) (lf 17044242358287)) (node (lf 1468220762757849154) (lf 7305550241306580729868) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1958123) (lf 127556503011396) (lf 1958123) (lf 1958123)) (lf 3359067))) (node (node (node (lf 756688309946753156) (lf 711652308504789016) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1417261) (lf 8043699252721969889338) (lf 1417261) (lf 1417261)) (node (lf 7583965201) (lf 9076689875064563744782) (lf 7583965201) (lf 7583965201)) (lf 66528440393833)) (node (node (lf 113811198828687) (lf 6198790635077291409424) (lf 113811198828687) (lf 113811198828687)) (node (lf 16577388695) (lf 90163309215777) (lf 16577388695) (lf 16577388695)) (node (lf 103972048106303450790821912) (lf 84672461881366) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3227907)) (node (node (lf 1269787) (lf 6862900447727854010392) (lf 1269787) (lf 1269787)) (node (lf 12819226783) (lf 78074452492296) (lf 12819226783) (lf 12819226783)) (node (lf 778321) (lf 8560181053094384680996) (lf 778321) (lf 778321)) (lf 3244331)) (node (node (lf 8191210140627843104918) (lf 6862945487022662680606) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 119310502125765) (lf 693631311784656908) (lf 119310502125765) (lf 119310502125765)) (node (lf 138554572898476) (lf 1107994367903809606) (lf 138554572898476) (lf 138554572898476)) (lf 3260771))) (node (node (node (lf 1155085) (lf 1134990677303123992) (lf 1155085) (lf 1155085)) (node (lf 12819226767) (lf 891801246032773128) (lf 12819226767) (lf 12819226767)) (node (lf 48933972369477) (lf 891795194289242132) (lf 48933972369477) (lf 48933972369477)) (lf 1121530463204868280)) (node (node (lf 114908697059465) (lf 7895909104260166680592) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711622825) (lf 891820483057057825) (lf 16711622825) (lf 16711622825)) (node (lf 12765696389844770185298) (lf 108861718052886) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3326217)) (node (node (lf 102814874558611) (lf 7896017195049270280216) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564833) (lf 8559982879317617229832) (lf 1564833) (lf 1564833)) (node (lf 1810593) (lf 9076870031144286797860) (lf 1810593) (lf 1810593)) (lf 3440961)) (node (node (lf 160532187643941) (lf 7379481342685233922078) (lf 160532187643941) (lf 160532187643941)) (node (lf 8560262138234951729288) (lf 127552744914956) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 111225898279995991730552880) (lf 137454926381166) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3244411) (lf 1597573) (lf 1597573)) (node (lf 11879653541) (lf 8855274911780210950174) (lf 11879653541) (lf 11879653541)) (node (lf 44535523106831) (lf 7305586271203111387150) (lf 44535523106831) (lf 44535523106831)) (lf 139104933028083)) (node (node (lf 112711552868493) (lf 918841536971112478) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686353) (lf 1071945231530573838) (lf 16174686353) (lf 16174686353)) (node (lf 65426915254343) (lf 127550328553492) (lf 65426915254343) (lf 65426915254343)) (lf 139105067245789)) (node (node (lf 47832447049751) (lf 7379481334988652527632) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074925) (lf 15972810785) (lf 4094074925) (lf 4094074925)) (node (lf 8389369885) (lf 891797393312727066) (lf 8389369885) (lf 8389369885)) (lf 3326231)) (node (node (lf 85837127663781805736280076) (lf 7822194192156302082076) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 112713432342661) (lf 135249057988616) (lf 112713432342661) (lf 112713432342661)) (node (lf 136905372803273) (lf 130849266352178) (lf 136905372803273) (lf 136905372803273)) (lf 3457357))) (node (node (node (lf 1188989885655154697) (lf 774698305241579536) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 7181033517) (lf 7895990184446622285868) (lf 7181033517) (lf 7181033517)) (node (lf 1071978771065200782) (lf 1044913185855258638) (lf 1071978771065200782) (lf 1071978771065200782)) (lf 205616728432694)) (node (node (lf 43432789794827) (lf 927851487487967304) (lf 43432789794827) (lf 43432789794827)) (node (lf 134152768102564) (lf 882787994900373526) (lf 134152768102564) (lf 134152768102564)) (node (lf 1108007568621101206) (lf 16509747220) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 16577716415)) (node (node (lf 1253401) (lf 6862891440528599253016) (lf 1253401) (lf 1253401)) (node (lf 4228341815) (lf 5534653800828964536328) (lf 4228341815) (lf 4228341815)) (node (lf 6375989279) (lf 134150754304026) (lf 6375989279) (lf 6375989279)) (lf 3195173)) (node (node (lf 52228882915343) (lf 9150422815860589019164) (lf 52228882915343) (lf 52228882915343)) (node (lf 117661167575234) (lf 9076437672385918910476) (lf 117661167575234) (lf 117661167575234)) (node (lf 16175161549) (lf 137452107808836) (lf 16175161549) (lf 16175161549)) (lf 3539291))) (node (node (node (lf 900812294652559497) (lf 878296495538143256) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 97318390243469) (lf 8855419042361449857082) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448465) (lf 130851414065166) (lf 14027448465) (lf 14027448465)) (lf 113643749955258445145505848)) (node (node (lf 927837191354318991) (lf 6862873421732043227152) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8120639543) (lf 11007172644) (lf 8120639543) (lf 8120639543)) (node (lf 14564384921) (lf 8560027923010472411158) (lf 14564384921) (lf 14564384921)) (lf 3293443)) (node (node (lf 50031738724379) (lf 7822131139562495524888) (lf 50031738724379) (lf 50031738724379)) (node (lf 499769) (lf 9224011622776840503304) (lf 499769) (lf 499769)) (node (lf 761889) (lf 127554355527716) (lf 761889) (lf 761889)) (lf 3506477)) (node (node (lf 270367) (lf 7895963155152276619294) (lf 270367) (lf 270367)) (node (lf 114912455614601) (lf 90169349013516) (lf 114912455614601) (lf 114912455614601)) (node (lf 1648379043718709294) (lf 9224471024023693590598) (lf 1648379043718709294) (lf 1648379043718709294)) (lf 3211625))) (node (node (node (lf 42333143965709) (lf 837755297094647836) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288719405) (lf 1098966828892192776) (lf 3288719405) (lf 3288719405)) (node (lf 64327135158293) (lf 1125982378402168852) (lf 64327135158293) (lf 64327135158293)) (lf 1702428837122228282)) (node (node (lf 7674638256168252850316) (lf 6346391609265000529936) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228341787) (lf 107757643005985) (lf 4228341787) (lf 4228341787)) (node (lf 138003542139035) (lf 127553416003606) (lf 138003542139035) (lf 138003542139035)) (lf 3211535)) (node (node (lf 102815008776339) (lf 8043735262827291246616) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515697) (lf 90169080578056) (lf 1515697) (lf 1515697)) (node (lf 999920078052524192) (lf 107757643006002) (lf 999920078052524192) (lf 999920078052524192)) (lf 3547567)) (node (node (lf 99517145063557) (lf 6715425577628246376478) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535388872717) (lf 137448349712396) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194289) (lf 1099005860212703314) (lf 16175194289) (lf 16175194289)) (lf 3277173)))) (node (node (node (node (lf 106662426919044) (lf 3416479) (lf 106662426919044) (lf 106662426919044)) (node (lf 11879653513) (lf 8043681222930297585694) (lf 11879653513) (lf 11879653513)) (node (lf 12322920488879407095878) (lf 8781325797102559870990) (lf 12322920488879407095878) (lf 12322920488879407095878)) (lf 139104664576181)) (node (node (lf 112711552966797) (lf 783718698635870248) (lf 112711552966797) (lf 112711552966797)) (node (lf 1482805) (lf 90170758299668) (lf 1482805) (lf 1482805)) (node (lf 65426781003799) (lf 13153894420) (lf 65426781003799) (lf 65426781003799)) (lf 16980549853)) (node (node (lf 1252047979033116695) (lf 8043618164838932889616) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8389107757) (lf 16375881844) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 1098962979258777626) (lf 14832804045) (lf 14832804045)) (lf 3522841)) (node (node (lf 121508719730843) (lf 8043564128240474112028) (lf 121508719730843) (lf 121508719730843)) (node (lf 918844288368394372) (lf 1107960283043348488) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136355549880520) (lf 1108016358136594482) (lf 136355549880520) (lf 136355549880520)) (lf 3195219))) (node (node (node (lf 92918464454789) (lf 918813493921603600) (lf 92918464454789) (lf 92918464454789)) (node (lf 3959808011) (lf 7896026217641687826484) (lf 3959808011) (lf 3959808011)) (node (lf 5436465229) (lf 882783597793673230) (lf 5436465229) (lf 5436465229)) (lf 136905775538359)) (node (node (lf 9961593105863934074890) (lf 1117004865827602499) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 34638307680279) (lf 82468875280406) (lf 34638307680279) (lf 34638307680279)) (node (lf 1777753) (lf 134148203888660) (lf 1777753) (lf 1777753)) (lf 135255903944894)) (node (node (lf 84626873552489231146975240) (lf 8043483061248158040088) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4228243487) (lf 630578720125583368) (lf 4228243487) (lf 4228243487)) (node (lf 14967070879) (lf 9003056027753991962650) (lf 14967070879) (lf 14967070879)) (lf 3326245)) (node (node (lf 87421577519247) (lf 8043699236229295472668) (lf 87421577519247) (lf 87421577519247)) (node (lf 57729259987013) (lf 76971317035020) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980517069) (lf 13288226886) (lf 16980517069) (lf 16980517069)) (lf 3440993))) (node (node (node (lf 106507) (lf 878304192119652376) (lf 106507) (lf 106507)) (node (lf 12684992677) (lf 88520082333708) (lf 12684992677) (lf 12684992677)) (node (lf 16174948553) (lf 1044913185855520782) (lf 16174948553) (lf 16174948553)) (lf 136905775456473)) (node (node (lf 26939175854089) (lf 8043465042451602014224) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416639157) (lf 1107975676205760545) (lf 12416639157) (lf 12416639157)) (node (lf 16711885001) (lf 82468875419670) (lf 16711885001) (lf 16711885001)) (lf 3449251)) (node (node (lf 50031738707979) (lf 9150296712871999160344) (lf 50031738707979) (lf 50031738707979)) (node (lf 466977) (lf 1125974681820758024) (lf 466977) (lf 466977)) (node (lf 663585) (lf 137449960325156) (lf 663585) (lf 663585)) (lf 3277107)) (node (node (lf 1319071) (lf 7379472335485979164702) (lf 1319071) (lf 1319071)) (node (lf 128107132035269) (lf 1044912086343630860) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175194287) (lf 16509747282) (lf 16175194287) (lf 16175194287)) (lf 3342697))) (node (node (node (lf 9887797112474236461066) (lf 954870333855924252) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 3288670225) (lf 882782497342234636) (lf 3288670225) (lf 3288670225)) (node (lf 102762974726248130400518164) (lf 10334978068) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 139105067229403)) (node (node (lf 10335994003) (lf 7379409277394614468624) (lf 10335994003) (lf 10335994003)) (node (lf 67623924949019) (lf 13288128545) (lf 67623924949019) (lf 67623924949019)) (node (lf 1126021967399051418) (lf 137449020801046) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 3457297)) (node (node (lf 6862900449933387776138) (lf 6862900449926877265948) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1597507) (lf 9127215112) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 13288128562) (lf 1925315) (lf 1925315)) (lf 3293509)) (node (node (lf 98967322140804) (lf 7822230222052832739358) (lf 98967322140804) (lf 98967322140804)) (node (lf 1495239061920055308) (lf 9076842996352382992396) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 16577896691) (lf 3252619)))) (node (node (node (node (lf 11074117765) (lf 3539325) (lf 11074117765) (lf 11074117765)) (node (lf 15637749897) (lf 7896161313535881281566) (lf 15637749897) (lf 15637749897)) (node (lf 131405666967695) (lf 90169483231246) (lf 131405666967695) (lf 131405666967695)) (lf 1135043461982863572)) (node (node (lf 7527046286980976582794) (lf 1080956277062393896) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 33538661720085) (lf 270356) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441649815) (lf 1044943972181000212) (lf 119311441649815) (lf 119311441649815)) (lf 16846348527)) (node (node (lf 100615985488019) (lf 7822347307946563190800) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685107357) (lf 16509837430) (lf 12685107357) (lf 12685107357)) (node (lf 14832738461) (lf 9076680874462378754074) (lf 14832738461) (lf 14832738461)) (lf 3293467)) (node (node (lf 990895282853224602) (lf 6863008536317934354460) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 47834058006599) (lf 5682236762817187397644) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925227) (lf 8781541999571487998020) (lf 1925227) (lf 1925227)) (lf 3342675))) (node (node (node (lf 92919001391241) (lf 1080943082922860560) (lf 92919001391241) (lf 92919001391241)) (node (lf 1342130966965370924) (lf 7822338320538517733428) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 7583965261) (lf 108861181181966) (lf 7583965261) (lf 7583965261)) (lf 16577880247)) (node (node (lf 96217938927759) (lf 1135024766928781398) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416639127) (lf 891797393312587802) (lf 12416639127) (lf 12416639127)) (node (lf 5973385289) (lf 1099009158747635732) (lf 5973385289) (lf 5973385289)) (lf 3162371)) (node (node (lf 828750302635278472) (lf 6198817661073102192664) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564859) (lf 5534662808028219293704) (lf 1564859) (lf 1564859)) (node (lf 1827023) (lf 8781532974780047196196) (lf 1827023) (lf 1827023)) (lf 3506473)) (node (node (lf 122606218076303) (lf 8855419025868775440412) (lf 122606218076303) (lf 122606218076303)) (node (lf 57729259970569) (lf 675616913275142156) (lf 57729259970569) (lf 57729259970569)) (node (lf 138554573144268) (lf 135253218738246) (lf 138554573144268) (lf 138554573144268)) (lf 3539297))) (node (node (node (lf 9597722763) (lf 954870333587488792) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 725157614459142152) (lf 1433647) (lf 1433647)) (node (lf 1522263958689046594) (lf 9076842997451894620174) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 1121531563521933528)) (node (node (lf 82209907429036952849072136) (lf 6420169578360718196752) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416622761) (lf 409633) (lf 12416622761) (lf 12416622761)) (node (lf 51133398278171) (lf 107762206408726) (lf 51133398278171) (lf 51133398278171)) (lf 3178761)) (node (node (lf 87421711769747) (lf 7527055291976643887128) (lf 87421711769747) (lf 87421711769747)) (node (lf 96718788214909369626001440) (lf 675614716399370248) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827025) (lf 1107975676206137380) (lf 1827025) (lf 1827025)) (lf 3359031)) (node (node (lf 1351717) (lf 7895981169550786134046) (lf 1351717) (lf 1351717)) (node (lf 128107668906121) (lf 108861046964236) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040714415) (lf 135255500439656) (lf 16040714415) (lf 16040714415)) (lf 3309935))) (node (node (node (lf 95117487743115) (lf 1135014318951071772) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879702697) (lf 1098966829160628236) (lf 11879702697) (lf 11879702697)) (node (lf 120960776315076) (lf 891802890870751252) (lf 120960776315076) (lf 120960776315076)) (lf 138004481663163)) (node (node (lf 46732801187861) (lf 8043492064049366286352) (lf 46732801187861) (lf 46732801187861)) (node (lf 104466222637210) (lf 1098987171535028294) (lf 104466222637210) (lf 104466222637210)) (node (lf 6241869909) (lf 9224443976037650251798) (lf 6241869909) (lf 6241869909)) (lf 3195157)) (node (node (lf 8043618171440365453450) (lf 7895918118056491204636) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1614019) (lf 108860778528776) (lf 1614019) (lf 1614019)) (node (lf 66528037642313) (lf 1107994367903711282) (lf 66528037642313) (lf 66528037642313)) (lf 3227975)) (node (node (lf 1425576) (lf 7600878300367170224158) (lf 1425576) (lf 1425576)) (node (lf 14027432077) (lf 9529622542) (lf 14027432077) (lf 14027432077)) (lf 2007157) (lf 3408249))))) (node (node (node (node (node (lf 17314627594) (lf 3539321) (lf 17314627594) (lf 17314627594)) (node (lf 10920724719606218129416) (lf 7600896314765679738910) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 990906280989720716) (lf 1125977980355641358) (lf 990906280989720716) (lf 990906280989720716)) (lf 1675407239156768820)) (node (node (lf 86321394720901) (lf 837756396606275614) (lf 86321394720901) (lf 86321394720901)) (node (lf 16174686381) (lf 9529729038) (lf 16174686381) (lf 16174686381)) (node (lf 1761367) (lf 108856349179924) (lf 1761367) (lf 1761367)) (lf 14020102025499227422780)) (node (node (lf 30238650343447) (lf 7379472327789397770256) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124077) (lf 15570108449) (lf 4094124077) (lf 4094124077)) (node (lf 6241820701) (lf 9002749782979330211866) (lf 6241820701) (lf 6241820701)) (lf 3211543)) (node (node (lf 51129237069845) (lf 6862945485923151052828) (lf 51129237069845) (lf 51129237069845)) (node (lf 1459212463588810818) (lf 127552476479496) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1621361844068098088) (lf 16375513138) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3490121))) (node (node (node (lf 22541666230281) (lf 878287698908119056) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104447385737) (lf 9298140884738121613342) (lf 128104447385737) (lf 128104447385737)) (node (lf 1071978771065200838) (lf 891790796242960398) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 2023543)) (node (node (lf 25840603766799) (lf 963877535123947578) (lf 25840603766799) (lf 25840603766799)) (node (lf 103366442524836) (lf 134148203487252) (lf 103366442524836) (lf 103366442524836)) (node (lf 135804116066455) (lf 15570108436) (lf 135804116066455) (lf 135804116066455)) (lf 16846151871)) (node (node (lf 963870386017198226) (lf 6420169582758764707864) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12684992669) (lf 137447141425185) (lf 12684992669) (lf 12684992669)) (node (lf 6376087583) (lf 10335436826) (lf 6376087583) (lf 6376087583)) (lf 3490079)) (node (node (lf 34636696870935) (lf 7822257242551085383708) (lf 34636696870935) (lf 34636696870935)) (node (lf 118211393167559) (lf 78074720927756) (lf 118211393167559) (lf 118211393167559)) (node (lf 2056427) (lf 130855037943876) (lf 2056427) (lf 2056427)) (lf 3391835))) (node (node (node (lf 900803498022609028) (lf 878288798956634136) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3020201997) (lf 8043708259921224646714) (lf 3020201997) (lf 3020201997)) (node (lf 14027448525) (lf 9224263827654508593166) (lf 14027448525) (lf 14027448525)) (lf 66528306077785)) (node (node (lf 783713206245908618) (lf 6346364587667236257808) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1107989974287310998) (lf 882795691481792545) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14564384981) (lf 738672805616582678) (lf 14564384981) (lf 14564384981)) (lf 3252619)) (node (node (lf 17044376608779) (lf 7379409281792660979736) (lf 17044376608779) (lf 17044376608779)) (node (lf 1564847) (lf 639585919380340744) (lf 1564847) (lf 1564847)) (node (lf 778273) (lf 9002902910864219226148) (lf 778273) (lf 778273)) (lf 3260715)) (node (node (lf 8191210140627843104910) (lf 7379454321087469649950) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128106595147973) (lf 84671790792716) (lf 128106595147973) (lf 128106595147973)) (node (lf 1957999) (lf 1126008766681727046) (lf 1957999) (lf 1957999)) (lf 3309923))) (node (node (node (lf 15944059559947) (lf 1135014318682636312) (lf 15944059559947) (lf 15944059559947)) (node (lf 16040583343) (lf 10805641224) (lf 16040583343) (lf 16040583343)) (node (lf 51132995625029) (lf 10066509844) (lf 51132995625029) (lf 51132995625029)) (lf 2056315)) (node (node (lf 97316510998665) (lf 8043483056850111528976) (lf 97316510998665) (lf 97316510998665)) (node (lf 16711622809) (lf 13153894433) (lf 16711622809) (lf 16711622809)) (node (lf 12765570287955625000986) (lf 8560181045397803286550) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3195149)) (node (node (lf 120407060603027) (lf 7896026202248525037592) (lf 120407060603027) (lf 120407060603027)) (node (lf 1548473) (lf 9002704737087451774984) (lf 1548473) (lf 1548473)) (node (lf 1777873) (lf 9224443983734231646244) (lf 1777873) (lf 1777873)) (lf 3473729)) (node (node (lf 160532187676709) (lf 7527055295275178770462) (lf 160532187676709) (lf 160532187676709)) (node (lf 8560262142083443769480) (lf 130851279847436) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13577380161131920359472) (lf 135256305746036) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3506545)))) (node (node (node (node (lf 1204363) (lf 3342715) (lf 1204363) (lf 1204363)) (node (lf 12416524453) (lf 9150422816960100646942) (lf 12416524453) (lf 12416524453)) (node (lf 61029271330887) (lf 82472901722126) (lf 61029271330887) (lf 61029271330887)) (lf 136905641320661)) (node (node (lf 95118293049477) (lf 954870333990141982) (lf 95118293049477) (lf 95118293049477)) (node (lf 168228903354419) (lf 1098966829294845966) (lf 168228903354419) (lf 168228903354419)) (node (lf 52232641470487) (lf 134148203626516) (lf 52232641470487) (lf 52232641470487)) (lf 139105067245757)) (node (node (lf 1252030385236410391) (lf 7822230214356251344912) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4094074909) (lf 15973228654) (lf 4094074909) (lf 4094074909)) (node (lf 14832853205) (lf 10335174682) (lf 14832853205) (lf 14832853205)) (lf 3408153)) (node (node (lf 85837127663781805736230924) (lf 8043555121041219354652) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 117111478853765) (lf 137448081276936) (lf 117111478853765) (lf 117111478853765)) (node (lf 136905372803241) (lf 134148203888690) (lf 136905372803241) (lf 136905372803241)) (lf 3490125))) (node (node (node (lf 1188989886728896521) (lf 878296495001272336) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 3959791627) (lf 8043618180232095678508) (lf 3959791627) (lf 3959791627)) (node (lf 8781650092566125265038) (lf 1107963581577969678) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1684412239320891446)) (node (node (lf 43433863667727) (lf 954873085252239432) (lf 43433863667727) (lf 43433863667727)) (node (lf 134153036538020) (lf 891795194289332246) (lf 134153036538020) (lf 134153036538020)) (node (lf 1108004270018969750) (lf 16778215444) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 137455464202462)) (node (node (lf 13745439023113) (lf 7379400274593406222360) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228341791) (lf 5682227753418909384712) (lf 4228341791) (lf 4228341791)) (node (lf 14967070935) (lf 135250265948186) (lf 14967070935) (lf 14967070935)) (lf 3227941)) (node (node (lf 52231030431771) (lf 9297996768450533867548) (lf 52231030431771) (lf 52231030431771)) (node (lf 117661570228418) (lf 693631310173995020) (lf 117661570228418) (lf 117661570228418)) (node (lf 16175161517) (lf 1044942872669470788) (lf 16175161517) (lf 16175161517)) (lf 3318163))) (node (node (node (lf 1138699) (lf 878297595049787416) (lf 1138699) (lf 1138699)) (node (lf 11879686309) (lf 9150566947541339553850) (lf 11879686309) (lf 11879686309)) (node (lf 14027432137) (lf 134149948997646) (lf 14027432137) (lf 14027432137)) (lf 113643749955257345633878072)) (node (node (lf 927837191354310794) (lf 7600743184681767469072) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8120639541) (lf 90165456699425) (lf 8120639541) (lf 8120639541)) (node (lf 14564368585) (lf 9076536757075279380502) (lf 14564368585) (lf 14564368585)) (lf 3318163)) (node (node (lf 32437673615371) (lf 7895918115857467949080) (lf 32437673615371) (lf 32437673615371)) (node (lf 499761) (lf 9126969352) (lf 499761) (lf 499761)) (node (lf 1056857) (lf 130852890460196) (lf 1056857) (lf 1056857)) (lf 3162419)) (node (node (lf 270365) (lf 8043537107742221467678) (lf 270365) (lf 270365)) (node (lf 128107668906183) (lf 891789696731332620) (lf 128107668906183) (lf 128107668906183)) (node (lf 1648378493627121710) (lf 15570108498) (lf 1648378493627121710) (lf 1648378493627121710)) (lf 3228009))) (node (node (node (lf 42334217707533) (lf 878304192388087836) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719377) (lf 1107974028146950152) (lf 3288719377) (lf 3288719377)) (node (lf 64327672045637) (lf 84665750994964) (lf 64327672045637) (lf 64327672045637)) (lf 1702428286225432634)) (node (node (lf 7674638256168252850312) (lf 6420178585559972954128) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 67624193450011) (lf 107762944720964) (lf 67624193450011) (lf 67624193450011)) (node (lf 138003676356763) (lf 130851950936086) (lf 138003676356763) (lf 138003676356763)) (lf 3244303)) (node (node (lf 120407194820755) (lf 6198817663272125448220) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515681) (lf 9224110701968642834440) (lf 1515681) (lf 1515681)) (node (lf 876611) (lf 1044942872669356082) (lf 876611) (lf 876611)) (lf 3178821)) (node (node (lf 810742502202318980) (lf 6862999530218191224862) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 51132458639373) (lf 1044912086343893004) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175145169) (lf 1099009158747635794) (lf 16175145169) (lf 16175145169)) (lf 3309941)))) (node (node (node (node (lf 9463472261) (lf 3441021) (lf 9463472261) (lf 9463472261)) (node (lf 15637815465) (lf 8043699237328807100446) (lf 15637815465) (lf 15637815465)) (node (lf 100949364644900102929432590) (lf 9076473702282449567758) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139104933028021)) (node (node (lf 6346382602072256233604) (lf 918826688061136936) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 29140480991253) (lf 107756703195156) (lf 29140480991253) (lf 29140480991253)) (node (lf 65427317907527) (lf 107757643005972) (lf 65427317907527) (lf 65427317907527)) (lf 16980549821)) (node (node (lf 100615582834835) (lf 7600959357463881646096) (lf 100615582834835) (lf 100615582834835)) (node (lf 8389107741) (lf 16375619700) (lf 8389107741) (lf 8389107741)) (node (lf 16980353237) (lf 107762474844186) (lf 16980353237) (lf 16980353237)) (lf 3195163)) (node (node (lf 121508719730829) (lf 6862999529118679597084) (lf 121508719730829) (lf 121508719730829)) (node (lf 954873085387358340) (lf 9076842994153359736840) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 136355549880488) (lf 1126030756914511922) (lf 136355549880488) (lf 136355549880488)) (lf 3227987))) (node (node (node (lf 110510650499205) (lf 954842291477438480) (lf 110510650499205) (lf 110510650499205)) (node (lf 7181033483) (lf 7822257255745224917044) (lf 7181033483) (lf 7181033483)) (node (lf 5436465225) (lf 8560172033800502018062) (lf 5436465225) (lf 5436465225)) (lf 16712130775)) (node (node (lf 87420906365067) (lf 1117005965339246659) (lf 87420906365067) (lf 87420906365067)) (node (lf 65424633258007) (lf 1098966829831716886) (lf 65424633258007) (lf 65424633258007)) (node (lf 5973401685) (lf 135247849734164) (lf 5973401685) (lf 5973401685)) (lf 1056893)) (node (node (lf 84628054252200188107210772) (lf 8855139800492854706200) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819325111) (lf 8559919828922833928200) (lf 12819325111) (lf 12819325111)) (node (lf 14967038159) (lf 891802890870865956) (lf 14967038159) (lf 14967038159)) (lf 3408169)) (node (node (lf 105014032031895) (lf 8043708243428550230044) (lf 105014032031895) (lf 105014032031895)) (node (lf 40136939708425) (lf 1044912086343385100) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980517037) (lf 127556637229126) (lf 16980517037) (lf 16980517037)) (lf 3473761))) (node (node (node (lf 1812062219) (lf 918817891968114712) (lf 1812062219) (lf 1812062219)) (node (lf 11611185293) (lf 1319041) (lf 11611185293) (lf 11611185293)) (node (lf 14027399313) (lf 1098956382189273102) (lf 14027399313) (lf 14027399313)) (lf 136905775325369)) (node (node (lf 44531361898505) (lf 9297843639466133225488) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416639145) (lf 1107975679092113444) (lf 12416639145) (lf 12416639145)) (node (lf 14564270233) (lf 1044917583901769750) (lf 14564270233) (lf 14564270233)) (lf 3482023)) (node (node (lf 10404224882845128286218) (lf 9297870665461944008728) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1056825) (lf 6051207670890045292552) (lf 1056825) (lf 1056825)) (node (lf 106390194915959185433296928) (lf 1044925280483426340) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3309875)) (node (node (lf 1319069) (lf 7527046288075924013086) (lf 1319069) (lf 1319069)) (node (lf 128107668906181) (lf 1098955282677383180) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507191861423) (lf 16778215506) (lf 132507191861423) (lf 132507191861423)) (lf 3211631))) (node (node (node (lf 9887797121270329483274) (lf 963877533110681628) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 7583703081) (lf 891789696731193356) (lf 7583703081) (lf 7583703081)) (node (lf 134704738771141) (lf 84667898478612) (lf 134704738771141) (lf 134704738771141)) (lf 139105067229371)) (node (node (lf 29139004497941) (lf 7526983229984559317008) (lf 29139004497941) (lf 29139004497941)) (node (lf 8254873627) (lf 13288874054) (lf 8254873627) (lf 8254873627)) (node (lf 137453719216282) (lf 1098960780235784214) (lf 137453719216282) (lf 137453719216282)) (lf 3490065)) (node (node (lf 8043492070650799079562) (lf 7379409283991684235292) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 565315) (lf 74772294025224) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 108857154650162) (lf 1990851) (lf 1990851)) (lf 3342661)) (node (node (lf 98967590576260) (lf 7896017198347805163550) (lf 98967590576260) (lf 98967590576260)) (node (lf 1495245659191222284) (lf 78068681179150) (lf 1495245659191222284) (lf 1495245659191222284)) (lf 16846332147) (lf 3277175)))) (node (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 97318121808009) (lf 8043735266125826129950) (lf 97318121808009) (lf 97318121808009)) (node (lf 131406606491847) (lf 9002749776382260445198) (lf 131406606491847) (lf 131406606491847)) (lf 1135043461982863540)) (node (node (lf 7527046286980775231620) (lf 900827139401121836) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64324987297813) (lf 1318932) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415255) (lf 1098987168514752532) (lf 135804250415255) (lf 135804250415255)) (lf 16846348511)) (node (node (lf 118209782145171) (lf 7896161305839299887120) (lf 118209782145171) (lf 118209782145171)) (node (lf 16980091067) (lf 16778215457) (lf 16980091067) (lf 16980091067)) (node (lf 16980353181) (lf 108861986488346) (lf 16980353181) (lf 16980353181)) (lf 3391773)) (node (node (lf 8117414157133615939724) (lf 8043600157037493141532) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12027664488512367419458) (lf 6051171644292049518604) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 8255299691) (lf 9002902928456405270596) (lf 8255299691) (lf 8255299691)) (lf 3391829))) (node (node (node (lf 110511187435657) (lf 1134986279256612880) (lf 110511187435657) (lf 110511187435657)) (node (lf 1342130966160048138) (lf 8043618185729653817398) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 5436448785) (lf 891790797048430606) (lf 5436448785) (lf 5436448785)) (lf 16577650871)) (node (node (lf 113810124972175) (lf 1117012562409111619) (lf 113810124972175) (lf 113810124972175)) (node (lf 16577405111) (lf 10335035418) (lf 16577405111) (lf 16577405111)) (node (lf 5973385241) (lf 1126030756914511892) (lf 5973385241) (lf 5973385241)) (lf 3187075)) (node (node (lf 972865490711134344) (lf 6346391613663047041048) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12819292335) (lf 639585917232857096) (lf 12819292335) (lf 12819292335)) (node (lf 14966972575) (lf 9224254832549881741348) (lf 14966972575) (lf 14966972575)) (lf 3522857)) (node (node (lf 122608365592731) (lf 9150566931048665137180) (lf 122608365592731) (lf 122608365592731)) (node (lf 99135754527527676485877768) (lf 82472767504396) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 138554573144236) (lf 137452242026566) (lf 138554573144236) (lf 138554573144236)) (lf 3162467))) (node (node (node (lf 10403029131) (lf 963877532842246168) (lf 10403029131) (lf 10403029131)) (node (lf 7449468943) (lf 74769005445128) (lf 7449468943) (lf 7449468943)) (node (lf 1522266157712302146) (lf 9224416950041839468558) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 1121531563521933496)) (node (node (lf 82209907429036952849055752) (lf 6862891436130552741904) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416622745) (lf 1318962) (lf 12416622745) (lf 12416622745)) (node (lf 67626341195859) (lf 882787995840184342) (lf 67626341195859) (lf 67626341195859)) (lf 3211529)) (node (node (lf 87421711769739) (lf 7822203197156533583896) (lf 87421711769739) (lf 87421711769739)) (node (lf 1564861) (lf 693629112761401352) (lf 1564861) (lf 1564861)) (node (lf 1826977) (lf 1125990074984054820) (lf 1826977) (lf 1826977)) (lf 3522871)) (node (node (lf 29140078370853) (lf 8043555122140730982430) (lf 29140078370853) (lf 29140078370853)) (node (lf 8560262142083443769540) (lf 9002902897670079692812) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080995317913600174) (lf 137454523727976) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3342703))) (node (node (node (lf 112709673787531) (lf 878294296917508126) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879702673) (lf 1107974028415385612) (lf 11879702673) (lf 11879702673)) (node (lf 134155184308437) (lf 11006148628) (lf 134155184308437) (lf 134155184308437)) (lf 9298289549712696230074)) (node (node (lf 1243039678521868309) (lf 9297870661063897497616) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 137451705696443) (lf 1126008769299300422) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241869901) (lf 9224470997635414523926) (lf 6241869901) (lf 6241869901)) (lf 3277077)) (node (node (lf 8043618172539877081226) (lf 8043492070646436053020) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1630403) (lf 891787498513547272) (lf 1630403) (lf 1630403)) (node (lf 66528037642281) (lf 1126008766681628722) (lf 66528037642281) (lf 66528037642281)) (lf 3260743)) (node (node (lf 1491112) (lf 7896026205547059920926) (lf 1491112) (lf 1491112)) (node (lf 14832738501) (lf 78070828662798) (lf 14832738501) (lf 14832738501)) (lf 68727597867093) (lf 3424633))))) (node (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 10920940896786848227336) (lf 7822257243650597011486) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 1695823) (lf 675618012786769934) (lf 1695823) (lf 1695823)) (lf 1675405039931916340)) (node (node (lf 95118293082253) (lf 878304192522305566) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879653521) (lf 10805690382) (lf 11879653521) (lf 11879653521)) (node (lf 48934106587207) (lf 409620) (lf 48934106587207) (lf 48934106587207)) (lf 14020102025498824769596)) (node (node (lf 47830836387863) (lf 7822194185559232315408) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124061) (lf 15570575464) (lf 4094124061) (lf 4094124061)) (node (lf 8389369933) (lf 9224110711864247484442) (lf 8389369933) (lf 8389369933)) (lf 3277079)) (node (node (lf 33537051025421) (lf 8043537106642709839900) (lf 33537051025421) (lf 33537051025421)) (node (lf 1459212463857246274) (lf 130851011411976) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 1621357445551554600) (lf 16509747250) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3375437))) (node (node (node (lf 40133852274697) (lf 878288798419763216) (lf 40133852274697) (lf 40133852274697)) (node (lf 8560118009301034107016) (lf 8043618178033072422952) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 999913480378695822) (lf 9529868302) (lf 999913480378695822) (lf 999913480378695822)) (lf 66528440148023)) (node (node (lf 43432789811215) (lf 981886979388497978) (lf 43432789811215) (lf 43432789811215)) (node (lf 1098981675520925860) (lf 134151224066068) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1108007568621101254) (lf 15972810772) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 16577847519)) (node (node (lf 963870386419859607) (lf 6641530511643681980440) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16980091053) (lf 5239505895649074839560) (lf 16980091053) (lf 16980091053)) (node (lf 6376054863) (lf 127553684439066) (lf 6376054863) (lf 6376054863)) (lf 3522847)) (node (node (lf 52228882915351) (lf 8043618171436002656284) (lf 52228882915351) (lf 52228882915351)) (node (lf 963883583378350274) (lf 639588118403596300) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16846282987) (lf 134153572876356) (lf 16846282987) (lf 16846282987)) (lf 3440987))) (node (node (node (lf 900812294115631236) (lf 878294296514854936) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 4094009357) (lf 8043735281518988918842) (lf 4094009357) (lf 4094009357)) (node (lf 14027448521) (lf 9530130446) (lf 14027448521) (lf 14027448521)) (lf 66528306077753)) (node (node (lf 927828394321764490) (lf 6420151563962208682000) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3825655861) (lf 891802890870751265) (lf 3825655861) (lf 3825655861)) (node (lf 14564384969) (lf 7305649325995941199894) (lf 14564384969) (lf 14564384969)) (lf 3260675)) (node (node (lf 32437673631771) (lf 7526983234382605828120) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564831) (lf 8559928836122088685576) (lf 1564831) (lf 1564831)) (node (lf 761945) (lf 9224263839749136498724) (lf 761945) (lf 761945)) (lf 3309867)) (node (node (lf 8191210140627843072142) (lf 7600815249972386922526) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 110514274869385) (lf 693631313932140556) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856929839) (lf 9003056051943247773766) (lf 62129856929839) (lf 62129856929839)) (lf 3342691))) (node (node (node (lf 24740957888523) (lf 711654507528044572) (lf 24740957888523) (lf 24740957888523)) (node (lf 16040452239) (lf 1044923633363648520) (lf 16040452239) (lf 16040452239)) (node (lf 64327135158341) (lf 82468875190292) (lf 64327135158341) (lf 64327135158341)) (lf 68727731871803)) (node (node (lf 114908697043081) (lf 9150287701274697891856) (lf 114908697043081) (lf 114908697043081)) (node (lf 1531963) (lf 13154656324) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961242) (lf 9002902903167637831702) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3244301)) (node (node (lf 102814874558603) (lf 7822257240352062128152) (lf 102814874558603) (lf 102814874558603)) (node (lf 1548465) (lf 738665109035188232) (lf 1548465) (lf 1548465)) (node (lf 1777825) (lf 891820483057057842) (lf 1777825) (lf 1777825)) (lf 3506497)) (node (node (lf 99517413531813) (lf 7822203200455068467230) (lf 99517413531813) (lf 99517413531813)) (node (lf 8560262142083443753096) (lf 134149814779916) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16175194345) (lf 137455329034356) (lf 16175194345) (lf 16175194345)) (lf 3539313)))) (node (node (node (node (lf 1597579) (lf 3375485) (lf 1597579) (lf 1597579)) (node (lf 11342749833) (lf 9297996769550045495326) (lf 11342749833) (lf 11342749833)) (node (lf 61028197523471) (lf 675618014934253582) (lf 61028197523471) (lf 61028197523471)) (lf 136905641320629)) (node (node (lf 112710479093893) (lf 981891931754414110) (lf 112710479093893) (lf 112710479093893)) (node (lf 168229171789875) (lf 1107974028549603342) (lf 168229171789875) (lf 168229171789875)) (node (lf 65426781003847) (lf 137447141163028) (lf 65426781003847) (lf 65426781003847)) (lf 16980599005)) (node (node (lf 1252047977422454807) (lf 7600878292670588829712) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8389107765) (lf 15972966510) (lf 8389107765) (lf 8389107765)) (node (lf 14832853197) (lf 84667898675226) (lf 14832853197) (lf 14832853197)) (lf 3424537)) (node (node (lf 103914386186381) (lf 9297933718055750565916) (lf 103914386186381) (lf 103914386186381)) (node (lf 954875284611965122) (lf 1044909887320637448) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 132506789159081) (lf 1099005860212703282) (lf 132506789159081) (lf 132506789159081)) (lf 3359055))) (node (node (node (lf 1188989886728962057) (lf 878297594512916496) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 7181131821) (lf 8043618181331607306286) (lf 7181131821) (lf 7181131821)) (node (lf 1071978770998018190) (lf 7305793436785970806798) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 205616661053494)) (node (node (lf 9961448981879765196810) (lf 1080973874818842696) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1098981675520925860) (lf 10066599958) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 9076798002144061472918) (lf 127550328815636) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 137455464071358)) (node (node (lf 48929945346069) (lf 7600761203478323494936) (lf 48929945346069) (lf 48929945346069)) (node (lf 4228309039) (lf 630578717978099720) (lf 4228309039) (lf 4228309039)) (node (lf 14967070927) (lf 137449289236506) (lf 14967070927) (lf 14967070927)) (lf 3260709)) (node (node (lf 86441664369572614550798350) (lf 8043681221830785957916) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1646665) (lf 76969169551372) (lf 1646665) (lf 1646665)) (node (lf 16980467885) (lf 1098986069003223108) (lf 16980467885) (lf 16980467885)) (lf 3375457))) (node (node (node (lf 1006739467) (lf 878300893584719896) (lf 1006739467) (lf 1006739467)) (node (lf 11879686285) (lf 9298140900131284402234) (lf 11879686285) (lf 11879686285)) (node (lf 16174948557) (lf 135249460641806) (lf 16174948557) (lf 16174948557)) (lf 136905775554793)) (node (node (lf 1187857) (lf 7822104113566684741648) (lf 1187857) (lf 1187857)) (node (lf 3825541145) (lf 1098968476816801825) (lf 3825541145) (lf 3825541145)) (node (lf 16711885013) (lf 9224110709665224228886) (lf 16711885013) (lf 16711885013)) (lf 3326211)) (node (node (lf 50029859659787) (lf 8043492068447412797464) (lf 50029859659787) (lf 50029859659787)) (node (lf 499745) (lf 1044909887320129544) (lf 499745) (lf 499745)) (node (lf 729121) (lf 134151425392676) (lf 729121) (lf 729121)) (lf 3195187)) (node (node (lf 270361) (lf 9297915704756752678942) (lf 270361) (lf 270361)) (node (lf 119310502125705) (lf 9395650572) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507192090831) (lf 15972810834) (lf 132507192090831) (lf 132507192090831)) (lf 3260777))) (node (node (node (lf 42334217805837) (lf 900827138327379996) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288702993) (lf 725157614727577612) (lf 3288702993) (lf 3288702993)) (node (lf 64327135043605) (lf 882790193923571732) (lf 64327135043605) (lf 64327135043605)) (lf 16980599027)) (node (node (lf 7674638256168252833928) (lf 6641539514444890226704) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959840795) (lf 1098986069003108385) (lf 3959840795) (lf 3959840795)) (node (lf 137453853442267) (lf 134150485868566) (lf 137453853442267) (lf 137453853442267)) (lf 3260687)) (node (node (lf 102815008776331) (lf 6346391615862070296604) (lf 102815008776331) (lf 102815008776331)) (node (lf 1450145) (lf 882780298319118344) (lf 1450145) (lf 1450145)) (node (lf 23757406274) (lf 1071964470836232242) (lf 23757406274) (lf 23757406274)) (lf 3195205)) (node (node (lf 98967590600869) (lf 7379508364282998194206) (lf 98967590600869) (lf 98967590600869)) (node (lf 1495245659191222340) (lf 1098955282677645324) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 16175145137) (lf 1126030756914511954) (lf 16175145137) (lf 16175145137)) (lf 3342709)))) (node (node (node (node (lf 11074084997) (lf 3473789) (lf 11074084997) (lf 11074084997)) (node (lf 12416524425) (lf 7896134291938117009438) (lf 12416524425) (lf 12416524425)) (node (lf 131405666967751) (lf 9224047654872394416142) (lf 131405666967751) (lf 131405666967751)) (lf 136905641074869)) (node (node (lf 7526974222789667537028) (lf 963862685005930536) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 64324987412517) (lf 107762944606228) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426780905495) (lf 13288128532) (lf 65426780905495) (lf 65426780905495)) (lf 16980353213)) (node (node (lf 100615985504407) (lf 7822320286348798918672) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685107381) (lf 16509747233) (lf 12685107381) (lf 12685107381)) (node (lf 14832803997) (lf 882790194863439898) (lf 14832803997) (lf 14832803997)) (lf 3244315)) (node (node (lf 846764701413228684) (lf 7822230220953321111580) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 954875284410613892) (lf 639588114242846732) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131957033337000) (lf 1108019656671526962) (lf 131957033337000) (lf 131957033337000)) (lf 3277139))) (node (node (node (lf 92919001325701) (lf 963849490866397200) (lf 92919001325701) (lf 92919001325701)) (node (lf 7181131787) (lf 8043618184630142189620) (lf 7181131787) (lf 7181131787)) (node (lf 5436465169) (lf 9076680867865308987406) (lf 5436465169) (lf 5436465169)) (lf 16712130743)) (node (node (lf 96216999387275) (lf 1135020368882270286) (lf 96216999387275) (lf 96216999387275)) (node (lf 11437260579666835947542) (lf 738675003700289562) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 5973401673) (lf 137447141425172) (lf 5973401673) (lf 5973401673)) (lf 1056889)) (node (node (lf 84628054252200188107210760) (lf 9150287705672744402968) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325103) (lf 9002641686692668473352) (lf 12819325103) (lf 12819325103)) (node (lf 1827031) (lf 11006263332) (lf 1827031) (lf 1827031)) (lf 3424553)) (node (node (lf 122606218076311) (lf 8043735265026314502172) (lf 122606218076311) (lf 122606218076311)) (node (lf 48933166964745) (lf 1098955282677137420) (lf 48933166964745) (lf 48933166964745)) (node (lf 16174915757) (lf 130855172161606) (lf 16174915757) (lf 16174915757)) (lf 3490145))) (node (node (node (lf 122891) (lf 927825091357073432) (lf 122891) (lf 122891)) (node (lf 12684992653) (lf 134151224172660) (lf 12684992653) (lf 12684992653)) (node (lf 16174948497) (lf 1107963581578231822) (lf 16174948497) (lf 16174948497)) (lf 136905641238745)) (node (node (lf 26939175837705) (lf 5829873768000938803216) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416639129) (lf 1125990074983677985) (lf 12416639129) (lf 12416639129)) (node (lf 16711884953) (lf 1098960780235522070) (lf 16711884953) (lf 16711884953)) (lf 3514795)) (node (node (lf 10404369013426366930954) (lf 7822194189957278826520) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 401441) (lf 675614714251886600) (lf 401441) (lf 401441)) (node (lf 1827037) (lf 1071946878650302500) (lf 1827037) (lf 1827037)) (lf 3326259)) (node (node (lf 1319065) (lf 7600833264370896437278) (lf 1319065) (lf 1319065)) (node (lf 128106595131529) (lf 1107962482066341900) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943823) (lf 130857453863016) (lf 16040943823) (lf 16040943823)) (lf 3244399))) (node (node (node (lf 9887797121271134789642) (lf 981891931620196380) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 7583703057) (lf 10805673996) (lf 7583703057) (lf 7583703057)) (node (lf 134705007206597) (lf 1098962979258581012) (lf 134705007206597) (lf 134705007206597)) (lf 16846119099)) (node (node (lf 46731190542357) (lf 7822131135164449013776) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001394393243) (lf 13288611910) (lf 138001394393243) (lf 138001394393243)) (node (lf 137453853434010) (lf 1125982378402660374) (lf 137453853434010) (lf 137453853434010)) (lf 3522833)) (node (node (lf 8043618172539944263826) (lf 7526983236581629083676) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 581699) (lf 7305793433487435923464) (lf 581699) (lf 581699)) (node (lf 16242262210) (lf 1044943972181000242) (lf 16242262210) (lf 16242262210)) (lf 3162439)) (node (node (lf 12282355881) (lf 8043591150937750011934) (lf 12282355881) (lf 12282355881)) (node (lf 12249052440094493409292) (lf 882783596853755918) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 16846348531) (lf 3309943)))) (node (node (node (node (lf 13221798021) (lf 684626312694005776) (lf 13221798021) (lf 13221798021)) (node (lf 128104984289445) (lf 8043744273325080887326) (lf 128104984289445) (lf 128104984289445)) (node (lf 122609439662223) (lf 9076536752677232869390) (lf 122609439662223) (lf 122609439662223)) (lf 1117027414004367540)) (node (node (lf 7527046286980976582788) (lf 900827139535339566) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 93091568025198314593222676) (lf 1056788) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804653068487) (lf 1107994367903711252) (lf 135804653068487) (lf 135804653068487)) (lf 16846348479)) (node (node (lf 118209782210711) (lf 5829873772398985314328) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058221) (lf 16778535034) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 891797394118197274) (lf 1826911) (lf 1826911)) (lf 3440925)) (node (node (lf 990895282853224588) (lf 7379535384781250838556) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1468216364308684866) (lf 639588116256112652) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 909419) (lf 9076689904751377694788) (lf 909419) (lf 909419)) (lf 3424597))) (node (node (node (lf 110512261177481) (lf 702645109250031640) (lf 110512261177481) (lf 110512261177481)) (node (lf 1342130966965354506) (lf 7896134305132256542774) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 7583965257) (lf 8560181040999756775438) (lf 7583965257) (lf 7583965257)) (lf 1117028513516011702)) (node (node (lf 113811198713999) (lf 5756068777307456864272) (lf 113811198713999) (lf 113811198713999)) (node (lf 12819292311) (lf 10805788698) (lf 12819292311) (lf 12819292311)) (node (lf 5973286937) (lf 1126034055449444372) (lf 5973286937) (lf 5973286937)) (lf 3195139)) (node (node (lf 972878685320454294) (lf 6420178589958019465240) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12819292319) (lf 7231763262812585050120) (lf 12819292319) (lf 12819292319)) (node (lf 1826975) (lf 108862657576996) (lf 1826975) (lf 1826975)) (lf 3162411)) (node (node (lf 122608365592727) (lf 9298140883638609985564) (lf 122608365592727) (lf 122608365592727)) (node (lf 99135754527527676485861384) (lf 675616915422625804) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 131957100478636) (lf 1044943972181098566) (lf 131957100478636) (lf 131957100478636)) (lf 3195235))) (node (node (node (lf 10403045515) (lf 981868287690825752) (lf 10403045515) (lf 10403045515)) (node (lf 11879702671) (lf 74775447896072) (lf 11879702671) (lf 11879702671)) (node (lf 1522266157846519874) (lf 9224443971639603740686) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 1121531563521802424)) (node (node (lf 79724190736521) (lf 7379400270195359711248) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622837) (lf 1056818) (lf 16711622837) (lf 16711622837)) (node (lf 52232909905947) (lf 9002893895968383074326) (lf 52232909905947) (lf 52232909905947)) (lf 3227913)) (node (node (lf 102815008792731) (lf 6715425574329711493144) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564857) (lf 7305604282303086018568) (lf 1564857) (lf 1564857)) (node (lf 1810649) (lf 9224416962136467374116) (lf 1810649) (lf 1810649)) (lf 3350935)) (node (node (lf 1315079681447624741) (lf 6641611579735509680158) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 7969930299079227113608) (lf 9224263826554996965388) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1974385) (lf 134156391448686) (lf 1974385) (lf 1974385)) (lf 3441009))) (node (node (node (lf 95118293049483) (lf 774706001822973982) (lf 95118293049483) (lf 95118293049483)) (node (lf 16174686383) (lf 88520215658510) (lf 16174686383) (lf 16174686383)) (node (lf 134154915848388) (lf 90165456699412) (lf 134154915848388) (lf 134154915848388)) (lf 2072701)) (node (node (lf 1243039680132481045) (lf 6346436645261274316816) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 137451571470490) (lf 671777) (lf 137451571470490) (lf 137451571470490)) (node (lf 8389369947) (lf 9224480004834669281302) (lf 8389369947) (lf 8389369947)) (lf 3293461)) (node (node (lf 1286173) (lf 8855148809891132719132) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 9002902895471056437256) (lf 1613893) (lf 1613893)) (node (lf 62129453998121) (lf 671794) (lf 62129453998121) (lf 62129453998121)) (lf 3293511)) (node (node (lf 1491118) (lf 8043600158137004769310) (lf 1491118) (lf 1491118)) (node (lf 121509793800333) (lf 1044913185855012878) (lf 121509793800333) (lf 121509793800333)) (lf 68727597867061) (lf 3449251))))) (node (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 89464347826477860678565896) (lf 8043618172535514284062) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 61028331806791) (lf 7231799294908138962958) (lf 61028331806791) (lf 61028331806791)) (lf 1675407238955171892)) (node (node (lf 112710479126669) (lf 900827138461597726) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686377) (lf 9530515470) (lf 16174686377) (lf 16174686377)) (node (lf 48934106587159) (lf 5503336468) (lf 48934106587159) (lf 48934106587159)) (lf 16980599029)) (node (node (lf 47832447000599) (lf 9150359758868735950864) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107771) (lf 15570313320) (lf 8389107771) (lf 8389107771)) (node (lf 6241755165) (lf 882790193923768346) (lf 6241755165) (lf 6241755165)) (lf 3293463)) (node (node (lf 51129237069837) (lf 6862963500321660567580) (lf 51129237069837) (lf 51129237069837)) (node (lf 117111747322053) (lf 134149546344456) (lf 117111747322053) (lf 117111747322053)) (node (lf 1621361843598065704) (lf 16778215474) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3391821))) (node (node (node (lf 1188972293469110281) (lf 756683906732064784) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 3959808045) (lf 6862972516317008347180) (lf 3959808045) (lf 3959808045)) (node (lf 1071971074416623758) (lf 78070828908558) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 205616728432726)) (node (node (lf 43433863553039) (lf 981891933633462330) (lf 43433863553039) (lf 43433863553039)) (node (lf 134153036562613) (lf 135250735710228) (lf 134153036562613) (lf 134153036562613)) (node (lf 999917878962077846) (lf 16375513108) (lf 999917878962077846) (lf 999917878962077846)) (lf 16577847487)) (node (node (lf 963870386419851410) (lf 6715317487938654404632) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16980091037) (lf 630578715964833800) (lf 16980091037) (lf 16980091037)) (node (lf 6376054815) (lf 130852219371546) (lf 6376054815) (lf 6376054815)) (lf 3178789)) (node (node (lf 34636696870927) (lf 8855274910680699322396) (lf 34636696870927) (lf 34636696870927)) (node (lf 113263121064130) (lf 8559928838321111941132) (lf 113263121064130) (lf 113263121064130)) (node (lf 16980517099) (lf 135253084520516) (lf 16980517099) (lf 16980517099)) (lf 3490139))) (node (node (node (lf 900812294652502148) (lf 774702703288090648) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11068316686594672459788) (lf 8043744288718243676218) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 16174948559) (lf 127552879132686) (lf 16174948559) (lf 16174948559)) (lf 113643749955258445950812216)) (node (node (lf 927837190414786698) (lf 6641512492847125954576) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 3825655833) (lf 11006148641) (lf 3825655833) (lf 3825655833)) (node (lf 16711885015) (lf 90170020102166) (lf 16711885015) (lf 16711885015)) (lf 3285391)) (node (node (lf 50029859676187) (lf 7600770210677578252312) (lf 50029859676187) (lf 50029859676187)) (node (lf 1056831) (lf 9076437670186895654920) (lf 1056831) (lf 1056831)) (node (lf 761937) (lf 11006525476) (lf 761937) (lf 761937)) (lf 3326251)) (node (node (lf 1318945) (lf 7822176178857304195102) (lf 1318945) (lf 1318945)) (node (lf 128107132035271) (lf 9002704739286475030540) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129856700463) (lf 9224416980828165046342) (lf 62129856700463) (lf 62129856700463)) (lf 3178857))) (node (node (node (lf 24740957921293) (lf 878288799225069596) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071961176731410574) (lf 1071945231127920648) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 46734814781461) (lf 1098960780235292692) (lf 46734814781461) (lf 46734814781461)) (lf 67627146502203)) (node (node (lf 7674566190327676371080) (lf 6198817656675055681552) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 67624059232283) (lf 13154394180) (lf 67624059232283) (lf 67624059232283)) (node (lf 12765696389844770185242) (lf 10067001366) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 3162383)) (node (node (lf 120407060603019) (lf 8043618169236979400728) (lf 120407060603019) (lf 120407060603019)) (node (lf 1548449) (lf 7305649318299359805448) (lf 1548449) (lf 1548449)) (node (lf 1712289) (lf 13153894450) (lf 1712289) (lf 1712289)) (lf 3522881)) (node (node (lf 95119098552453) (lf 8043564129339985739806) (lf 95119098552453) (lf 95119098552453)) (node (lf 1679437) (lf 135249326424076) (lf 1679437) (lf 1679437)) (node (lf 16175194321) (lf 137455463252086) (lf 16175194321) (lf 16175194321)) (lf 3178869)))) (node (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 15637749925) (lf 7600959365160463040542) (lf 15637749925) (lf 15637749925)) (node (lf 61029271330831) (lf 8559964868217642598414) (lf 61029271330831) (lf 61029271330831)) (lf 139104664576213)) (node (node (lf 112711552835717) (lf 1135014319085289502) (lf 112711552835717) (lf 112711552835717)) (node (lf 168229171806259) (lf 90162369667092) (lf 168229171806259) (lf 168229171806259)) (node (lf 47834326425623) (lf 891820483057057812) (lf 47834326425623) (lf 47834326425623)) (lf 16980598973)) (node (node (lf 1252047979033067543) (lf 7896026197850478526480) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094009373) (lf 16375513121) (lf 4094009373) (lf 4094009373)) (node (lf 14832853149) (lf 1044919782925025306) (lf 14832853149) (lf 14832853149)) (lf 3490073)) (node (node (lf 121506572230797) (lf 6862972507520915324956) (lf 121506572230797) (lf 121506572230797)) (node (lf 7822338331541218279556) (lf 1098953083654389768) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136904835670185) (lf 1108013059601662002) (lf 136904835670185) (lf 136904835670185)) (lf 3162451))) (node (node (node (lf 84122371432581) (lf 878304191582781456) (lf 84122371432581) (lf 84122371432581)) (node (lf 7181017099) (lf 7600959373956556062766) (lf 7181017099) (lf 7181017099)) (node (lf 1712209) (lf 107761669537806) (lf 1712209) (lf 1712209)) (lf 16712130803)) (node (node (lf 9961593097067841052682) (lf 1135017070347386952) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1499191) (lf 10805755926) (lf 1499191) (lf 1499191)) (node (lf 1108007568553853078) (lf 130849266352148) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 137454927200446)) (node (node (lf 48929945329673) (lf 7895909108658213191704) (lf 48929945329673) (lf 48929945329673)) (node (lf 4228309023) (lf 76974940848136) (lf 4228309023) (lf 4228309023)) (node (lf 1827035) (lf 1098962979259039770) (lf 1827035) (lf 1827035)) (lf 3309861)) (node (node (lf 86441664369572614550765582) (lf 7822338307344378200092) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 44535120453701) (lf 9395404812) (lf 44535120453701) (lf 44535120453701)) (node (lf 15772262573) (lf 1107993268392181828) (lf 15772262573) (lf 15772262573)) (lf 3408225))) (node (node (node (lf 1812045835) (lf 819738699561877528) (lf 1812045835) (lf 1812045835)) (node (lf 103915460010125) (lf 88519813898248) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027432081) (lf 137448483930126) (lf 14027432081) (lf 14027432081)) (lf 136905775554777)) (node (node (lf 9346855575561) (lf 7895891089861657165840) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639513) (lf 1098968479837356068) (lf 8120639513) (lf 8120639513)) (node (lf 14564368537) (lf 10066739222) (lf 14564368537) (lf 14564368537)) (lf 3350935)) (node (node (lf 50031738740763) (lf 8855148807692109463576) (lf 50031738740763) (lf 50031738740763)) (node (lf 466993) (lf 1098953083653881864) (lf 466993) (lf 466993)) (node (lf 1056849) (lf 135250937036836) (lf 1056849) (lf 1056849)) (lf 3227955)) (node (node (lf 270353) (lf 6862963501421172195358) (lf 270353) (lf 270353)) (node (lf 128106595147913) (lf 76971317280780) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175194319) (lf 16375513170) (lf 16175194319) (lf 16175194319)) (lf 3309929))) (node (node (node (lf 9887652997286160605194) (lf 927848736091652124) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 7583703085) (lf 738667307118895116) (lf 7583703085) (lf 7583703085)) (node (lf 102762974726248130400632900) (lf 891797393312530452) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16980599003)) (node (node (lf 10403111059) (lf 6862900443329807499280) (lf 10403111059) (lf 10403111059)) (node (lf 8254873651) (lf 1098986072023400516) (lf 8254873651) (lf 8254873651)) (node (lf 122060556427418) (lf 135249997512726) (lf 122060556427418) (lf 122060556427418)) (lf 3440913)) (node (node (lf 120409073868947) (lf 6641539521041959993372) (lf 120409073868947) (lf 120409073868947)) (node (lf 855787295642878112) (lf 891787497708077064) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1990891) (lf 1098986069003108402) (lf 1990891) (lf 1990891)) (lf 3260741)) (node (node (lf 94569275629700) (lf 7600869293167915466782) (lf 94569275629700) (lf 94569275629700)) (node (lf 12249052440094493409292) (lf 1107962482066604044) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1085498367650955440) (lf 1108019656671526994) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 3211639)))) (node (node (node (node (lf 13221568645) (lf 3506557) (lf 13221568645) (lf 13221568645)) (node (lf 15637881001) (lf 8043708244528061857822) (lf 15637881001) (lf 15637881001)) (node (lf 114912858267791) (lf 84671925010446) (lf 114912858267791) (lf 114912858267791)) (lf 139104664330421)) (node (node (lf 7527046280383705464964) (lf 981877083783847976) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64324987412501) (lf 108862456250388) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804250415303) (lf 108857154650132) (lf 135804250415303) (lf 135804250415303)) (lf 1139548161054572732)) (node (node (lf 118209782161559) (lf 7822338300747308433424) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107373) (lf 16510099574) (lf 12685107373) (lf 12685107373)) (node (lf 16980353229) (lf 9002893898167406329882) (lf 16980353229) (lf 16980353229)) (lf 3277083)) (node (node (lf 990879889489084556) (lf 8043591149838238384156) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1630279) (lf 5534662810227242549260) (lf 1630279) (lf 1630279)) (node (lf 136355079848104) (lf 108864805060676) (lf 136355079848104) (lf 136355079848104)) (lf 3293523))) (node (node (node (lf 110511187370117) (lf 981863889644314640) (lf 110511187370117) (lf 110511187370117)) (node (lf 1342104577880981514) (lf 7822320306140008218676) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 5436448841) (lf 9224254820455253835790) (lf 5436448841) (lf 5436448841)) (lf 136905775308983)) (node (node (lf 113809185431691) (lf 1135023667417153620) (lf 113809185431691) (lf 113809185431691)) (node (lf 11437512784544570728470) (lf 738678859909857306) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 5973401625) (lf 1099005860212703252) (lf 5973401625) (lf 5973401625)) (lf 1056881)) (node (node (lf 84628054252200188107194376) (lf 9297861658262689251352) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325087) (lf 639585915219591176) (lf 12819325087) (lf 12819325087)) (node (lf 14967038111) (lf 107763145932836) (lf 14967038111) (lf 14967038111)) (lf 3457321)) (node (node (lf 105014032031887) (lf 8043744272225569259548) (lf 105014032031887) (lf 105014032031887)) (node (lf 57729259986953) (lf 1107962482066096140) (lf 57729259986953) (lf 57729259986953)) (node (lf 16980222125) (lf 134153707094086) (lf 16980222125) (lf 16980222125)) (lf 3514795))) (node (node (node (lf 221195) (lf 954846689523949592) (lf 221195) (lf 221195)) (node (lf 846773498580074636) (lf 725156514947497992) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 50033618231379) (lf 1125977980356149262) (lf 50033618231379) (lf 50033618231379)) (lf 136905641107641)) (node (node (lf 82209907429036952849072140) (lf 6198808649475800924176) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622839) (lf 108856349179937) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 1125982378402398230) (lf 1794139) (lf 1794139)) (lf 3547567)) (node (node (lf 10404369013426501148682) (lf 7379481339386699038744) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1056817) (lf 82472499068936) (lf 1056817) (lf 1056817)) (node (lf 1827033) (lf 1098968476817178660) (lf 1827033) (lf 1827033)) (lf 3391797)) (node (node (lf 1319057) (lf 7822194193255813709854) (lf 1319057) (lf 1319057)) (node (lf 128107132035209) (lf 107761535320076) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407411798191) (lf 134155988795496) (lf 131407411798191) (lf 131407411798191)) (lf 3285391))) (node (node (node (lf 86321394720907) (lf 1116978477548462108) (lf 86321394720907) (lf 86321394720907)) (node (lf 11879702701) (lf 1044912086343491596) (lf 11879702701) (lf 11879702701)) (node (lf 1098999269854716100) (lf 90163309215764) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 138005018534075)) (node (node (lf 46732801155093) (lf 7895918111459421437968) (lf 46732801155093) (lf 46732801155093)) (node (lf 138001528610971) (lf 1044943976006484038) (lf 138001528610971) (lf 138001528610971)) (node (lf 1810525) (lf 9224416954439885979670) (lf 1810525) (lf 1810525)) (lf 3178773)) (node (node (lf 8043618172539944263818) (lf 7600770212876601507868) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 680003) (lf 107761266884616) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 1098987168514752562) (lf 1908841) (lf 1908841)) (lf 3211591)) (node (node (lf 12215238824) (lf 6863008537417445982238) (lf 12215238824) (lf 12215238824)) (node (lf 14027432133) (lf 891790796242714638) (lf 14027432133) (lf 14027432133)) (lf 137455464251635) (lf 3342711)))) (node (node (node (node (lf 882795696314450053) (lf 878285499884830736) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 101716168319113) (lf 8855419026968287068190) (lf 101716168319113) (lf 101716168319113)) (node (lf 131405532684431) (lf 9224110705267177717774) (lf 131405532684431) (lf 131405532684431)) (lf 1135041812513849524)) (node (node (lf 1171471) (lf 954870335466537012) (lf 1171471) (lf 1171471)) (node (lf 134702591025317) (lf 5503197204) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976533143) (lf 1126008766681628692) (lf 122609976533143) (lf 122609976533143)) (lf 16846282975)) (node (node (lf 819742003801809042) (lf 6198808653873847435288) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12685058205) (lf 16778272890) (lf 12685058205) (lf 12685058205)) (node (lf 6376087639) (lf 8560181047596826542106) (lf 6376087639) (lf 6376087639)) (lf 3473693)) (node (node (lf 1302559) (lf 7527109337371195686940) (lf 1302559) (lf 1302559)) (node (lf 1468220762355195970) (lf 7231763265011608305676) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1007723) (lf 13154009156) (lf 1007723) (lf 1007723)) (lf 3293529))) (node (node (node (lf 110512261243017) (lf 878287699444989976) (lf 110512261243017) (lf 110512261243017)) (node (lf 1342130966965370890) (lf 8043681238323460374586) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 5436416017) (lf 8781541969884674048014) (lf 5436416017) (lf 5436416017)) (lf 2039929)) (node (node (lf 96217938911371) (lf 5829855753602429288464) (lf 96217938911371) (lf 96217938911371)) (node (lf 16577454263) (lf 1107974029354909722) (lf 16577454263) (lf 16577454263)) (node (lf 8120901657) (lf 693636809342795798) (lf 8120901657) (lf 8120901657)) (lf 3219847)) (node (node (lf 972878685320454280) (lf 6641539518842936737816) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1564855) (lf 7305550239107557474312) (lf 1564855) (lf 1564855)) (node (lf 778333) (lf 891802891676336164) (lf 778333) (lf 778333)) (lf 3195179)) (node (node (lf 7010483411371519295630) (lf 6420223629252828135454) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 114912455614661) (lf 9076473701182937939980) (lf 114912455614661) (lf 114912455614661)) (node (lf 138554170245292) (lf 1098987168514850886) (lf 138554170245292) (lf 138554170245292)) (lf 3228003))) (node (node (node (lf 84671925944459) (lf 1116976278525206552) (lf 84671925944459) (lf 84671925944459)) (node (lf 16040468655) (lf 725162012505718792) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 882787994900283412) (lf 1744981) (lf 1744981)) (lf 1121531562716496056)) (node (node (lf 97316511015049) (lf 7822122127965194256400) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416524441) (lf 10805198898) (lf 12416524441) (lf 12416524441)) (node (lf 67626072694811) (lf 9076680872263355498518) (lf 67626072694811) (lf 67626072694811)) (lf 3293449)) (node (node (lf 120407194837147) (lf 7822230218754297856024) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564849) (lf 84671522357256) (lf 1564849) (lf 1564849)) (node (lf 1810641) (lf 9003083054849314373668) (lf 1810641) (lf 1810641)) (lf 3408193)) (node (node (lf 160531650773029) (lf 6862972508620426952734) (lf 160531650773029) (lf 160531650773029)) (node (lf 8560226109437932765320) (lf 9395912716) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13577380161132323012656) (lf 135255903092846) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3457393))) (node (node (node (lf 112710479093899) (lf 878296495940796446) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879686313) (lf 882783596853862414) (lf 11879686313) (lf 11879686313)) (node (lf 134155184283844) (lf 1125990074983677972) (lf 134155184283844) (lf 134155184283844)) (lf 14020102025499227619420)) (node (node (lf 1243039680132513813) (lf 7822176171160722800656) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 137451705688218) (lf 1318994) (lf 137451705688218) (lf 137451705688218)) (node (lf 6241869853) (lf 738675004639838234) (lf 6241869853) (lf 6241869853)) (lf 3326229)) (node (node (lf 15944730714125) (lf 9150296715071022415900) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412161093) (lf 9224263824355973709832) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500509225) (lf 15570108466) (lf 66527500509225) (lf 66527500509225)) (lf 3342663)) (node (node (lf 1384489) (lf 7379535385880762466334) (lf 1384489) (lf 1384489)) (node (lf 13758931085) (lf 1098956382188765198) (lf 13758931085) (lf 13758931085)) (lf 66528305913909) (lf 3473785))))))
set_option maxRecDepth 524288 in
private def p29365 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a2a751c0151d4539761bc8e5c82ef132c0bb433783a20cda731c44b1cc50a9616c82a481db075c07640e783ae039a075c1d701d50e461bc839081d3075c074419783a6065a0cac1d30329066e0e9819a838b07440e241c183a207021c7c379071d0e561bc83948bc31adc2f0438d86f20e321d4c37b07510e9e1bd83a6827f075409f413b83aa04ea09ec1d50279070e0e881c287c3075c1f04e9f86f23a7a6fac1d51d811cd63fe87348ff70a3c3a1823c8ecf0d642a987fb0ecd1eee2b68df50f751da61ac87690ecd1d46147823f0e871d0c3a84f0583620312781c41f07553c0602c80dd012d3b9e07781b11cf510b602e8ee6884f10b42ac84269dff166c2e54efd9bf61ca277dc2af051d20262cd88089df3004c75749fb9bf61d321cec6bf0739243e4fd80a5121d3bde320862a9deb0dd41d08ef38c561dec3f9c7d70fe53bc61ba83a11bf61cfa73fc37507391c9e0f1856d1cfe1c9a777c7790fab1fc43ea4df5900a1c9c0ef48098cd637d44044dff891e37fa721c66b1c861172776c0ef0362049a775c2af1c2137fe1ba8dfe9dd30dd424687c18f82117251ec495056628f2773c1b101951f4e40387d28f8b1f142b64e2185e63882772c23d06e637ca771c0a5014e279a6fec56d1bfa0e72489ca0f12253b860e580f5059a04da76fc02504da019c3ad460f8c1e15d276ec3231d953b6e35b82730afa178a0cec5650aba0c7c0ce4ed9850203a276bc52f0d61172629a84a48af717242bd862887c3115414480ea87bf0f7c2b183e09dab004c0cb4ed3889614342b44ed188a603a2767c6171d9b144c34b4ecb83a60672764c5f51c953a7e00b8e9e9d83045c16a8ec09d8f131429984450ad13b160e5830f00ce062a761c6b30a02180434246f1859e12fc2a986f102653b06264813c9d7f03d4281871a8de71edc3794ebd84ea110406b43ef89f60fba75dc37b002e0f141c84eb9902e1c863db87209d6f0dcc74047258be215d236bc6d70e49391672285e29d6b0f140224eb385e608f2758c3c500853a3e02e8e8e9d57073428480f31d551cde3f087368e37073438d4eaf81de3ab602d80108e1b1ff438647618ec20d623adc1cd026e036c38687fd0ddd0ade40182b70dae1d6a3acc81b0eb11ed63da818890032004387c7b70e1d3aae189818a9d1317f47444ea98aa61bc638687fd0f611b4e36986f08e3704dc38d818a9d4f18b4752c74d0fdf201c3f74ea3841a07c2750ce2505153a7e1ea83909d3b3a1c0f046f58dae1bd274dcdfd0ad93a663b583849d2f1eec2b6471b8e36204438547df8da61f7a74ac01900213a4e00980109d230ef41be84808e771b5c39d4e8f81de0042746ce0b0ee93a2e13a84410bc53a2618686848ff30c4c284864b0d0a1fe4407c811101d3a1e39787718f561dc2742c1e505591c4636b87109d070ffc04a4e8187021dae2b6876b1cff20143dd4e7d85de389a73dc05d02f51e5622e86c580061e543eb86c49cf306c40b94e779bee1e4a35cc003005a1ae436cc8050db139d602e80109ce70a6c0f14e718a7215a219bc33702da070a737c58b0cc12636737830706062632737c987062226aa1d5c37b075505de22581769cdb1ed40c54e6b82ca0584008479b80b6025a0ccc1d3033111c62a9879b08e139a60e983191ccf0ccc1b74e658be615d20bbc38707b905d60bb800b02e928be1bc852d1cba28ba731c3870a22100a72ec50b0a1a0e523afc75f06b137c62b68df1047528be2228e5d0ad1283e50780a7014a2782507ca0f014628ba730c3790725397e0f282249cbb0f042124e5b86f60042711c05b01251fee36b87b88e07388c38146d18da21fea3dac5530e3620443d7479b8f5e20443cd46d58daa1ed42a94e598622141412383f50e921e2e3db878a8eaf201c381429d853a0d643ab88110ebd395e268865e8e2b1fc438a4e558b4616fa729c58f0cc125464a985fd12a139462d185bc9c9f09fc18e81e504ad39362fa8574854b079418e82a48273075409c41bf83a206fa725c5a30ae9392619982f89c6f38dc38147438fae1d0a375c7f10dd50e961bd83a49c8f204438d4e4586b21f7c3f087629c871e4c720c7f110111e3640d878c8f7b1ef42b647058fae1c123bec7ab0ef9388602b8e3f1c011d1e02c8e208d9f1b3c3a34e3f8d921d12389c7130dd3201c37446c78ea21b1c71ec6c5000538ee00b80109c730ddc24683a108ba1dde3bb8e37900e1e423a0c3850d771dac35d872b8d72000a361c74103be1b0c3954e3586ee119471547318d9e1cc2719c59d1bf1116e1bb845a9c63386439e4e2f9c161e3a702c0031c0a078a37bc8050ded38b6027817f02a91e5e3d587968f831f042b64e2b8ada116c3e0c7c11c531f5c3ca4e2786ee11741478e258f2e1eac3a94e23900e1d32708c56d1c220a3a710c01b0021387e0bf80fe9c3b1f042b64e1b8e96386640287269c2f3854708856c9c2b0a541464e13852e15b41468e118f82383e3eb87509c1b037402c80c68d831b040014e0b900a1daa704c2ed051d1b2e2b687c30d931b2c36480029c0f07840018e058e4e201435c4e0380b20042700c057047d37fe1d086bf8eee1afc35ec6bd000537f63de8dfb900e1dda6fcc56d1be208fa6fbc7f10e8137d636187bf8f7e15b26f9c56d1be31d043f887be8bc310f4139857d0bc1) (ReplayFast.packedGroup 6 0x417610681faa0b70dcc3655059852e40f282bc979020624ba82ac9b114260514520505392da276c0a489cea0a303740214efb84b23bea7b6c7b30fde161c7b6862aa09f00740f7504d85e608fa825c6cf0479412602586c89e0b0174782504786e61f12822ca4d028a26f2821c2ef0ea13c060098f00a0831b443cf503f88ca0e0a81ece1d2077383c1454e879d0e0e0a81cc05501611f0624887c0a06f0dd4365503588be0e0a819c2ef1c213b661598ed8a05f005481747b583960c3c03687b4a0631ec474b4f7180263dc2817c20d03dd38fe71f9004a05b0a6c0f0500fa01e0a32815c7551c2940a67ed828a9f9707fc7e550278b4215d2812cf5d074137f61d88dfca047190431350218efa39fa80fc3e70701407602986c8a0371dac1c1501986f615d280bc03301d940564078764a0273edc2c34fe186ee3f82789c04d1e25404616181fc8ff70bbc02887faa01f389422d500d8f7a1ecc2c3500b8dc21dfa804c20d03f1401e2d18e64a00b014411d47bb84861eea801ce8d1cfd3a061d88e80a00317643584fff85ae197a7fec27b01d23be40754ffb803a0e427fcc26704f207ea7fbc34103853fd601f82df027d160e32085829fe70eb42ca4ff1819603147f7c27b01d93fb612c8f249fd70f942ac84a89dd709641138eea9fd312341d049fb93f60a2a7f3c20f1f8207ec0f882d106760b0a7f2c3ad07513f8e0db826101953f862488f5a9fbf049c08f8fdd899204fa7edc2af03f53f6637286c09faf096415787509dd73bac0fe4fd586ca0da41534fd385660a3a5f6c31d04ee0dba5d8cbb108da2fb27e8c6410b0d185e2f986170cf5181e23286069f9f12940904fcd899e04f27e5c29103e13e6e7cd81f09f93047c26484a49f8f17742c24b6187662d827e2c48d073d3f0e22383a69f83083c0fc4fbf89060eaa7dec289018d0a7e14f81f09f7700647014f5589223d527dcc4591f6f0eb424183a89df73bec0fe4f8387aa3e0a04ec2b31c11026604e800501313ed620a8f869f6719ec19f8ed69f6313e41c24faf85ae19727d6c415078e0e9a7d5c3811d0f3a1c0ef4743847a1d0c1464fa9878a0ea27d3c2b31c213e9600d83909f471aec1c04fa1842e3e7e15c81fa9f3b06340b84f9b85220a2a7ccc77d073d3e5e2d28ee09f2b097c7c9c21303f13e460b981d31f1f063c2b44f8d88d211627c5c2b31ee93e2616787669f0f0efc1d34f8587860e9a6f8c25b1be13e0e00b8e6087370eb41cd4f818eae04427bfc72306b1206e40d87f49efb0f0c1d44f7b9d360e7a7bcc4d708b93dde1bc85749eeb0a541454f73875a117c7304f4f875a3d3c7304f7181ba01127b7c3b7073d3db61578f6b83fe07ea5aec3b916b93da610681ea9ecf19043024f659e823d227b1c81b0ad93d861c88395075a117c7afc39f1ebb1ddc22c4f5b82563d660878f578e0a38f27aac2b31e353d4e364875305153d460d880c29e9f117c22c4f4d83fa07e40db8f4b85a60b0a7a0c2f51e813d262f985a50cf61a84345836e9e8f0a7c10581f09e8b0a5c1454f43889e03aa7a0c2f706dd3cfe33685749e7b146c1938eca9e77097c79cc20903f13cde30287b10e953cd61fe83949e671d541454f31867a0712797c29105193cb61d6839e9e570a4430e4f2987660e7a662c48d09223312793c20103bd3c9615781fc9e4710141d54f218f2e1cba78fc26503f13c761498f109e3711a414b8ea19d421162361c1fd03f609640ff86c29e33096411d46c38d8608ea344c5f30d1219ea78bc5dd0bb53c5623387fc9e27033c36086e500e53c461458f0f9c36078a786c1df04763c2e0ff8f0984b207e2783c05b00360de40084ee186f2399276fc2ed1dbb0a3411e8291048207ca76dc6411db31ef43f7862a9d7f16941bd8e649d6b119422c4e89803a0e52736c64108d21812721c37700051fe61bd87f890371e5c22c4811803a07ca403c6bd100b37ec1cf47fd88b238bc1c2470385161c0c08747f980323aba3f8c3770d951fa62ef87e78fbe1eb23f0c3771c851f5e0e58e6c8f9310fc76f46f1839a1bc23e3c6b30ff11f0e25d8ebe8f6f12ec77047ab802e3ad23d3c6b51d110e161b983848c971ad432546498d6a19220c4c1cb0311062e0e5818a87070dcc1c1438186e60e02323c6b50c8d0e6e1ba839a873f0dd41cf40db839e036a06bc1cf01ad178e35b85e2826f073409b4133839a04ca098c1cd026104d60e681348d031acc34046858d661a1233fc6b30cfd1a0e35986828bbf1adc2ef47838f6e1e9a3aec7b70f051c8e3db872280071d7400147558eba1d52384c75d0e111bfe3ae86fe8dc31d7437044c18f56130238cc7ab0e311c1e3d587068dfb1eac37e46df8f561b7a3c4c7e10f111e763fe879c8f031ff43c047a390221e8a3c3c8110f0d1e8640d87a08f731f5c3f447178fae1c5a37dc7d70df51b963f886e48f67201c3e446db900e1b6a3d8c8050fcd1ebe40287c68adb1f0c2b645538f72154a3d6c7b30aa51e7e3d885528ecb1ebc2a947638f5a154a260c79f09810d663b283588d9b1d8c1ac40038d9a000a22cc37708b111761bb845c8e8f0de43a341ad839206b206cc1cf01b10e861ba83a0835f07240d7443d887a3b6a76ac1d31da9022e0458edc9da3075c76c4ec383ae3b421c9c01d07253b061868ec29d7b073c75e4e8b8d6e)) (q (ReplayFast.packedGroup 6 0x19b42dc518983ae07448c4519384ea177a8c8c5a70ae9462600680c48fd309d422087e89f1312fc7c44abd83a2074c0ba8abc9d7b19342c946f1901e1a0a175c1d303a2219c0ea891d096e12fc4bc916d12fd06ae38886f52311069613a84bf059e0c4c37881ab035206941ac86f30e1e0baa378c3130a12110413a84bf059e1d9c2a981a703461bd475e817f0de1463e45381d1140e0cbc8c68a3aa30f1c3c37984bd231545b62b2855b06d60d84319916d0cb91d86166827100460d643b086f3230d46362b2855b06c218d48b68faea317009421f9189826e461e0bf80daa30b123c22e4761804609c43b08136a30707440e9814f029219944c0518183ae07444778275141145fe0e881d31416051c4d449ab83a2074c4d549bd83ae07444778441086a28242e78a02937707440e981d51252051c4a042eb9d7a05fc09942e783ae071c0e981d5134a26f44dd88e3126226e417382eb0d660b3c13a84410ed21f942ef4a2193760514510517d828a1424511517b83a2074c0ea894d028a24c2820c6b5059e12fc82086489eff040c1638f7f035d26ae4d58a0ca2f312347c646898a1a1a228bbc3a707560eb4241910483bf090c0ef50e9a2c243a28bac1cb039e072446a803b12e545ce0e681c9091e04328b8c37507623dea037c1cb039e0144037471385b6133c09f42298396073c0e4822d0452054c38980aca2df057c287819aa2db1ab483f86b08a6f047429b81c0a2d70244865461585ba18543305169850203b28b3c053000511ce23984750ad1459602b8002a2c70b0485f5161875211141d5515f863a0a8a8aec32504ee095a8adc5a30be61a1c33d5159802e0e3a847c25322420ffc2de908f0b7d455e71e86fb1c1e03fc8aac149051939e600380051cf1454e29e86aca2a311947b3514f8b3a15b279ac01b1e6905860038161013545361e08e60a297119c22d439386f20e4a8a4c2431c3e078c82fc6fb0e59380e0098e029d330dcc74c4e2b86ee38aa741c4d70ac2156c57f84ef225e3a0c82f514787861652741c01b0096074c0eb8e82a283083c2ca505f83ae07440e9804b20be024c003801902e20b9456d8ac915ca450454d505f8482094c56d8ac915ca417c54d5145800e02528a1c2591dfd417e233829320bd45061498467201d44fe2488e26942b07440ea8947020e28523f0c59b0fc144f614a8e9ca27707440ea80ef0582047a89cc1ff0b2d44de02a8a84a26b3c3c146513385260a32898c64d0c3544be0288a748ec31c343b0506586e64192896c3130d0144ae3268596a2531b1c1474a5783ae07540ff80230092295a530c3b90762298286dc44921b5449e16c82d103f544962b7831d064216fa891c46d22030ee432083832202161a890c01904a607ca88fc4df08b9447602e81b11dce03bc88dc1710a1e3b2a88cc3cf074d445e2c982dd0c1a0a9a88ac041008e114c768511385a207c2888c37b0b9e111c21144af8ae6186430e832105b20dba255c4af0aae12aa323c2cf0c8d443e29e81c4a21b137c22d510b8996130c1d451098aaa157c214424f84a2092c1b742498492093c1b7510788ca441622c8e2f9c5e0e0a881c417083a3b1c2b483c107513b3e1908ecea2031dc43e74ec786f60e8c7638ffb0a220e4a31dc3ab0bb6169431d50ff88a23f0c2f750fd874e0eac26283e4a1f7203c39950f984fa422c22883a6a1ef1b6401550f5857a07f2879c48f08b143c637f8772a1df083400a8fc103e240bc876c1fb06760b445f650eb85aa07ea874c3e50751439e6c0840d1ae143961a2853d0385438e0f481f8a1c33da4168905ca1bf083c86ec2d703f5436e13d80bd01d1436626884cd0725435e3d084e2a1ab14e4869c33f0d5943462958569098a130c1c94ec79d8e14cc1c984c30ad13b4e2958ed2a19f113c07650cd8a6e3fda865c5191d95432628a8ecaa18f07cc16c81eea18b0ee41c050c3819e00aa228c4510bdd430600a820d217142fe13281fca17b35d41d98d6aa17714442b450b983de0c740f850b7841e07ea85ac44308513da600a8f68a16714e435750b18dc21dca373c02b0db21b9a800c539200142be16f811ea15b04ac0164ff589a63fd2855c3b1070542a6384810ea14f08640fc50a58fe61f32769c4c51da518c67ff86310ae9428e2868402a1430cf408e85370389427e13f831706dd42762368382a137083c2cb509983ae075400a820d008142468488384a12f1e6422c509587ce0e12849c05500054246717845aa11f007419085b11d9e0e52846c5bb0b7a0c8428b8696a117111c2e9827d0bdd42263be87cea10f16fc2dd9085889a17ba819c56b0d791c26384877e8dc7167c819407380e600ac36d86e2a1073ebc3188e4aa10318dc7d7507f8b4a3992729c2e11ca5391e284880f1c8e1a0c1798188a0fb045409e42cb859617f4323507b84de177a31dc5350c75032606480c70a6e047419e805d038118ee19f863b0d5941e626a82e3027d41de14480eca0eb13142698122a0e7135409e507180263b2a837c4a307553e961ff8fa4a0db17942ed506b8136025414080eaa0d317942de4217842e0bfe15d81fa85fb0bbc1798c6a85570bf41ad82fe85530aac1b182a8a0cf0c7c15350658d760e0a831c01b012d41168228a229357051c4d550618f2e1faa82fc1e31e42116a74ece9d0705) (ReplayFast.packedGroup 6 0x15840bbca4b0d2d035e0e981d1028625ec0eb88e310ea156c1b080d7136605dc05189910bb2400435785f5233105de0a181d301ae26cc510818b0a0226d40e88abd0a0a415429f89a5060e1acc123897b0656075449881d711c621d40e38f7f133646344fb82cf0d9a0d64369872301b206bc0108025020a26b44db83a302ed035e0e981431442062c28089b503a22af428290550a7e269418386b3048e25ec19581d51262075c4718875038e02947bf899b231a27dc16786cd0da6036406b802500c2398c4d6418b83a6050c4d28a21060e1acc12381d112f60cac0ea893103ae238c43a81c7060a06944d980a50a523dfc7c4818a834b198c2ad836103a62af40a186ad0d5e170c43a81a50baa0b9c185c62f0ae90c160e98143134a0c1c35981d112f60cac0ea893110ea071c34188190ed20b1c167818b8316266a123c1d3028626940e8897b0656075449881d711c621d455e8565038e153c2a3843b088210d482a89b9136616d42d485b1144226340d2868310321da416682c7059e26144cd89f70b1618c20d2c55b06c2060e33185cf0d5d050e55e8143034a091c1748182848f075c0e88abd0286051447c81d30d6e1acc4dc8a230b6216cc509809900d229420d2c1d703a22af40a1814511f2156c0e9836104da09ac13a905313ce26e42d585b30ba21abc35881878bea19ea0c1c1d1157a050c0a2888d22f6060c25b84bf143a45b44fb418383a22af40a18145111a45ec0c182c7059e062c4fe418383ae074455e8143028a23e4182917b0aca071c0e985670d9a1d7c1ac87df0e1e461c50881a50ec2061c123876722fa141c0c1850320aa04dc50d85b100420e1c4dc83e50aee3912123cabd028605140e889cb1422075c47c856706da091c2ef89b90b1a17bc2e785d11dc6285a123c09f03a22af40a181450ab6159c2e1840f0852285a0c3c1c702860c143af81a50ed2206436687df0da6075c0e88abd028a23e42ad81d306c2061c06b853f00ce01a482990550b6e16d451089b90d06464c33185c30d5d06960eb81d1157a050c0a288f9060a074c21d844120aa26e42d885b51442414c0338e468287229c1528142830f1b343b386d3030e035a0a1c1d512ce0c2c4fb86b503ae24440e88a07114e2af40e383670ac2050c52481a5149a465c34b414383a2281c453855b06c2050c1988a2d0ba2077635781819d921ac20a1c1d512ce0c2c4fb84bf0d6a091c0c0814303ae24440e381d30ace0db41a485770bde0fcc3b481dd103228ac0338a79013216c451084778a121a121f9c1d7122209ac2e88a2c86931ad43e3864b149a200c2d9876904da28aa185c2470302050c0eb891103aa259c2b2836b038e463c1858a550cc215dc7228a491cde16245128049004629a2185c8a7054b456c525424783aa259c45382c7059e26640c5d18d13ed06060ea8967114e15941b385610bf2062c526869703020b1c1678999210627da0c0c5610bf207544b38565030203d423d8a448303075c4888181145609b40a181d512ce071c123854b0a8a12fc76289f70e42463c1ac42478ac217e40eb8911030228ac0ea8967157a15940e881d30f9228fc12385070a064154522838708ed091e0eb891103aa259c0c08a2b0f9228fc033826d0bf2050c0e88a07157a15940e38ec50e361c7439080230e1a28940998e53034627dc35a83588317062c4fb85fb148a17f451a81d512ce0b3c15281d712220604515806704da17e40a18abd0aca0dac1b38561055a12040ec8387048e28fc8c38748831717e40eb8911030228ac136818b14921acc0a181d512ce2af42b2836b038e19848c78e6f0b12289451f82cd230e0d62152c5f903ae24440c08a2b04da062c524806703aa259c2b2836b03a6290404c82a513ee1984737858914ae2892152c1d7122210ec0c08a2b00ce09b42fc856506d60d9c2b085fd0bf628d452282ad090207641be8e58830317e40eb89110aca0dac1b38181144207741388275144a292473789f70bfa3a1451a41dd830228840eb891103a2281c2ad8567031629242da8a41087601a40ee86d301ae027c05180a5145a290c2e9842883bb075c48881811442062c52485b5148201a40ea896706d60d9c38f8eab054e28d20c5c6b30286075c48881d512ce074450388a7157a15941b581c7034a27dc330918f0aee3a2c3f28769030b0b1c8c689988303050c0eb891103aa259c2d985b714922904034850703021c7c0c5818501e628d20c2c36b06ce0a9a0c0c1d7122211043c483f282872af40e88a070286075c48881d512ce0d241a5830f030a0c2c0c08313145628d452685b3149212ec01181dd144a17e415244bb83ae244422081d512ce159406d875b0de612ec25f87e3148a27dc2f185770c29077651585ad146a075c48881d512ce229c4528023144a1b240f2872f03ba15d43088ace9c8b09d42208e44a33f074c0eb88e3134a2af41368275131616cc4dc519d88821f9c745519b943e456c0e9886b90d6292a50fd15b157a07440e98149029e219c52549b983a2074c4dc8145143d41162b3836d0be2193481385ee9497156c1b086af0d5a28ee2d0872493ef2af44fb8a4a94432af40e881d32089265e0a2899693ef07440e98a2093332af40e881d3147627dc0a389989edb19047b651998b4619ec8cbc5a31e7d46562d185e50aea))) (q (q (ReplayFast.packedGroup 6 0x267a011c1d301a22af405381470146261c0eb88db01ae269c220852300ea26ec25f86b50aca071c2b38021004a267401189ab0b6e267c27d919d0f5a15dc3c483e506fa0fb2011c0d1157a029c0a381d31376075c46d802313060084051898701ae269c22082750a4601d416784bf0d6a0dac0e3836d09fa46742a980db0aee1da4112830d03ca264a051c1d301a22af40538147029a26ec09884fb09f213644d18135157a034409880a7028e074c27d899f09f2268c0eb88db01ae269c03a80d9013e028c052898f048e268209ac1d3133e21a40eb88db004a26747d1838715d503660eb81d311b6110413a85650ac2036437987e31d1615e42408387133904c60eb81d301a22af4053814711b6035c4d3844104ea21a4291814d00ea26ec16784bf0d6a071c0a187e90ec61b544c1875901b60d641848131131e1714365413183a6034455e814710d2053403a89bb059e07d436489990ea6040c14682b481b701d455e80d1137612fc0eb81d3014e051c46d80d7134e110435a8523038e0b3c0a1898306620cbc4c781f51331035e0eb81d301a22af4053814711b6148c03a89bb059e12fc35a855b038e0d840c281311306035c2a987ad0daa1bd43c488170306261c13680db133e16c409a898d0cc61d9c19886af0ba2263a0c1c18503a60dac1b385b313561e9c742899281b7075c0e988db0aca159c136806b01b60fd4010802506fa26742c683e4826b06140e985b50b62263434189aa81af034455e80a7028e074c098898303ae236c21a843f134226742c680d682632af40688147030a075c0e988db0a4601d44dd82cf097e1ad42ad81c706c2050c21a89a10306051c0e981d711b6071c4dd8523030a050c21d899f0b6226ac2da898d004609c409886830346204c3868134830b074c27e84fb135616c44cf4143804609c406ac0d50aa61bd406c413183ae074c46d81c70a8e10ec4cf85b50b6226344d5876910321a0a053c1d1110a075c477856706da029c8c0826b13be050c2e885ee814f03440e881d312e213fc44281d711de01d455e89bb059e12fc35a81c70262029c2bb8143233a28220a1c55b06c217940ee40a783a222140e9897103ae23bc2b281c70ace0db40a18a090bde035c2e189bd0ba2280c3b1855313be1e3437a87110356029c209918b00420e5c1f189fe8287156c0e383610fd2170c0ee4131957a034426e8afe81af159c1b685cf0bdd01d60688abd0aca0dac0eb81d103aa01d40a3814911de25044428a0b01ae04c472986611cde27fc2bb8a0923023a2c3f18185230d04c60688abd00ea051c0e88149110a0a9206bc0d1157a01d40a381d1029222144e082a5157a034403a814903aa07440a3894103ae23bc0118271141622142b2836b03a6197433080d70262036c033806920a628042d7830a826307440eb88ef06d6159433080d70aee07544a0802304e2158437786f30e1a1e043f187b70bc62814504858913fe12f474840d7888210fc504858913fd01d60688abd0aca0dac0eb81d3034a466c0a1866101ae01d44dd88db0262069c220843f134e16244ce41a783ae074c46d8983004609c40d480d88263075c0e988db1306008c13882cd03a225c41b585650cc215dc0e38367013e068405281a713420b9c4d386b71d1639143f187e50e1e1cec098820703b20a64156899285cf156c0eb856703aa16242f280490856297c0d7c4a3075106a60eb81d311b6260c011827103a225c4291836b0aca19842bb81c70ac2075437786f30dea1e043f185e3134e1624024899d149e12f41de855306fa13e424089a280eb0dac2b280d1233619842bb8abd03ae07440e981d5029e2354433891d035225ac1668271004601d44be85890bca01244b98a67035e1ce410241af83a6075c0e888d5087e075448e84bd0ab6159c379875d01b20eec04f8397081a10ac4bb407583a207540e98abd01a2053c48e81d711aa008c13882cd10ca05440e386b708823a2c3f187e50de61cec06d82071c7a1b0437d86e505d61c3c16686d5026e13ec27c8e1f03b601d206bcabd01a206941b58565233619842bb81d103a6035c72982e7029e219c0d742e783ae07440e381d31376236c4348971134e26740a685230d6e110474584bd004a1f8c3ae86d5077a13ec27c8740835f0dac2b280d1233619842bb8abd03ae07440e381d303aa05440a788d510ca24744be89730d6e110474584bd004a1f8c3ef875d077a000c3b981a90f5a13ec7d841a981a207440e9851f22da25e20d2c1d103a645fc0a7897e828703442b2836b2336197206bc0d10aca0dac0e980d71352466c73740d781a22af42b2836b03a2074c0a7897f143e39ba068cabd0aca0dac0eb81d3028621d44d288e301ae09c413a8985137203444fb8e6f0b16411432f40d18286035c55e81d3134a075c471827513720344138898504d626441a781d112f6075449884bf034a04d408181ae834b050c06b919f1442074c0eb88e304da262c55e89a504ea26e42da89b10a0a10ec1a5835703a225ec0e3870b0e1a203c3cf86830a5206944d940d5834206a4754813481a3074c0eb88e304e22614135899104da262c0ea893106d6159c1b68021004a035406889ad0b1a08942f7825304ca29b2123c36d06c2176413341af83ea266a06bc1d30286035c43a919703a6050c43a818b86ce) (ReplayFast.packedGroup 6 0x294663280ef18e5293e29d81c0949b386450d4a4b875a011a524c519032d29161218e7294871194879497386ea25ca3bbc95f0eee43ca520ce1f051a28fe37b874a946b01047618046934f014c4d347838f06205a518c46708ca2ed2516ce1b051928ae23490f28fcb1cec3f24a2588ca42aa511c7190ea528863a9828c8e1f0a5c3874a1f86ea01543644a1d8e62286e14981e0942f014c3654a1380aa1b2a508c2590149282e02b89a694130dd480e4a03852615e24fec1fd05a607e24fbc285136d27d67c0874c93d30dd48b349e7880a26024efc2ed047926f610c89ac937707ec7eb81f8858f01541a44137821a04441638136937337ec7e249b783f226d60fe82d3044926ce0218041075a07fc7d5414b8f22389c3ab814b022126c61598ea6935b0b040fd49aba0be03f24d4c29701f9269e001915713471e6422d49a18402381a4cfc3b3213926764cb8d3693370ecc4ccc46512c1265e1d9846712c104d606e80070269264e1d98e7e93233a6c4c042e388ca119c653413585c604d4022498f8aaa157c211498d853611b407e90f10709262e4888040930f09ec1b7498582560ee40a190b10059260e1db82012159260624783a08857015c2154359800e002c14d835892f711942338c9a8d771aec0a149738d8a43ca4b8c469069525be2338967876225861c18e8d12bf123c1cf495da2ca1f12488c139027a134c02248a5880215a2435cfb9070521a61418289012d21960498f430135206616e8660901f167c62747e983a6075c04945fd876217f23acc31f063a1d641b2831f063a03ac04947df8dbe1cba3e4d0f3076638ba3e3c59f1d2d1ede1d887b586e6406a3d3ce2508b11e7e1d98e9c8f0316743e247679d4a3bda3b0c3b306911d7e15f826303f91d6e8b2877e8eb3026c22780928e9307f47a581f88e170ccc385472d86b60d941b182c3044a07ea391c6411db10526391872d12de05244fa472d829e265a391c993146a051c4f543cd879a0ea238fc31903311c762af910921f91c6e2ce8c488e1f0bb4146470d857242bc0fd470b866a07f237ac28b0de7041c07e46ef842a07ea082ca3113d204144ae46d58d8e0a3235bc6b713e6040c4b046d39882190461e46cd85aa04f235bc109020e24fa35ac0950646025a356c34103891a1620a85e70c7519e60c6836e8c8f078430ad03b0e5918461a186ae849b0954126836e8bfb0ecc5a245c5827204ac4af45b78ee616ae39887550a9d16a614a854e8af31cbc3a9854f83c207fc814454b8432011a2a3c3b3070511fe1d6847f07511516246834a8a830f2c29fc499075114de39781e087df0fbc1ab8c5287df11941f745298dc21f42282c129005913fe1d883831d1a3f1227ed003070513d61d984f387063a341cf44bd86e615b43b8844188fe110225dc3b1030511fe241834a88fb38643a58e1488833f941c1443f879e0ea221dc47f0aba11f221ac29503c110ae18187c48827123c8b8440f80ae0bb43638e1487eb0bb470a43f385e2137c71343ef88da2fea1dec48f22ca425a1acc0ff1ce605f4120809a86af11942338bfe869f015c76f434b86ee3d8a1a4c3731f4508a602b8228865f0ccc161432b8a0e1ed2186c05b1f210c2e0e6904086130de4868430786e61b02182c0231e91035e22180d6804b0c5c012430386ea000a175c2d322250586005816085d3013481942e78b4a3932171c01320a10b3621883ee856b11048c942a58a1244b214cc4bf0c8d09d62d0906c84e30b5483e426d85c239ba135c33d0a6d091e191916a83bb14e488841ab868a454a0d4c345221d069e84c90ee834b134472941a386f243620c5c4c72101061e22a9076830b0b8c839408b8a2a022a0c1c46502ef3f142468f5c82870ee41c1413585be04f2098c44901d1036e2f2859281b30a840f640d7888a0e4206ac0071cc1034627a855509e5029e24a839e814b0b040fe40a38032094c0f740759d2603a2012c67905f5008e2ad81d103a60d8455e80d1004605240a78075004a14fc2a0852112ee028c4c083070d0620543ef80a50d5e1ac42d18186814b074c0eb81d111aa170c2e7919312f9028e0e881d3157a0344011814f0292219c8cb818a80eb07440e98149029e219c1b385610cc605dc8c14025957a008c17481d103a62af403a80d1004605240ea814f123a12fc0eb88d510ce1ad42ad836101461f940529053060609b4012854709fa13ec4c089750b6225f42ef85c3232e1aba012c81903a2071c0e985530d0600944c040a583a6075c0e888d5038e02942a9843b088225d42da897c814b07440e980a6814701d455e80d1004605240e881d503a6053c48e82cf03ae235435a81c7014a414c05180a789fa13ec4c085b712e9028e55e81d303a20344011814f038e01d435a814903ae23540ea891d059e029482984bf10ce156c1b080a3130216b42d9897d0fd2170c79f86ae814b0c0c1368768814701d455e80d1004605240e881d503a6053c48e82cf097e075c46a86b5038e0c1c3418769102e09d413686d512fa414c21d85b512e900960e981d703a2235421d844112ea16c44be402381a22af40e8802322b600940a38885149500960e9802322b621aa011c075157a03444dd82cf097e1ad40eb81c703a6029c291814711b6035c4d382750882028c4c3802301aa13f427d89ab0b6e)) (q (ReplayFast.packedGroup 6 0x417c3e082e5194e32ac26b915a9fcf001c7f350b188fe42c28dec4ef004544b610781eea1630dcc6f98abc9c5f0a4c2d54135a25a465c8578135225a38bc8c58d469c5f44b40078e2f0b3215d42fa90ae9c5f44b47178135232e374c1778373001e001c84190ab170226141dc90b108da01446e78bdf1476028c6e681ff20761b7c856516b88da2612896c1351c5e003c89685990aea17d48dd91ad22d6166c6a851bb800e420c37c91b98b3e2e2a8dbc29305161d5480d4c1b85260a5c60d50ed80a22e8a37cc467000e04ac4c290ed236e0a4407e86f90dfa1bdc36d87530f1e0a2c22c82af090607ec1d481ff21b146de89081f1041e46c60288be0a22f001c2f29116a30328fc07e512d88fe04d2876c46706e6001c095912d1c7a07fc37d90ed03e144b671e872b1c521b6422c8fb7215937b62cf859d1bd943460298c44a15f167c6e94135826a3282775c6cf1dd53d8e23290d09df7001c8418d4c9d571d4c3a282ed1df53a4e17884df00ae0c1e1b983071c7a1e5438a8e0f1d5528ce3ac82a68f5f096c11f444188ca3a3209ac1350882167c00785750bea32aa220c135001e15d42f883730ada1dc465384650881144e289905a8c3b167c65545138b860f2e02a8ca7230244b20b0c6bb08ca329a09ac1611c5e040407883cb0b3204041b991b715362d2c3e286e30e62424c1578bf9026a2ebc7b581de826b3e0474983c902690f2e0038c7b21062d2a0b0ce2f0b3246c40ec91b70c3a085c1e5810101e2465c2b7837d05de42bc54d805500a22fe45d78f8107923d8c2898ca70876119414a8a330e16058418b82fa8c3b328c2b7859906e6001c005820107721f142b68e970dc21cc42d587710f5e00ac793829102860e042c380cd00d6090422f83e70c7e025c30e8a30a36f465c65550af86e60c1c3648df7215d21ae232886a9ec7001c005915f1ec60a8a8d9c25903f946c68d991b118f546d61779128a363166417783731c3a1b2c7078051051a46c45d751b38b4632aa8d8c291224138be8d38e2ea35f11b46e751ad852616ac80d51ab8daa373a8d4c7d30b9538be6738e2f232e33c455e859f08fd469e0778ff6a34b167c67851a38eaa4686177828ca33f1dc40a1519d99e2166c675519b8b3a33aa8ccc29719d93bae775823ea32f003c7645193899a11e24d5c9ab03c1413602b904ca31f0b0407845138c9a454c30d851308f146363ac82a28c2b185450d518b85260dcc8c3c5ab0f893cae65385f319553b6681e8ed908be3caa8c1c40522854606652841f17f13aa626f82f100a606847548e3c9e5718fc795517f9c3a45f63f9862c983b424c60e50f188ca206a4c2c98521e2050a88bd081041e0d9c88b81f0930b001c4c2517b99d603bc693517799d203bc69250c189221e9c7e95083a132420a7e5c4672181261609589851f9603f28b5c3731a96455c20f916b183145b62f89152a2d7424c80d515788ce45da8a9c64d0c3944b62329176a22703bc693841f2126305a888c41f2126302a887c00f1b0a0b9c6c050ef9bbe107c62650ed852203f286cc3ad215904d67c0800700163a4c09a50d1a2ca3a32860c2970de942c63648745215f1d4c77d50ab9b962bfc8404efb9df608fa841d0c12012083481781fb03e209dc19d912706dd1b1e3638fd2a1033f0410781f121da07ba83ec44b21f941de8938bec9cff18f473f83aaa0e7001c836c373069d3a4619c86b095bf001c0f881ef03f607e4748912706762b7a820c41f04ca18ec85f501d854207ca7d1cbff1f462e0256fcadf17d93fde80e80a5208241bc29d8ff6869f1efc3e28df70eaa0d3a748c1f11d2207ea82fc2b30dc5407e1d6901ea0ab18fc30d505381de346a828c2971a8541163a587b11ecd4106837901d01820292743c2411d0d390e23381431c861dca81dc373229d40ce15c86ee8dab0a5c1b986d492bb0dcc4ae501d8582128c80e81aea0530b94147501d83f63fd4092501b88ce3a32801c7b30b093e3e18c8194914b167482d43c987f2229209ac0dd026a02541e48f8ea00316746e64fd786e6103a7dcc7310eaa16a27d8c12b01f93e8e1dc90ac949b0a344dd874b03fe29327c8c20114353e2620e84170ad13e0624e8f7f883a0eaa771c3731dc53d8e0c6809a9ebb12747a5c41b07553d2626f8e2a9e8716746f94f3f80a22f0a78ac05117993bce06e80949dc7000c7464edf85de0a3a4fbcf03083e099485f8f1f1d8a27dc0644ec59e06107c13290bf1e3e032401e83a69d57055c084828e9d531c5c0ab4a37877228da37acf15070a1dcc37f87550de9206e24882b310363bda753c7970fe93a4e24b83cc96cf19042488ed88b8b17145b34e91855e0a4481e4e8d8f321dcc4354e8b8ee21e5c4354e1b95ea0caa23fc46706e611fc70d4e8589220d2a135c00b1e06099485f841f04d6032a6f9cdf305da277c740ceeb1c0139fe19f90b287970f2c737c4970751398e66780ef1a15396614d8c849ca7015c35f4e4788d23242722ccc701de34023d6c7890f59287650e87c49c5f05040784e27828204040784e258762386e233901a98e7119c1a54c5388ca0d2a5ffcd2301de339a4efc05713bd2ed60f1822d05192bae1d8895e8d7f0dd435f895e957b31c40778c6294db0dd47404a6780a2015c5e04a5f88da1d0252bcef3014d295602882431c09) (ReplayFast.packedGroup 6 0x1bce31f85968b8b0aa465543af855209ac2e28d45193e119c1d745c586e609ac1548c9f08ce0a4c7f98e97069640f437b86f2875f2bec003908321022dfc4c28dc6856337dc7078edc855310ac1548e6305de0ebc2cc82a9056210ac00390470d9e1d54146828f05220a4c1578e4503e609048d98238875f0ebc07782ef0b3e0aa4158842b000e411c3678755051a0a441498e4503e6090411e805122422f0a1d7c3af05de167c15482b108560dcc8238755051a0a5c1498e450b8a389467445c5801e001c2e287251fcd17165599080875f0aa4215832b84d6414c67042a98562119c195848f0b8a0aa2195c3af05520ac46a0832a9a87130c31e4d4188ce123c2e2c59906950cae158832b0b892df60f881f304160922334c2bf04c207f22e2c46704d617140038af3210642042a9c55316f117161358d3c8aa726146d944db83920734085432b85521664158846708560a4c37a82ef051a403c3a9874b0e9e136c37e87711c32390407e80ff0706078c334832a85530aa4158859f08ce0ebc247834a875f09ac6b842a98562119c154848f0b3e0d2a154c2b108ce10ac13582ef0b8a0aa48608db885530bbc2cf846704d6003c1b987250552384c2a942a986fa003c392843b0c46119c1358007075e0a5c18582af03f60aa41078db28b8b119c13582930dea0a3480787530e96136c37e87711c3203f407f838315ea078c195c12d086e0caa2a9c0071a8626148418b7c855304046a082a9042e08642e243af9b8a350c57c90808617119c14b8f1b1f963d1424587530e961bf43b887b101fe03f41c186050a0e10dc18542b188562af4642916b091e167c215837305de1b8c2b687bf0f8a0d2c158877d0e0e1e5c720909308c611844af917308ba0ecc1d784db0cd2154c38886d7035a04da334c6b30cd146ae1d6895e99333f9c64c516b84d63252839cc6f01de3182215d0731b0e0bb48b5805720e6003c1b98cab08ce10ac2ce86d51bc237941818a3b0f32379c8bfc48d08b145ae839826b1b75455e2f8864d0c3144fe159913ea227157c2f74eb380ae3aca83fc5990ae941ce02b90458b3e416a7a4c59f1e913fce2cf8dba9f47137c6dd4eab8d0e16e26f6cd510b36352a6f5c5a31b0d35562ce859f1bc109ae13581351aa9356e14280ea9ab314d43554d559aaa355e2ce8d809aab11fc642426b826a09ac6424d53883e3c0c85f82651d8a0e9c262868507c929361af8ed684d70dcc8ab901b083e424c61241618bca165209ac26b1aa6293475582930b56280c0b08373026a40043e241359d561dc41498161026a16842f28dd105663c7414582410e9616f470c83e714360e040ff8ff28df30a4c37c4d5382c2372c755826b052616ac3f683730f8a3aac1498161026a37448578bff237e373a5ffc46d1ecd2936755816104d60a4c2d583730f8a2ffc8578057237e45fa37cc05705da2932135c26b0202058409a86f91fce351a37cceab04d6058409a83730df235646a982b30dc6356c8df8d57052e11b456fd0451e891be656f800704d605846aa86f9215535560b0900095bf05841358dcb02c2001c8418eab0df242bc75f8b8122d6373a37cc00721063aac08080f1028205841b98adf0f8a07fc3708fa284d741fc0b0826b0df2444c6aa46f984d641fc7558161001e41cc2cc8ded0aea17cc003805705da1be436a8dea84d741fc0a0826b02c24344755905b215e3afc8bfc2ed235541fe0b08bfe9d5705846504d6399de03bc6954d5f868a1ac260fd0950b7d1e9e24884650f4e3e2a0a7c491056638f43ca87051c1e04440a78fd2983b0acc24883f298370dcc89445138d2618820b0c161026a3aac28991ad08ce0dcc60e82b3092211643cc87970eaa424c7e9828b05de306c60f903b1ac5307e8d682b309223c6c1b9846708b21e64849875505163f4c1778c1b0f2e46fc81d8d5e9837306c6b091c1183d3586007907e9837470460d4c1da35a30748dd8d60983b46b41b991c1183a406a836d1bf1bc5417e10c8d5c997735448df8d4c8a273aac0b0813518f6144c65d4ed98b3645fa65dcf631db2167c2ce8cb9237e32ea76cc00f1ec63b642ba837320da17cc654905f195541b67b18ca69db30dcc2b785a31952417c65e8e859d0a0acc2488ed88a273d8c0b08135001e16842ba906d0b4232a4007857506e6144c2f991c119562fe417780550d8d47064fb90418bca41028dfc00f200d410e707859d1c393aae755904302c246b46a591bb8b3a11fa755d04302c246ec8d68467001e015c17686d50b4235342ba85f31aa2167c88687971d5546ee8d68e44a087410c55e8ca522270dcc7a1504382c204d455e800f0b4215d41b990430bee17e46f9906d8b3e3caa821c66318f63cac7b1c4651f723a32748ce9122b53bee02890428f831a1c30f46f98b3a41b21e5c59d1bbd05867b187c1026a076400781612376406c803875507960acc7a28efb0df22e1a1e5c00721061be45c4416182020dcc007800721063f9c2cf859d1696328c655900707960582888c4651bc542c623291009ec71f047b1915720360dcc85887550d9e001c02b82ed051e0a34157829103fa07cc12c8241046d42c62ce91132222466a7b1cabd0b32003c2ba83730b3e3d8c7954fa78256043a3e0c47f026a42c43e081011fce328a3e0d0b1026a0dcc6548fa716ce)))) (q (q (q (ReplayFast.packedGroup 6 0x11ea758c15d1d530c647244ea58502010226dcf5709b53a4e191807d032925460e681c912a224fa742c31f1d953a0618f90c89ce707340e581cf0392247401788d49ccf014435e4e5585a2399a717c3770d91389e234829723023d12712c25d1e71386e8ad852f0a1613ba35bc26321e9041635b81049c13455422d4df19a02354426f8d469bc300740f84dc78aba13b26e2c4ab095213141d34a4f8186293c0634d4588aa17ba6a0cecb02f132ee14480e8993b0a2c3a68dfb014d326619d827d06dd307e24c813f023d30762de85b9064a3b321cec3b70739306e28584c30a5615a25dac2d105ae186a5bec31505452c7629984288b2339841c884c321750f1e1e38fc30b212bae0b8853102f1023604690ca93eb00645be47fb86ea1b223cac3770f291d6e1ba839c8e4f167c3fd47218b3e3aca1dec59f20990c4600b8eb0829f16746f8414b86e6053c188814f02960dcc50383bc86231d6c5754307856627d20a7c3070e4e1e9c1b9831100ae053c3904afb9bba1e9e2f985a320311c9e188837300ae1c9c58e8afa8e4f0dcc0a583111e860bb402b809f0f4e137c393913f090643bc1d5431186220dcc5da8f4306e6459480d8ca4976b0dec1734a0788ce328a188c37306220dcc503880f1be5281e0a081011f0219a40e08141055603440a583730f4e015c50347a786fa0dcc1768d531bc216743c087a70d9e3a02503c4df05e21c9c503810922512c76754814f1bcd2bee6268c1d189d0c468b38ea90621282e2338bf8930b0c5c17c4307930a052c6d983071b72124415990f11b6e17cc17690c108be2bea4c2c373130a3aa48b38dbb0f021a646da498586e630e402b82ed130a36d42ce87811dd61e9a4c2d0bf055e306a3e0c4651dc51e9e2ce87810d9e277a388c6870c310c1e7d18db91b760bc489f414b860e0dcc0a58711077a119c654471180ae0c1c3d385f106e61c423d3c3070f4e015c4b9846506562e1a3d3c607055e015c1b986c90ea63822393c4df0f291c461de82ed0d92117c3a98f2f22a50cae1d986be860f0c1c1b98b1c860f1c441bd832b0e4e401c1834763a23210fc1e782190a66165c26384a88e4f1c44195872186e645942208de2860f015c176830709be379a388c373163a0cac6dc4607843207ea195c32b0dae181a37ac223002a07c236bc37b1d91181e1958af306e6181c69e86d51c9a166402b82ed0d8237dc70082591f811b5600490808c0f0cac0808fd71b6e1a1c303845f22ad181e2d1864d0bea1a1c8ab81370522181c157863d0d36130c253460785163c443a982410ee2307a195ce9306e636ec02b80030623406c65542a9852e2fda09bc5f12261019609b80651cc6181c23382a906220cac09b806522ee13fc6b142a98552181c032813706560c4423386d5001e15d46b1848d08b21e6471791171c891b56303846706220cac09b806522f6358c246859d0695181e09b806515790aa62d182a8865704dc032832a8aa71a1c72a448b99ca03bc690446199c603bc68f43038bca1642135c3b11b1d04de09b826b08ce3212135c26b00ae04dc154905b0b3a443c181848d212d09ae13581371ae10d1e2ce82430e4d04de15485a3068e050409b80f108ce0aa4135800f000e3934230805705da1b54245855309fe41b22a9ce651bad122e7328db688c716746da4461a102083c7d0836703e23994153442b852e2ffa1d7c6870b750d1e1a381370552198c02b82ed0daa32ea1a3c1370526119c1b98a0a826f0aa42d18347026e45ac1548663001e0ebc65184ff08ca3cac2ba4347a2d604dc246834718f50ebe0038a9b21010d1e1548663001e15d4795815188ca3ee484b4137801e0aa47268ca8825b0abc0fb41078be61f02032c15108ce04b40838137001e0aa42cc90f30f2237ec5758d7f1c9a04043cb87991a8201947f38d3482a3321409bc107091e04041a383af08ce25bc87989730f221e3c71487ef1c3226140a88136875f041c1a3848f055232a415983af068e041c654848f21e61e443f78150875f117c2328ca9194e17cc57d4347801e0aa409681ad8b323932096c107091e31cc0964151856618b209bcd4f1fce3762096c107091e389c154866306e60d2c70e856d0d96118c23087051c521df48b9845d1302257c29084330766139c3d487a10e221b5c3b18137068e02a40d6410784d635c4135815122d6119c0838db909220acc22c87990eaa0a2c148800715e634f48408ea30aa5041e8b5812d0526041c397875317690546096859902a104b6188842b08ce09ac1d7834a820f119c14986f51c4e09ac37e87710f2e03f407f838308b204b421b848b020e386c78e442b84d60c4464e82a906e6181c63c8c990856326a303c26b193a0aa41b9842b0f4d0c468cb82a880cb1fac39886ff08ce389c154866306e639cc14d860701fe0c442848683102e1c840c48065000532661358c9d020243c464c47a784d632743d38c9a9a83003c7328d8282a3003c72682a88297123c159814f029605440a689f593ea3f4a0a5c48f0296117257dc68715f52c7602b814e95f7187c30c82910c7e0a2c559cea50c5510ae2f98e84875f12446dc42a988560aa41d785c599e203bc69643af8552361c1d785c508ce25cc8798e290eee1e3c70c898507620aa40038d511bb62c74840498586e60a4c70e822f03c5) (ReplayFast.packedGroup 6 0xccc88e40b7807e00e401782d5048202dc18f81ef054502de120803f007600e4017807f1bea01f40e4802103d6059418c830513da27cc4f5822713ba436c4f783a5016d059601f8039005e09040f5803b00fe0b5403e81c91d96432c2ae855f0a2a04f48ac8113139e1384006816500ba3ff44ea871f06fe21f2182c24103d6072418c8305111e2734506816303b62a3c560829705de2b348ad8ad4860b0c6412081eb03920abc1828883110a27040b181db151e29bc560829700a22b348ad91b515a90c1612081eb0a920d541a8834d044e024434188130e6a0c140ed8202860b07244e189bf1392436c1d289c5016f0e6453982431589024612081eb03920bbc3328ac103b621ec0b189ca807f01fc6fa82d500fa073c0e4802111ee00fc475809103220c8c18c8327063e23a447788fb016e133c182801708f10c160e481cf11da23a4412854906aa0d441a6816311f207d433288e703b6059e10190fb0d0502de0e481cf11da23ec41281410a920d3447a8601060a058c47c8665016e1e0c340416382ce058c00843058392073c47688f5002e005401a89cf11ce076c5478467159502de2a485430cca115c27240918676071c76590cb19320dbc28d82770b8100fe03f8df500fa073c0e48305016e23c401b803f012102de765851521960eb48ac80b6860b0c8c18c88e9044e23ba05bc1c9039e23dc76585151dba23d2048c1c9039e37d447b882505aa05042a4834d0a8639ac48888ef0226089c3c488e902ce0c8c47c8ecb0a2a146c47a88fb08ae199427287a1101a1a0a03fc07d05aa37d403f80910026073c0e480b7104a3abc735891111de07d411388ea816f01f416a8df500fe02440c681c70392037401d80e3010e39a41b7833b016e22141138880816f07244ea871f00260b5415780b710fa133c77c813c816f117c1bf838f1d5e2aa45748a7f06ee015426d409180b6004c0e781c911d221fc4ec803b010e3be400889d113a6058c7e689db13ae0e3c576407f80fa004c6fa82d5039e0724048808511e6209447b8ef9027a134c26788f1071e23d41bf8aa915d2123c1d48ae080fb073c0e4807d00fe0c1405b88150026037406188e904b209dc19189c6902b01fc18280b705aa073c0e48195032e0c8c2ae88e910fe04f40178aa2816f0c140e681cf039222fc49d8085016d0c1603e8241060a0c7c0cc81950a323c02182c07f00fa07340e781c9060a004c06e88bf01861e2416a811303ea2442182c305032d1e260e781c9104a0042182c5190a2a157418282d500fe073c0e48df5027a044c270882511ea23dc0088017006e3b7447844e1848207240178039007607ac1c789cf09c21e241bf888900211e26445801089c3221c008430580fa07340e781c9117e24fc06f8f8f1282089c49e833b060a065c28a8519129225140e481cd064e254c760880d102a1e843c481970392073419389530aa215242a1850f129a199454c84e108ce0fb2182c1c703360dbc28a851b05ae18844a88b0e80ff01f40e681cf0392016403f8305117e02d449e82271f1e2502182c07f048201f402c800503920b5418280df016a00e401d8e6914921c7c0ca8197063e14540f5838f10fa273c1bf89d593fe089c4f049cf94e2090c561487d940a089c4f2471f93c6089c50043058392073c03e80591bea065c47b85150a1e23d447c845715f901fe03e8059039e072403f88e9016f0c8c0ca407f9d2601f405b80df039a072449d82d5007639a40e489cf13a227540e6893b00960abc55d82ed00fe2ab408b89d9074a0e6456b407f839221f426d407d9e3a01fc01c8f0900f9064e43f801080fb01fc182808701c601dc78e803b005e01f416a81c9138e0c9c18f819310fe00440898fcd13ae0e3c38f8a92832701fc1828f1d005e01dc0718193138f0b540e381c903320dbc2ae833b027a2204551419380fa3c7403f8039005e07ac182808700ee00ec1938193138e133c1c88478938f37d41d481c9071e1c7c5498a191116271c0088113231e2a7c0ed89f0953f2b2c6628ad08e3f18840c28113002215cc30f4305832a065c1b2855f01d101fe03e8f1d05aa073c0e488e900fe37d40ca819711ee0d6c1b28319064e0c7c28a850f11de23ec47688f511f2089c30084570cca23ac5918b21060a099a03fc1cf03922ad4479807f0a32004c03e88e9104a3c7416a871f11de089c47581f5153e004255ac1cf03922ad475488ee956b01f40098f1d0392073c474822711d607d447382d51e5e0c7c47681eb15693cbe1f381c719320664795c51b0b8101f678e82d5039e07241918f2b104a0654009807d03321574551813c9e3b07340e781c9117e3c74795c323010a3c442af819a9e3b073c0e481cd117e15441aa8351038e008449d8ea91282089c49e81f5067609ec13389390b863c741b7831f127e076c10187350fba41ec2e8894e9e3b07240e6893b05a2438449f8ab583b62ad41768ac09e2302147684eeb844e24f276ac555032d01d606e80e300e93b3619e815f0a62143c0e08ed51d993b8e02082d31d4901d619e81bf038604642ac80749977115465d4edd839e072428c850f11e623e4576c37f08ae2ba2551c11300212a7e089891095272a4c5748a9f08da2c82549caa3152611a45764aa388ca119c5514ecd82320042752c32306de09fc7524eb38a2a)) (q (ReplayFast.packedGroup 6 0x90c2ca8a7680eb32ec499857d050204c4496843d07321f8c3ae83ba80df072c0e6803f107a073c45e81c9123a20fc06e80bb016624b403a8119023a06c4008892f002a00cc49583a507322ae45398ac500ae090c7ec806e80eb072c0e6803f039e22f40e4891d0172248c03a8921044e24a419e80b3107e07e4018801102d201de29e81c080eb072c0e681cf007e22f406e807506c6059203ac1cb039a00fc0e4891d067a073c45e80df038e0dbc18e8925062e24a41928937016602e441f854d0a920d3416181f90c4600c40088075038205ac49886650d06204c36882cb0c6a24d203ac1cb039a072429e891c807f00fc19e807500ee04640ac81ea80ef01dc03a803f067a07340e3807d05a20c7c1b78eb100fe0a0406f80bf02b6064c01f833d00fa0c7c0e382d106de01fc144828100ea41c48658f2a817f070c2aa819a80ff01fc03b803f063e07340e78eb1067a071c168836f04ee3a940ce407f863e0b4400a82a280fb01dc01f854906aa0d441a681cd039e008403e807f06320c9c0ae816704e2207c46388c31192067446088d3017e076c766820311a21ccc33286f084e3059c0ae81bf007d059e0ae807f063201f403b803f039a073c0fa819d016600c41bf415d80fe0c9c18c836500fa01dc03a803f067a07340e7815d03ea067407480310ab20dfc0ad81c282bb00fc03b80750a920d541a8834d039a073c0108a35000a0024766838f118e230c46488d11182234c0ed866502cd01fe03e807700ea00fc19e81cd038e45bc0ae819502b61464850827106de08440c9801720e201fc2aa855d0a2a146c0e282c1060a3ffc14480330b2909c619e836905a60ae4138451980ea065401f833d038e06e428c82d305763c7c6af451986de1156108825d03f10c160e681cf11a2232446788cd11a6115c549866522b62c8a0c9c193060a09ec13bc279008101fe01f807500ee057403e81cd038e073c00b801520e2432c28a851b0c422a4c466895512ca01fc019827682bb05740ca437f83260c16182801084ef07344e7822712b2255c1bf895a84e307142aa855920e203a4020419d918a230c11388c880fb071c01f833d00ea0c8c03e816586d2095c00a82ea80ef00fc19e81c705aa01dc03ec32306de084413b81f880ef00fc08a807708aa01d40ce815b038e05942a6835506a2073c010807d120220ac0088035006e09c40c288fd1206133c483857f120a17fc32584e5840a1cec401407d80ea3cf403a803f033a01dc22a8f6902b6071c0b284e100f906760ce827080fb0cf408a81cf0022005c01a80371bea09c40c281f90752155c2678621038a2a4c060891b122a23fc485807d123113862b883790b7616fc28c844d0805115601f8075067a04540f5ced5038106fe05c81f882cb00e416a816500fe07e20b2c36503f209c405c856301d101d601f833d038e01d416a811502ca03740718679037d059601f807500ee045416a8013067a071c0e78165038207140ae818d1c0620bc1b7891104fe09e441582271059059601f8075010b04542ab86cc80ef045419e815904e2155c0e04075802600fc19e81cd039e01d406e8059103e0104008811902b2070429d81f51c1901d601f833d038e0594042807701c6021c0f5836f031a0c9c03a85710b7d07ae01f816500ee02148508013039a0b4416981eb08aa0564008837b10b62124422884d03b62b1456582bb0572123c6628cca88ab0cf415c81be860b2124113884a832721440084165802600fc19e81cd038e073c7718041118607d4462822711920574872409187322bc203ec1db060900fe0e6803f0392073c45f8091010a24ec03e818d0026210c0e38e6b1282089c49e807f05a2438454c8ad9127e0a4c5634091839e07240e6803f117e071c048801505d6059449d832305020cfc1b74165812200540e481cd007e210c03e81651cd625040fa8eea82cb0904048801505d6073c0e481cd007e22fc421807d038e07ac18f807f127a089c7358940812307240e6803f108601f40b282071276064c22a8319064e0c7c4a08953127e089c49e81f51272076c547816301222b0456a829722b62b3222ac07d007e07240e68165040e24ec0c988431cd601f401f81c9039a0594103893b0326073c45f8843038e2504113893d00fe0b44169893f1272076c52589431d86058c73d8acb00ca3b2c86589cf0a2a0e52103c32304ad064e0e481cd039e22fc01889390066250c00b8007000a071c01089cf0326064418c831f128205ec49f822703b624f405b90db129e251c22a82071292306c4a583a5060b0e645624207839e07240e688bf06fe13844a24193839a07240e788bf0066250c83890cb032505960e781c9039a00fc45f8365050209ec49d893d044e25040b28017006641c44e790cb1286064e28a894506fe25220b2c07d0392073401f88431cd502de1aa83510afa10f43f2820680ff0cec4c3403f80fe3cf401f8039005e01fc03e80b702ca064c0f8830483270b540e484cf0a2a04f4765811306ca0c8c0c9805d071f03a465d844f0b810c1605b803f007600bc03f807d1cc237d40e4838f1d960c8c43f8163060a13862278402871f37d428c850f03220c141408256860b07244ec89d113a6276c57689d682cb00fc01c802f00fe0b5403e831f1d0a06742af813d0546071c0f78f11049e) (ReplayFast.packedGroup 6 0x54c09d836b06c205bc0ad805d02ba00941bd82c303f6079c0f28011237e156c2b284a906c20dac16181d103aa2abc082c10515b62a6c14b8b1082d72a145318f1314e90566531812b1535054e081816b004b05bc0e881d306c205640ad817102e600940a9416b82de0dac1b68361058605ac0fe82671d7e2abc56d8b1715fe2c447aa8a9a82d705ac5798aaf15b644dc09d8b17056612540ce86bc82070dac1b08103202204ec0818fc115b6002c84c81d103aa047c09082af09062a145318b05030a2bcc0b78aff0f4e2c4478d8a9a8207002c0e881d50206072408f410382062aba0e4c13b03921d3456d8005055e07d47cd41c983920db41b082670206002c2b2836b03a207543f78af3155e2c5c08f812102de0abc0fa84830f4e2c4432e8ef701b62c120e4c103155e0e5c00581a38aca156c0e881d51f9d06766fd87ef0c5618fc84c839f14c60eb41db909b160906162b2855b0ace0e5c1db842507c6023a081c36b06c204041618adb162e44dc09d909903aa0acc081848314c62a6c095884f1eb5040e159813b213244dc0818101213207545798a63075207ec1d681ff1536061409586db109e1af2081c1010aca156c0eb81d10ace0e5c21284ad0392040c58b82b3092a243a081c5650202156c1cb84ad03ae07540ce81a3147a29ac55f805b14f6033c4658103121907261ba8a59151a0acc24a8f5b14f90716725816e815702ac57241bf85661c9a0b7c55b06ce15841b082fb09da008a0b6c1d703a2107c062415b8ab60d9c2b0836102d905662ad83670ac20d84077816c8277075c0e9836706da095c0b7815b0276006c0ac41a3834206760e88a1513f1056e0eb81d30016451209dc16f06da0d9c12b81d703a604ec0acc09500b6156c2b0815882770db41b38257000a00240ad813b1d0600241b6836704ae00140ad824115ca07440e985751c9616640cd819d02e104ee725813a833b0b94772415989de05620cdc55b0ac213c409d419386ee2bfa0c2ca9b215a2aba0b7c16706ce0db412b83ff15c905b617c91bc82d70dd4579416986e6297a0b3c37d0ace1584040840282cb0f9c1a4408f83ae0744047408184a6020209dc02306ce0d8417d40ab94c229941d98af6811f283c0478909015623c2047c1d703a2244a040c081011e0f9c2da813a82bb156c0eb81d10ace030c06282650845056e0ac855b03a2074c2b084ef09da19dc0b841598aca156c0e883670ace0d84011830d05f104ee1208ac902b22b2409d837b0022019457f413b94c60df42b2856707ba2bcc1d98fab03fe080409d415983ae07544d941538cee15942ad81d106ce0d840ea901905f205bc89d8fce827716545824131856e192208cc1a3034a0f0c40c8de0822b133c09d410b841607ea071c533095102fe0d1865e81770edc2c39089073d02de04281fd06820dba059c6f71f6102b686d8048812313447d7408583f609e40fe407f8b463eca03ec4cf0d9901e614280ec80eb0bbc67f406f86421a5a01fc4430077100c28b85ba806f1d943d184e6805f01bc01d807500f201bc01d811505aa073c0e5835106aa153401f833d0586188c0178911007e01bc01d811505aa073c0e5835106aa153419e82c30c4600bc03a807d006e00447e688df10420abc0fa88d9018e14ec0e0816902d637d446d88e311c208c422b84db156100de037803b022a0cf403a805d00ed00be0108035006e00bc0c288d711ba23942bf84e50c9101f64118079807206fa01dc07500de0b5401f81cb039e072401088d51ce6219c8ba80390076037406f80e100f20cec86d80b512ee00440898f1f0586072c0e4896b0aa215341aa835100fa25f42f785770b2e081431b873912f21d741cc83ba80fb188c0e581c90a9a0d541a8857d040a1cdc3ff86490c6a25fa03cc1cb007e072403781cf11aa00e40fc407580de00fc2a883550396073c0e4802100ea01e446a9175007232ec4b5897d0afa01f439a87dd0bc501f61aa8351040901d6037807500fa0cf408a853b038901f603a806f007e072c0e781c911aa219c8ba803901ca038c4b5807d0aee15f42bf897d12fe17bc26a85cd0c6101f60e5803f039201bc0e788d5007245d403a8021039607244b585510a9a0d541a882050e721cd43ae87dd07760e5c21381cb039225ac2e185e10b9e25f203ac07d0396072401f806f00ea37d44bc407d89060eac037803f0396072403c917512ee0e64540806f039e00fc0e481cb11aa00e4784805510ce0abc05686ed0e0a1c5c03e8ef915722b5c176815280fb07340e4810b155501e60378075867a045404281c480df00fc0e681cb0392247419e806f214224bc03a81c50a762ab403c83ab15e101e62478afc80eb00fc03781cb039a072448e90a1125e01d40e788bd107e0464008807d12420a0403c81311d8624b41d28091125501f60e681cb007e20fc0e4891d023201bc850892f00ea00440e788bd00fa114c03f80e906ca09ec4918227125205b4724407f839607340e7803f117a01f401e883f0392247408c806f214224bc03a801100960abc77c8a8315763c2456c82ed04521d4203ec1cd039600fc41f81c9123a046403790a1125e01d4008892b008e07d4491822712520cdc29d892d074a024203ac1cb039a073c45e85510a9a00840098031006632ec48f892b126615f403a8921016e))) (q (q (ReplayFast.packedGroup 6 0x163422845178b12395a278c5630abe11ea273c65502250f767bf83dc889739e474743238896044a044c44f0111025600980591e020c8c04a44398872177a272c315066a0422064c41f01923c0a26dc01d03f207ec6f084b783de12be19d8022895b0dd474d8fc48953112403c44a793623f4a243cced198e0a54667448187ce154a239cb6d07622dba21ed0bd082b0edc1dc8d6487d7323c64b8c611906052c63743e9882a044a1e4c3ff07290eee26b8178874b090c71f439998ea0a4c688438f994e0a4c6c1437f8e8a1c640aa436f86de0a4c14d8d8c86df32dc14a8c8886db323414a8cbc84af0c5c17c835f04ad0dae821828c854b3ae41524367896e1d921b0c3e105123c0c2f7435587564584296811286a306c40904227891a001c3a687531bf61e5c11342158422085408441998a360c9c0cc433788860f441c84311879e0112186c4c309490c26004857485ab0c540844023804641da165c0230b210ade0118c988507008c60d42818046395205bc023016d09c601186d4849f008c4fa424d80460f22124c023210108c60118f888453008c1264205804611ca0ebc02322050756011824883a7008c25741d18046093a0e3c0231da507160118ec68337008c84f419380460c220b7c02317d905b60118f6482d7008c7a0415b804628ba0acc0231ce1044e01185688213008c1b741058506114203ec6070a96044c03e4089811245a207bc01d03de3fec2da8594815701740dc8ff08103004c756404383623bb4012c12105aa04fa011c02515fe010c1728adb01ee156c1cb8565094e09c424780ab06ea1b243a981d103a607544b98023051a415c07c8a9a808700941388aff091e0712014c3790e49009601480ab02b607440e984d703261b243a9804302ea0b941bc8271020a168c0128adb1fa60a34148881102120a4c70a80808213010c1bc8e4d15a504160ad81d103a6135c1b3836105f605d2014c029015744dc0cd912e80530814579804304e2075c0ea831102b2056c082802500b6075c0e881d303aa00a448e88bf038e24ea014c48307520eb408281d50086075c1888271021202ac40e86bd0db600a453140ab8ab6159c0ad805d075610a4012805b015629d40ea804303ae0c4407b836b03a60d840b582c3124d05ae0ea806900ce211c0b541058906156c2b3816d1f7e10a411485d700860de413880f706d607441b3836103aa05bc77082a705ce0b0c082422981ee0dac1b081fd01560b0a0b6c16d03261b240c9914f16150816114819b225e0812114d137040b1e5457f41cf9ed6009a0e3c06714e9066e021801b00b208c20b4c2911021059e2d18f76829b117c3bb408f8e120442040caa70e4a2a92021ca9b008605a4741820514c62b942b08567011e100c02580810aca059c2fc848107ce09c40e881d508da04ac4c689691292053455b416995ca059c04783e702d22a6a0b3cb110ac2159c04784030336016c0e381d103a605c41b3836102ce0bea0cdc19b1622059e2b38561011e168c572816708060a04732416586e60f9c3a040438ace075c2b0808f0806004c0ea8ae5039e010c1d6804b15ca05940474205811e15942ad81d703a2074c2b385610806009418680071c45071e0eb81d3000e0812047cae5056e08a419b837302de198c13881c7011e0fa41f58a5315360094165855300062c443cc846d15fe11648a58527090e00da19bc061225d0b2e19b82ca811f05bc0128553011d0d361208552866f075c0e881d3066e25d403388f2866f075c0e881d300da01ac46a422982de00942a98025056e15942b08481009e075c0e98a9b1622023c0bf846d0452237a182c4910f290b2e0eb81d103a6274c4b6806911d10ade0eb81d3004a026453a42279e9e3f120e7c013044e073a140c00d00121fa213bc5a31dc109c607b8aae846300943f4422980d62622113c1670fd1020600c8080840b009471142038bea18f20f5c2950c8d076e2339104839f075c0e980130129072e4c48069120902060eb81d30fd2020404a41c99c5a1c5436040f781ee2b6a0d1c8050e990616149861482bb0dd4403413b88ca1e7a011c7950d92135c3a99029004503de07b839702b603bc0d1913b02b503de07b8af28207168c39240f782762bfc07b8a970206056a0a9ce2f0e5d040e552836706d60a9c0e881d501de047c0908153055e120c0c58aa702062a4414a8f6305162a543a687ef1dee2a8432383c32271040e55381d103a6061422c845d08ca135c54a8173003a057408181f2830b07440e987910f321fbc3aa8ef7051e2a84172820f02e200140f840f795fe07440ea815b01de06141498297159e2be43fc837b14f2047c0909099055e120c53480f708b21e643aa828f05ca071601184d71d061e5207bc1d703a6075423380f701f22bbc45e801d019e3a3c545418581de2bfc1bb81d103a6075408f8121055e120c14587530f2e117426b904902e5057602e815a82771e9c0b7408f96222a6c0b48ae4804b023c01280ab8d3205ba047c36d06c2156c2b38185084607141338025027642642b28fc107c605740e485750b5e3fec055808f150907262b3836d0bde15941f18379015622a444e88ad011e171c54441c5804a075c0e880c523120174764819a833b0dec813418586f600940e2815d8bea05ba0a9c1d103aa469c2518120804b) (ReplayFast.packedGroup 6 0xa1c14483db1abe011431a86d480ef011c803800d0b461a1c2dd85f30c32041c16e81dd00ee06a4090816b04fa3ef2090c107008e17cc34386190352154c2d185bb089a401c1bc86890806002403b867b02be048471180b903f9048616e833d0381011e2f986870c32168c2dd900706f6021c007810705ba0484023833f038318d41614121824e048426a82dd067e18d428b8fff0b6217943584087898e18cc2e44047820e17cc343861905ba154c2d185bb200e011c0e0844d06f21434201800f001a07742978675018a13bc0438170838300348ad81dd062a0ce406580c504f60422023c5530b461a1c2dd844d0be618640e0804722ae179432a8e910a1a044a023c5530b461a1c2dd844d008e0a1c13685ee808f17cc34386190aa6168c2dd844d200e0dec1bc83db001207bc02382d487b713441ed4047808a011c65d84d504990b568038379001200342a985a30d0e16ec22685f30c32041c16e82d50a1a463420142d58d0e17cc30c810705ba2df48ad41c18aa6168c34385bb089a17cc30c81c10b461a1c2dd85f30c32041c16e85ed0a5e456c35182d48383155c0e045cd949a17ba2d8c52f0b6116ce18a8e488b63155c8ad869b05023ffc2f682130b2904ce40081328b1f3c3c70a42039f321a020d7c1af20de128c16080a5135a049c2c783410bb2080a2b9c2bf05760422243c7710f2e21aa1f5c72105e60dfa1cec3b720421a021b7c05901ba293a1b6c49502560edc85480a6840741bc251820321650da62e68efe866f0dd41ce432787860cda082c6870722154c08285b885fb0bf46338cdd08ce33ca17ec2fd18ca11b466d42fd88d2119462f41c3824a048c07781c2855b155c6e34075850e0ab42f782e100ea0bf4193861f020e17c432f8557050e17bc2e890d303f90c9e305902685fb0a1c15685ef05c2196c3179026855b0a1c2f782e100ea15cc17e861f055a196a17ec2870bde0b84266865f055b18d4136c5d103f903ce288919280eb01d418d80f305c20a1c385810881e701d418d81fb05ae0adc0fc407580ea03cc86e866104da09f40fc426d80ea1a4408985ef0d4a197a079c2e1050e09b432f87190bde098c07981fc854b003c0068aea83831a6c34f865f06d217ba079c2d7050e0afc38c407580ea03cc03a8657050e17bc38c826302930cfc0fe40f38cae07ec0fc827d06761c6203ac0750cb60b8486e4075855a0a9400484d5098e157400685710c9e194c31a80750b6616c41938f3d0d2e0f8443486991a8901d60078123001a15742d9800903e616c42ab809b00ea1c7c0fd407586b61a3c276800d001e05e40e0807501e605241b7848706f20dec17e82930536362c6bb896f1add0bf61bc837b07d60db42d382fd091e228a079c37101e631d46358bab052a2952156c2a500120c8416e86130e2a16cc38f81ef05591c7e14385ef0d4e042238cc69302111c5616e86130cb51c467ea81ec8c071ec430142a5854a18bc8c84659990e322c2328c808b4f31f46588295190d0a96152865b0c124642152c3630b4e15d430486590aba19b434b408d863e02320c4c2a503111c2628684ed0be61c4237ac01d04911bc626284c706051bb61d8909c83b70ec40ed46d5a0f2048a368c3771d2d1b163498619224a1882341c37713211a061ba856c8ccb0c5438580850cc919e68188f668393013c0e44665a24e0422325c3bf02251116222845301890cde1d483a7066e1622071c3a901c60e9a29dc53b01821ab2324c3191d950fa620d83e88c8f1b6438045ff891a3bd41d090250bfe27ea31dc37b16f112de0fd81f1096e07e2318c669010a042230ac26121e918061598c9c8bc7190424a82b314ad17861d88fc487c302642df879b033103ae1f080eb089e16f22efc11f093604fa2ebc2c306b60a9a2e6ceef0741171e02b8f3e80f7086403d45af833e120c093450b821205ac7ce44d387564584296850b2216044a267c59b0ad90d9e26984cf0ac615747308402839b07341b34281862a0a022c8c4d10cb916361bb86bc8b1314cc165433384e215d20cdc33303e607c4169819a87ab13346a140e98d8a116205ac007051601f43a6845f0db64364730407d851628fc7d8407b83f20de41ea80171f063a7c03e8045089e004405a807b01d115fe12e81f68afb01543d7456982f605cc18c90ca8acf442c73045658c824032064c41f0192061c31d4561874e0eac1e0849f022507161d383a9088607122add12503e50c4e2de85bf0d260c4a2a8c0c30952032a2a6d0f50a970af41a0811e8a9315241d88b608a932d7468f4543833e05ca1e6c4990799149e15c81088a370ec41dc8b7a8a1340c43024077868a01da189c28705a604220c4c509062606221ccc35b06ca099a074c27b01d1088e2dc915d0b7905160278bae81e70de421d80f31a2a345c234889f052e341a079c199028a0de421d839908da21c444f80f3052e2164111837b1a111466199819a8447002411181f119fd088e7fa88ab07620ecc67f8b5b0446343a1ccc14506f210ec1bd80091a06348469781f108ce21c407988591fea22ac1d883b31a621bd45b1414586f210ec0a285191a5e119c1cc889e8a330a6c236889e828b0de421d8c6d1a2a345c14d8469113d01d6007800d02e237c4453888d10ea051403a8d0481e703cc07a889e88ef0c4c23b4451850e)) (q (ReplayFast.packedGroup 6 0x32846e58dcf04020a6c81687290e5e1b6c37e802b215a387c23b8ce71d1e348a045c06d092e0e2c1d3406d892e0e8c1c88fa5071a1264223808b089210bc2af837306ee130c41888210a0e0fb43c5881717be0434036847a8987125c1d18fa50932105c75d847786ee2f7c5c080cf188901b62fc837100da11dc414883b0b5a183a24cc49707460e3422f8ffb1f4a0e4429984051d7604341bb8283040a044c28a8bdf1a8e2e046508dcf05362914003800500020ddc394872f0dd21bf47d88e1f19ce348c0b98e79033e311406780ae892f0ddc1ba8db0860f0bb4183439383a21f942df832103e506ae3b38f448117022c79e85c0832f01a440e410d86ee0dd46d88813098613141c68e61002e001c0028fa50992131c2ab855d06ee12646508b8119ce04ac42b885f021a065c27687090b46373c2fd880d10c1065e0cf837710ba15a46918197028e20f2086c4c709920ddc40984c509863984650849919ce005c5c0812b10be0e4c6a384971ba2120c08688410e02386440a8dcf005e06aa40ac3770c8240b489c8dca90270dcc3d0480d8ce2406227cc4f9006d09ee747805d085a031413d9016900f3e142a08230900b0d2c7b984ac9007126408948019f4e38dc7c647ff88ba38dc7d346398c72434a288c51108f11fe67188f2686470e9c1d5849f06451fa61498a548fcb082410581088fbb0824105824f0faf0a8408447c38486014439886cf1e1913be4fb83c309dd025606e80948f5f062c16b859107511e4e2b28fb71db51a2e2f9868b0c3501ae00a81ee80cf019c46f806b135d019e033806d122d1de63bc87930f5b257c7b990f28f4734d46808d470296331a3d0c3771b3d1e7e1d884ac8f13287c34047838a6603123aec59f17d11d06232849101d11cee2ac8efd1edd02ee10080ba8aff3ad47538ef682df0bb40b74211842215fa39ccf3d02f11cde2068ef10a311cd6246873388d203a2390c48f02210ca6243856c85930ecc81f41318c0a0ca416481308e3f0b6427247198072047a227c05d019500ce019845301d9039e22780e68e2b187c2df845f21291b562d0906888fb11f42eb46bb842a07e2359c0510d951a961b987808d471a3c2dd469788d21a5a09cc67502711a6e7f68ede8d2f0ddc4d3469180aa3092344d02d1e423e3233fc3c11cdd19d616f90ea8cc335f432fc4df1b0d196e0fe89fd136e0d7c16146578c8212441598ab31f15195629087ad0599194e11a822f2269193e66f80ef1a3118d62cf8da88c670a4c5168a1a8c5f40cc084461989d2044a309d0bf1e3e0abc0ff81848c173c9476f46099c1203fa301c293229117be71e86fb1f61057e0af828c8bb3015471945d7852a1562266c61b0c3e13347ff45c98c82404c77b4221983e049a10ec4d10442087408445b18582049a2c4c0171f520f142c58589074d162e06b8f868ab308040f043dd8ab20f721d2c051074915f670d802e829f01540a7456786ee2d9a144c5f905110fae02b83ea8a7b0b442eb44738782159a20ac41508e5010e077804281571564055452f86e61aea087c10f1021021e16c8086835f469c0d740758b1601d2292c017210514662ce857c86a303bc1a84517802a420a280c2d30a3113be20f83a689d714f46af44e78c9a17c430c832122d9135629a863c89a30a843498136897f3e941ff8253014644842288e51021d0c062ba86090b7100f6229803d1ab5073e87c81f8821f413c00e83951ff63b3c2e085bf0b421142074c37701d102a6003832680c702a43c88757091e018c0cf810d02561e641bb800300a22eba07dc051176502a63c88757091e018c0cf810d025601946488791091e37ec1cf83ad1f49018e24787911bf63cb403140a180aa01445ca4063815212fc031879906ee000c0508fa50151028600383910042002c0e780cb018a113c7f740638f320ddc00187911bf6123c7b7878f0dee1d5c36d8007001604ac087810d055e20141d68e611f4a117c07d8fb103f607fc01380cd0142018c0628ba70dea0c0225fc7911bf6279a0e7c05517f102a63c88dfb13ce1e641bb80030f2237ec24787570db612c4095810f021a073c25f80a9130112fe0328c2e839f0abc00580c5019a073a258c06519210f6e005826501950dfe0038d37049236821a9c50d068b14b4276431d80ae0bb41bf8e0086032e6c1498b9c85bb0a541c742d59e7a16fa167ce15052a180c3a54299892e044a144c65908d211b46b441dd88ce1512099c4bf0265070e1d9815c82670b3c099829883830a246a241a988be00ba0c4c18905260a5464d4189a0a231e20b7c28f02bf38bc3a9412180ae1fc2083c4eb022503d6297867a810f09fc72f4077985e019462240478aba158c201402f8be61a1c0838619005e0b7403b8e4f008e07e203bc31d04a60a8a023c34302dd011627385ee805f17cc3438619020e0b742d185f90cc6154c2dd844d200e0034004837b06f2003c043804700ee077429e8345008a19ec3448403022613bc03084b109aa1344327814106a2057c0e18ed7012617a40758109004200bc1808121031222bc45b88b51172218c3e185030a4a10cc07a83530fad0486438887910e621b443786b30a0219fc2928433202901160238553200e0d1429e85a30d0e16ec03b85f30c3211341bd8087001e0de4004810705ba0c5408485ed0bd2) (ReplayFast.packedGroup 6 0xb2e00b83c50595126600382cb8752162c24e82ca892f44842e340bb891a02ea23dcc7108ef0a4c2338ea088df46dc638436b9a46121c3a9836a843b134410e81090bda3af2194c001065111262128d22885f12341d98f5f084b119c638441b8766060a208c04b00210fc6000876b133d0fb6000918687d70a54685439181b6349a1bbc00120790a8e27382a322d90dd68168c7086e7000428443718de618aa1b5cf4518e10d8600086e2867f167c69643318b3a349a187c01d064d0c1e3938d2c856b0c0c31f86268533096c00085d884df0a4c4d5423f988e37542068db2846340ac3cc41cd8aae04fa0e3c31505f504f62b1813c8333446c0bd418ba23639ea0c0c5390d55034e2998112819b00041b540998a66200c212407d8002167c71040738a7218e2038c59d005501863f281f080571b2c000c07106e60ddc1ba8db10f4201f406980991a8e3fec1e283bf0002018401e80791e0612fa000c37706e61e841ba8db100e2034c04c8d471ff60f145c083ad1b9601f40668073000215ac82781c7048200ac11d8df70db9034e1b987a106ee0dd41838db081330ddc1b987a106ea36c40388ebb06ee372c03e80cd06e61e841ba8db100e601c4000856b17020804069824104862f7c7d28061075a0efc1b0802b1ca21b746e98df7047e0bbc6be407d86ee0dcc3d083751b6201c403e80611f523df45c08dcb0132351c069824104862f7c02c906281a701cc000856b0ff208ea04cc37700fa0dd46d880611e0601c41b987a11f522e0403980010ad63fec1d6809903fe1144057824104a208ec39f86db0fca098487a8ca1215a339a057ce51021d02661b984db0f4101f61bb83730f420dd46d8807d0f562e046228b0100e601c40308f7d1b96071c4488893112a209c0c5847701a6033c1c8839507e20eb41df878b0f0e1f8c04c90f90756134c1188429112e1cfc28e84fb0db60734016409980e622442e182b50ba2226203ec37706e61e841ba8db100e601c4000856b03fe01841f68fa91efa0eb45c08dcb00fa177422880af0b0a062c23b87cb0b4237dc11d824107c101f604c837706ea36c403883730f4201847be8dcb1f522e041f683bf075a07fc03980010ad616842de8241010e08ec39f873d0db6386403e802b1e4e098c23b824f1a8d02661bb83730f420dd46d880611f522e041f683ad03fe311404c84bf08ee3c8c0c0409986ee01c41ba8db106e61e840308f7d1b963ea45c083ed075a07fc6228d47075610140c0818b08ee08c439e8e191e4e09042e0879b03320262118c37700e601c4000856b047e08ec1208e510f36374c1798d22830301cc373903882b708941ae8ff882b30bc4146414785263252039c073092d027e7fd8e890a4a1bd426583e280e7018412c81fd075601cc2e18371013e107419f81812165027e03083a90756458440983c1013e0ddc622409f80e6170c04f910902b101ce1b9837700e6367a073c5550aae11ea039c49700c2096418383a9077e01cc1bb8dcd00fb0ddc0388fa917020eac0fc81fd083607fc1578ca11afa06146a38e8908be08146e782971e8a01f43a68ce70f661fbc05285c91ba102c6121829880e70ddc6e54025804a049a038c37706ea36c40388307102501c6030837706ea36c44098fa910260ffc1bb8b811b9601841ba8db10462039c23b807303fe01c42ee8fe5015f1614294802a80e70ddc1f5881280e308c4073806108ee20d440983ed070e20cc2598389075a20e41bb8bdf1702372c6228b0115fa0dd46d883e706e600040ff802b00e61b7436f826f0dca1bac3e780710b0e140c18783ab080a056c05780b1106e148c198814709c61ea43d287690f3a191423743ed86ee01841ba83a91b610fae0e3882687170ffc5ec430780c23df2118c37706ea36c41188061075108c61bb830706ea36c41b987a107820fec118430786ee0dd46d8806107550b361578606853305fc1f541c78402136c6a341ab856606aa0d2cced170e04ac65341a19f4e191c85641978fea1c1c7d3418b86e61e8400d801708ed04be2af856308f604561df838d08863e1a086c49d0531022e1ca81c71cc101b60d0830680c3204c086806107f60fdc29a811280c3125c030838d07860eb47448ebb06ee2e046e58ca11a8e08040368dcf205a1ca436d87b3215a161c673864109463742036c49706ee3aec5c08061071a0f0c6e58e891a8e08041ca801b17be32841d6802f00da125c1bb84a319ce42b43ef81de80db35641bb8d47170235f450d872909de1b6c23b802a80c3125c0458391077e018429a820480c3065c030849701160e441df828300da0ddc2418dcf022a04bc0c581a503f504be1bb83c31b963aec5c08b0115fa01841d6845f06e60dd445d88b3116213ec2908431059a1e143c3878d0eca10442e184bf1a8e08042c387cf098204bc6504115892e022c1c883c306ee372c75d8b8116022bf41df828300da04341b986430c823744251849d19ce044c27b8ca1022a04ac42a885310ba10c432a4197892e022c1c883bf05060f0c0368ebb021a0dc41bb838b023214d408984f70a2a32845ef8b811b96373c1f686411ba2128c7648ce7022a043c0959169107a065c42943ed86e60ddc45d88b3116221dc290843107da05fc86b87848717125c045839107860eb475d845f06e20ddc5ef8d471702))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d2c3f78e191dee175c08a43079a56076c0e28d01088e346c6858d23091a09bc15781db1a523c6c638426f800234040ed8d2903f607fc6858295085e349c85f8c1700aa381a0edc045067e01142cc8ee10389074e19f8044838b34046918d1303b60c1c68d81c51a52119413781d3055e0b046858cc1052a123c750426f9a26348c0e28d2908ca34040ed83071a3634941d88967198226b40ff913d1a15074e6918465060e346c3038b5f0a8e1dcc398875509a107166808d1303b60c1c68d8d23038a0abc1608d0b1982123c23d41c59a02344c0ed81d31a4a0c1c68d8d2300ca07ec0ff8d0b038a120c2478cc104de048a0e2cd1b038a348a0e9c5f1060e346c02285991a46193439286070c7a2d7c24181fb03fa02141d98343220a117c0e9430789a60c1c69441db9a46344c6808d2b06620abc0ed8d2908ca0dd468d848d0306106c8bf857f075a2d7c3c88d2504321fbc1b843759a5234ac69187af06ea349424387eb07d645421bacd2306ea07fc2624375885e0e420edcd2b0662344c1838d1b1a461234157837503b51126691848d008a167c27981a91a590dd6691848d06ea2d7c10c842f1a4e3c7c60b805502ba0eb40b0442f8b3a01121bacd23091a128c8be877a8663344c6808d2303f607fc1988d2909c6346c0c1841b07622d7c10c8d248663348c68983751a4a0cc4212cd1b091a0712198cd011a260dd40fd81ff1a4607f41988d0b084a3304159846e884b348c032841104df04a4638846704dd104608f90cd02450cc60228d5306610dd6691860716be0c1c2178d1a860f01142cc837b1cca0cfa0edcd25038b076c638419783a2423440840458002342c70e8e0f008a1b2a05dc4bf0b42423a022c19701760de40228ec91a5a125c14891a0832f34ac0cb81c51a350b1e1db84ac838b348c02280bb003a0c020cbc0011a5602ec02284db03fe083c69281971a5215941d681af838a3fea0cbcd2b1a46342c0cb8cc109220acc0008cc1008a02ec28b8b5f003a0de463880f108223d6a0cbc0bb008a136c1078d0b041602fc0cb82af057a1f943ee82a1178620443458241060d065e68580011c3a383c0fe8259008a1e9c69682ef1bf20a3414884968177344c00080450176065c68d81af1a4a145c5af83b31a46019420991710f8a330424186e1053726b4160812303fe14120d7c51716be0ecc691820f089226b44b08cc0832f0004691856d084a3a2a05dc0011a4634ac05d8d2908ca3874714819722fe346a0cbc0011a4634ac05d8d291d2e382c3e286cf1c3a1ee42328065008a0dec0cb8d2502863d9c5af8291002a40247b4801104b20904025823a832f42dc3d7903f075a426a05dc001008a348c695851716be02ec69283b91d2e382c21283828177011428b8b5f1a4642dc1578c7101760ae466081038922065a05dc20f216e3f0419d8d0b055e07440f680d905220adc14585930e9a18fc3f78628808b0004691856d0efa387471482c7008a2d7c2c480171a3602ec3d68cc0817700046858d01017626b40ff84c0808b00046858d01008a349410084c0808b000468082c70176011469481031a3638743e28e290e6206bc66089ad03fe0dd20d7cd23145631c2081c07b16be348c7be81af09063304638829b1f1a11a4059c0b30f1d011605d82c7008a346c32685f106f2348c51d81031a5a084c15782c11a16330476f8753093a1356247827c893b171c3fd421389aa18440fe40458c9a3df402283c7042e127410984ef040a139a08ac4831f522d7a05dc0011a4634ac68081151a5213dc69287c50e62190416385031a3602ec5af80170601140e2c48b5f04020dd227bcd01022a34a46918d2b058e111c68d868109871e5c8bc8c70888f34a46918f7d0786120c638868903fe07ec3d78596860312344024115800234ac08a8d1b1a46123416386cb100a006c2e3427d80360ffc7b04197832e18b208ac2c71a02045469280011a020b1c2c48b5f0402130a08acc711f0a0f0c7be8d2b06f21e9c6968d0b0526045469385a10bca0c0c378830107f60fa208ac001064e006c5e18f85080a3df429984830786348c2e1827d08be04541c6842907f6201c660805105de1b1a13ec4591d421e4415787d3228607f2022cf851efa14cc1e181f9228e165c13e85d3088e011410284cb87f60e32163cd011a26132c16344ef8ae604241a181fc89c7348c262c4c51a15132e00084cb03fe130a265cd23135a33042658d2909a6346c2478c5289a7348c243872f0ea613462d48d0a899726b466084cb1a36134c2688d2489a7104c69144d1800226b46608d23091e19342cb83ad1ef5132e69181fb055e31c48db8d0a898f08641e78160898b119414a8e8b0a6d0b1e68082c70002130e68584c1943a31c2259c0011425128e2468f288123058404880da858f00046918d2b058e34a470e8e971c52382c638917910d6346a163c00103fe128c69682c716be12cc6938f1f03f2305c12c80551bf20bbc68544b3800238743df87f30faa12cc69281ff03f207ec12c82af0af512ce0008d230c0e0abc76c8483091a10fc68d42c7894634b40ff82011a4a12cc6938161075a3c7c60b80db0bca168469184ad1a360dec18083e7058d12ce0008d230f7e1f542598483091a346c0fc9183075512ce0008fdb1db1128e69187a7005e346c1e2c45f0a89) (ReplayFast.packedGroup 6 0x351a3b1c37b081e28ec6e7443f8d8e32821e7cdcd0b3a141c6be4323852620ca05ec43f079e446405e8606822f0a4c65a40e584520c8c2df40ad887e0f3c88c84c70ec6181c10c90a7022e0394056485b832205e242cc59d2382368a05ec219214e37d405e4857a096111a42acd5510a71fe401541819ab206041d548518b3e361a10dc59f1bcd01ae10d806a909f0144361484d858606dc0bd484b80a22f9a424d05f16d502f605e80488f271e4c1c148478b3e074c0b4484586f641fa360c59f0d810b6689082d90145210e26287728d3714943a9869a8bb3361c5f485d9195521063218c84907f41146c346b98d720a3a41ec055105920ee3c08d8090730a4c5fc48378d8e32aa41ac29302b120ce14688319c1e10ba417c5910b2520b62cf86dc8d87167c36146e58b3a1b92361c2430d860abc393482b8b3e12ca414d19d0d8e318a413cd3518323544412c2ef05311be640786f917f1208e407802a82b702140ad81fa90431474624481f825615ea40ed19f07891aee084825f0d751da61d68f6c8bab0a542f745398a72175421442d985b2449415341698ea61d14177823d051a09040b4471f80361da2144c37d05110f762ab83dc875f168c1d7427984f21c7a082c5a30209182e12c8e0f0c1520660e984ce902f1f0c22348159e0614d434c8dc490271e5c4af87bf8f7e43ca20bc4171f0d2036077804490130bb402240df81be030a403c5e708051da62d187688f570ee423d8e0b0f55201613d8dc49007004c06e898a8ff3015c02247e980ba1f123f1c45f08d200bc6d247df992e04d464947bf875a1efa3eacec91b4d19663fd87528513196414484671b151f4e3438bb48a2b3c1c1e1837900ba06c440384e90ad2112c28a838c8f97382c2a347c78946361213dc1b104f50596017855308be0592321cbcd148a360a2c7c3a51799150e2f285a3005e1a1c22f81650b710b8617089de8a3f0a542c742578afa095c1d744fb80360c9a25ac64312bd0f467d283ff07a241aa21bc0370e5d0e1626b8542806f1dc43cb83850706116422d851f09f612d421b80368f8b0de471d42cb992a32441658b4a8f7f117c06a47bd9fa2429477b47bb8e6a32122d7c2af0b5d0c462078ddc81cb004c88c843f062214cc07284288f5740fc1c181a91b6d1ea62fa81668f4b0b942be47a18bb23282304c2930c111e760178db68f3716742bf4795a1ee11ea0a7c243029d1e4e3b884d08f2316746b6478d80a22e623c5c4050d0514162ce85048f0f45fc7b98fc48f0b11948bf46298c52116a3c0c4c50a111dae02b802a8ed30ffc0824767a06a00ba31cc2b30c710b860e987448427084c17082248e7b17c439e47658cea089239ec64d042506260c484f68dbb0bbc36e836086d70acc1b5472b85660d82391c5e50b751c26159829506ed1c1e3fd84d08e03117c27346f3930a1c52378c25d1f250d362be82e506990c8e20083228dd70a54374c1d30af11b9e23381428dcb1f0c28446e3898a1102086c10d1cfd1b863fd8a028dbb3fb429246cb852a13da364c4470e6210bc70785a88d8f0a4c1f642b5875a0ad2360c2ef0a490c8e1f483228d7b0abc29446b983a61d4a359c1d30fe91aae15985288cf3012c01546558f660e422ebc5d70e62111a323c2ef0c8b074c5104643a01642b231cc29306ed18b636784468c5338a4224461185260a2a307ce0b084917ee0018772869b00bc22f83eb1d3237dc1f3834d0479000600087928bdf000433c45d980021fa22e4c0011bf916b600087ba8aff0004359457b80021ae22b6c0010f8d15ae00089a08acb00042f7455f80021c8a0e4c0010391133e00084ce8a9300043634537800215921d2c001074914a60008f528a4b00046fc434780020d1a291c0011ccd14760008f428a1300043c0434f80020d3a283c0011be514160008a16829f00040a745038002416227bc0011c0913d60008a54881f000420744e380024592269c00122cd1346000914e898b000484944c380022022260c0011eb112760008f5a892f000435e447b80021caa237c0010d8111260008e3c888f00043e2442f80023872212c0011d2d0fae00087be878b00042b6439180021ef2001c00100050dd60008f1286e30004709436b8002384219fc48d0f290c1e1bc902684df435413a41db82c2407c36a41d380021b220d6c0011c2d04561e2802e808b01142cc81d304de076c0d681d304de0b046608d23060e346c08a80450b3217d41998d2512de31c2183c1d30dae09be69581ad055e01142cc8d2304de3b846948d0b060e3494638833188d20a5c56f43078dea0452137cd2b1a2609bc1838d29035a348c1578d251a2615fc685848d06d6346a183cd2b1a2609bc08a80450b3217cc28b90191a361524224426f822a01142cc8d23034e09c47328b5f1a52342c232826f1a36123427a426f835a0abc1b541db9a260de472641ad835a074c21786991a4d06b60e981ad1a2604540e980450b32136c0fe820b041210bc69382630212074434781c58ba216ea0d6cd231a5606b46928425035a349408a80450b32348c1bd81fb1cca07fc1068d2921622d7a0d6d0b7022b0454022833f008a07141bc81ac822b045468d8d2303b634a4695826f055e0c1c692848d1dee130c3fa41159a160c1c6928d2b04de0abc0ed8d29038a340414a828b0e9a)) (q (ReplayFast.packedGroup 6 0x3e4886415582aa34d20acc6930b7d055601681550ada056419541559a8e00b41558d510ada03446f881550e8e03c40accff70301055663d804505e2166c0aa8bc902fe0c744d28259032a07e41b289b482ab3df424187e081f3055407c81588adb084c69e45239cc2453479a8f810c95133e20b805d01de1d1c0d8842b085a1c3412c841d04420abc160875105ca131e2638550805b209c0168d4718f634dc23382131a7a354474584ce885b1c3c216402d9bda05041098d3d1a8e34d463d8d51015a105c1778b690c16001c722812b005a2f24291914d1e6a044c7c087368a470bbc22f90c11a9e3e041028d4d13521bdc2b6402d98f604ac02885231376152436d81ff1a9e1b54016460b86f201743a3801117920144177860b0d351cde1b58d4e8e03117c232802f1a991ae61d984671ebd153616080a5135a02143b284108a5714ac276855d0949084e10987e300ca351a18cc2ed0d710a8e10b82a281071254253401f9d1e007c0d880591dce112c18c808305f60cd406143a18e6e0e82109cd4b0426351a195c7a31a6d084e195859d0a9a084c69b8cc7091e104c6298d491a9a181c10c90a70fa6085c8958ebd075a0adc38087768fa7181c853833b198e34d46a782c3108235442f987d28b93181c16b82190b2d15362a68d46825b0964096454d8a9a1fe410988a51a6d15363f185c9065500d616080a5135a213404280350a9a06c413345c98b3a21746a788a5009601540288c19179206c406e80c5080a17244de8d4890bb12348b88d49005601540288c19179221741d682191ee1213616089ad006a047a3f1c2131a6d0cae1958d4a8cfb120c14d432b842619f43f18d371a8e2da43fc832b198d1f8e33e82131a6e351c5b487f90766057424b8483091a1b6c14d8d4e8cfb084c69b8d4716d20ecc3f18c19109a331c33e87c8909b084c69b8d47109a2da41d9885c909b06c4426485d873e1dec714867d08b12136241848d0b62353a420c2ef094d1cfe0d88fc91dd91cde3be84d08427352c1098d3486e3123c4b84369881a096c1b4427d8a3a0112109cd470b3a0de41098d4d06e23b246a7848d04f90dc62ce8d5105de0dc234dc01b0a4a14660288bc8842709dc2ce83791aa20bbc10980170e6e353c28c869b183114662ce840d04b614648d4873e8d37005c34d8cc7091e09f613e857f17911a6e6a882ef06f2029474782590ff21492109cd510b3a1a6c6a78213104a3062109c2131aa11a6e6a8859d091a1a6a109c213198e123c34dc27d0d362f22109c5f11082029416089ad04ba084a422cdff19910dc61b88c7a8e6f0bbc24687e1094e1cdc6f88cc71d1e306234dc2ef00a21fec34d460b8c161122420c2c10e7920ce1778370902f468c223414d875a05323f1c40d00aa1d6a3c3c7990f0d1ec61d8876b88ce05da027c04f08911d8e20680530eb51d0e23387b48e1f3fbc78246e9876e057236ac3ad09311b0e121874282070acc08146a584860dd2312c62506e5191e1598fe08aa30174773884c8a1f096c1d2403b8bca00ec36a44c789da143c0b8442b8aa207e21e6c1b10aa10b3e14986e8815b145c1678d7d015a01942c48d66815b0b3c69a858906f602b40228081059e2f341e68851102d0f361678d6715b22b746be80ad0cc61e9c6c18465086e2102167c5170179067623482ce817b16240568045033a02f41e688331a9e10ac60c8ec51a961d8c81d442b86f613143cc87730d4a21ac6a58a3b1a990f361bd83cd026a46b47b18081175e32a465380510d861c94655859905ce1f0c3528ca4879b0dec6d38c91052616ac2848da31d8a0b9c6178da900aa191a05ec623033a02f426388331a9231ec2338e8b0fd60f1421583cc898f0674056804506f6131c09a91ad1ec602045d78ca700a21b0c3d38caa898f188c05e819d06f6368464882930d8e16ac2cc86350fda15d42f984c68dcb16743d846bb8fc63242263c7e31ece36920cec0ad008a0dec6cf8d47026a02045ef80510d7637340ce8dd105ce1b0c6e9419d815a01146a386bb1b9a06746a3837b015a011409a808117be1aec6e684c71b9601446a386c31ba617cc6e782950b561fb45ff8ca08d770dec09a80810dca2f7a302c2430479180e1778856879f0a5427a42cf852e17ba0dcc05d1e0a0eac06281b91b8902b62c480ad059e0dec3b585991c9a2142167c0ad1b0a02f46bf82cf0a2e34d2167c0ad1ace0b3c3b588510b3a360475f8d8308ca121c32087eb1cb21812072c5f5108902b63b582cf015a03941e783cc87eb3cdc14643cf8a2e121c3a9870e879b16641bd85750b3e145c6a885f31a990396167814b02820f3c1fa8ff7059e052c1e783cd0b320dec2ba859d0b3e0b3c81987b10d6e1aec42e85f70d2603945f48cab08ce180a42ec3cd06f615d416785f30d1e03945f28ca7071e0b8c8a447b195f635521e7c59f233633c475f8f6319d902b62cc8833079e406431a82ed0be617d46d28da7015a0a5470a8da10e9619043d88e470c0902f605e80ac9067145c69b43f5890e1d4c1fa43cf9d8a0f3a387c70f18f520562cf8de4883f107c40a47639d1619f62338c7a879f14746d142cf9afa0f3c1bd88330b3215d428b8d47098e372c76290d1215e0bb43b185f31ba2373c2a486410a3e339c167824320661adc1e6867d01ca2f7a419c517087e) (ReplayFast.packedGroup 6 0x17400980ad0e8e105c0aa874700ba004c1d3841d0316038c2ae910b09da0e34305856883170e9c1d484170e8e017405681b10c2a062c3868365044205ec1a982830719080e00991c11aaa1b1c06f415587860f040aa83a30086187a0aac37b04f609f206fc013019b47040ca8d4a807320d45118e2c8027004c64a803900263fcc69e80df1ae100e60098ff31a7a327c3638d7a8027004c6a390af0199004e0aa80130ff200e410190bf055e08542cf87f0842b361c65586590c21080e00981f59aaa07363fc87f08073011433482131be2099485f9163055e00e20aac01302aa42bc429415580261fe442a8155008907260c28caa82ab42fc157813982de031e32f833f1b0900e66a88c7b198e0bcc1378b6903920dbc5e440259a6a35446a7848d07e5004e063805d0026099485f8f1f055e07fc01287c5214e00e48b18155055e04e424781730c6a21442cf8477195504e68d281728073004c0128265214e00e2012c0131e3e07fc85f82af018e00948b1813902ab32840c28d7c82733c7c0ff90bf04ca27f409c874700ba07342cf81730de20cba09cd0bf055e04e2012c01304ca27f485f805d004a0d4206fc2ef0645033665086c71af9004e00980c7008337346e98ca11afa0a4c17780cc80273554063805d002601040aa80df0f8a05ce0b981f51afe36848c58ca281bf037c0b9820303eb104c6b386c7192105ce0fa8cce81bf1d1c06f848f02e601445e68b2f17c22ebc149873a82ab19a402e81b102aa0b044d683d90b62085438c84a1018a108c4c7844309da1ad4143431d876e2dda101cda11946265c5c141dd876e080a0b9c58d0db61c1c6528dd513062e1206fcceb0f362eea020c0df0026355402e80410f8a05cc0ee831d19d2318c67787b119b1010606f80131aaa01041c2817303ba0c76247872b1bb245c46d340418e8e037c6aa80c70bb2010415791b30b1e1944177865a81bf06c46aa80c700ba009418e825d01bd0c7602e87c503621c34210873f1dda07ec38c878282e7376c6f38da90f6232aa012c1b100ba009418e8ee7050e05cc0c6832a870b33bc6318b5719b2044624686b88027004c10b8d55018e017408887c5214e08644de82591006163c1d284c08223004c6aa80c7093a09640aa8111055e07ec0ff84a5039a0f5c2638385199d131e177863287af2d2c64883b30f6a0f5c17144c197ae462c5d744a583f607fc3a3873d0ca2123c1d28baf0d122f92088c1550de219a410b810900ba04e43a3818d039a04446678c85070b2dc44cb8d6682233b7c0fa874d091e1d5c73e8385022112760aa86f1042e01740fe81f9055e07fc09c8747039a0cbe157832f199e32145b88d67091e0ecc0d0432f855e3b7c3a6875703ea123c0888e7d033e135c0bd41f599b2462c63141cd971633c46d48997195504e609c8041839a333c6428b7100822f320e6cedf0e9a1d4c3ab81d300a22cbc5d7864b177504e65c58be919e232ac020c12b00a2123c2604013865e098412c8d55018e01740e684ab02721f1410c8607055e0b0c33a85c9075a004c24e852b03b9004e06e8013008104e612c81f50272129426381dd83ba359a263c4c71b4e462c65444c7856620a209cc1390e8e163c26382ef0b2e194432dc2b310961492328c3a51775165e3a8884b00a212345978bbb175e04ac4b141f584c2096415781f505860b5c2cb84a5894a040e6b38c9119b2369c0818b76893b12746d445978e8e165c1d6858f098e14ae1778edf0ea21d344dc884a898f0e945f441cd8de201740d88fa1039a1f143038421855e05ec26b8421094b12741b081dd9b0a0774642449d9956462c6c344219b52359c73e848d1b4d07360d884210e7e073408f432f8de207f44fe90a708421294197898f068a1542210c05d0362009418e817a818f031c6a3426f891e1ffa063c21304de00e469a821322c642fc1578265018e0d8463f8d3b1aba25bc666403984ca27f478f90bf00ba0cdc22a803906a31294161832f08420cf4263403980ba06c40bd80c30a5600e41a843379e3e099402e89b70cb60a147a8426fa17e0abc78f82650aee429c1379163093a112419b870518ee2d943258cc2893b146463d8cc716d21d1c4ce433783a61d4c76f8c7f10923334247849c84df099413790be818f01743a387e90a32031c20288451bfe0cdc5a943cd9e3e099402e87470fd20f3432d464b891e3e9a1a3c293068d181602886048c93090c42b46278b3e364a2cac82f0b290f6601a815487af117c15140e1a14e0984303821907b217242cb8651058501262b183d701c21b34024461f8cb61cb413080c10315031e0fc89b7050a031a305c1b701821d222efc48d0c4d166e1d883b3170512967a6844e89030a8430f442b83a216f2195c70b05f505ee0bd8e6902e5062e17d818a863b14ac276855700850a1e0d8805d1dce19240b940258aaa15742528024832b170c0ca427d875602ac6e241cf839e0a1c87f4195832a1e0460c41959a6a09f4016cd350ada00b46a38c7b237634da038c05d03621c34773842b04ba05aa016c02d0ada351c0a0859d00e201445e48747015239146a487a90f4e353c2b38d4c82ff0be418b848082ab06c416085b10e1a177a07cc0510c8d00b62b680ad1a6a05540168d471aa2011460c8c7b00a60bc426f84d31c5e11243cc87530e2e))) (q (q (ReplayFast.packedGroup 6 0x1a3c024867b01ea1862081c1410cc6040c0a8859d1baa0ec44b391052336120c0d885b082a30f143db8b03160e00da081cda30b3a13441a58797091e040c66c40df802617d40b3816f02e6037c0a8859b02fa26648cd86c882fb37746eb8ced0b3a104a0a8cda30b3a05420b9c5f502ce19a42d186f1042e05ac084868f0cf6135c0aa8e2b08b616743c78da30f962e120b7c5f502ce168c017868708be05bc06f817302fa259c18e877682fb33648cd87b682e72e0c6d087c919d105be22f86f1042e04dc0b582910c2e16ac26b89a280c700c40098063008a0bb40b781730a0e0f2c2ce848d1b4605f46ee82311d6905f624685a30afa00bc22f87fd220a13fc1f383ad1baa154c75585c9214e181c18b82b682e71fe40e683cb0b3a12346d181c3170905be00980450ff2168c1bc87f10b3a103c7328ddc80c700c4009816f00c5055622f802f05c61aea0a8cda516ee175c6d04063828205f403183cb0b3a12346d1815502a237720aacb09161a123433185f3005e1a1c22f803709fe1d4c3fa8dd5059a0552031c1410cc605cc363844708be1d5401780632222369a031c4551dd2135c0318ca708ca3e2c66c417d82fa0f2c2ce848d1b462e141d9841b220a06a46ee417d8cc605cc0d483c50d921df45c38de3094636920b9c545162a2c646d38ddf006e13420b7c5a30e8e3b840b183cb0b3a37745f18ca500a21cd20b1c6c70d92329a0aac28b0c560a4482a412180863c7c85f81ff055e061413289fd00ba42fc78f80c3050a05ec26b844f080a38e46544103858206c42d8808509063de403140fd88aa01740d890330c2a142a031c1b100c63b9a06fc1b1031500c6009821301fa1a6485f82af01be00c4022810306f234dc6a78d490e0213fa081c2ed051e1d343f790071a9e35246a6848d1ded00c622a826513fa3c7c85f805d02d6154402180c302e200c406e816301ff081c79e84e08087099402140dfa17e0abc13289fd0b4a3c7c11285e904fe176c1d7840501bd03f610990bf055e09944fe80130b4a1bc413a85e5214e1a64350840502121a3c2dd8255032a095c06fcd4f0bfe353206ac0450ff205ba031c70d02d5010e0d88f4c808335f4016c1351b3d009622f85468027004c6be8013004a42bc21f40259a8e004e01291c110aa010401291c1002601940168d6700ca03bc0218da9015a01941778c9119b22ddc149828d0ea61d2c37e8e191f62156422f84691b420a8c6d24043815a0194081402d805a34e2020c0630082004c01291c10302469c0788499075a05046aa80a90b1203540218b711afe321410090ad0db21b42021c67f082e3e040898d55015216241cb8065000e0bbc02182cb1946037c23e852308ea329a021c2ef0cfe105c7c08113234e001c1498043051a148c1fe87530e96117c23a86fd1c320d640d280fc81ab398c3638abc80c703340124041804a47046aa8d87106e3542012c013004a018c02080b180ca365a020c0130082015c03286350fe1010600980651ace004c0328635008a36a407782ef192233640d68293091e020c6d2828d1b4e1d4c3cb817300821162031c0250026019469b402580c63fcc012801301aa3e8c0588dba81ab01140778dbb01fe35c2031c121217e009400980630282034415580d50cc2361c17980f1231e046c6c2848d148d035685f82af05da0a3c3a78e4101aa04e62cf84df0cd5035685f82af05da0a3c3a68dfb0eae1d4c3cb80d500ae33c48b1813880c73c7c0ff90bf055e09940aa8851190a398c81b8051179a018c5b8878b1c19018e24780630f7e06820aacf1f03fe42fc15781c9217e0abc76f874d1bf61d5c3a9879701aa184c55e40d5a17e0abc247872121e6067c22f83db01aa10141cd412182420cac012801302aa3e8c058c0071e92117c1ca8c9501620e2a0aac121065600940098d71008a03bc6aa80ff85de001c0058c9519c20a4c0aa828d17b21d4c1ff86fd072a117c7d880ff16f205f477941219aaa04841958d55004a004c1978e63000e40dc0288bcd07fe3e940a6c14d07290cbe009832f05de123c00383510ef23d846fb83ff0c0a2eba1a8c293051a1d343a98dfb10250d1622f91ab01a90cbe009880d05de0c8c631432b9b7635540098121065613542e2432b8afe2fa2012cd3d002615b46a8832b028242fc1578013231e0092195d0bf055e001c69a8edf0ea61e5c19583ff072a117c8798e4486573b7c3a985190ff50b86246848f177d0a1e02b82e084fb0bbc302404188be0102012c0251a7909be1098d3e840709940cac2030362065210ac98f0689080e0fe8749067a06520fac4911081065602e844f018612a40fc418b814a26b4386825d0449010633486f1042e139c084401f85260552009c01f002647046e680132382007c020819482ab0144361401f803e004c8e081f481bf32ac5d782ef00a2192200fc0132382007c3348f810d5d010e14982ef051a1d2c70c87530f2e383c02183c301be213c59740df8ab246c422440438752120c22c845f0995007e0218c85002647046aa8043015a037c1bd8ca9194a32ac177815506d6130c63184d7003d055665580ad0e8e2ebc02882430e4e133c1598c628087004c05691c106f63554101815504de08541ee818b008609ee6c28491199d010e00f8dc7008509be1d482158906062e6398d6682ab) (ReplayFast.packedGroup 6 0x4de0a98d61026e12ca0adc2af05ba0dda0a9c055015202f43758b871bae0e3c2b5413780aa1bac37240cb8196311460c80bd026e054661791ad17f104de3d3813700363c1c193804505da2d04625847d188d04de62583cf174503fe3638bfa8197032c3d38d4700aa04da065c0ff01961e9c02a800308f6382c3cc8d4d10d634da065c7a700aa1bac065410380aa1baa07fc05501fe351c0818dcd1f2e04de3758dce8207167428280451e0e143c5ef40ff815a03fc0818f9700aa353409b8f7d01c231ea09bc1031f2e352409b87a91a9d04de02a80030fda3534097cc7b022b0a5c736410380aa1bac7cb80ca81ff03fc3c08d4a81ff1e9c02a81d30ea61bac07f80f9055e0a3c17680451e0e377402a86eb0b3a143c5f240ff9efa3e140978b1c81f3056c0fe40f580a61f02070c4830e65037e1f3822281ab01946cd40cd98760194616406d892201b2065c2cf194d02566258c2f1ec63112041c02f0afa117c1728a4080ff168418380730bb501260d88170803f16743134013803e004c6a391c11b9a01246be40718c1e4312009c01f2382004c03f80710f4e020c6ab83291b05020e7b191ad194d01c603f8013003e1e9c03887a90106359a038c01f00fe004c3d391c100e2359c6c085090dfe1cc46428d830c8611a43a383ff06b101c600f807f002602b43d391c106f6025403880070152032c0228e8f02c61b942ce83cb2336195c6ea40cb85da141c372859d170a11f46ea4095803e004c3d380839b4a216436440718026007c056807f0f4e47043a3807101060a54364859d0ca60f2c8cd8b850c8e3292041cde3194e2e1c5f280f919d901c63a3801f00fe4704038804505da141c372859d0a3e090c5f140718e8e007c0098167015a168c8e0805d032a14540d88071039e19dc338822302e2091c2dd407f819a007a031c4e902d6216a00fc0631afa018c00f8d471e3e07fc85f82af030a328200fc063003e09bc6d8800f00263b2404a807f05da032c04185a70519032e1498083051901fe03f8dd0812b46fc00940838eaa14246e6407f81060a4c1f6865300fd020e6578a51196216743844063803e004c03180831ae234d478f81ff001e0b9c6b08d851b0612343448c848107007c0318013217e0abc06a800f05ce099407786a10e91018e0318d7100c6007c0328d571ace004c0078ec9000e0c046c24063803e004c2b6806301060bb46da85090eaa44cc64a4083801e01140778ec9010636d464a8db90b3a18e2041d07323361b1a031c01f0ada019400780130cc63b2404a80cb0106050403180dd8b3a368a041c04505da020c6d340cb80ca004c0078ec901ba0bb46d1859d0195037603280450c9e03bc246919b0696117c01782fc812b004c0078ec9012a010c1e5859d0566089c3088ca4812b004c0078ec9012a015c17680cb0b3a3294149815e8197111c0d68755051a0a4c6548115194d02560078ec9008a03bc8cd83c50f2e358c55e854522f2117c0178cec8113168c2f9802f0d0e03d41024063891e0f14341834b0efa1e5c4af845d097210cc2908ae715c613e2021c48f078a0d2c3be8344803f007c6be8089003e018c78f81ff217e0abc02181eb1b9d022600f8d4680c7007c0318d7c80ff1fec2bc4063803e09bc6e680498b3a10fa01ac7a117bd00c603f81f6803f004c00f8031006a1a646b88043009209946b38d851b06060c20d83b116e2429c6bf404980921d1c78f81ff0b8e2f340a981de80931d1c3f48202808709944fe8f1f217e004c2f990270d0e03fc00686990086030c065828502da02242e784cd22be0eba01ac01f1a6900c600f80311ae236042ce80351b060f1422387710f2e01246b384651d32290c2a383e7199e2dc403187c3012a2f32024c3eb1bee1d1c5e682430b5a3c2c80240359b021674009802f08be03746b380e10cd2037c081876d02422dc402480351afe259c66741218db637ec1d987c9073e19f466741038a8e0e0c5b883b1009235fa070c02f08be15146c240dd84ee004a018c2131a65007e01880dd01c2007a07fc6990205038678f81ff217e0abc00980451a7a0bb414787530e961dc470c80e1086a36da070c5a31f2e17cc2be86871b2e16cc2808714803f004c06e8045006234f46da82ed0b3a1fe40d68db7069a365c3a38bd9003e325206ec0130b4601740708265217e3c7c4fe86990086113c0618419050a05ac0bd817109d2022419b83cd01ba100c10382d481c300c40098db50b3a2bc457a81410cc603846cb83c5006e03f622f84650f3903866da8d3d0e8e2f641a38c9481bf15f406f836505f100d622a80e100ba00d40d880fd002203fc0b840e185ea05ac2b986ee8113168c2f290a70cde16ec04485b880c7115430a862e8063004c018806301c21a6400980451e3e42fc0818f1f03fe42fc15782ed051e1d2c70c82dd03c1040e2d185f30afa1a1c28085b30b76179426640e180c6004c34c8063024200c206fc57d0d0e0be4070813680c7004c03185f502ce19a401880df008a14746d1814b19d60b044d68103137a40cc108863103fe375434783b1026e377414a84651d3904de2d1857d130a421a081cda30ff22e14188876102fe15f2070c68f0afa0c5409b40df8026018c2fa81670062037c02481550205012622a86690bea168c10b82190c0e26f40b5810901c2)) (q (ReplayFast.packedGroup 6 0x6c7578c0b0d06123c4af90f30816101c22e83b509f1040e1db8da0817b02540548117017a131408190af088d040e3b9802f08be367c2a38b80817b1314097844700aa11ec36c85f90b3e355431a8103017a2e2c03286bf02ba19f4678412f82be13143b98799005e117c8bf812f0d32369c2a38b88825f04bc6d14117812a02a409c80550ff61d4c39784c504ee111c2cf81170a9d04e61bc85f904ee04e451d8103898a1fdc3bf8055088e167c5c58de7020604dc6ed413984ee01540be4137891a0ad47e24133876601941e2877d0dbe05cc4af839f0cfa33aa081c4971bf61fec3e7872f0265031e20683a08153025401280a91682312c6228295018e30bc1bc84f51746006c7578c0b091e1cec0818c468153025405480550ff61d4c09b813882771f546d44139898a1dcc6d28dcf170e0b8c2a340a980aa02543fd8753015204de14a817b1c2904c65f38be305ce2fa2054c095004a02a41bc801b1d5e13143bf8dcf170e33b42478f6f0206375a054c37900aa1fec3a28b8717ca057c0b780a90d4a37746f28dd707ce4652063c3b3052a04ec16484651336106c88382010ee61dbc24287550f7238540988f74804b01140128c25012a04dc01289e90efe1dcc0638b710272359c2f881730a8e117c01782ab01a219846c38d8105e6229c81341399afa1f1c6b340c780ae0de40b18d7d018e04e42f890271b01058e7cb8d810f4a0a620adcd6d1b12128c6c84137804a30940128095026e2dc44f4877302a7360c6be82c91acd04de012809500ae27a450487990e8a04dc3308d7d1b0e031c8c283bd1422333a09bc3791d92360c09b8d7c8273015c71787d902b504de02987bb1b0903862fd903e81530edc09b4025808a00943fc84491c1e0bb441c828c804b02a404a804501c200940228a090ea6134c40587730efe04e40b68dd282730df402282ed029601941468291027202f467883831f8a117c0a98de6804b025402280a901c2282417685050ea6134c3b98095025e058c0128b8082c70254022814b051a0a4401285a50be62d5c35b857d0d0e1bca097cb85004b009401740e181c2282409790af0d0104be50482ed0a0a1d4c269880b0f321dfc1468293194a04bc09c8da906f217e458d8b1f02c628ec6f3412f941205b45c540e18a0a03846cf8f971b99038650482ed0a0a17e43a984d30f321dfc1468293194a3e5c5718b7715ce058c34c8da681530254022817f0a0a103c6ee8dcf008a103c02984490e2e28243a984d30f321dfc0a5806519da02a40708de481530114176806502962e1c67684a31bc602a42a6812f17c905fe04a8045081e36940bf8a09081e20541e2417f94121d4c20782ed051a0a4c0bf85a51b9e2d3c1bc84d30f321dfc5898b0f02c639346f1417f881e141465c417d9aaa00aa0bdc4f7045a00aa0b9c40d132505be2cf827c82673e441db82011f8a04ca0b6c59f078904ce1db85870af61afc099416380a60cfc7f48fc522fe136426e8409076a11c20afc4c50fb6056e206859d04b6172a0a9d16d0a9902f65c583b31b51025605e8d35017a025441e8c18812b02f404a8d50817b02f40a980951af6167c2598c2282af01946b24153817a02540a98c4305de167c1918bf68073137c1788038807b00f41f04153812a02f47f984b282a3167c40b41478fbe019464740d581aa36fa05ec0bd184a20ac05e80951b0d03fe0568b70817b051c0a9859f01fe051c0a980bd02ae13ec0a84157909e2e8a05ec2ef017a311c5a082010c662fe20a9c147012a313a0a3c095107a01541678caa81c30bc426f911f01c20a3a09bc201019503862d7815681970134065409581c2025469a412f8bca1a842d18fa11f2a042411486a281c3038404a8d7081c31e9c0704099a212026207cc3e90ac1038604a8d7d06f6025407c8c251d9201546c185a51b0a04bc6bf85e51f5a038434f8d6708ca1d0466785411f42197408980db06061a340ff83ad1d0e16ea097c055015a2dc472c856a81c33df40708c8481f30254612883b012b025407c8d3c812308640488606825b117c22b87691cc103e604a80f9187103f600d83c881f303f407c809500aa09dc6cb854300aa118c82d40fd812a03f2081c01b00b63e941ff83d107a63acc1ca40fd80aa1bac6db40f98206025407c866315e22bd46d9812d1b2e03f409781371b6e054c01b872f0ea6051c2a741538d0e00bc2f981410afa1c2c17c8985062a154c30d8401232504de14a85ab0fda3d9c34c8db8825f2bd4578805508c636d412d903b025e1492096cdb300aa0de400d8ec907fe36e41ca845f025a3e5c6db82950cae19042b58ce107ea2de477c8808825b006c1ff839508be36cc231871f0baa36da07cc0f9020702546d840f9812a03e45ec81030486198c5788af51b2e00bc22f814703c604b489a412f85da00da081c12f02062f6a097c05504860622096c2ed086d03e604a80f917b23e5c231857e81f302545ec824300aa1b2c6db40e585da0fd2065c0cf0f2902a6121872f0e8a1d4c0ef8237051e07fc09640958196039460c8c450f4e02f41bd8095015203e41738c4d18962d04623865708fa302c176880c81f3025405480bd0e36056c07c40e5819604d409b8d37019604dc05487a70966351c02a8d4d01ca35246a781d30fd604ba09bc1370f4e04d402a86eb1b49) (ReplayFast.packedGroup 6 0x8a62598c38844f18b411d4225827e41e424d863c82af055c6b942178672456a035c015042e01aa111c291102d087e028817a84330a84408406b83a240740354217843e0a7a109c2df03d900f600c80a304a602ec1ff8fa50b4600f2108cc4105ce30fa103cd6700ca35f2102c1890089077e60982e71821072e08485e90855061e0c38b8c82b700640ad41879bd2077c65640679e7a061c03381ca8407035c21142018e2604fc1b3839483d73f7409341e380ae01445d541e180ae01445e240c3836e030a0efcdbd07e236aa059c469016628aa0edd0c921960e520eac05117b106160e8810e809f0614027406b8212074403541cd985a30f440e8b3e83931b4c1b9418985da06220e1c18b0aa505ee2cf817a82d3167c0b4412d9afa04b46b8402980aa00a20d8cceb05ce33ba0d6c3b70a6d06962cf883283470fec23a8394832b17cc2d183088317011c288418980ae19120c2c6fb1c3d060e0288bd6830317f43da417f812a00aa0bec6a703a105ee224846f05de0ac20b0c1610b22036a0b9c055181505be0258e5a82db01540288b9682c701540288b9e82b707540f7415399ce37442f18dce829f400c3b6414d8b4a1a8433681d10b7504e66228465185d04de0288bde826716746ea412f9afa04b601c8d84824319fc7ae8fb5022503ce32a858481bf3e0433f84170225031e62d82ef185102f67da847301f1018e1b18062809303bc02440a98b463aaa04ac05521d9024602e8fe28027004c00b40818bce174c87e40539e522e3200dc59d1709005e00b8d350036005c60c401b802e006c040404d892a068c7e9401b802e351c04a80170036084c34c82131a9e13143bf87f7026d006e00b8d49012a005c00d8d371a8e210c1d887010705006e00d8095002e1e242cf8d508037005c6a38095002e084c026801b06f2014c02a8038809b005c0268081907a3542026c379012a005c1098f971a8e2f240268c7b1a9a084c39a805385ce353a01bc2970d2d007e2ce8be2802f014c612808100a6005c4078036802f014c0408017003e311201bd18b17f1007e0a08663003e2fe2012c02f1895007e14984670af22a1c5418036802f014c6128053002e1be4022401780a6311404a801f00a602040548045002e052c01285a5181615f401786870d6e0be44c283150d1603cc2df4025829602440128c0a8123312c0488c468153020402980450e362572048c2950b6e2892040c053002e30ba029c0531afa020400f8053012a005c02a87fb00061dfc3cc87731ace02a404888510789024634c8091005e117c8bf826b070502a600187730b42086430390a70bca058406d81db06760eb416b83490452037a048c0911b1e1e146c64091944a17846ca408180a6005c6b380551aae416a03dc2b70b29014e00b801f012a014c03d80550ff615e41498ca10ff615e4149872f0ea616a400187730122329c0408ca300560ec42cf838302aa32aa048c7fb0af20a4c001877f0fea32a409b85e11945020610c864d01b501ee02a82cf1921014e04a80550ff615e4149815f194900d6247848d19dd00964de8090802f00946128025003e20ec2d084b300aa025400b8379006a35f401cc003022d00d64288e4d1b0900960128c45006a009400f807b002e0de404a8039188e014c5d18ef91f4a0ffc0a68c0a80a70de4121884f189e3e5c7648c4b189a0a5424685ab03c61e64394917f025a117201cc37900723be4097403998922e8c1a38bf8806b009400f803500f6005c1bc8039008a311c1ff839508be141c176880f1f2e3b246258c4d052a19041fa40399042011201ac025188a009400f807b06f202540228c4717462fe41498039189e3b240418c4d189645e483081148053015c3c64025803e02540148025006a328402a86e0806b0de40408141002e0ffc1ca845f00aa25cc1678abc804b00a404a801f1f4a009402283ad0ff61d8c3978753006a373401585a9215e3e5c6e74035804a11ec37b80030f321fec3a9872f002e0ffc1ca845f008a3e941d687630c1232942d480a88053025400f802900aa00d43fd872f0ea616a41bc80170006045c1678052805300a46e6814f17bd00a602a802881530de408b8053994e28ec65440298006005c01581171aaa16641bc8e4d079500960298044803f00946128029012a009400f8b71017a359c05480550d3220fa054cd7d0766361424680a909e6117c017885081530e5c25683c5085e02a421e40bd812a00940148b711ace35f46c1815300ca119420d876d02423612054c77d0fe604da00fc029004a02545b8801f1ace02a41e2877d018d02a60998d7c803f02543c883b3015202f400f40c782e6056a05ec397005e439c22f84fc81530e5c87389930eea382c0a94029817a0de401280a9005228ec0638dea8153025401280a916e235f46c2848d00aa1314374877f0fee04dc6bf40a99afa36040548d84822f1dfc3c340bd804a025405e88510f11031e02a88191b0102f61bc8ec91b0636146be80550f7502a624680c6804b02f40548095004a2d046228c2f00ee0ecc09c845f005e203c08b413987661f241c1910518161db4241848d0db60a6c626411794161ed2012c0a906f202f401280951682311408b8c4f109e2e8c00d8eaf025f1354605411795062a1c1bc81410cc63e5c624871b09a200ac3be879721da)))) (q (q (q (ReplayFast.packedGroup 6 0x4c00f801b0b320a4c7cb80e5076e25cc674402786f23b24009801f0b32009c1498f9701ca03a601a80e881cb007c6708d711b6e36e440d8db2804f118c0bb83ca803f006c072811f004e011402b801f076603d465380e1194103d6832803788ce46ba00fc11f020a009c022801f006d039608f8105004e011400f80e5006f36946cf8c91185e00dc6b340e5804e039408f81050026006c0228143192a2fe465380f5194103960728013052a09442cc81f903da051619081c48287011402b81ff041e04bc7fb8133188a0d5c6258c4722023132099c4c50ee604cc6e587c11bad04ce1dc852f213a119c6e7412f9b62390c6d9411f81ca004c14a82510d6e007c2cc815b0d260a8406c81b50b7611340c580750c4104160728013052a167c00f801b22c642fc78f80f903fe083c0828d97192a36ec6dc8db30d1e448c6db85f305421332082c0e5217e0abc013804500ae007c08283191acd041600d80e500263c7c10790bf22c60a5412886b7004e011402b85c3020a2a6454e861d194632a40a18165194d041600d83b30b3241943b0846d07ce16fc189868f102903e68208d5281cb007c06e80e500ca4002072c0271aae004c07282af019e1fe407c820f053207b207cc133003e03746aa801b2002055429740e58026042c00990b71aaa166407c80e506ca053a07cc013004e006c010824b03a243d4130810481cb004c00d8021016e047a01cc2130795007e01c826d01f2007c1ff8379004e011464a8ca1028a3b24009827d195100e607c801f06f2009c009801d1d9209240228039052a3e5c12881f305221fe409f812f1b6e36e46b88db308d21904072412f804e01140c4812e827f06246be4039804e004c07c83791d92007400f87f90796118c01c900081f3004c00f80270b3200741248d550d6e0a5425b826f06c607fc0cb85dd0ff23fcc09f8256803f09b41fb83fb01f2355400f8193835e004a00fc26d07f60fdc07c83ff07ce006c1c38389078200bc089849f0026136c1d581d703262044120801f06ea1c6a0c9c1e5032503e605e80f9071214fa136c26d1aaa004c1bc827684db0de4136801304ef00740f5426d8026009c1bc801b0b32007425f8ffb0ff2007c1d6859d2002092476483cb0072118c26d81cf03fe082c065842b0c2a3122109c03908c507ae14a902704a2156a0dac59900260a5412885be823f047c0938fdd05b6084a0c9c599218e07cc1248fd5054e053e347908682531a3c153411d8d320c32082c26708220d741a081ea819f0ae413b402780260aac077811d029e033c12981d1057a06cc08f81290c2a07ec0ff8026819f0aac00d8021019e041410481ef032a1c42082c0ef02120af40d98fde819f033c077801b004216641b280630d1e0bd42dd85bf089a04120a7c0cf055603bc00d80210b321adc79d81d102d60424031868f0b7616fc2f38105820a007400c8402820b03bc00881f306f20c7c0828402823b033c15580ef003600846aa86b71e760744084811d002209240f9837b06f2095c15083df0c6a42bc21d83b9102a1194455411d9aaa1adc1558f3b0212074400d8599003a18d408e8315063607b42dd85bf0e4607fc2ee83e704ae0ee40a790c4823b355415586b703a23cec084811d019e03bc2cc817102f206d40c9842b0a1a13b20c9c0cf01de355415586b703a23cec084811d02e206d400c8179003a16642f390a30b7e1a54276411d803200742cc8f3d032216ec40385be820b01244324089820a0fdc04440cf80b6012c00680050b32092415881ff0412033c15782c1057a0a143f2857503e6449414882a106420c7c18a85bb0bba42142f3811d03260fec05e82478a5204b20c9c3e70036008402390e90036064c6d987610a5235aa0c9c13f1b72112429487b91aee320c5ff8d64827f006c1db8003048d047602d811d02ea14340c98402819f0ac4104800504920aac0778599019e047c0d981d10fca07cc19085bf0b7609b484240cf8562016c00282ab01de006c0108599027e0d9c264812703660e4a013c01b003e1c6c06780270db60ba2158c005096d0aae1058f9e85470b6c16f81f082b700647a387dd02b50a6e3598ef685330a4429442958d6e1f9479d852703f504f64c59115027a3b42149c3330bea0582142c2eb04ef0af40e8401b8352006a13ac28120b906a628b8012803709d48dc801300362e242cc8b8102c22e0c0d4863b16f2401c5c380ff023609dc5a0427f8d6e007426d80bd04160fec34681d10b7d046e6a98f03217e099420f80c902361d1a13bc27703fe1b8c5bb81af075a3f443e687b9022a2d2a13bc4db0dc62dda0d4c277168201540d441618666083c2f980db21be05820d4cb8103522ddc13ec01d007109de00d8b81217e3c7c157820f170606a45bb8f97170e2dc41988b4a83532e0c2cd84bb02ee06a45c342758026145c8dc8699003509ce67483b118c6119c3c9426f803a3d1c0e8904f10220a843f24219803a3d1c12f821884d700740d181af1f6a0f0408985351e95086613181d10432042212dc20f1bc20de481380f701b6437c306859084af167c6ed41438c820ec402b84e30dd21d6c3b087730fa212242498431028616047e8846b04e61f9c21c425580a21fec0b442478fa2161201dc5a10075090e02a8c44846f015461c42318afe2e9a116ca311761) (ReplayFast.packedGroup 6 0x22421783c50f72009461a8c33022a2fd2012c0251d1501ae34c808300d6168400b82930a2e039407480e1026230d2074c003010601ac59e80250301039600180e5167a1e7c5a240e5800603842564089800630846148b3b004a2072041c00300d6005c01885170b460a4c1bc8ec9010630ac61482c71675020e018801700d6145c0018f971896005c1bc8ec9007a168c14980890006005c01e8231000612340ee819d166d01ae00180170062145c2d182930b8630ec6118c3d01060de47cb8211189606745fb40318b46005c0358c3b006239341bc82710a2e020e6168025004d00c60358017187600c4616803d023e2e82018c0031882005c1be80250062009c13890071846312c62982a90c4a0dda018c01701d23a8c018829101ca312a035c12d01063114035813107660ec45a380e918b104c600180250f6901ae01280be8063005c2f9868700d60834751835f068609d401840bf80061512012c45f08ca0092041cc45010630d40018017007a02262bf8ba88107005c0418271041e401c0518c4b0dea058c39a8bf4810730bc00b801d007a04c4625826f0be602243438f4705ee02fc30d829117462fe46128083008904c62468c47000610bc3f99022825b168c00b8e4d04e2145c1bc8c2f00060de41ef84270bfa22a411f8b41103a117c09c8024823f014400d410580061092081c0030cf103de00183c481d3069c00b40e580060722070c3b3076e30ca06ec2b306d90276159870280db083409e902e80c3099c2f6859280570edc25a4029800640da013c0030399008e0019170803f00a4015401b8056000e00f801b004216640118013004e1b5c3d380031aae35f46c18293023609ec34887331909000e01180270f4e004c00d80210b3201b404e82930236000c6228ca1048604ca001c599004e008c009809d0526006c010811b00da04d4030859d0f4e0dec00f81551d1a3a2c3f58003036233a4676811518c5000e0a58003008a00e404a409d8b3a008c01387a70dae007c00d90010796466c6ee8ca505661244400406d80c2008c01387a700261b5c00f859901ba33646d38d9f1b4a0a4c2488da103563242030c023004e1e9c009801b0042136c0c9830f03fe0eb4036809d00c240046e78dcb02363f4412181d30f9d0276036802303260eb400984db03fe0c3c01387a7003e006c010919b19d233b408d8fd1181613143e840618046004c0368193075a136c0ff80270f4e006c159849100c20684653406d8046064c1d6801309b607fc187859d004e1b5c331837b003600841e5811b189a00f4065813080c3008c0c983ad0026136c0ff830f00360acc24888010f7a328a013c02306f616640098575003635544288103215e009c10d85f704d618d407c81350296011401c80950c8e0c142a48667195500e602d8e94804f42bc6aa801306f616643928815004e18d407c81350f82012c74a8094804f064c1d68d550026006c26d80bb024207fc105875d07f6032c087880f0cd20742011c023008a009c7f9810301ee394c857402780da038401180130b32009c14980390ff2018201cc0e10026008c00e87f9025a008c0368204804f008c80080270ff200e2036c0e10026008c14887f900da007402686a100724002036c02300261fe407480e1008a007c2cc80270526401c0e9847b0ea6382c350874904ca01b40728d7d19ce02746e840e581c2006c0aa838307660392036ccd9185e359c6d3806d1b3d03a6009800906f2009c07482910d420132074c02306f21fe4009827100c10386011804500263b24004837904e2009c3af8057009a0a44030c01f0046011400d8189027e333c6b8843d0d7d01360f881f304a21f92013c0230ff203a2011c02700260134030802308c608dc1198235045e075485f826504a644847128281144d0186009801f02e601441198235045e466c85f8f1f04ca2eec79d82d304a605ac5134023809a009c0708105009a004c013801b0042167402a8051046608d4117806106f2008a030c6630026007c76481310796313489090bf200e14f2011c00904e20f7c44e88a111360cd401182f500c10416331801300360eb41d9859d00a2041407a8271027504161bc8fa5026103860268027003603841db8105092a08d42534105802616646ab82931afd038624a86230026009c00f80a70ef6383c1198235045e3f4c6ab8f150d22094c13284ab1451013600980271fe6214408180f701c208d402640f78026006c1d683b3076e18d412b820f01ed038610d80e10c6a02ec028875c81c33554857895f0eea382c00d859913360e0440a83e7147600243af8f4703a205640e540278036009c00980e10c6a3fcc1d981030d7e42ba081c01f23490386013801b0b3203a414980e11b2e36c43d58db281c31664149801b01c203d61d9810281c3007c07a80e119b103d635f815d092a1a646e840e1803e339c070800319da1dcc3b340e9803e006c23180dd20020ecc35f919a804f007c009801d004e3fcc8578497000637ec3cc87ad2349009e0098379003e006c2cc8ec9004e40046e88db119ce0a4c24a86e91b95009e1bc8ec90026007400f8599004e117c0178e61075a00e414980e919c235c46db8db91b660acc248829a81d30de4764801f006a057201cc013003a00e2013c3791d92007c01380e908c5009e01383791d92)) (q (ReplayFast.packedGroup 6 0x312c3d3882280ef0dec0258011012a00f403b4075837a127c15e8124804f0054014801700ea09041298ba100a2009a03ac003044607ca013c0030c050056001801700ea006400a8c57011a1b746134015803e005c00e8075002a009c62e8c03237630da013c0170032009c0018bf301421b72013c017003a30bc001847f002b005c03a8019003a00a400a8c3b185a2e845fb8c231886119c0138003002e3f0485b8259055e3bea03ac0251896007c3d380308053005c03a8028811b01445d24029872e007c0188c45002e00a400f8017004a312c7a3808d016617c400a8097012a30bc890815b0d2217f4032829117f20afc05784670eee09cc05282250a9502ce107821d057e07ea04bc017012e3092046c08d0035025e0bd8c4e811b012c00a8017016607fc104820f012a00f4890825300ae0a4460b8c2f018e0f9c04b80eb0ae23abc04640c7800629b462340b3802e028c04a4015804a312c00b8015041a40bc14f80a3048204f414281f704b203a2057c003102e3172043c01d024e048c0d982a304020132012c025002e021c014c03f0051021e00b8517004a000c1e28771085e1fcc7148c2f188a005c521903f075a17f41d9909b041e2ce431f89ad0bbe2d1a042c00320b5018600b820f00c1009600b802500eb00640394025800601d401d8025002e17e428b801f0492073c04283eb1bee02cc38e806100de44840f9804d012a09040438f1903f9021e00b85f9003e092403081ff067602ba037c06f010e1702030c06103f502ce09890b50a66155c8744085802e09240e78517010a0aec15f80610fca0744026908d0642170409884430a71021604281fd0686099a057c00303fa0abc6238001189902760dd81748113005c26d8209041606bc2288119077e065c0e8856f015e099c1fd810d0e91020e05b822080eb005c01e8073800605fa012c0170036009401fc03d0129009600185a306f6005c726801f0bf200fc28b83c5004a01cc2438089186a06745fa4073800617e45a18c3107de2072012cc51004a30ca035c20b0b461f940e886a280c3005c0fc833b04ce092c388403f802e083c85b8fc10f5e0cec030403b800608a200fc03b1872000c0398c4b00ea005c00f820f03fe145c2d0806b014a00fc59b8b4306e22ce201fc0a5007e2ff46288c0f01660a5c614403f800600fa035c00300ea005c00f820f03fe145c2d0806b18b22d1c01fc3b7007d01ae0018073002e312c28b806b166e1a043cb9179168501ae001806b00e6312c00f81ff035a005c890801f041e031a035c00300e601ac00b801f041e312c0ff85170b420a44043908d0bba02745a28bfd07e230cc614803d012a020a04ec0030caa160a039c017003e083c0ff803b0a2e01cc14881e905420a543f2875f013a023606c8b4517fa31646288c29011a303a06cc0d918aa2d1c600802b1825036606c8b4317f6309c06e8c0c81b3000c246917101b22cec59e8b3905663ccc08b40d998160edc300802b17e5027661d8b3f17ee308c6048c41011b04ac248809c80e7005c00f820f03fe00ec0358517224203cc046801d04de204435b8241018e0444090813301b201cc611413398ae2e9410f8c2682432d245a38b3b037e2c92088c16d180a05ec60a40d9800600ac2bf8b94818f000c118408d802e007c079820f0076145c063808d168a30cc5fe8c5902223142063cc3b17ee30b42338026811b000c00b8517003e083c03a80f303fe168404685fd018e2d0c01fc39d080a3c5c01f40c78006005c00f820f0a2e17f406384ad01b103ce10585a10e4a05f400481f281b3000c2098c12818f000c03a801f0b42005c14a86b703fa29b412883e70625023600b8517224201d400f81ff167a2fd4618802b180e029461a848d02c61ba203ac017003e082c2d082630fca0744046824f1022031c34985bf0b76179c03a818b0a25031e0018017003e082c13181d1011a083c28b803b10220f7c127825900d6312c21d8231018e30ec6118b3f17ee30b42348297146d031e00184251c16031c376816318421b0461b40c797ea28945fd408d802e007c105826303a216840a287e48107125c32287b3018e0edc2c2401f802e136c0fd8003002e03cc051806b0b4207e412f8121000a001c184808306c6094406c81ed09ca4234892808d0bce007c85181788107005c14a82fb0106066479885550a623502090d0b905d60422079c26303f1020e001801e80e7310c10f8ba0807f000c079403b802e00fc26d81ff04d606bc1d6803b0b42406403585f702420fec6238e8901ca30743d98fc6807f005c01d85a1203201ac28b803f010601ca08ac0031d6d00fe00b803b0b4240640358517007e01ce0fe868500e643f201fc0170076145c2d08115007e02042de403f8262174c01f4131a0fa0e9a096c20b224e07b208ac259048203a604a80db8006089a01dc20f0dea3eb47e080db014600ec13190df03a103862fb812107f605f408740bd803a0dec05e83fb03d5020e05182532242168480c851704c61f943ee9125211a0fe484590fc80d731142d080170526145c2e1806b06f61e9c36b8c4b010606bc01e84db04fe0eb40ff809501ca1ecc0708c2b1fa230a2072c0030721038636d87b301c22d1c60090ad03bd03867e88b4517fa191c6074083800601ac3d38c4b002e1b5c2d082930a2e) (ReplayFast.packedGroup 6 0x1a4031801a80d300246b84061801a004c81780610036004c01c80e700c7212c09b81830b3604ca030c013205e00e407385a3001201842de8d71039e354c03940618012039c1f380271aea359420a8114801b004c023803901ce168c2fa80b304a21a3c17a800c808f092c10487108073016c12980190146448481780fd225a431c104816b00720a9c1ad818d0eb201ac0249085217e1a6416140398146082400c8253225a04fa019c37b037202ac1d383ab08a62012004c0090017039c3d380ad00261b5c01980270016001c0778249096e0094105804704a64484153831f06b61d64711806b01f20702013c0130dae1e9c1bd80e70b4600e4034820f052642dc03087af00ba38942c983c7080616d4031812d004d01a600980ad01ce168c098806906ca094434785bb0b9e4212034c0e700261b5c1bd8039015a432c098844300260dec02390a307ca038c874829508960262019c0130dae0dec72587a70b460b64019812d0b7e39443478f3d0ce619c40138175039e02dc0e5403380260dec72587a705b21b5c2d182410496094406780691fce0a4c85b80611f82092415787af00ba096484d8033037203040cc82e5051e1d3c6fb80dc819f03bc03340838006048c62f4069815a1e9c073810700d20a5c6e78dd71b4a033c5c3406981ce02b408387a700d2020c6d24107992232845a58ca3019f05540ac40838dae039c0348d9f1b4e000c6d04069802609441bd8e4b0f4e0b64073843b0dae02b409a803700ce00940c0855d0ac63b2c8b480830a7a265451c80691215020e009837b03f6079c3f28e750d4201d2033c01304a202b406781fb0416020a004c0e70026002412980a91b2e36c464a8db705c6075414b81a916f2159467080cf216e04ba004c013205e041c00480e70b460f9c2a985bf1ca2365c5ec8db108760b8c033400981ce041c6cb81d50011041e07380fd1b2e04a46d840a98026168c2f98333005e094c073818b032a02a47a381d1042e13a434e86a10b9a158c23c40bd9f82096406d40b38ae607ec34e87e48013039c2d18013028202cc00485f5061207cc86382a70d1e00360bb867a8013004c07381410166168c05e8161020e0034004800f03e6431c79d82a70d1e0482083c5a300260584813811d000a001c79d812d020e048607385a302ee16fc2dd813d02f21a7c023844d02120644089411d8026039c0a081f3218e07bc14882a706b601ac2e886bd03f902f60738013028240bc090912d0026039c2d18005000e04740bb80bd0b7d0486090811512f6146c6de40b385ca0bd417b87e5016607b209ec35f0b4616fc09e85ba8283070c017412987ce004c00c80a32242431c896820902d604a409fc15b075e04f635090848253019402d897b054e42440c683ba823b44b419980050ce6041e338873881fb004c2a985a3003244842df90c70251039e0438012817b13ac2b4409583ae06e2043c3790b463b240838307010e136c13f820b0299021e04a845f020e145c1bc8ec91f2e096c00e84f101ce047407e803f007a1a840268291017a04f429482af027a36e40a086ab02ce04fc230808719c5059e0a08ce50916021a09ecd771af204fc6ba40bd86f23b2408380951f2e13c407e803d003a039c350804d1d0200fc00f811d08be145c12d80bd055e07f409e80ef010d04f628b801d0d5a12dc33281ff02ea135c314813d02ce0edc6e540fd8a2e00741bc8e251d1e099404f874907fe433c06140bd86f23b2400e803f0d4201341488246812b041c28b83791d92096c00e83951cc203f41fb817f01de3a3c35b80bd012a01341f1829120ea0abc123417f820e136c28b801d072a0fdc07e807903fe0de4764817f04ca030c3a4417f803a39841d680fd0a2e0de47648f9704b6007c0b3c18702fd05360a686a10ba21d22083c4bf00e6041c1cb81670a2e17cc25f801d1c4a1bd425b818f072a13c404f418fa10a433c061806a82ff2e1c5b88b8102fe2d5a09ecb89027a2e020c4c2b3024905fe0bf884b003505fe091849105663c6c5a64107897e00740bf819309b60f041df845104160824083806b02d60d6c05b81db02e9061e08286d9218606065f28be117ce2f345dd812317bd02de1ad833d016d030e02e8261018505fe25f817d83aa006a0bbc5bf0b761134851413b892a04ea0b9cce9076e2d5a0b6c66902b502ce14880b30519041e72e810682cb1b3c0574003800606720aec003030d01c6001807082b3000c40e40438006010a0a7c0030a0d052e00182868287000c3da40018006000209fc0030bdd04f600183008277000c2af4139800614da099c003095904ae001834e824f000c71a41258006140a091c0030acd04860018e988233000c1bb411780064012088c0030ea1043600183ea81e7000c11e40eb800608ea06ec003047103667d7859281a7000c3a140d1800611fa063c0030c1d02ce0018830815f000c22340a580060fc2050c7f90035025e02a801a811b003c00680d109da063c0b8407b8256389a03bc4650063000c25e4027841e42dc03d8fc0804b43a47f580e2802b00540148c23002a00a400f8031004e310a00ac015002e01dc01240758e3a43f4214855701a643a202fc017096e0dec0d7803d04de068c2c583c11fea0d6c385811303b6022c04e805f002201d4078408b86aa0a0c0454025804a))) (q (q (ReplayFast.packedGroup 6 0xe40098517000e002c0128563001a000415087e504c2098c03a4007800e003c0c983bf0026003428b80390006040402384bf00f200a2003c013001e000c0808007073203c40438068800f004c0078001001a082c003805f054d0006009800d04b2001c0f98241002a1f941309121000200fc06d4001800201940b180da802b004c003825103e5002e0098007005a07cc120801503fa00ac12c800a802b004c00381f3003e17c400a800f001a082428b80390ae60c94240861b221618dc874402d803e004c006820904160a84277402b80e6013200fc00f0dae00ac00a801f000201946d281a51b5100ae01e801580260054007c02b007236cc0078003006a00b2007c02b0082000c080802d0002004c003801f0086048c6e48f47193e003c25f826f03aa01dc323806d16fd010e0168041001e00ac0218013097e047c5ee4043a32e00ac6dc4041801e00ac00080650082366400080650056004c00f8003000e07d40a888251b3a0a44066866900990106009800f097e004c015801f000e087c5ec400f80260104157800e8083004c00681fd04c61f9410580070b4201340e88144801f003c0168219029209ba016c02b01620002007c00f204e00b402085f6805b00340ff85170056007c001800f000e0b9c021802d00d6013414880b516f1010e015801f00020194001814716ea01ec06a402d992a00ae01680130a2e010c000806500a607fc5bb800100ca000c0158c9080a700340094043807200040328da08083000c080800901e100f625880008073001c1248012803f007c103402d8006010c000401f800200b401c401583260efc26d82090416000c080801f002900e66b88c85000604040788193075a004c26d81ff01ce03fc05d8f15103d005600a800f05ce00e2016c0430005003600384b680030004009803d1af900060008013000e000c01680411ae6370415983610256370c0068d1c808300b46cf81a90026001c124800301ee1df46e884950046014a016cd7d1b3e003c7648dd30026001c0bd80130a2e001c1248b81048604dc6508dcb02b205b401b40019afa00b4020919700010106000801309b6082c00f820903260efc0018101002a00e6034801280030104000801f8026000c08080f103260efc1e0801f000e068c135826f022612fc1ad870b03b60272000c0010026001c85540018b12004c26d81ff0002064c1d680390006039436d90ad196100e600984db03fe064c1d68139007232ca000c013000e09240018b73171a2e445c782b3000100e600984db03fe064c1d685890006374401c8b7303122e3a01cc039000500f601e8055017604da031c1e503f612bc0fc4055908e374a01ec003006b04040314003800603bc0504003800633640328ce6803f064c1df83c1000e39740454003803e000c25f80128053001c25b820b01e200f401a40038052004c00f800319c200f600384b70b16082c10480150346037c02f40158cfe003c764801507f6037c08986a9011100560078ec9021e09442774003802600a4003824901e2021c67080ad096e162c0ff820b00f200d400a805f00ce00f46348cfd19f633dc0018cf4806b021c04a80c307f60612014c013199e00a4311801f00aa020403f801519d6339c01a836881030154137803c80ff007c03184bf072e01de1af835b000e03c40ed80c30122035c101821501da027413a8ea280ab018c678402980c6007c02a826f00ee33f467c866902be00a203bcccf003e12fc12a8bba80e719a400a405580c633c4667803d82a24664631401f80c6004c02a8007007a00fc28b801f096e07fc03381d302d233c2035c069000e12dc105835b04c60a9c0fe807f03e6179c2da809e80d3001c0079027096e082c13580e080cf001c1248cd316aa2ee406583ad076e06bc6704055800e004c02a839700c6092428b8f1f217e09940ff82af00fe17742f3809f0b6a07cc14880670516333a033c74d0f6605cc2c28ce880c7039c0784055800e004c1248ce1008f099485f8517023602ec0644039a15a1b6c072400b80aa036a004c00d0012002c07385a3002600e41388e651c9a011c08f8be4808f011c6d3804703061cd4648404788ca02fc425808480130024006800b01ce168c00982711cca359c6b880771b05009e5e5807717a5003600680091af90036009800b01ce168c13883330526393401c85f3008e083c1cb8fc1001a092485b8005004e158c2f580d8804f069c0768063216e0abc19d8267085a0314161819f21be426c1d68067004e336a033c0a7092a023a031cdef1b5e2e440528cb2804f2d6463280a519e500360d3842700ba030485b800d0846155c29983dd1f5e426a006c5eb088a4502005c0e70b46003400780ef0026393401c800b00c6009c0ec8067040e01a46d3837f01063692034ccdb1b5e36b409d8daa80cf01946be8181021a37dc0338ea3205e083429e824103ee096408b406782ba0ec40a9406381ce00240ab400b801a039c005820680c3025c00a400d81ce004c01c800d004f02a40a0400d80c6004c013806104a20034023803901ce019c084806903f2079c0b7801a80d3090401c825904c203a2033c51704a2082c4fe8067096e00940028563033214ec87e40278026011c07385a302d6082c28b80632032009c0fc86730b72020487f4063802600e428b800d01ce) (ReplayFast.packedGroup 5 0x8c08c828900323432011c051007e0a240278019190d00867e082590042008c01f8bd517a62f3c5d68735004d008e5e38bc1008e2eaa010c05703c6299c0928bc6803f007c006801b00a2015c595401f8aee0abc29e862300aa007a007c011001e083c7e081ed04c2074200fcb29166a2cb4598830b164d00660a1803100dd003e00481a9023e2cbc5f08bdf00d62eba004d1210022028401580631c4a006400f803900b60024033800f0052024200fc0590cca07f401e831f012602e400f40118416028c10582ff06c60d740d4810b05d600140088fc10042008c004803305f6030401a402384160b440f682410ff202f2010c20b05fe042c00882d7213606a415c8f1f06ba12ac1ee86b08023082c17f810b05720d7400882590e91004608582b904160bfc16881ed04820bac002836306ba06a40108011007607e4012855d0ac63b2c87e80c100a6002417d801e8043042c15c820b05fe0b440f6824105d600141b1835d00a6002417d80350e9214ec05c81b9007604346fb80eb022e008c1708136802300445998b4d171a2e4c08b84671cee45fa008c3b300922fac5f8876b1765001e01d8003820a382c08f822d00820e0a000c01300d201840008019000d00060008241003608ac0258021000600ec12481f300220f7c07a87f91142002438581c68003000c01d802104920f7c07a8001008a052c6b340018002226c129806300ba0132034c0130a2e2dda001cd6700d2000c00c818300e600244168da880e701cc6b340699ace0014034804b000a00240bd8da880e7053c02240679e8e1f5a02ec05d06b606dc3858034805300a4296808c80b7006412990c7205e016c890800900ce0a9c0008315063e005404d82a5055a0932037c3b3007501b602882ef02a20d8436080f3058a09a41968245053901ae2338158808f011c85b403b802600ec0be40698256011201dcdb10036031c01d8db303522de411b800b192a1b9c6cb40678032028c890820b146500ee138802b007501962328f4880bf06a45b8405580a20212021c52903a60a443a2804303d9014e3fc80da8093059408b4047855e049200ec1030039010e12080ea80830ecc1d88b32807f0bb4088403d84ba098408440398502066a00ec379003a0042000c0011ce900d60008198805b00040b7402b80023eea014c0011cf5007e0008170802300040084015800205e2007c35d016d003602e8048801700043a340039cb600060018101001600040a48748800f060c00d40018006040400780390026145c003800b004a158c87e853b21161574006800104f2082c0788009002a419c037835302e900560018101001e)) (q (ReplayFast.packedGroup 4 0x1e00290b70352001c5c680d11699001e00290b7000e281c00c4007800a42dc004811f17d5000e0098001000a42dc00481a90006001c6e5803b01ca37ec006811f1ede006c5f78483092a07847768bbc801b047c59840078002004c0d48009000a42dc00180070bf200ec00683b1015e050c06986cf08be003c02f8a5d164e296c036802f16a1003e0728dfb023e128c5db400d807603dc006846701f61fea006c143017e0ecc5c94003800a00443188e25007642fc85b8009001a06a400290b70012000a006c5f104a21a4c240818b07aa17048898478800b0024157800f05220014150800d002a38942b940158076005400f8119023e2f3a00fc3b30232047c0998bd4802b046402f400d8022003c00282a1007a438c0168084800b00140078291055e00240d48055045a04645e88159165900160078291055e002400881a91f821bc401e84e5063e0a8400f800d000a08b408c8bb917a62f3c5d68fb113361bfc220803a800b003c0088fc1007a0a8413881a900120abc1488249000a096437884e5063e007c006853d1d920144010801509ae04640288289004615943148c86804733440938cd48043008401f82890046334466a806519ad008e2b2807d191900860108289197e15946354021841e010a006cfc104b20abc160800d0042) (ReplayFast.packedGroup 2 0x4c0ec8003003a0002001c001002e002c28c801a8003018400980010006004400281fd007a07ec0ff800700120ee4007803101ca01c422f87b307ce0b8c0068586801f00240038011000a07f401e81fb03fe0ee4072815900e21ecc22f83e71942161c01b800d8c7e1b12004c1a9170206a401884671695))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29365 : (runProg 6 (evenMask 217) (s29365,get4 s29365 0) p29365).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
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
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [15] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h37 h50 h51 h57 h67 h74 h83 h85 h89 h101 h105 h114 h115 h118 h127
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s29365 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3863,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1005,Z5259,Z1005,Z1005⟩,⟨(R u118 Z1970 118),(R Z7051 u74 74),(R u118 Z1970 118),(R u118 Z1970 118)⟩,Z2965⟩,⟨⟨Z283,Z4200,Z283,Z283⟩,⟨(R u96 Z1241 96),Z6133,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2188 u74 74),(R (R Z7238 u74 74) u89 89),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3181⟩,⟨⟨Z512,Z4800,Z512,Z512⟩,⟨Z1519,(R (R (R Z6603 u37 37) u101 101) u105 105),Z1519,Z1519⟩,⟨(R u48 Z2360 48),(R (R Z7403 u37 37) u101 101),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3422⟩,⟨⟨Z677,Z5071,Z677,Z677⟩,⟨(R (R Z1735 u2 2) u50 50),(R (R (R Z6856 u37 37) u101 101) u105 105),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R (R Z7708 u37 37) u89 89) u101 101),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3654⟩⟩,⟨⟨⟨Z141,Z3979,Z141,Z141⟩,⟨Z1030,Z5304,Z1030,Z1030⟩,⟨Z2023,(R Z7118 u89 89),Z2023,Z2023⟩,(R Z2998 u114 114)⟩,⟨⟨Z302,Z4516,Z302,Z302⟩,⟨Z1351,(R Z6210 u74 74),Z1351,Z1351⟩,⟨Z2234,(R (R (R (R Z7265 u37 37) u74 74) u101 101) u105 105),Z2234,Z2234⟩,(R u127 Z3252 127)⟩,⟨⟨(R Z560 u67 67),Z4906,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1558 96),(R Z6641 u105 105),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2403 48),Z7458,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3456⟩,⟨⟨Z735,Z5140,Z735,Z735⟩,⟨(R (R Z1791 u3 3) u51 51),Z6892,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R Z7742 u37 37) u101 101),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z3733⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4055,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1095,Z5720,Z1095,Z1095⟩,⟨(R u48 Z2050 48),Z7143,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3054⟩,⟨⟨Z346,Z4735,Z346,Z346⟩,⟨(R u83 Z1406 83),(R Z6357 u89 89),(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2266,(R (R Z7299 u37 37) u101 101),Z2266,Z2266⟩,Z3321⟩,⟨⟨Z618,Z4926,Z618,Z618⟩,⟨(R u96 Z1606 96),(R (R Z6740 u37 37) u101 101),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2458 48),Z7533,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3521⟩,⟨⟨Z773,Z5197,Z773,Z773⟩,⟨Z1846,(R Z6935 u89 89),Z1846,Z1846⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z7780 u105 105),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,Z3771⟩⟩,⟨⟨⟨Z247,Z4115,Z247,Z247⟩,⟨(R u83 Z1191 83),Z5994,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z2138,(R Z7179 u74 74),Z2138,Z2138⟩,(R Z3104 u128 128)⟩,⟨⟨Z386,Z4762,Z386,Z386⟩,⟨(R u96 Z1457 96),Z6533,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2316 u37 37),(R (R Z7362 u37 37) u101 101),(R Z2316 u37 37),(R Z2316 u37 37)⟩,Z3359⟩,⟨⟨Z650,Z4985,Z650,Z650⟩,⟨(R u96 Z1646 96),Z6787,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2480 112),Z7562,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3616⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5225,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1868,(R (R Z7010 u37 37) u101 101),Z1868,Z1868⟩,⟨Z2865,(R (R Z7814 u37 37) u101 101),Z2865,Z2865⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3869,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u83 Z1016 83),Z5264,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z1984,Z7059,Z1984,Z1984⟩,Z2973⟩,⟨⟨Z289,Z4220,Z289,Z289⟩,⟨(R u96 Z1247 96),Z6154,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2197,(R (R Z7242 u74 74) u89 89),Z2197,Z2197⟩,Z3190⟩,⟨⟨Z531,Z4816,Z531,Z531⟩,⟨(R u32 Z1530 32),(R (R Z6613 u37 37) u101 101),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2364 48),(R Z7435 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3430⟩,⟨⟨Z695,Z5095,Z695,Z695⟩,⟨Z1751,(R (R Z6861 u37 37) u101 101),Z1751,Z1751⟩,⟨Z2671,(R (R Z7714 u89 89) u105 105),Z2671,Z2671⟩,Z3675⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3991,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u21 Z1046 21),Z5425,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R Z2027 u101 101),(R Z7122 u89 89),(R Z2027 u101 101),(R Z2027 u101 101)⟩,(R (R (R Z3021 u51 51) u57 57) u63 63)⟩,⟨⟨Z315,Z4560,Z315,Z315⟩,⟨(R (R Z1357 u74 74) u89 89),Z6253,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R Z2238 u105 105),(R (R (R Z7270 u37 37) u74 74) u101 101),(R Z2238 u105 105),(R Z2238 u105 105)⟩,(R u127 Z3256 127)⟩,⟨⟨Z565,Z4910,Z565,Z565⟩,⟨(R u32 Z1573 32),Z6715,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2410 48),(R (R Z7465 u37 37) u101 101),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3489⟩,⟨⟨Z739,Z5145,Z739,Z739⟩,⟨(R (R Z1815 u67 67) u115 115),Z6899,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u118 Z2763 118),(R (R Z7747 u37 37) u101 101),(R u118 Z2763 118),(R u118 Z2763 118)⟩,Z3741⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4064,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1133,Z5743,Z1133,Z1133⟩,⟨(R u112 Z2065 112),(R (R Z7148 u37 37) u101 101),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3077⟩,⟨⟨(R Z351 u67 67),Z4740,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1420 32),(R (R Z6370 u37 37) u101 101),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2275 112),Z7314,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3325⟩,⟨⟨Z628,Z4930,Z628,Z628⟩,⟨(R u32 Z1632 32),Z6747,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2464 48),(R (R Z7540 u37 37) u101 101),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3533⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5202,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1851,(R (R Z6951 u37 37) u101 101),Z1851,Z1851⟩,⟨(R (R Z2809 u51 51) u63 63),Z7795,(R (R Z2809 u51 51) u63 63),(R (R Z2809 u51 51) u63 63)⟩,Z3794⟩⟩,⟨⟨⟨Z262,Z4147,Z262,Z262⟩,⟨(R u32 Z1203 32),Z6018,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2146,(R Z7187 u74 74),Z2146,Z2146⟩,(R (R Z3127 u57 57) u63 63)⟩,⟨⟨Z403,Z4769,Z403,Z403⟩,⟨(R u21 Z1480 21),(R Z6541 u105 105),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2331,(R (R Z7371 u37 37) u101 101),Z2331,Z2331⟩,Z3384⟩,⟨⟨Z656,Z5037,Z656,Z656⟩,⟨(R u96 Z1652 96),(R (R Z6798 u37 37) u101 101),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R u112 Z2487 112) u128 128),(R (R Z7690 u89 89) u105 105),(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩,Z3620⟩,⟨⟨Z923,Z5235,Z923,Z923⟩,⟨Z1937,(R (R Z7015 u37 37) u101 101),Z1937,Z1937⟩,⟨(R u118 Z2870 118),(R Z7820 u105 105),(R u118 Z2870 118),(R u118 Z2870 118)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3875,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R u83 Z1021 83),Z5272,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨(R Z1998 u37 37),Z7064,(R Z1998 u37 37),(R Z1998 u37 37)⟩,Z2979⟩,⟨⟨Z293,Z4259,Z293,Z293⟩,⟨Z1307,(R Z6178 u74 74),Z1307,Z1307⟩,⟨Z2205,(R (R (R Z7249 u37 37) u74 74) u101 101),Z2205,Z2205⟩,(R u118 Z3201 118)⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4854,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1534 32),(R (R Z6618 u37 37) u101 101),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2385 112),(R Z7441 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3439⟩,⟨⟨Z707,Z5110,Z707,Z707⟩,⟨(R Z1761 u114 114),(R Z6867 u105 105),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7728 u89 89),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3699⟩⟩,⟨⟨⟨Z179,Z4015,Z179,Z179⟩,⟨(R u21 Z1056 21),Z5592,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R u48 Z2032 48),(R Z7130 u105 105),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3029⟩,⟨⟨(R Z323 u3 3),Z4611,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1372,(R Z6265 u105 105),Z1372,Z1372⟩,⟨Z2242,(R (R Z7275 u74 74) u105 105),Z2242,Z2242⟩,(R (R u127 Z3262 127) u128 128)⟩,⟨⟨Z586,Z4916,Z586,Z586⟩,⟨(R u32 Z1580 32),(R Z6724 u105 105),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2431 112),Z7476,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3496⟩,⟨⟨Z761,Z5160,Z761,Z761⟩,⟨Z1821,(R (R Z6910 u74 74) u105 105),Z1821,Z1821⟩,⟨(R u118 Z2774 118),(R (R (R Z7769 u37 37) u101 101) u105 105),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3760⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4080,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u118 Z1139 118),Z5879,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u112 Z2073 112),(R Z7152 u105 105),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3086⟩,⟨⟨Z359,Z4746,Z359,Z359⟩,⟨(R u96 Z1440 96),Z6393,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2285 112),(R (R Z7346 u89 89) u105 105),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3333⟩,⟨⟨Z638,Z4934,Z638,Z638⟩,⟨(R u32 Z1637 32),(R Z6763 u74 74),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2469 48),(R (R Z7545 u37 37) u101 101),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3559⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5212,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1856,(R Z6986 u89 89),Z1856,Z1856⟩,⟨(R u127 Z2822 127),(R (R (R Z7801 u37 37) u101 101) u105 105),(R u127 Z2822 127),(R u127 Z2822 127)⟩,Z3800⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4164,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u32 Z1218 32),Z6061,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2162,(R (R (R Z7194 u37 37) u74 74) u101 101),Z2162,Z2162⟩,Z3137⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z4774,(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨Z1485,(R (R Z6569 u37 37) u101 101),Z1485,Z1485⟩,⟨(R Z2345 u101 101),(R (R Z7376 u37 37) u101 101),(R Z2345 u101 101),(R Z2345 u101 101)⟩,Z3395⟩,⟨⟨Z665,Z5062,Z665,Z665⟩,⟨Z1659,(R (R (R Z6831 u37 37) u89 89) u101 101),Z1659,Z1659⟩,⟨(R u113 Z2516 113),(R (R (R Z7697 u37 37) u89 89) u101 101),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3639⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5240,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R (R Z1947 u37 37) u54 54),Z7025,(R (R Z1947 u37 37) u54 54),(R (R Z1947 u37 37) u54 54)⟩,(R u113 Z2921 113),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3879,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u83 Z1025 83),Z5292,(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z2013,(R (R Z7087 u37 37) u101 101),Z2013,Z2013⟩,(R Z2993 u114 114)⟩,⟨⟨Z297,Z4299,Z297,Z297⟩,⟨Z1324,(R (R (R Z6201 u37 37) u74 74) u101 101),Z1324,Z1324⟩,⟨Z2224,(R Z7259 u74 74),Z2224,Z2224⟩,(R u127 Z3248 127)⟩,⟨⟨Z550,Z4876,Z550,Z550⟩,⟨(R u96 Z1548 96),(R (R Z6623 u37 37) u101 101),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2389 112),Z7451,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3447⟩,⟨⟨(R Z720 u74 74),Z5127,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1770,Z6886,Z1770,Z1770⟩,⟨Z2681,Z7737,Z2681,Z2681⟩,Z3706⟩⟩,⟨⟨⟨Z184,Z4035,Z184,Z184⟩,⟨(R u21 (R Z1064 u17 17) 21),Z5618,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R u48 Z2044 48),(R (R Z7137 u37 37) u101 101),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u127 Z3038 127)⟩,⟨⟨Z334,Z4688,Z334,Z334⟩,⟨(R u83 Z1394 83),Z6313,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨(R u48 Z2253 48),(R Z7287 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3317⟩,⟨⟨(R Z612 u74 74),Z4921,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u127 (R u96 Z1602 96) 127),Z6732,(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨(R u127 (R u112 Z2435 112) 127),Z7527,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,Z3514⟩,⟨⟨Z765,Z5183,Z765,Z765⟩,⟨Z1834,(R Z6921 u89 89),Z1834,Z1834⟩,⟨(R u118 (R Z2781 u114 114) 118),(R (R Z7774 u37 37) u101 101),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4096,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1148,Z5958,Z1148,Z1148⟩,⟨(R (R Z2107 u9 9) u57 57),Z7161,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,(R Z3099 u128 128)⟩,⟨⟨Z378,Z4754,Z378,Z378⟩,⟨(R u96 Z1450 96),(R (R (R Z6501 u37 37) u89 89) u101 101),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2302,(R (R Z7354 u37 37) u101 101),Z2302,Z2302⟩,Z3351⟩,⟨⟨Z645,Z4970,Z645,Z645⟩,⟨(R u32 Z1642 32),(R Z6772 u105 105),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2474 112),(R Z7550 u105 105),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3572⟩,⟨⟨Z883,Z5216,Z883,Z883⟩,⟨Z1864,(R (R Z7001 u37 37) u101 101),Z1864,Z1864⟩,⟨(R u127 Z2833 127),(R (R Z7806 u37 37) u101 101),(R u127 Z2833 127),(R u127 Z2833 127)⟩,Z3824⟩⟩,⟨⟨⟨Z276,Z4184,Z276,Z276⟩,⟨(R u96 Z1232 96),Z6090,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2184 u74 74) u105 105),(R Z7206 u74 74),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,Z3151⟩,⟨⟨Z478,Z4779,Z478,Z478⟩,⟨(R (R Z1513 u85 85) u89 89),Z6590,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2349 48),Z7394,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3413⟩,⟨⟨Z669,Z5067,Z669,Z669⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6848 u37 37) u101 101),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2645,(R Z7703 u89 89),Z2645,Z2645⟩,Z3645⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5250,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R u118 Z1966 118),(R (R (R Z7045 u37 37) u74 74) u101 101),(R u118 Z1966 118),(R u118 Z1966 118)⟩,Z2946,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3864,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R Z1010 u19 19),Z5260,(R Z1010 u19 19),(R Z1010 u19 19)⟩,⟨(R Z1972 u101 101),(R Z7052 u74 74),(R Z1972 u101 101),(R Z1972 u101 101)⟩,(R (R Z2968 u50 50) u57 57)⟩,⟨⟨Z284,Z4211,Z284,Z284⟩,⟨(R u96 Z1242 96),(R (R Z6137 u37 37) u101 101),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2189,(R (R Z7239 u74 74) u89 89),Z2189,Z2189⟩,(R Z3182 u54 54)⟩,⟨⟨Z518,Z4803,Z518,Z518⟩,⟨(R u32 Z1521 32),(R (R Z6605 u37 37) u101 101),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2361 48),Z7408,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3424⟩,⟨⟨Z678,Z5077,Z678,Z678⟩,⟨(R (R Z1736 u2 2) u50 50),(R (R Z6857 u37 37) u101 101),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R (R Z7709 u37 37) u89 89) u101 101),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3658⟩⟩,⟨⟨⟨Z158,Z3980,Z158,Z158⟩,⟨Z1031,Z5305,Z1031,Z1031⟩,⟨(R Z2024 u101 101),(R Z7119 u89 89),(R Z2024 u101 101),(R Z2024 u101 101)⟩,Z2999⟩,⟨⟨Z308,Z4532,Z308,Z308⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z6221 u74 74),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2235,(R (R (R Z7266 u37 37) u74 74) u101 101),Z2235,Z2235⟩,(R u127 Z3253 127)⟩,⟨⟨(R Z562 u67 67),Z4907,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1559 96),(R Z6649 u105 105),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2405 48),(R (R (R Z7461 u37 37) u101 101) u105 105),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3465⟩,⟨⟨Z736,Z5141,Z736,Z736⟩,⟨Z1796,(R (R Z6893 u37 37) u101 101),Z1796,Z1796⟩,⟨(R u118 (R u113 Z2712 113) 118),(R (R Z7744 u37 37) u101 101),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z3735⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4056,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u21 Z1101 21),Z5727,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u112 Z2058 112),Z7144,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3066⟩,⟨⟨(R Z347 u67 67),Z4736,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R Z1409 u89 89),Z6361,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u112 Z2269 112),(R Z7309 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3322⟩,⟨⟨Z620,Z4927,Z620,Z620⟩,⟨(R u127 (R u96 Z1607 96) 127),(R Z6741 u105 105),(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R u48 Z2460 48),Z7536,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3522⟩,⟨⟨Z774,Z5198,Z774,Z774⟩,⟨Z1847,(R (R Z6938 u37 37) u101 101),Z1847,Z1847⟩,⟨Z2787,(R Z7781 u105 105),Z2787,Z2787⟩,Z3773⟩⟩,⟨⟨⟨Z249,Z4116,Z249,Z249⟩,⟨(R u83 Z1192 83),(R (R Z5998 u37 37) u101 101),(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z2141,(R (R (R Z7180 u37 37) u74 74) u101 101),Z2141,Z2141⟩,Z3105⟩,⟨⟨Z391,Z4763,Z391,Z391⟩,⟨(R u96 Z1458 96),(R (R Z6537 u37 37) u101 101),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2317 u37 37),Z7364,(R Z2317 u37 37),(R Z2317 u37 37)⟩,Z3373⟩,⟨⟨Z651,Z4996,Z651,Z651⟩,⟨(R u96 Z1648 96),Z6790,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2481 112),Z7563,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3617⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5226,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1869,(R (R Z7012 u37 37) u101 101),Z1869,Z1869⟩,⟨(R Z2866 u54 54),(R (R Z7815 u37 37) u101 101),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3872,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u83 Z1017 83),Z5265,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1994,(R (R Z7060 u37 37) u101 101),Z1994,Z1994⟩,Z2975⟩,⟨⟨Z290,Z4228,Z290,Z290⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6158,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2202,(R (R Z7245 u74 74) u89 89),Z2202,Z2202⟩,Z3191⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4831,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1531 32),(R (R Z6614 u37 37) u101 101),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2375 112),(R (R (R Z7436 u37 37) u89 89) u101 101),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3433⟩,⟨⟨Z697,Z5097,Z697,Z697⟩,⟨Z1753,(R (R Z6862 u37 37) u101 101),Z1753,Z1753⟩,⟨Z2672,(R (R Z7715 u89 89) u105 105),Z2672,Z2672⟩,Z3677⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3992,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u21 Z1050 21),Z5459,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z2028,(R Z7126 u89 89),Z2028,Z2028⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨Z320,Z4564,Z320,Z320⟩,⟨(R (R Z1358 u74 74) u89 89),Z6257,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R Z2239 u105 105),(R (R (R Z7271 u37 37) u74 74) u101 101),(R Z2239 u105 105),(R Z2239 u105 105)⟩,(R (R u127 Z3258 127) u128 128)⟩,⟨⟨Z567,Z4911,Z567,Z567⟩,⟨(R u32 Z1575 32),Z6716,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2428 112),(R (R Z7466 u37 37) u101 101),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3491⟩,⟨⟨Z740,Z5146,Z740,Z740⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6902 u74 74),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u118 Z2764 118),(R Z7748 u105 105),(R u118 Z2764 118),(R u118 Z2764 118)⟩,Z3756⟩⟩,⟨⟨⟨Z194,Z4068,Z194,Z194⟩,⟨(R u118 Z1134 118),Z5744,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u112 Z2067 112),(R (R Z7149 u37 37) u101 101),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3078⟩,⟨⟨(R Z352 u67 67),Z4743,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1426 32),(R Z6373 u105 105),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2279 112),Z7318,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3326⟩,⟨⟨Z632,Z4931,Z632,Z632⟩,⟨(R u32 Z1633 32),(R (R (R Z6756 u37 37) u74 74) u101 101),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2466 48),(R (R Z7542 u37 37) u101 101),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3553⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5203,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1852,(R Z6983 u89 89),Z1852,Z1852⟩,⟨(R (R Z2813 u51 51) u63 63),(R (R (R Z7797 u37 37) u101 101) u105 105),(R (R Z2813 u51 51) u63 63),(R (R Z2813 u51 51) u63 63)⟩,Z3795⟩⟩,⟨⟨⟨Z263,Z4148,Z263,Z263⟩,⟨(R u32 Z1209 32),Z6022,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2153,(R (R Z7191 u74 74) u89 89),Z2153,Z2153⟩,(R (R Z3131 u57 57) u63 63)⟩,⟨⟨Z404,Z4770,Z404,Z404⟩,⟨Z1482,(R Z6542 u105 105),Z1482,Z1482⟩,⟨Z2337,(R (R Z7373 u37 37) u101 101),Z2337,Z2337⟩,Z3385⟩,⟨⟨Z657,Z5057,Z657,Z657⟩,⟨(R u96 Z1653 96),Z6805,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u49 Z2500 49),(R Z7691 u89 89),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3632⟩,⟨⟨(R Z930 u81 81),Z5236,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1942,(R Z7016 u105 105),Z1942,Z1942⟩,⟨(R u118 Z2878 118),(R Z7827 u105 105),(R u118 Z2878 118),(R u118 Z2878 118)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3876,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u83 Z1022 83),Z5280,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨Z2002,Z7066,Z2002,Z2002⟩,Z2985⟩,⟨⟨Z294,Z4279,Z294,Z294⟩,⟨Z1315,(R Z6193 u74 74),Z1315,Z1315⟩,⟨Z2206,(R (R Z7250 u74 74) u105 105),Z2206,Z2206⟩,(R u118 Z3202 118)⟩,⟨⟨Z541,Z4860,Z541,Z541⟩,⟨(R u32 Z1535 32),(R (R Z6619 u37 37) u101 101),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2386 112),(R (R Z7445 u37 37) u101 101),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3443⟩,⟨⟨Z717,Z5116,Z717,Z717⟩,⟨(R Z1762 u114 114),Z6872,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7729 u89 89),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3701⟩⟩,⟨⟨⟨Z180,Z4023,Z180,Z180⟩,⟨(R u21 Z1058 21),Z5601,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨(R u48 Z2035 48),Z7131,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u127 Z3031 127)⟩,⟨⟨Z328,Z4639,Z328,Z328⟩,⟨Z1376,Z6282,Z1376,Z1376⟩,⟨(R u48 Z2243 48),(R (R Z7276 u74 74) u105 105),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z588,Z4917,Z588,Z588⟩,⟨(R u96 Z1599 96),Z6725,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2432 112),(R Z7513 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3509⟩,⟨⟨Z762,Z5167,Z762,Z762⟩,⟨Z1822,(R Z6911 u74 74),Z1822,Z1822⟩,⟨(R u118 Z2775 118),(R (R Z7770 u37 37) u101 101),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4087,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u118 Z1140 118),(R (R Z5923 u37 37) u101 101),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u112 Z2074 112),(R Z7155 u105 105),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3088⟩,⟨⟨Z360,Z4749,Z360,Z360⟩,⟨(R u96 Z1444 96),Z6394,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2286 112),(R Z7347 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3335⟩,⟨⟨(R Z639 u9 9),Z4935,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1638 32),Z6765,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2471 48),(R Z7546 u105 105),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3560⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5213,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1858,(R Z6989 u89 89),Z1858,Z1858⟩,⟨Z2823,(R (R (R Z7802 u37 37) u101 101) u105 105),Z2823,Z2823⟩,Z3820⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4168,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1219 32),Z6065,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2176,(R (R Z7195 u74 74) u105 105),Z2176,Z2176⟩,Z3138⟩,⟨⟨Z471,Z4775,Z471,Z471⟩,⟨(R u21 Z1486 21),(R (R Z6570 u37 37) u101 101),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R (R Z2346 u101 101) u105 105),(R Z7380 u105 105),(R (R Z2346 u101 101) u105 105),(R (R Z2346 u101 101) u105 105)⟩,Z3397⟩,⟨⟨Z666,Z5063,Z666,Z666⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6832 u89 89) u105 105),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2518 113),(R (R Z7698 u89 89) u105 105),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3641⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5241,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R (R Z1948 u37 37) u54 54),(R (R Z7042 u74 74) u89 89),(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,(R u113 Z2924 113),Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1027,Z5293,Z1027,Z1027⟩,⟨Z2020,Z7092,Z2020,Z2020⟩,(R Z2994 u114 114)⟩,⟨⟨Z298,Z4332,Z298,Z298⟩,⟨Z1327,(R (R (R Z6202 u37 37) u74 74) u101 101),Z1327,Z1327⟩,⟨Z2225,(R Z7262 u74 74),Z2225,Z2225⟩,(R u127 Z3249 127)⟩,⟨⟨Z554,Z4883,Z554,Z554⟩,⟨(R u96 Z1549 96),(R (R Z6625 u37 37) u101 101),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2390 112),(R (R Z7453 u37 37) u101 101),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3452⟩,⟨⟨Z721,Z5133,Z721,Z721⟩,⟨(R Z1787 u3 3),Z6887,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u49 Z2692 49),Z7738,(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3708⟩⟩,⟨⟨⟨Z185,Z4043,Z185,Z185⟩,⟨(R u21 (R Z1065 u17 17) 21),Z5658,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨(R u48 Z2045 48),(R Z7138 u105 105),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u127 Z3044 127)⟩,⟨⟨Z335,Z4699,Z335,Z335⟩,⟨(R u83 Z1395 83),(R (R Z6317 u37 37) u101 101),(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R u48 Z2255 48),(R Z7289 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3318⟩,⟨⟨(R Z613 u74 74),Z4922,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1603 96),(R Z6737 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2436 112),Z7530,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3515⟩,⟨⟨Z766,Z5184,Z766,Z766⟩,⟨Z1843,(R (R Z6924 u37 37) u101 101),Z1843,Z1843⟩,⟨(R u118 (R Z2782 u114 114) 118),(R (R Z7775 u37 37) u101 101),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4100,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u21 Z1164 21),(R Z5961 u74 74),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z2108 u9 9) u57 57),Z7162,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,(R Z3100 u128 128)⟩,⟨⟨Z379,Z4757,Z379,Z379⟩,⟨(R u96 Z1451 96),(R (R (R Z6502 u37 37) u89 89) u101 101),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2307,(R Z7355 u105 105),Z2307,Z2307⟩,Z3352⟩,⟨⟨Z646,Z4972,Z646,Z646⟩,⟨(R u96 Z1643 96),(R Z6782 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2476 112),(R Z7551 u105 105),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3579⟩,⟨⟨Z894,Z5217,Z894,Z894⟩,⟨Z1865,Z7006,Z1865,Z1865⟩,⟨(R Z2836 u115 115),(R (R Z7807 u37 37) u101 101),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3825⟩⟩,⟨⟨⟨Z277,Z4192,Z277,Z277⟩,⟨(R u96 Z1235 96),Z6094,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2185 u74 74) u105 105),(R (R (R Z7207 u37 37) u74 74) u101 101),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,Z3156⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4782,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R (R Z1514 u85 85) u89 89),Z6598,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2350 48),Z7396,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3417⟩,⟨⟨Z670,Z5068,Z670,Z670⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6849 u105 105),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2646,(R Z7704 u89 89),Z2646,Z2646⟩,Z3647⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5252,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R u118 Z1967 118),(R (R Z7046 u74 74) u105 105),(R u118 Z1967 118),(R u118 Z1967 118)⟩,Z2958,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1014 u19 19),Z5261,(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨Z1977,(R Z7057 u89 89),Z1977,Z1977⟩,(R (R Z2970 u50 50) u57 57)⟩,⟨⟨Z287,Z4212,Z287,Z287⟩,⟨(R u96 Z1244 96),(R (R Z6138 u37 37) u101 101),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2191,(R (R (R (R Z7240 u37 37) u74 74) u89 89) u101 101),Z2191,Z2191⟩,(R Z3184 u54 54)⟩,⟨⟨Z519,Z4806,Z519,Z519⟩,⟨(R u32 Z1522 32),(R (R Z6606 u37 37) u101 101),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2362 48),Z7410,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3427⟩,⟨⟨Z679,Z5083,Z679,Z679⟩,⟨(R (R Z1737 u2 2) u50 50),(R (R Z6859 u37 37) u101 101),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R Z7710 u37 37) u89 89) u101 101),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3671⟩⟩,⟨⟨⟨Z159,Z3984,Z159,Z159⟩,⟨Z1041,Z5368,Z1041,Z1041⟩,⟨(R Z2025 u101 101),(R (R (R Z7120 u37 37) u89 89) u101 101),(R Z2025 u101 101),(R Z2025 u101 101)⟩,Z3009⟩,⟨⟨Z309,Z4535,Z309,Z309⟩,⟨(R Z1355 u89 89),(R Z6222 u74 74),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2236 u105 105),(R (R (R Z7268 u37 37) u74 74) u101 101),(R Z2236 u105 105),(R Z2236 u105 105)⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z563 u67 67),Z4908,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1560 96),Z6713,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2406 48),(R (R Z7462 u37 37) u101 101),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3467⟩,⟨⟨Z737,Z5143,Z737,Z737⟩,⟨(R Z1812 u115 115),(R Z6894 u105 105),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u113 Z2718 113),(R (R Z7745 u37 37) u101 101),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3737⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4060,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u21 Z1103 21),Z5733,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u112 Z2061 112),(R (R (R Z7145 u37 37) u101 101) u105 105),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3067⟩,⟨⟨(R Z348 u67 67),Z4737,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1414 32),Z6365,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2273 112),Z7311,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3323⟩,⟨⟨Z621,Z4928,Z621,Z621⟩,⟨(R u127 (R u96 Z1608 96) 127),Z6742,(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R u48 Z2461 48),Z7538,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3524⟩,⟨⟨Z775,Z5200,Z775,Z775⟩,⟨Z1848,(R Z6939 u105 105),Z1848,Z1848⟩,⟨Z2791,Z7784,Z2791,Z2791⟩,Z3774⟩⟩,⟨⟨⟨Z255,Z4123,Z255,Z255⟩,⟨(R u83 Z1193 83),Z6006,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z2144,(R (R Z7181 u74 74) u105 105),Z2144,Z2144⟩,Z3115⟩,⟨⟨Z392,Z4765,Z392,Z392⟩,⟨Z1466,(R (R Z6538 u37 37) u101 101),Z1466,Z1466⟩,⟨Z2318,Z7367,Z2318,Z2318⟩,Z3375⟩,⟨⟨Z652,Z5005,Z652,Z652⟩,⟨(R u96 Z1649 96),(R Z6795 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2483 112),(R Z7688 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3618⟩,⟨⟨Z920,Z5228,Z920,Z920⟩,⟨Z1870,(R (R Z7013 u37 37) u101 101),Z1870,Z1870⟩,⟨(R u118 Z2867 118),(R (R Z7816 u37 37) u101 101),(R u118 Z2867 118),(R u118 Z2867 118)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3873,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u83 Z1018 83),Z5266,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z1996,(R Z7061 u105 105),Z1996,Z1996⟩,Z2976⟩,⟨⟨Z291,Z4236,Z291,Z291⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6162,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2203,(R (R Z7247 u74 74) u89 89),Z2203,Z2203⟩,(R u118 Z3192 118)⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4841,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1532 32),(R (R Z6615 u37 37) u101 101),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2376 112),(R (R Z7437 u89 89) u105 105),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3434⟩,⟨⟨Z705,Z5100,Z705,Z705⟩,⟨(R Z1759 u114 114),(R Z6863 u105 105),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2673,(R Z7720 u89 89),Z2673,Z2673⟩,Z3680⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3996,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u21 Z1051 21),Z5537,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R Z2029 u101 101),Z7128,(R Z2029 u101 101),(R Z2029 u101 101)⟩,(R (R (R Z3025 u51 51) u57 57) u63 63)⟩,⟨⟨(R Z321 u3 3),Z4576,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R Z1359 u74 74),(R (R Z6261 u37 37) u101 101),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2240,(R (R Z7272 u74 74) u105 105),Z2240,Z2240⟩,(R (R u127 Z3260 127) u128 128)⟩,⟨⟨Z569,Z4913,Z569,Z569⟩,⟨(R u32 Z1577 32),(R Z6720 u89 89),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2429 112),(R (R Z7467 u37 37) u101 101),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3493⟩,⟨⟨Z748,Z5152,Z748,Z748⟩,⟨Z1818,(R (R Z6906 u74 74) u89 89),Z1818,Z1818⟩,⟨(R u118 Z2769 118),(R Z7751 u105 105),(R u118 Z2769 118),(R u118 Z2769 118)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4072,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u118 Z1137 118),Z5745,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u112 Z2070 112),(R (R Z7150 u37 37) u101 101),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3080⟩,⟨⟨Z353,Z4744,Z353,Z353⟩,⟨(R u32 Z1430 32),Z6389,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2280 112),Z7319,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3327⟩,⟨⟨Z633,Z4932,Z633,Z633⟩,⟨(R u32 Z1634 32),(R Z6758 u74 74),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2467 48),(R (R Z7543 u37 37) u101 101),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3555⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5206,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1853,(R (R (R Z6984 u37 37) u89 89) u101 101),Z1853,Z1853⟩,⟨Z2816,(R (R (R Z7799 u37 37) u101 101) u105 105),Z2816,Z2816⟩,Z3797⟩⟩,⟨⟨⟨Z267,Z4152,Z267,Z267⟩,⟨(R u32 Z1215 32),Z6030,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2156,(R Z7192 u74 74),Z2156,Z2156⟩,(R u127 Z3132 127)⟩,⟨⟨Z405,Z4771,Z405,Z405⟩,⟨(R u21 Z1483 21),Z6557,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R (R Z2342 u101 101) u105 105),(R (R Z7374 u37 37) u101 101),(R (R Z2342 u101 101) u105 105),(R (R Z2342 u101 101) u105 105)⟩,Z3386⟩,⟨⟨Z658,Z5058,Z658,Z658⟩,⟨(R u96 Z1655 96),(R Z6829 u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R Z7693 u89 89),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,Z3633⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5237,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R Z1945 u37 37) u54 54),(R Z7019 u105 105),(R (R Z1945 u37 37) u54 54),(R (R Z1945 u37 37) u54 54)⟩,⟨(R u118 Z2879 118),(R Z7829 u105 105),(R u118 Z2879 118),(R u118 Z2879 118)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3877,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u83 Z1023 83),Z5286,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z2009,Z7067,Z2009,Z2009⟩,Z2988⟩,⟨⟨Z295,Z4291,Z295,Z295⟩,⟨Z1316,(R Z6194 u74 74),Z1316,Z1316⟩,⟨Z2209,(R (R (R Z7257 u37 37) u74 74) u101 101),Z2209,Z2209⟩,(R u118 Z3204 118)⟩,⟨⟨Z544,Z4861,Z544,Z544⟩,⟨(R u96 Z1546 96),(R (R Z6621 u37 37) u101 101),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2387 112),(R Z7446 u105 105),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3445⟩,⟨⟨(R Z718 u74 74),Z5120,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R Z1763 u114 114),(R Z6884 u74 74),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z7730 u89 89),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3703⟩⟩,⟨⟨⟨Z181,Z4027,Z181,Z181⟩,⟨(R u21 Z1062 21),Z5603,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨(R u48 Z2039 48),Z7135,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u127 Z3032 127)⟩,⟨⟨Z329,Z4644,Z329,Z329⟩,⟨(R Z1381 u19 19),Z6293,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨(R u48 Z2247 48),(R (R Z7277 u74 74) u105 105),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z590,Z4918,Z590,Z590⟩,⟨(R u96 Z1600 96),Z6728,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u127 (R u112 Z2433 112) 127),(R (R (R Z7514 u37 37) u89 89) u101 101),(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,Z3510⟩,⟨⟨Z763,Z5173,Z763,Z763⟩,⟨Z1827,(R Z6914 u74 74),Z1827,Z1827⟩,⟨(R u118 Z2776 118),(R (R Z7772 u37 37) u101 101),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3762⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4091,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u118 Z1141 118),Z5943,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u112 Z2076 112),(R Z7156 u105 105),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3092⟩,⟨⟨Z365,Z4751,Z365,Z365⟩,⟨(R u96 Z1445 96),Z6397,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2287 112),(R Z7350 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3337⟩,⟨⟨(R Z643 u9 9),Z4959,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1639 32),(R Z6768 u89 89),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2472 112),(R Z7548 u105 105),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3561⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5214,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1860,(R Z6990 u89 89),Z1860,Z1860⟩,⟨(R u127 Z2827 127),(R (R Z7804 u37 37) u101 101),(R u127 Z2827 127),(R u127 Z2827 127)⟩,Z3821⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4172,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1221 32),(R (R Z6070 u37 37) u101 101),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2179,(R Z7199 u74 74),Z2179,Z2179⟩,(R u127 Z3147 127)⟩,⟨⟨Z472,Z4777,Z472,Z472⟩,⟨Z1502,(R (R Z6571 u37 37) u101 101),Z1502,Z1502⟩,⟨(R (R Z2347 u101 101) u105 105),(R Z7382 u105 105),(R (R Z2347 u101 101) u105 105),(R (R Z2347 u101 101) u105 105)⟩,Z3399⟩,⟨⟨Z667,Z5064,Z667,Z667⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6839,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R Z7699 u89 89),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩,Z3642⟩,⟨⟨(R u83 Z967 83),Z5242,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R Z1950 u54 54),(R Z7043 u74 74),(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R u113 Z2930 113),Z3856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3975,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1028,Z5298,Z1028,Z1028⟩,⟨Z2021,Z7093,Z2021,Z2021⟩,(R Z2996 u114 114)⟩,⟨⟨Z299,Z4384,Z299,Z299⟩,⟨Z1333,(R (R (R Z6203 u37 37) u74 74) u101 101),Z1333,Z1333⟩,⟨Z2232,(R Z7263 u74 74),Z2232,Z2232⟩,(R u127 Z3250 127)⟩,⟨⟨Z557,Z4904,Z557,Z557⟩,⟨(R u96 Z1556 96),(R (R Z6626 u37 37) u101 101),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2401,(R Z7454 u105 105),Z2401,Z2401⟩,Z3454⟩,⟨⟨(R Z723 u74 74),Z5138,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R Z1788 u3 3) u51 51),(R Z6890 u89 89),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u49 (R u21 Z2694 21) 49),Z7739,(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,Z3710⟩⟩,⟨⟨⟨Z186,Z4051,Z186,Z186⟩,⟨(R u21 (R Z1067 u17 17) 21),Z5681,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R u48 Z2047 48),Z7139,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z3049 u115 115)⟩,⟨⟨Z336,Z4733,Z336,Z336⟩,⟨(R u83 Z1403 83),(R (R Z6318 u37 37) u101 101),(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R u48 Z2260 48),(R Z7291 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3319⟩,⟨⟨(R Z614 u74 74),Z4923,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1604 96),Z6738,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u127 (R u112 Z2437 112) 127),(R (R Z7531 u37 37) u101 101),(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,Z3517⟩,⟨⟨Z769,Z5185,Z769,Z769⟩,⟨Z1844,(R Z6925 u105 105),Z1844,Z1844⟩,⟨(R u118 (R Z2783 u114 114) 118),(R Z7776 u105 105),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4103,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u83 Z1180 83),(R Z5963 u74 74),(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R (R Z2109 u9 9) u57 57),Z7169,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,(R Z3101 u128 128)⟩,⟨⟨Z380,Z4758,Z380,Z380⟩,⟨(R u96 Z1452 96),(R (R (R Z6503 u37 37) u89 89) u101 101),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2308,Z7359,Z2308,Z2308⟩,Z3353⟩,⟨⟨Z647,Z4979,Z647,Z647⟩,⟨(R u96 Z1644 96),Z6784,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2477 112),Z7556,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3613⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5222,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1866,Z7008,Z1866,Z1866⟩,⟨Z2840,(R (R Z7812 u37 37) u101 101),Z2840,Z2840⟩,Z3828⟩⟩,⟨⟨⟨Z281,Z4195,Z281,Z281⟩,⟨(R u96 Z1236 96),(R Z6102 u74 74),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2186 u74 74) u105 105),(R (R Z7208 u74 74) u105 105),(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,Z3158⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4784,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R (R Z6601 u37 37) u101 101) u105 105),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2351 48),Z7397,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3418⟩,⟨⟨Z671,Z5069,Z671,Z671⟩,⟨Z1712,Z6853,Z1712,Z1712⟩,⟨Z2647,(R (R (R (R Z7705 u37 37) u89 89) u101 101) u105 105),Z2647,Z2647⟩,Z3649⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5253,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1968,(R Z7047 u74 74),Z1968,Z1968⟩,Z2959,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1015,Z5263,Z1015,Z1015⟩,⟨Z1983,Z7058,Z1983,Z1983⟩,(R (R Z2971 u50 50) u57 57)⟩,⟨⟨Z288,Z4216,Z288,Z288⟩,⟨(R u96 Z1245 96),(R (R Z6139 u37 37) u101 101),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2193,(R (R (R Z7241 u74 74) u89 89) u105 105),Z2193,Z2193⟩,(R u118 Z3189 118)⟩,⟨⟨Z522,Z4810,Z522,Z522⟩,⟨(R u32 Z1523 32),(R (R Z6607 u37 37) u101 101),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2363 48),(R Z7434 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3428⟩,⟨⟨Z680,Z5091,Z680,Z680⟩,⟨Z1749,(R (R Z6860 u37 37) u101 101),Z1749,Z1749⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z7711 u37 37) u89 89) u101 101),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3672⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3987,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u21 Z1044 21),Z5420,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z2026 u101 101),(R (R Z7121 u89 89) u105 105),(R Z2026 u101 101),(R Z2026 u101 101)⟩,(R (R (R Z3020 u51 51) u57 57) u63 63)⟩,⟨⟨Z310,Z4536,Z310,Z310⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z6226 u74 74),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2237 u105 105),(R (R (R Z7269 u37 37) u74 74) u101 101),(R Z2237 u105 105),(R Z2237 u105 105)⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z564 u67 67),Z4909,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1561 96),(R Z6714 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2408 48),(R (R Z7464 u37 37) u101 101),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3488⟩,⟨⟨Z738,Z5144,Z738,Z738⟩,⟨(R (R Z1814 u67 67) u115 115),Z6895,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u118 Z2762 118),(R (R Z7746 u37 37) u101 101),(R u118 Z2762 118),(R u118 Z2762 118)⟩,Z3739⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4063,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R Z1121 u54 54),Z5738,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u112 Z2064 112),(R (R Z7146 u37 37) u101 101),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3075⟩,⟨⟨(R Z349 u67 67),Z4738,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1419 32),(R (R Z6369 u37 37) u101 101),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2274 112),(R (R Z7312 u37 37) u101 101),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3324⟩,⟨⟨Z622,Z4929,Z622,Z622⟩,⟨(R u32 Z1631 32),Z6746,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2462 48),(R (R (R Z7539 u37 37) u101 101) u105 105),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3525⟩,⟨⟨Z777,Z5201,Z777,Z777⟩,⟨Z1850,Z6943,Z1850,Z1850⟩,⟨Z2797,Z7786,Z2797,Z2797⟩,Z3793⟩⟩,⟨⟨⟨Z261,Z4124,Z261,Z261⟩,⟨(R Z1198 u85 85),Z6014,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2145,(R Z7185 u74 74),Z2145,Z2145⟩,Z3125⟩,⟨⟨Z401,Z4768,Z401,Z401⟩,⟨Z1476,(R (R Z6539 u37 37) u101 101),Z1476,Z1476⟩,⟨(R Z2319 u37 37),(R (R (R Z7370 u37 37) u101 101) u105 105),(R Z2319 u37 37),(R Z2319 u37 37)⟩,Z3382⟩,⟨⟨Z653,Z5007,Z653,Z653⟩,⟨(R u96 Z1650 96),Z6797,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2485 112),(R (R (R Z7689 u37 37) u89 89) u101 101),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3619⟩,⟨⟨Z921,Z5230,Z921,Z921⟩,⟨Z1924,(R (R Z7014 u37 37) u101 101),Z1924,Z1924⟩,⟨(R u118 Z2869 118),(R (R Z7817 u37 37) u101 101),(R u118 Z2869 118),(R u118 Z2869 118)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u83 Z1019 83),Z5269,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨Z1997,Z7062,Z1997,Z1997⟩,Z2978⟩,⟨⟨Z292,Z4248,Z292,Z292⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6177 u74 74),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2204,(R Z7248 u74 74),Z2204,Z2204⟩,(R u118 Z3193 118)⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4843,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1533 32),(R (R Z6617 u37 37) u101 101),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2378 112),(R Z7438 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3437⟩,⟨⟨Z706,Z5104,Z706,Z706⟩,⟨Z1760,(R Z6866 u105 105),Z1760,Z1760⟩,⟨Z2674,(R Z7721 u89 89),Z2674,Z2674⟩,Z3697⟩⟩,⟨⟨⟨Z178,Z4008,Z178,Z178⟩,⟨(R u21 Z1052 21),Z5543,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨Z2030,(R (R Z7129 u37 37) u101 101),Z2030,Z2030⟩,(R u127 Z3026 127)⟩,⟨⟨(R Z322 u3 3),Z4584,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1360,(R (R Z6262 u37 37) u101 101),Z1360,Z1360⟩,⟨(R Z2241 u105 105),(R (R Z7274 u74 74) u105 105),(R Z2241 u105 105),(R Z2241 u105 105)⟩,(R (R u127 Z3261 127) u128 128)⟩,⟨⟨Z580,Z4915,Z580,Z580⟩,⟨(R u32 Z1578 32),(R (R Z6723 u37 37) u101 101),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u127 (R u112 Z2430 112) 127),(R Z7471 u105 105),(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,Z3495⟩,⟨⟨Z749,Z5158,Z749,Z749⟩,⟨Z1819,(R (R (R Z6909 u37 37) u74 74) u101 101),Z1819,Z1819⟩,⟨(R u118 Z2770 118),(R Z7752 u105 105),(R u118 Z2770 118),(R u118 Z2770 118)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4075,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1138,Z5875,Z1138,Z1138⟩,⟨(R u112 Z2071 112),(R (R Z7151 u37 37) u101 101),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3081⟩,⟨⟨Z354,Z4745,Z354,Z354⟩,⟨(R u32 Z1432 32),Z6390,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2281 112),(R (R (R Z7345 u37 37) u89 89) u101 101),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3328⟩,⟨⟨Z634,Z4933,Z634,Z634⟩,⟨(R u32 Z1636 32),(R Z6761 u74 74),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2468 48),(R (R Z7544 u37 37) u101 101),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3557⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5211,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1854,(R (R Z6985 u89 89) u105 105),Z1854,Z1854⟩,⟨(R u127 Z2821 127),(R (R (R Z7800 u37 37) u101 101) u105 105),(R u127 Z2821 127),(R u127 Z2821 127)⟩,Z3799⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4160,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u32 Z1216 32),Z6045,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2157,(R Z7193 u74 74),Z2157,Z2157⟩,(R u127 Z3134 127)⟩,⟨⟨(R u65 Z443 65),Z4773,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u21 Z1484 21),Z6558,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R (R Z2343 u101 101) u105 105),(R (R Z7375 u37 37) u101 101),(R (R Z2343 u101 101) u105 105),(R (R Z2343 u101 101) u105 105)⟩,Z3394⟩,⟨⟨Z663,Z5060,Z663,Z663⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z6830 u89 89),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u113 Z2515 113),(R Z7694 u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3637⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5239,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R Z1946 u37 37),(R Z7020 u105 105),(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R Z2891 u128 128),(R Z7830 u105 105),(R Z2891 u128 128),(R Z2891 u128 128)⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3878,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u83 Z1024 83),Z5287,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z2010,(R (R Z7074 u37 37) u101 101),Z2010,Z2010⟩,Z2991⟩,⟨⟨Z296,Z4295,Z296,Z296⟩,⟨Z1317,(R Z6198 u74 74),Z1317,Z1317⟩,⟨Z2223,(R (R Z7258 u74 74) u105 105),Z2223,Z2223⟩,(R Z3207 u128 128)⟩,⟨⟨Z548,Z4869,Z548,Z548⟩,⟨(R u96 Z1547 96),(R (R Z6622 u37 37) u101 101),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2388 112),Z7450,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3446⟩,⟨⟨(R Z719 u74 74),Z5122,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1765,Z6885,Z1765,Z1765⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z7733 u37 37) u101 101),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3704⟩⟩,⟨⟨⟨Z182,Z4031,Z182,Z182⟩,⟨(R u21 (R Z1063 u17 17) 21),Z5610,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R u48 Z2041 48),Z7136,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3035⟩,⟨⟨Z330,Z4668,Z330,Z330⟩,⟨(R Z1385 u19 19),Z6294,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨(R u48 Z2249 48),(R Z7280 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z591,Z4919,Z591,Z591⟩,⟨(R u96 Z1601 96),(R Z6731 u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2434 112),(R (R Z7523 u37 37) u101 101),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3512⟩,⟨⟨Z764,Z5178,Z764,Z764⟩,⟨Z1828,(R Z6915 u74 74),Z1828,Z1828⟩,⟨(R u118 Z2780 118),(R (R Z7773 u37 37) u101 101),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3763⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4095,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R Z1142 u85 85),Z5954,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2084,(R Z7157 u105 105),Z2084,Z2084⟩,Z3094⟩,⟨⟨Z377,Z4752,Z377,Z377⟩,⟨(R u96 Z1446 96),(R Z6497 u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2295,(R Z7352 u89 89),Z2295,Z2295⟩,Z3339⟩,⟨⟨(R Z644 u9 9),Z4969,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1640 32),(R (R Z6771 u37 37) u101 101),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2473 112),(R Z7549 u105 105),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3564⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5215,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1863,(R (R Z6993 u37 37) u101 101),Z1863,Z1863⟩,⟨Z2829,(R (R Z7805 u37 37) u101 101),Z2829,Z2829⟩,Z3823⟩⟩,⟨⟨⟨Z275,Z4179,Z275,Z275⟩,⟨(R u96 Z1229 96),Z6077,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2183 u105 105),(R (R Z7204 u74 74) u89 89),(R Z2183 u105 105),(R Z2183 u105 105)⟩,Z3150⟩,⟨⟨Z475,Z4778,Z475,Z475⟩,⟨Z1508,Z6578,Z1508,Z1508⟩,⟨Z2348,Z7387,Z2348,Z2348⟩,Z3412⟩,⟨⟨Z668,Z5065,Z668,Z668⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6840 u37 37) u101 101),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2628,(R Z7702 u89 89),Z2628,Z2628⟩,Z3644⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z5247,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨(R u118 Z1962 118),(R Z7044 u74 74),(R u118 Z1962 118),(R u118 Z1962 118)⟩,(R (R Z2942 u89 89) u105 105),Z3857⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3976,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1029,Z5303,Z1029,Z1029⟩,⟨Z2022,Z7094,Z2022,Z2022⟩,(R Z2997 u114 114)⟩,⟨⟨Z300,Z4444,Z300,Z300⟩,⟨Z1348,(R (R Z6205 u74 74) u105 105),Z1348,Z1348⟩,⟨Z2233,(R Z7264 u74 74),Z2233,Z2233⟩,(R u127 Z3251 127)⟩,⟨⟨(R Z559 u67 67),Z4905,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1557 96),(R (R Z6627 u37 37) u101 101),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2402 48),Z7455,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3455⟩,⟨⟨Z724,Z5139,Z724,Z724⟩,⟨(R (R Z1789 u3 3) u51 51),Z6891,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u49 (R u21 Z2699 21) 49),(R (R (R Z7741 u37 37) u101 101) u105 105),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,Z3730⟩⟩,⟨⟨⟨Z187,Z4052,Z187,Z187⟩,⟨(R u21 (R Z1068 u17 17) 21),Z5712,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨(R u48 Z2048 48),Z7141,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3052⟩,⟨⟨Z340,Z4734,Z340,Z340⟩,⟨(R u83 Z1404 83),Z6342,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R u48 Z2261 48),(R Z7296 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3320⟩,⟨⟨(R Z617 u74 74),Z4924,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u127 (R u96 Z1605 96) 127),Z6739,(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨(R u48 Z2456 48),(R Z7532 u105 105),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3519⟩,⟨⟨Z771,Z5194,Z771,Z771⟩,⟨Z1845,Z6930,Z1845,Z1845⟩,⟨(R u118 (R Z2785 u114 114) 118),(R Z7779 u105 105),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩,Z3769⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z4111,(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨(R u83 Z1181 83),Z5966,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨Z2136,(R Z7178 u74 74),Z2136,Z2136⟩,(R Z3103 u128 128)⟩,⟨⟨Z385,Z4761,Z385,Z385⟩,⟨(R u96 Z1456 96),(R (R Z6506 u89 89) u105 105),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2314,Z7360,Z2314,Z2314⟩,Z3357⟩,⟨⟨Z648,Z4984,Z648,Z648⟩,⟨(R u96 Z1645 96),(R (R Z6785 u37 37) u101 101),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2478 112),Z7561,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3615⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5224,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1867,(R (R (R Z7009 u37 37) u101 101) u105 105),Z1867,Z1867⟩,⟨(R Z2864 u54 54),(R (R Z7813 u37 37) u101 101),(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z3829⟩⟩,⟨⟨⟨Z282,Z4196,Z282,Z282⟩,⟨(R u96 Z1238 96),Z6129,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2187 u74 74) u105 105),(R Z7214 u74 74),(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,(R Z3179 u54 54)⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4792,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R (R Z6602 u37 37) u101 101) u105 105),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2352 48),(R Z7400 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3420⟩,⟨⟨Z676,Z5070,Z676,Z676⟩,⟨Z1723,Z6855,Z1723,Z1723⟩,⟨Z2648,(R (R (R Z7706 u37 37) u89 89) u101 101),Z2648,Z2648⟩,Z3651⟩,⟨⟨Z989,Z5258,Z989,Z989⟩,⟨(R u118 Z1969 118),(R Z7050 u74 74),(R u118 Z1969 118),(R u118 Z1969 118)⟩,Z2962,Z3862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29365 ok29365)
