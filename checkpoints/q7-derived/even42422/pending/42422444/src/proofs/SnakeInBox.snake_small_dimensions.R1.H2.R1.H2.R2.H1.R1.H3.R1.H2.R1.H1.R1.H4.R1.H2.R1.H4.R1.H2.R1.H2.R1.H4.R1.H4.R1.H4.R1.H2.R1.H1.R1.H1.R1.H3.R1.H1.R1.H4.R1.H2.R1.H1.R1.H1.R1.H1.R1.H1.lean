import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s29738 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 837769597188259894) (lf 1204363) (lf 1204363)) (node (lf 16174686353) (lf 8855337975369133785142) (lf 16174686353) (lf 16174686353)) (node (lf 8929206034056162730178) (lf 1157555961688080488) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139105067032763) (lf 84665751076890) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 927837191354310794) (lf 136350381621368) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 138001528610971) (lf 1135023662786642004) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384969) (lf 666610813532012558) (lf 14564384969) (lf 14564384969)) (node (lf 3424553) (lf 1108013059601661988) (lf 3424553) (lf 3424553))) (node (node (lf 102814874558611) (lf 1080949680932519964) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515697) (lf 1071934784021995534) (lf 1515697) (lf 1515697)) (node (lf 1990891) (lf 81366410772500) (lf 1990891) (lf 1990891)) (node (lf 774708755769425936) (lf 7748542345840383574084) (lf 774708755769425936) (lf 774708755769425936))) (node (node (lf 31338833174565) (lf 7822230229749414133804) (lf 31338833174565) (lf 31338833174565)) (node (lf 6241755211) (lf 141300800765988) (lf 6241755211) (lf 6241755211)) (node (lf 1153054011328954544) (lf 909811792090447894) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 927831144039825438))) (node (node (node (lf 11275534480) (lf 927843788759089210) (lf 11275534480) (lf 11275534480)) (node (lf 134153036562613) (lf 8855355991966666555450) (lf 134153036562613) (lf 134153036562613)) (node (lf 119311307530437) (lf 9076437672385918910476) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153060609606975676) (lf 1044919782925025306) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14161240211) (lf 7822131135164449013776) (lf 14161240211) (lf 14161240211)) (node (lf 8389107757) (lf 1117024657439916144) (lf 8389107757) (lf 8389107757)) (node (lf 67626072694811) (lf 1125977980355657742) (lf 67626072694811) (lf 67626072694811)) (node (lf 3539273) (lf 1107993268392067110) (lf 3539273) (lf 3539273))) (node (node (lf 85837127663781805736230924) (lf 7527055295275178770462) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 117111747322053) (lf 1157559254585868308) (lf 117111747322053) (lf 117111747322053)) (node (lf 65978214719560) (lf 909808493555646484) (lf 65978214719560) (lf 65978214719560)) (node (lf 878288798956634136) (lf 1108019656671526982) (lf 878288798956634136) (lf 878288798956634136))) (node (node (lf 4094009381) (lf 900814491930394668) (lf 4094009381) (lf 4094009381)) (node (lf 61028197556295) (lf 130849265991713) (lf 61028197556295) (lf 61028197556295)) (node (lf 136905641074869) (lf 135247849357334) (lf 136905641074869) (lf 136905641074869)) (lf 900812295390167080))) (node (node (node (lf 41784394776589) (lf 927853684363739212) (lf 41784394776589) (lf 41784394776589)) (node (lf 12752191671) (lf 1135009369135480890) (lf 12752191671) (lf 12752191671)) (node (lf 48934106587207) (lf 1107962482066112524) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105597) (lf 9076870025646728658970) (lf 2105597) (lf 2105597))) (node (node (lf 117110136316053) (lf 6862900447727854010392) (lf 117110136316053) (lf 117110136316053)) (node (lf 8523341883) (lf 141296639705100) (lf 8523341883) (lf 8523341883)) (node (lf 8389369947) (lf 78068681326606) (lf 8389369947) (lf 8389369947)) (node (lf 3375473) (lf 1126015363751493670) (lf 3375473) (lf 3375473))) (node (node (lf 52231030431767) (lf 9298239963929923944478) (lf 52231030431767) (lf 52231030431767)) (node (lf 57729796874311) (lf 141302814277654) (lf 57729796874311) (lf 57729796874311)) (node (lf 8389533773) (lf 909808493555761172) (lf 8389533773) (lf 8389533773)) (lf 1134996726496591896)) (node (node (lf 7449485359) (lf 9150666019036560490540) (lf 7449485359) (lf 7449485359)) (node (lf 5436465229) (lf 141304022384690) (lf 5436465229) (lf 5436465229)) (node (lf 69277219209270) (lf 134148203626518) (lf 69277219209270) (lf 69277219209270)) (lf 963864889196724268))) (node (node (node (lf 918828892453732493) (lf 1117009266760155220) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416639157) (lf 9150666036628746534988) (lf 12416639157) (lf 12416639157)) (node (lf 135254427492562) (lf 1071933684510408716) (lf 135254427492562) (lf 135254427492562)) (node (lf 3408153) (lf 107756837699620) (lf 3408153) (lf 3408153))) (node (node (lf 84628054252200188107210772) (lf 7379409283991684235292) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 516145) (lf 141296773808142) (lf 516145) (lf 516145)) (node (lf 778273) (lf 8560172033800502018062) (lf 778273) (lf 778273)) (node (lf 3441021) (lf 134148203790386) (lf 3441021) (lf 3441021))) (node (node (lf 270353) (lf 8855401018067335692328) (lf 270353) (lf 270353)) (node (lf 6040420427) (lf 1157540563290570778) (lf 6040420427) (lf 6040420427)) (node (lf 131957436268718) (lf 1125981278890934292) (lf 131957436268718) (lf 131957436268718)) (lf 1134996726765027356)) (node (node (lf 3288719377) (lf 9150548926545760272430) (lf 3288719377) (lf 3288719377)) (node (lf 14027432081) (lf 141303216980038) (lf 14027432081) (lf 14027432081)) (node (lf 136905775456473) (lf 1098989367538040854) (lf 136905775456473) (lf 136905775456473)) (lf 1080959579020197934)))) (node (node (node (node (lf 1597587) (lf 927848737836482614) (lf 1597587) (lf 1597587)) (node (lf 3892740147) (lf 7896134305132256542774) (lf 3892740147) (lf 3892740147)) (node (lf 8929206034056095482002) (lf 1157559260625666158) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135045110511911098) (lf 1107970178647621658) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 10035389090458612408334) (lf 5829855753602429288464) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1126004373065261210) (lf 9150666042126304673878) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885013) (lf 8781316789903305113614) (lf 16711885013) (lf 16711885013)) (node (lf 3522863) (lf 4698030118) (lf 3522863) (lf 3522863))) (node (node (lf 120409073885339) (lf 6420241643651337650206) (lf 120409073885339) (lf 120409073885339)) (node (lf 2105521) (lf 1157560353694859278) (lf 2105521) (lf 2105521)) (node (lf 1990819) (lf 909808493555531796) (lf 1990819) (lf 1990819)) (node (lf 837759150552727568) (lf 8781695121958818873412) (lf 837759150552727568) (lf 837759150552727568))) (node (node (lf 10920940896786848227364) (lf 819749698637578284) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 5167947789) (lf 141303216980004) (lf 5167947789) (lf 5167947789)) (node (lf 16846348531) (lf 1098962979258581014) (lf 16846348531) (lf 16846348531)) (lf 963877533244899358))) (node (node (node (lf 9597722763) (lf 1080966176089964602) (lf 9597722763) (lf 9597722763)) (node (lf 1098981675520925844) (lf 8855392020763685584954) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 117112149942421) (lf 666609714020384780) (lf 117112149942421) (lf 117112149942421)) (node (lf 69827243728991) (lf 7748515301152875118618) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 46731190542357) (lf 6862963493724590800912) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685107357) (lf 141300800765985) (lf 12685107357) (lf 12685107357)) (node (lf 104576584825608357357895706) (lf 693632412638461966) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3391829) (lf 130849266253862) (lf 3391829) (lf 3391829))) (node (node (lf 103914386137229) (lf 6863008537417445982238) (lf 103914386137229) (lf 103914386137229)) (node (lf 8412670172896167502018) (lf 2550407190) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136905372803241) (lf 1125981278890655764) (lf 136905372803241) (lf 136905372803241)) (node (lf 878297595049787416) (lf 9076870052035007725642) (lf 878297595049787416) (lf 878297595049787416))) (node (node (lf 368653) (lf 9150503889449974857772) (lf 368653) (lf 368653)) (node (lf 61028197523471) (lf 141300398063666) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298276040563618513076) (lf 4697931798) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 963862690173468712))) (node (node (node (lf 112709673787531) (lf 1080976071694614604) (lf 112709673787531) (lf 112709673787531)) (node (lf 135252682408119) (lf 9150512912042392404040) (lf 135252682408119) (lf 135252682408119)) (node (lf 65426915254295) (lf 76969169682444) (lf 65426915254295) (lf 65426915254295)) (node (lf 3449251) (lf 115454224154660) (lf 3449251) (lf 3449251))) (node (node (lf 954862087250813074) (lf 8855148807692109463576) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4228243487) (lf 882794047046451212) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 945833992576614414) (lf 6241820701) (lf 6241820701)) (node (lf 3482023) (lf 1108016358136594470) (lf 3482023) (lf 3482023))) (node (node (lf 86441664369572614550798350) (lf 7379517376979811090472) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12101532535098593321028) (lf 141303619682326) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 8322416716) (lf 1107966880112853012) (lf 8322416716) (lf 8322416716)) (lf 774708756574732316)) (node (node (lf 91277957943850287122137102) (lf 7896026214343152943150) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436448841) (lf 945863679390810145) (lf 5436448841) (lf 5436448841)) (node (lf 1117028513516011702) (lf 945863679390810134) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 94568939765804))) (node (node (node (lf 43433863553039) (lf 981902379597906006) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416622745) (lf 1135019264740130892) (lf 12416622745) (lf 12416622745)) (node (lf 1777753) (lf 1125976880844259340) (lf 1777753) (lf 1777753)) (node (lf 3522841) (lf 1107993268392067108) (lf 3522841) (lf 3522841))) (node (node (lf 14563877013) (lf 8855148809891132719132) (lf 14563877013) (lf 14563877013)) (node (lf 466993) (lf 78073982910478) (lf 466993) (lf 466993)) (node (lf 729121) (lf 7748542316153569624078) (lf 729121) (lf 729121)) (node (lf 3383707) (lf 1107996566926999602) (lf 3383707) (lf 3383707))) (node (node (lf 1319057) (lf 9298239969427482083368) (lf 1319057) (lf 1319057)) (node (lf 113813212455051) (lf 1157560354500165658) (lf 113813212455051) (lf 113813212455051)) (node (lf 1974385) (lf 9002956945263654748180) (lf 1974385) (lf 1974385)) (lf 774708756708950046)) (node (node (lf 7583703085) (lf 1080959576537169966) (lf 7583703085) (lf 7583703085)) (node (lf 8855378520966094717072) (lf 1157540566511796298) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9445854497302812360920) (lf 1098993765584617494) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 819754099167117364)))) (node (node (node (node (lf 581647) (lf 981884785264377910) (lf 581647) (lf 581647)) (node (lf 33538661834789) (lf 8855419040162426601526) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327135158341) (lf 1157562559563251828) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389615733) (lf 84667093270554) (lf 8389615733) (lf 8389615733))) (node (node (lf 11879456911) (lf 5829873768000938803216) (lf 11879456911) (lf 11879456911)) (node (lf 4094124085) (lf 1135024762298269782) (lf 4094124085) (lf 4094124085)) (node (lf 16711884953) (lf 78068681195534) (lf 16711884953) (lf 16711884953)) (node (lf 3440961) (lf 134148203626534) (lf 3440961) (lf 3440961))) (node (node (lf 8043492070650799079562) (lf 7822194193255813709854) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1663171) (lf 141297176690708) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 1098959680723664916) (lf 15638241477) (lf 15638241477)) (node (lf 927848735286345744) (lf 1126010965704917062) (lf 927848735286345744) (lf 927848735286345744))) (node (node (lf 3959808045) (lf 8043618180232095678508) (lf 3959808045) (lf 3959808045)) (node (lf 114362968260804) (lf 141304022384676) (lf 114362968260804) (lf 114362968260804)) (node (lf 68727597867093) (lf 3355738134) (lf 68727597867093) (lf 68727597867093)) (lf 1116982328389730334))) (node (node (node (lf 13624270987) (lf 918844286085726280) (lf 13624270987) (lf 13624270987)) (node (lf 65424767508503) (lf 963872583295090746) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704738771093) (lf 9076464693983683182604) (lf 134704738771093) (lf 134704738771093)) (node (lf 115457138711704186634616894) (lf 1044919782925189146) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 86321931657363) (lf 1080943083862753296) (lf 86321931657363) (lf 86321931657363)) (node (lf 16980091061) (lf 141303619682337) (lf 16980091061) (lf 16980091061)) (node (lf 138003407790235) (lf 9224065669270903930894) (lf 138003407790235) (lf 138003407790235)) (node (lf 3490139) (lf 945866977925742630) (lf 3490139) (lf 3490139))) (node (node (lf 846764701413228684) (lf 7527109338470707314718) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1026937276964839618) (lf 17247387670) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1117024664621449384) (lf 909808493555662868) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 878304192119652376) (lf 9076870068527682142312) (lf 878304192119652376) (lf 878304192119652376))) (node (node (lf 12617908397) (lf 9298086849239174463532) (lf 12617908397) (lf 12617908397)) (node (lf 131405666967695) (lf 115454224252961) (lf 131405666967695) (lf 131405666967695)) (node (lf 9298276040562678857908) (lf 134148203528214) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 783720904101576748))) (node (node (node (lf 95118293082253) (lf 963883580894396494) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825655849) (lf 1080973870188331080) (lf 3825655849) (lf 3825655849)) (node (lf 47834326425623) (lf 1071933684510392332) (lf 47834326425623) (lf 47834326425623)) (node (lf 3383707) (lf 135247849373732) (lf 3383707) (lf 3383707))) (node (node (lf 47830836387863) (lf 8855419023669752184856) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819325103) (lf 945844441829752844) (lf 12819325103) (lf 12819325103)) (node (lf 6376087639) (lf 1107963581577871374) (lf 6376087639) (lf 6376087639)) (node (lf 3424633) (lf 1126035154961088550) (lf 3424633) (lf 3424633))) (node (node (lf 87971601793166) (lf 8043618178033072422952) (lf 87971601793166) (lf 87971601793166)) (node (lf 14564270277) (lf 84664811528218) (lf 14564270277) (lf 14564270277)) (node (lf 1957999) (lf 8781532965983954173972) (lf 1957999) (lf 1957999)) (lf 837759151358033948)) (node (node (lf 130854635831471) (lf 8855274920576303972398) (lf 130854635831471) (lf 130854635831471)) (node (lf 5436416017) (lf 1098986069003108385) (lf 5436416017) (lf 5436416017)) (node (lf 66528440393833) (lf 1107993268392067094) (lf 66528440393833) (lf 66528440393833)) (lf 900815593925050414))) (node (node (node (lf 113809185431691) (lf 117658683949142) (lf 113809185431691) (lf 113809185431691)) (node (lf 16711622809) (lf 9150666037728258162766) (lf 16711622809) (lf 16711622809)) (node (lf 5973401625) (lf 1071933684510670860) (lf 5973401625) (lf 5973401625)) (node (lf 3473693) (lf 134148203790372) (lf 3473693) (lf 3473693))) (node (node (lf 32437673631771) (lf 819740902544556060) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564861) (lf 141296774037518) (lf 1564861) (lf 1564861)) (node (lf 2105561) (lf 8781596013080202592270) (lf 2105561) (lf 2105561)) (node (lf 3506559) (lf 1071984262045827122) (lf 3506559) (lf 3506559))) (node (node (lf 3489988645) (lf 1134999473530830888) (lf 3489988645) (lf 3489988645)) (node (lf 8043708269824413548682) (lf 17247289380) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 111225898279995991730552880) (lf 9076870022348193775636) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 878300893987373086)) (node (node (lf 11879702697) (lf 819754096684089396) (lf 11879702697) (lf 11879702697)) (node (lf 5772050515) (lf 1157560357721391178) (lf 5772050515) (lf 5772050515)) (node (lf 9445854496202495295672) (lf 1099005860212703254) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 927840490224205876)))) (node (node (node (node (lf 11342651537) (lf 100066497904694) (lf 11342651537) (lf 11342651537)) (node (lf 64324987412501) (lf 9298276005921082507318) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135043605) (lf 639588115450806284) (lf 64327135043605) (lf 64327135043605)) (node (lf 114852675792889672658288700) (lf 1107970178647638042) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14027202705) (lf 6641539514444890226704) (lf 14027202705) (lf 14027202705)) (node (lf 4094074925) (lf 9298276025712291807322) (lf 4094074925) (lf 4094074925)) (node (lf 67626206978123) (lf 945833992576483342) (lf 67626206978123) (lf 67626206978123)) (node (lf 3547567) (lf 909834881834975270) (lf 3547567) (lf 3547567))) (node (node (lf 51131384569877) (lf 9150359766565317345310) (lf 51131384569877) (lf 51131384569877)) (node (lf 46184589230149) (lf 1157540562887917588) (lf 46184589230149) (lf 46184589230149)) (node (lf 66528037642313) (lf 693635709831168020) (lf 66528037642313) (lf 66528037642313)) (node (lf 1080953530431176720) (lf 1126015363751493702) (lf 1080953530431176720) (lf 1080953530431176720))) (node (node (lf 475182) (lf 837764097147093036) (lf 475182) (lf 475182)) (node (lf 1695823) (lf 8657616934) (lf 1695823) (lf 1695823)) (node (lf 68177774944340) (lf 115454224138262) (lf 68177774944340) (lf 68177774944340)) (lf 783718705078321192))) (node (node (node (lf 42333143965709) (lf 963880282359513160) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424633258007) (lf 9298239979323086733370) (lf 65424633258007) (lf 65424633258007)) (node (lf 1098997070630109332) (lf 76969169567756) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1056895) (lf 1125984577425817626) (lf 1056895) (lf 1056895))) (node (node (lf 117108525670547) (lf 6198817661073102192664) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564735) (lf 76968028717068) (lf 1564735) (lf 1564735)) (node (lf 137453651968154) (lf 78070023487502) (lf 137453651968154) (lf 137453651968154)) (node (lf 3473761) (lf 1044950569250865190) (lf 3473761) (lf 3473761))) (node (node (lf 52228882915351) (lf 8855274911780210950174) (lf 52228882915351) (lf 52228882915351)) (node (lf 5839118407) (lf 10805100566) (lf 5839118407) (lf 5839118407)) (node (lf 16846282987) (lf 1107966880112754708) (lf 16846282987) (lf 16846282987)) (lf 954852741401444376)) (node (node (lf 103365905588364) (lf 9150548925446248644652) (lf 103365905588364) (lf 103365905588364)) (node (lf 1071971074416656526) (lf 141303216980018) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 66528440148023) (lf 4698030102) (lf 66528440148023) (lf 66528440148023)) (lf 900814494413422636))) (node (node (node (lf 774704907479523466) (lf 113260637438030) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3825639449) (lf 9298086866831360507980) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038939215052822) (lf 882782497342275596) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3457297) (lf 115454224252964) (lf 3457297) (lf 3457297))) (node (node (lf 5838725143) (lf 6198817663272125448220) (lf 5838725143) (lf 5838725143)) (node (lf 12819226783) (lf 1157559254048997388) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 909805195020877838) (lf 6376054815) (lf 6376054815)) (node (lf 3539321) (lf 1107993268392067122) (lf 3539321) (lf 3539321))) (node (node (lf 1318945) (lf 7896107275837910876200) (lf 1318945) (lf 1318945)) (node (lf 1044953874766045380) (lf 84667093229594) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 69826438094895) (lf 1044916484390305812) (lf 69826438094895) (lf 69826438094895)) (lf 954852741669879836)) (node (node (lf 130854635823246) (lf 9298077843139431333934) (lf 130854635823246) (lf 130854635823246)) (node (lf 16174948559) (lf 141300800766022) (lf 16174948559) (lf 16174948559)) (node (lf 113643749955258445145505848) (lf 134148203790358) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 954858789453594670))) (node (node (node (lf 113811198828687) (lf 1135039060579942512) (lf 113811198828687) (lf 113811198828687)) (node (lf 8254873651) (lf 1135020364251758670) (lf 8254873651) (lf 8254873651)) (node (lf 8120901705) (lf 9076870017950147264524) (lf 8120901705) (lf 8120901705)) (node (lf 3440927) (lf 1098989367538040868) (lf 3440927) (lf 3440927))) (node (node (lf 49481915809819) (lf 9298077833243826683932) (lf 49481915809819) (lf 49481915809819)) (node (lf 1548473) (lf 141296774201358) (lf 1548473) (lf 1548473)) (node (lf 1925349) (lf 9003083042754686468110) (lf 1925349) (lf 1925349)) (node (lf 734172510832263184) (lf 1126035154961088562) (lf 734172510832263184) (lf 734172510832263184))) (node (node (lf 3691372583) (lf 8855220876281263800364) (lf 3691372583) (lf 3691372583)) (node (lf 1679437) (lf 107762944606244) (lf 1679437) (lf 1679437)) (node (lf 1153054011731804368) (lf 84664945688598) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 900809546275553310)) (node (node (lf 11879686289) (lf 1080962875072053300) (lf 11879686289) (lf 11879686289)) (node (lf 118211795902611) (lf 1098993765584617505) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727731871803) (lf 1126030756914511894) (lf 68727731871803) (lf 68727731871803)) (lf 1080962877555081268))))) (node (node (node (node (node (lf 1335435) (lf 900819991971561526) (lf 1335435) (lf 1335435)) (node (lf 32439284441139) (lf 9150485880549023481910) (lf 32439284441139) (lf 32439284441139)) (node (lf 8043744303020015894674) (lf 1157559260223012968) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1135045111048913114) (lf 84667093254170) (lf 1135045111048913114) (lf 1135045111048913114))) (node (node (lf 1187857) (lf 138549404876924) (lf 1187857) (lf 1187857)) (node (lf 104466222637210) (lf 8855419057754612645974) (lf 104466222637210) (lf 104466222637210)) (node (lf 16711885015) (lf 7231790287708884205582) (lf 16711885015) (lf 16711885015)) (node (lf 3506473) (lf 1108016358136594468) (lf 3506473) (lf 3506473))) (node (node (lf 120407060603027) (lf 1116978477951549468) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515681) (lf 1071934785297694734) (lf 1515681) (lf 1515681)) (node (lf 1925315) (lf 81367216078868) (lf 1925315) (lf 1925315)) (node (lf 783715955024183312) (lf 9224281871739832057924) (lf 783715955024183312) (lf 783715955024183312))) (node (node (lf 57727112241189) (lf 8855247897879028072492) (lf 57727112241189) (lf 57727112241189)) (node (lf 5167996941) (lf 141301337702436) (lf 5167996941) (lf 5167996941)) (node (lf 16577896691) (lf 945840589646282774) (lf 16577896691) (lf 16577896691)) (lf 954852741804097566))) (node (node (node (lf 13423018128) (lf 954865386523361338) (lf 13423018128) (lf 13423018128)) (node (lf 1098981675520925844) (lf 9150503897146556252218) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 134704738771155) (lf 666609712141336588) (lf 134704738771155) (lf 134704738771155)) (node (lf 140754468946108) (lf 1098962979258777626) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 115459056894099) (lf 7895918111459421437968) (lf 115459056894099) (lf 115459056894099)) (node (lf 8389107741) (lf 1135039055949430896) (lf 8389107741) (lf 8389107741)) (node (lf 67626072629275) (lf 693632410356760590) (lf 67626072629275) (lf 67626072629275)) (node (lf 3359055) (lf 111055641034790) (lf 3359055) (lf 3359055))) (node (node (lf 86322065875085) (lf 7822203200455068467230) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840344261) (lf 141297579147286) (lf 125907840344261) (lf 125907840344261)) (node (lf 65978214719528) (lf 945837291111481364) (lf 65978214719528) (lf 65978214719528)) (node (lf 774708756306296856) (lf 8781596046065551425610) (lf 774708756306296856) (lf 774708756306296856))) (node (node (lf 3020201997) (lf 7600977387255553949740) (lf 3020201997) (lf 3020201997)) (node (lf 43435743043599) (lf 141303619682342) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104664330421) (lf 137447141048342) (lf 139104664330421) (lf 139104664330421)) (lf 918826693899681832))) (node (node (node (lf 41784394874893) (lf 954875282128011340) (lf 41784394874893) (lf 41784394874893)) (node (lf 135252682408119) (lf 8855355999663247949896) (lf 135252682408119) (lf 135252682408119)) (node (lf 65426915254355) (lf 693631311784656908) (lf 65426915254355) (lf 65426915254355)) (node (lf 2105593) (lf 3355754532) (lf 2105593) (lf 2105593))) (node (node (lf 117110136348821) (lf 7526983234382605828120) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228309039) (lf 88520081588236) (lf 4228309039) (lf 4228309039)) (node (lf 6241869853) (lf 882783596853903374) (lf 6241869853) (lf 6241869853)) (node (lf 3408241) (lf 1071984262045827110) (lf 3408241) (lf 3408241))) (node (node (lf 86440483642843358226989070) (lf 1080950780444147742) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 57730333745223) (lf 141303216979990) (lf 57730333745223) (lf 57730333745223)) (node (lf 8389533741) (lf 945837291111596052) (lf 8389533741) (lf 8389533741)) (lf 89620399243288)) (node (node (lf 3154436111) (lf 1080958477025542188) (lf 3154436111) (lf 3154436111)) (node (lf 5436465225) (lf 107756837699617) (lf 5436465225) (lf 5436465225)) (node (lf 136905775308983) (lf 135247849472022) (lf 136905775308983) (lf 136905775308983)) (lf 1080958479508570156))) (node (node (node (lf 1171471) (lf 1135023665269669972) (lf 1171471) (lf 1171471)) (node (lf 12416639145) (lf 9298239989218691383372) (lf 12416639145) (lf 12416639145)) (node (lf 135254427492562) (lf 1107962482066243596) (lf 135254427492562) (lf 135254427492562)) (node (lf 3424537) (lf 945863679390810148) (lf 3424537) (lf 3424537))) (node (node (lf 10330573028833030774806) (lf 7600770212876601507868) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 516129) (lf 693632416597884942) (lf 516129) (lf 516129)) (node (lf 761937) (lf 8781532962685419290638) (lf 761937) (lf 761937)) (node (lf 3506557) (lf 135247849635890) (lf 3506557) (lf 3506557))) (node (node (lf 1319071) (lf 9150548923247225389096) (lf 1319071) (lf 1319071)) (node (lf 6040436811) (lf 1157552657918656538) (lf 6040436811) (lf 6040436811)) (node (lf 1080995317913600174) (lf 8781559987581718446100) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 89620667678748)) (node (node (lf 7583703087) (lf 963865986225324078) (lf 7583703087) (lf 7583703087)) (node (lf 16174948553) (lf 141303619682374) (lf 16174948553) (lf 16174948553)) (node (lf 136905641238745) (lf 1107996566926999574) (lf 136905641238745) (lf 136905641238745)) (lf 1116988376039227438)))) (node (node (node (node (lf 106663500726410) (lf 954863187500105782) (lf 106663500726410) (lf 106663500726410)) (node (lf 3892756531) (lf 9150512902146787754038) (lf 3892756531) (lf 3892756531)) (node (lf 1744981) (lf 1157560360137310318) (lf 1744981) (lf 1744981)) (node (lf 9298289549712696230074) (lf 1125984577425539098) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10035389090458612408332) (lf 6346364587667236257808) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 137451571470490) (lf 9298239994716249522262) (lf 137451571470490) (lf 137451571470490)) (node (lf 14564368537) (lf 693632409685639182) (lf 14564368537) (lf 14564368537)) (node (lf 3359031) (lf 111055640870950) (lf 3359031) (lf 3359031))) (node (node (lf 120407194820755) (lf 6641602572536254922782) (lf 120407194820755) (lf 120407194820755)) (node (lf 2105505) (lf 1157562552718147598) (lf 2105505) (lf 2105505)) (node (lf 1597603) (lf 945837291111366676) (lf 1597603) (lf 1597603)) (node (lf 900809545336029200) (lf 945866977925742662) (lf 900809545336029200) (lf 900809545336029200))) (node (node (lf 15637815465) (lf 7527109346167288709164) (lf 15637815465) (lf 15637815465)) (node (lf 114912724082885) (lf 141303619682340) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577880275) (lf 1107970178647539734) (lf 16577880275) (lf 16577880275)) (lf 981874339568369694))) (node (node (node (lf 10403029131) (lf 1116994973108994106) (lf 10403029131) (lf 10403029131)) (node (lf 1499191) (lf 8043744288718243676218) (lf 1499191) (lf 1499191)) (node (lf 134704470319253) (lf 666609715362562060) (lf 134704470319253) (lf 134704470319253)) (node (lf 69826975227967) (lf 9224254827052323602458) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 46732801155093) (lf 819734305474789392) (lf 46732801155093) (lf 46732801155093)) (node (lf 16980091067) (lf 141301337702433) (lf 16980091067) (lf 16980091067)) (node (lf 138003407855819) (lf 7453178238191565750286) (lf 138003407855819) (lf 138003407855819)) (node (lf 3424597) (lf 134148203790374) (lf 3424597) (lf 3424597))) (node (node (lf 6936696433977169445004) (lf 7896026205547059920926) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 954875284611965122) (lf 10804838422) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 132506789159081) (lf 81367216209940) (lf 132506789159081) (lf 132506789159081)) (node (lf 810737553325326360) (lf 8781695129655400267858) (lf 810737553325326360) (lf 810737553325326360))) (node (node (lf 4094009381) (lf 9298077842039919706156) (lf 4094009381) (lf 4094009381)) (node (lf 100949364644900102929432590) (lf 17247551538) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9298276040563618382004) (lf 111055640772630) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 1080956280485314600))) (node (node (node (lf 95118293049483) (lf 1117004868713644108) (lf 95118293049483) (lf 95118293049483)) (node (lf 16510337207) (lf 8855401035659521736776) (lf 16510337207) (lf 16510337207)) (node (lf 65427317907539) (lf 882782497342259212) (lf 65427317907539) (lf 65427317907539)) (node (lf 3482023) (lf 127550328455204) (lf 3482023) (lf 3482023))) (node (node (lf 954862087519248530) (lf 6715425574329711493144) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8523341871) (lf 1157532865769537548) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 1044913185855160334) (lf 8389369933) (lf 8389369933)) (node (lf 3506545) (lf 1126030756914511910) (lf 3506545) (lf 3506545))) (node (node (lf 86441664369572614550765582) (lf 8855256902879259574312) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 128107132035269) (lf 135247849332758) (lf 128107132035269) (lf 128107132035269)) (node (lf 8322416684) (lf 1125981278890770452) (lf 8322416684) (lf 8322416684)) (lf 783715955829489692)) (node (node (lf 131403519221903) (lf 9150404811357684154414) (lf 131403519221903) (lf 131403519221903)) (node (lf 7583965261) (lf 1157540566109143108) (lf 7583965261) (lf 7583965261)) (node (lf 136356019486902) (lf 1044942872669356054) (lf 136356019486902) (lf 136356019486902)) (lf 810743601377476654))) (node (node (node (lf 5301985295) (lf 1080981569252753494) (lf 5301985295) (lf 5301985295)) (node (lf 16711622837) (lf 8855392031758801862734) (lf 16711622837) (lf 16711622837)) (node (lf 5973401685) (lf 8560172032700990390284) (lf 5973401685) (lf 5973401685)) (node (lf 3375389) (lf 111055641034788) (lf 3375389) (lf 3375389))) (node (node (lf 14564139161) (lf 9150296715071022415900) (lf 14564139161) (lf 14564139161)) (node (lf 466977) (lf 141296773922830) (lf 466977) (lf 466977)) (node (lf 663585) (lf 8560199055398266290190) (lf 663585) (lf 663585)) (node (lf 3408255) (lf 1044950569250865202) (lf 3408255) (lf 3408255))) (node (node (lf 29140078370853) (lf 1080956278002286632) (lf 29140078370853) (lf 29140078370853)) (node (lf 129207314784459) (lf 1157562553523453978) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584211049) (lf 9224317874148572020756) (lf 7584211049) (lf 7584211049)) (lf 878296495940796446)) (node (node (lf 7583703081) (lf 1116988373556199470) (lf 7583703081) (lf 7583703081)) (node (lf 1728595) (lf 1157552661139882058) (lf 1728595) (lf 1728595)) (node (lf 9445854497302812360888) (lf 1108000964973576214) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 837768497676632116)))) (node (node (node (node (lf 319511) (lf 1080963977066709046) (lf 319511) (lf 319511)) (node (lf 64325524299827) (lf 981884782781349942) (lf 64325524299827) (lf 64325524299827)) (node (lf 46734814781461) (lf 1157562559697469558) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615709) (lf 909811792090546202) (lf 8389615709) (lf 8389615709))) (node (node (lf 14026940559) (lf 6198817656675055681552) (lf 14026940559) (lf 14026940559)) (node (lf 4094124077) (lf 9150666044325327929434) (lf 4094124077) (lf 4094124077)) (node (lf 9150562459341049888920) (lf 882783596853772302) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3473729) (lf 135247849472038) (lf 3473729) (lf 3473729))) (node (node (lf 8043618171440365453450) (lf 7895981169550786134046) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1728707) (lf 882786895388745748) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 1107966880112623636) (lf 16443547845) (lf 16443547845)) (node (lf 954852740864573456) (lf 1044950569250865222) (lf 954852740864573456) (lf 954852740864573456))) (node (node (lf 3892690988) (lf 8855274919476792344620) (lf 3892690988) (lf 3892690988)) (node (lf 936861435992506508) (lf 17247387686) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 68727597867061) (lf 107756703219734) (lf 68727597867061) (lf 68727597867061)) (lf 1134996726899245086))) (node (node (node (lf 13624369291) (lf 918844288233209928) (lf 13624369291) (lf 13624369291)) (node (lf 34638307680295) (lf 8855419042361449857082) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704470204565) (lf 693631310174011404) (lf 134704470204565) (lf 134704470204565)) (node (lf 115457138711704186097745982) (lf 1071941381092065306) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 99516071190675) (lf 1134986279391297552) (lf 99516071190675) (lf 99516071190675)) (node (lf 12684992669) (lf 141303753916449) (lf 12684992669) (lf 12684992669)) (node (lf 137453652033738) (lf 78067876003854) (lf 137453652033738) (lf 137453652033738)) (node (lf 3375457) (lf 1071967769371164710) (lf 3375457) (lf 3375457))) (node (node (lf 846764701413179532) (lf 7822257243650597011486) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 47834058006599) (lf 107756703195158) (lf 47834058006599) (lf 47834058006599)) (node (lf 1080992018976014504) (lf 945837291111497748) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 900809545872900120) (lf 9224480053213180903534) (lf 900809545872900120) (lf 900809545872900120))) (node (node (lf 11812577420) (lf 927836089694666796) (lf 11812577420) (lf 11812577420)) (node (lf 131405532717199) (lf 141301337702450) (lf 131405532717199) (lf 131405532717199)) (node (lf 2023543) (lf 135247849373718) (lf 2023543) (lf 2023543)) (lf 810742501865848876))) (node (node (node (lf 112710479126669) (lf 981897979403911246) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825655833) (lf 1117002667207360584) (lf 3825655833) (lf 3825655833)) (node (lf 65426781003799) (lf 1098955282677268492) (lf 65426781003799) (lf 65426781003799)) (node (lf 3375377) (lf 107756703334436) (lf 3375377) (lf 3375377))) (node (node (lf 3691192343) (lf 1080947481909264408) (lf 3691192343) (lf 3691192343)) (node (lf 12819325087) (lf 1157540562351046668) (lf 12819325087) (lf 12819325087)) (node (lf 8523604059) (lf 1125977980355788814) (lf 8523604059) (lf 8523604059)) (node (lf 3449251) (lf 107756837699634) (lf 3449251) (lf 3449251))) (node (node (lf 104464343359642) (lf 9297996775047603634216) (lf 104464343359642) (lf 104464343359642)) (node (lf 15638012101) (lf 141297579229210) (lf 15638012101) (lf 15638012101)) (node (lf 69826572574799) (lf 9224254823753788719124) (lf 69826572574799) (lf 69826572574799)) (lf 900809546141335580)) (node (node (lf 130853696299150) (lf 9297996778346138517550) (lf 130853696299150) (lf 130853696299150)) (node (lf 7583965201) (lf 1157559257807093828) (lf 7583965201) (lf 7583965201)) (node (lf 66528440295481) (lf 111055641034774) (lf 66528440295481) (lf 66528440295481)) (lf 918829992434565166))) (node (node (node (lf 96217938927759) (lf 119857707204698) (lf 96217938927759) (lf 96217938927759)) (node (lf 1531963) (lf 9298239990318203011150) (lf 1531963) (lf 1531963)) (node (lf 5973385289) (lf 8781596011980690964492) (lf 5973385289) (lf 5973385289)) (node (lf 3490077) (lf 135247849635876) (lf 3490077) (lf 3490077))) (node (node (lf 50029859676187) (lf 8855274910680699322396) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564857) (lf 882783596853862414) (lf 1564857) (lf 1564857)) (node (lf 1777825) (lf 9224317870850037137422) (lf 1777825) (lf 1777825)) (node (lf 3539327) (lf 1108013059601662002) (lf 3539327) (lf 3539327))) (node (node (lf 3490021413) (lf 6862972516317008347180) (lf 3490021413) (lf 3490021413)) (node (lf 8634004080183119200394) (lf 3355738145) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507192074449) (lf 9076897043945958047764) (lf 132507192074449) (lf 132507192074449)) (lf 819744752982736926)) (node (node (lf 11879702673) (lf 7896161325630509187124) (lf 11879702673) (lf 11879702673)) (node (lf 6040485971) (lf 1157562556744679498) (lf 6040485971) (lf 6040485971)) (node (lf 2056315) (lf 1108013059601661974) (lf 2056315) (lf 2056315)) (lf 954862087988478004)))) (node (node (node (node (lf 13490135185) (lf 107214598553654) (lf 13490135185) (lf 13490135185)) (node (lf 64324987297813) (lf 1116992771602710582) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762089264516544363790356) (lf 639588116256112652) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139105067245757) (lf 1125984577425555482) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 7674638256168252850316) (lf 6862900443329807499280) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094074909) (lf 1117012562812010586) (lf 4094074909) (lf 4094074909)) (node (lf 67626341195859) (lf 1044913185855029262) (lf 67626341195859) (lf 67626341195859)) (node (lf 3424585) (lf 945863679390810150) (lf 3424585) (lf 3424585))) (node (node (lf 85837127537679366701088780) (lf 9297933719155262193694) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 5100863557) (lf 1044916484390002708) (lf 5100863557) (lf 5100863557)) (node (lf 66528037642281) (lf 81367216193556) (lf 66528037642281) (lf 66528037642281)) (node (lf 89619862372368) (lf 1071984262045827142) (lf 89619862372368) (lf 89619862372368))) (node (node (lf 1417261) (lf 7527172396562072010796) (lf 1417261) (lf 1417261)) (node (lf 44535523139655) (lf 141300800765990) (lf 44535523139655) (lf 44535523139655)) (node (lf 68177573347380) (lf 127550328438806) (lf 68177573347380) (lf 68177573347380)) (lf 810740302842593320))) (node (node (node (lf 42334217707533) (lf 1080973872671359048) (lf 42334217707533) (lf 42334217707533)) (node (lf 65425170161703) (lf 1080966173606936634) (lf 65425170161703) (lf 65425170161703)) (node (lf 1098995421161226388) (lf 76970511745036) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1056893) (lf 9224281848650087874586) (lf 1056893) (lf 1056893))) (node (node (lf 117110136283283) (lf 6346391613663047041048) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228341815) (lf 76974471168012) (lf 4228341815) (lf 4228341815)) (node (lf 1126020317460381850) (lf 909805195020763150) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3490145) (lf 1071972167417741350) (lf 3490145) (lf 3490145))) (node (node (lf 52228882915343) (lf 9297996769550045495326) (lf 52228882915343) (lf 52228882915343)) (node (lf 47284235075655) (lf 17247551510) (lf 47284235075655) (lf 47284235075655)) (node (lf 16040943819) (lf 1125981278890672148) (lf 16040943819) (lf 16040943819)) (lf 963859940656201752)) (node (node (lf 1433647) (lf 9298122878036193493036) (lf 1433647) (lf 1433647)) (node (lf 130855844044942) (lf 141303619682354) (lf 130855844044942) (lf 130855844044942)) (node (lf 69826975031351) (lf 111055640870934) (lf 69826975031351) (lf 69826975031351)) (lf 918828892922937388))) (node (node (node (lf 918820095555379338) (lf 963886879429279828) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8120639541) (lf 9298113888429124780108) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415315) (lf 76970511876108) (lf 135804250415315) (lf 135804250415315)) (node (lf 3490065) (lf 127550328553508) (lf 3490065) (lf 3490065))) (node (node (lf 47832447049751) (lf 6346391615862070296604) (lf 47832447049751) (lf 47832447049751)) (node (lf 860289795624386718) (lf 1157560353560641548) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8523604047) (lf 1071934784022134798) (lf 8523604047) (lf 8523604047)) (node (lf 3375485) (lf 111055641034802) (lf 3375485) (lf 3375485))) (node (node (lf 270367) (lf 900812292907139112) (lf 270367) (lf 270367)) (node (lf 1663051) (lf 84671052955674) (lf 1663051) (lf 1663051)) (node (lf 61580100878382) (lf 1071938082557181972) (lf 61580100878382) (lf 61580100878382)) (lf 963859940924637212)) (node (node (lf 1450033) (lf 8855364992568851546158) (lf 1450033) (lf 1450033)) (node (lf 14027448465) (lf 141301337702470) (lf 14027448465) (lf 14027448465)) (node (lf 113643749955257345633878072) (lf 135247849635862) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 963865988708352046))) (node (node (node (lf 783713206245908618) (lf 131952335110256) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 67623924949019) (lf 9150666041026793046100) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973286937) (lf 666610811652964366) (lf 5973286937) (lf 5973286937)) (node (lf 3473695) (lf 1044950569250865188) (lf 3473695) (lf 3473695))) (node (node (lf 87421711769747) (lf 9298113862040845713436) (lf 87421711769747) (lf 87421711769747)) (node (lf 1548465) (lf 1157536164438687758) (lf 1548465) (lf 1548465)) (node (lf 1990885) (lf 9224443971639603740686) (lf 1990885) (lf 1990885)) (node (lf 734173610343907344) (lf 945863679390826564) (lf 734173610343907344) (lf 734173610343907344))) (node (node (lf 29689901285415) (lf 9297942734051098345516) (lf 29689901285415) (lf 29689901285415)) (node (lf 5436448843) (lf 141300398063652) (lf 5436448843) (lf 5436448843)) (node (lf 1153054011731804336) (lf 84665750994966) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 900827138461597726)) (node (node (lf 16174686381) (lf 1135006070600597556) (lf 16174686381) (lf 16174686381)) (node (lf 133605361361107) (lf 1157559258746617938) (lf 133605361361107) (lf 133605361361107)) (node (lf 69827243499579) (lf 1108019656671526934) (lf 69827243499579) (lf 69827243499579)) (lf 1116991674574110772))))) (node (node (node (node (node (lf 1597579) (lf 918834390481076278) (lf 1597579) (lf 1597579)) (node (lf 31889461510195) (lf 900819989488533558) (lf 31889461510195) (lf 31889461510195)) (node (lf 8929188018558074372242) (lf 1157560359734657128) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135045111048913082) (lf 1044919782924910618) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 10035244966473436872716) (lf 138551552360572) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 137451705696443) (lf 9298140915524447191126) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564384921) (lf 7748299121773691174926) (lf 14564384921) (lf 14564384921)) (node (lf 3522857) (lf 1126035154961088548) (lf 3522857) (lf 3522857))) (node (node (lf 102814874558603) (lf 1134992876461064220) (lf 102814874558603) (lf 102814874558603)) (node (lf 2105529) (lf 1157555955648282638) (lf 2105529) (lf 2105529)) (node (lf 1925283) (lf 882786895388655636) (lf 1925283) (lf 1925283)) (node (lf 810737552788455440) (lf 8560235113882099269700) (lf 810737552788455440) (lf 810737552788455440))) (node (node (lf 57728185999397) (lf 9150395803058917769260) (lf 57728185999397) (lf 57728185999397)) (node (lf 5436448837) (lf 127550328438817) (lf 5436448837) (lf 5436448837)) (node (lf 16846332147) (lf 1044919782924828694) (lf 16846332147) (lf 16846332147)) (lf 954870333990141982))) (node (node (node (lf 13423149200) (lf 963872585778118714) (lf 13423149200) (lf 13423149200)) (node (lf 134152768102548) (lf 8855364999165921312826) (lf 134152768102548) (lf 134152768102548)) (node (lf 119311307530389) (lf 666609713080860684) (lf 119311307530389) (lf 119311307530389)) (node (lf 140754468896956) (lf 1107970178647736346) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 1220629) (lf 8043492064049366286352) (lf 1220629) (lf 1220629)) (node (lf 12685107381) (lf 1135043453995942008) (lf 12685107381) (lf 12685107381)) (node (lf 104576584825608357357961290) (lf 693632410490978318) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3457359) (lf 115454224416806) (lf 3457359) (lf 3457359))) (node (node (lf 103914386186389) (lf 6715425577628246376478) (lf 103914386186389) (lf 103914386186389)) (node (lf 125908377215173) (lf 2416189462) (lf 125908377215173) (lf 125908377215173)) (node (lf 61579698176040) (lf 1044916484390027284) (lf 61579698176040) (lf 61579698176040)) (node (lf 878296495538143256) (lf 8781695125257353756746) (lf 878296495538143256) (lf 878296495538143256))) (node (node (lf 368677) (lf 7896125292435443646508) (lf 368677) (lf 368677)) (node (lf 61029271330891) (lf 141303753916454) (lf 61029271330891) (lf 61029271330891)) (node (lf 134705544077493) (lf 3355754518) (lf 134705544077493) (lf 134705544077493)) (lf 927833893154439208))) (node (node (node (lf 86321394720907) (lf 963882481382768716) (lf 86321394720907) (lf 86321394720907)) (node (lf 135252682408119) (lf 9298077857433082495048) (lf 135252682408119) (lf 135252682408119)) (node (lf 65426915254343) (lf 9224065668171392303116) (lf 65426915254343) (lf 65426915254343)) (node (lf 2105585) (lf 107756703236132) (lf 2105585) (lf 2105585))) (node (node (lf 810733705035423890) (lf 7600770210677578252312) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4228309023) (lf 76974471397388) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 78070023503886) (lf 6241820749) (lf 6241820749)) (node (lf 3441009) (lf 1108013059601661990) (lf 3441009) (lf 3441009))) (node (node (lf 86441664234464075638292494) (lf 1134993975972691998) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12101460473106039095364) (lf 134148203487254) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 7583932461) (lf 1071938082557018132) (lf 7583932461) (lf 7583932461)) (lf 734173611149213724)) (node (node (lf 7449468967) (lf 1116987274044571692) (lf 7449468967) (lf 7449468967)) (node (lf 7583965263) (lf 141300398080068) (lf 7583965263) (lf 7583965263)) (node (lf 136356019716310) (lf 137447141163030) (lf 136356019716310) (lf 136356019716310)) (lf 1116987276527599660))) (node (node (node (lf 25840603766799) (lf 116559172321364) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639129) (lf 1080976069211586636) (lf 12416639129) (lf 12416639129)) (node (lf 16510550231) (lf 1098955282677383180) (lf 16510550231) (lf 16510550231)) (node (lf 3473689) (lf 1044942872669356068) (lf 3473689) (lf 3473689))) (node (node (lf 10330573028833030774804) (lf 7822131141761518780444) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 499761) (lf 1157509776159227918) (lf 499761) (lf 499761)) (node (lf 761889) (lf 1044913185855422478) (lf 761889) (lf 761889)) (node (lf 3539325) (lf 137447141326898) (lf 3539325) (lf 3539325))) (node (node (lf 1319069) (lf 9298140890235679752232) (lf 1319069) (lf 1319069)) (node (lf 120410416455883) (lf 1157555956453589018) (lf 120410416455883) (lf 120410416455883)) (node (lf 131957436039342) (lf 8560235087493820203028) (lf 131957436039342) (lf 131957436039342)) (lf 756694358199435294)) (node (node (lf 3288703017) (lf 9150666020136072118318) (lf 3288703017) (lf 3288703017)) (node (lf 14027399313) (lf 141303753916486) (lf 14027399313) (lf 14027399313)) (node (lf 136905641238713) (lf 1126010965704917014) (lf 136905641238713) (lf 136905641238713)) (lf 1135002774548742190)))) (node (node (node (node (lf 188431) (lf 963870386754863158) (lf 188431) (lf 188431)) (node (lf 1482805) (lf 954863185017077814) (lf 1482805) (lf 1482805)) (node (lf 48933972369477) (lf 1157562559160598638) (lf 48933972369477) (lf 48933972369477)) (node (lf 1130536563082215610) (lf 84665751093274) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 9731956877) (lf 6420151563962208682000) (lf 9731956877) (lf 9731956877)) (node (lf 137451705688218) (lf 1080981566769725526) (lf 137451705688218) (lf 137451705688218)) (node (lf 16711885001) (lf 78067741671438) (lf 16711885001) (lf 16711885001)) (node (lf 3375425) (lf 115454224252966) (lf 3375425) (lf 3375425))) (node (node (lf 120409073901723) (lf 7379472335485979164702) (lf 120409073901723) (lf 120409073901723)) (node (lf 9445588753034933305504) (lf 141297176461332) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1089999767986520226) (lf 1044916484389912596) (lf 1089999767986520226) (lf 1089999767986520226)) (node (lf 918823943845543952) (lf 1044946171204288582) (lf 918823943845543952) (lf 918823943845543952))) (node (node (lf 15637881001) (lf 7600896322462261133356) (lf 15637881001) (lf 15637881001)) (node (lf 114912724082829) (lf 141303753916452) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846315731) (lf 1125984577425457174) (lf 16846315731) (lf 16846315731)) (lf 981891931754414110))) (node (node (node (lf 13624254603) (lf 1135009371618508858) (lf 13624254603) (lf 13624254603)) (node (lf 31339772796967) (lf 8855401027962940342330) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704738771141) (lf 8781316788803793485836) (lf 134704738771141) (lf 134704738771141)) (node (lf 115457138711704186634747998) (lf 909811792090808346) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 46732801187861) (lf 837748703984304144) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058221) (lf 141302814277665) (lf 12685058221) (lf 12685058221)) (node (lf 120410684874907) (lf 7748326143371455447054) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424599) (lf 135247849635878) (lf 3424599) (lf 3424599))) (node (node (lf 720662262378037388) (lf 819742002056183838) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1026932878649893058) (lf 8657354774) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 136904835670185) (lf 882786895388786708) (lf 136904835670185) (lf 136904835670185)) (node (lf 819744752580083736) (lf 9076870056433054236754) (lf 819744752580083736) (lf 819744752580083736))) (node (node (lf 3020201997) (lf 918828890439909420) (lf 3020201997) (lf 3020201997)) (node (lf 131405666967755) (lf 111055640870945) (lf 131405666967755) (lf 131405666967755)) (node (lf 9150688575524852891828) (lf 115454224154646) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 1116985077504344104))) (node (node (node (lf 112710479093899) (lf 1135019267223158860) (lf 112710479093899) (lf 112710479093899)) (node (lf 1515577) (lf 9150548940839411433544) (lf 1515577) (lf 1515577)) (node (lf 52232641470487) (lf 76970511859724) (lf 52232641470487) (lf 52232641470487)) (node (lf 3514795) (lf 130849265991716) (lf 3514795) (lf 3514795))) (node (node (lf 954862087519273109) (lf 7896017195049270280216) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 8523341855) (lf 76970511835148) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 1071934784022036494) (lf 6241755165) (lf 6241755165)) (node (lf 3375481) (lf 1108019656671526950) (lf 3375481) (lf 3375481))) (node (node (lf 105014032031887) (lf 9150404808059149271080) (lf 105014032031887) (lf 105014032031887)) (node (lf 14027399365) (lf 141303753916438) (lf 14027399365) (lf 14027399365)) (node (lf 7516815404) (lf 882786895523250196) (lf 7516815404) (lf 7516815404)) (lf 810737553593761820)) (node (node (lf 131404458745999) (lf 819750798149206062) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436448785) (lf 1157552660737228868) (lf 5436448785) (lf 5436448785)) (node (lf 135805928128694) (lf 1071964470836232214) (lf 135805928128694) (lf 135805928128694)) (lf 819750800632234030))) (node (node (node (lf 43433863667727) (lf 1117010366271782998) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416524441) (lf 9150548944137946316878) (lf 12416524441) (lf 12416524441)) (node (lf 5973401673) (lf 9076680866765797359628) (lf 5973401673) (lf 5973401673)) (node (lf 3391773) (lf 115454224416804) (lf 3391773) (lf 3391773))) (node (node (lf 972878685320454292) (lf 711654511487467548) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 401441) (lf 78073982926862) (lf 401441) (lf 401441)) (node (lf 106390194915959185433296928) (lf 8781559984283183562766) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3441023) (lf 1098993765584617522) (lf 3441023) (lf 3441023))) (node (node (lf 28590255439909) (lf 9298275998224501112872) (lf 28590255439909) (lf 28590255439909)) (node (lf 120410282221707) (lf 2550431777) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584161873) (lf 9076843000750429503508) (lf 7584161873) (lf 7584161873)) (lf 783715955963707422)) (node (node (lf 7583703057) (lf 1135002772065714222) (lf 7583703057) (lf 7583703057)) (node (lf 50033618231379) (lf 1157555959674814538) (lf 50033618231379) (lf 50033618231379)) (node (lf 9445854497302812229816) (lf 1126015363751493654) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 900818892459933748)))) (node (node (node (node (lf 581655) (lf 1116992774085738550) (lf 581655) (lf 581655)) (node (lf 29140480991253) (lf 9150666024534118629430) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135158293) (lf 5682236762817187397644) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615677) (lf 945840589646381082) (lf 8389615677) (lf 8389615677))) (node (node (lf 11879456909) (lf 6346391609265000529936) (lf 11879456909) (lf 11879456909)) (node (lf 4094124061) (lf 9298239996915272777818) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 78070023372814) (lf 1794139) (lf 1794139)) (node (lf 3506497) (lf 137447141163046) (lf 3506497) (lf 3506497))) (node (node (lf 8043618172539877081226) (lf 8043555122140730982430) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1613893) (lf 909808493555621908) (lf 1613893) (lf 1613893)) (node (lf 134155989721284) (lf 1125981278890541076) (lf 134155989721284) (lf 134155989721284)) (node (lf 963859940119330832) (lf 1098993765584617542) (lf 963859940119330832) (lf 963859940119330832))) (node (node (lf 376876) (lf 9150422824656682041388) (lf 376876) (lf 376876)) (node (lf 114362968260748) (lf 141300398063654) (lf 114362968260748) (lf 114362968260748)) (node (lf 66528305913909) (lf 4697915414) (lf 66528305913909) (lf 66528305913909)) (lf 89620801896478))) (node (node (node (lf 1155085) (lf 927851485340483656) (lf 1155085) (lf 1155085)) (node (lf 30239992635415) (lf 9150566947541339553850) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098997070630109380) (lf 76968230043660) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 115457138711701987074490430) (lf 1098962979258941466) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 117108257235091) (lf 5829873772398985314328) (lf 117108257235091) (lf 117108257235091)) (node (lf 16980091053) (lf 639588115115261964) (lf 16980091053) (lf 16980091053)) (node (lf 120410617757850) (lf 78068681310222) (lf 120410617757850) (lf 120410617757850)) (node (lf 3408225) (lf 1107996566926999590) (lf 3408225) (lf 3408225))) (node (node (lf 1302559) (lf 7896044219945569435678) (lf 1302559) (lf 1302559)) (node (lf 5302198343) (lf 107760797122582) (lf 5302198343) (lf 5302198343)) (node (lf 1117020815994978472) (lf 1071938082556919828) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 918823944382414872) (lf 9224480056511715786868) (lf 918823944382414872) (lf 918823944382414872))) (node (node (lf 103365905588364) (lf 9298113870836938735660) (lf 103365905588364) (lf 103365905588364)) (node (lf 130855844045002) (lf 127550328553505) (lf 130855844045002) (lf 130855844045002)) (node (lf 69827109511255) (lf 137447141064726) (lf 69827109511255) (lf 69827109511255)) (lf 819749701120606252))) (node (node (node (lf 112711552868493) (lf 1080977171206242382) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120639543) (lf 1135017065716875336) (lf 8120639543) (lf 8120639543)) (node (lf 65427317907527) (lf 1107962482066227212) (lf 65427317907527) (lf 65427317907527)) (node (lf 3408145) (lf 4698030116) (lf 3408145) (lf 3408145))) (node (node (lf 47832447000599) (lf 1116976278928293912) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819292335) (lf 1157552656979132428) (lf 12819292335) (lf 12819292335)) (node (lf 6376087583) (lf 882783596854001678) (lf 6376087583) (lf 6376087583)) (node (lf 3473785) (lf 945863679390810162) (lf 3473785) (lf 3473785))) (node (node (lf 855771900802187406) (lf 837761898123837480) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 15638077641) (lf 141297579343898) (lf 15638077641) (lf 15638077641)) (node (lf 69826572574767) (lf 909808493555925012) (lf 69826572574767) (lf 69826572574767)) (lf 918823944650850332)) (node (node (lf 1071961176731410574) (lf 837765196658720814) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027448525) (lf 1157560357318737988) (lf 14027448525) (lf 14027448525)) (node (lf 66528306077785) (lf 115454224416790) (lf 66528306077785) (lf 66528306077785)) (lf 927837191689322542))) (node (node (node (lf 113810124972175) (lf 1117024659922944112) (lf 113810124972175) (lf 113810124972175)) (node (lf 4228341811) (lf 1080977168723214414) (lf 4228341811) (lf 4228341811)) (node (lf 8120901717) (lf 8781695091172493295628) (lf 8120901717) (lf 8120901717)) (node (lf 3359007) (lf 137447141326884) (lf 3359007) (lf 3359007))) (node (node (lf 50031738724379) (lf 837755301054070812) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564849) (lf 882794047180668942) (lf 1564849) (lf 1564849)) (node (lf 2105553) (lf 8781695092272004923406) (lf 2105553) (lf 2105553)) (node (lf 734170311808974864) (lf 1108016358136594482) (lf 734170311808974864) (lf 734170311808974864))) (node (node (lf 30239724216359) (lf 7600842279266732589100) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058123378647646346) (lf 17247387684) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507192074417) (lf 9224470996535902896148) (lf 132507192074417) (lf 132507192074417)) (lf 837759151492251678)) (node (node (lf 16174686383) (lf 8855419039062914973748) (lf 16174686383) (lf 16174686383)) (node (lf 6040502355) (lf 1157552661676752978) (lf 6040502355) (lf 6040502355)) (node (lf 69827377979483) (lf 1099009158747635734) (lf 69827377979483) (lf 69827377979483)) (lf 963869287243235380)))) (node (node (node (node (lf 13490266257) (lf 900822190994817082) (lf 13490266257) (lf 13490266257)) (node (lf 134702591025301) (lf 1135007170112225334) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400632852) (lf 8781289767206029213708) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140754468946164) (lf 882790193923768346) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 10403094675) (lf 7379409277394614468624) (lf 10403094675) (lf 10403094675)) (node (lf 8389107765) (lf 1135026961321525338) (lf 8389107765) (lf 8389107765)) (node (lf 67626072694859) (lf 1071934784021905422) (lf 67626072694859) (lf 67626072694859)) (node (lf 3457353) (lf 1071964470836232230) (lf 3457353) (lf 3457353))) (node (node (lf 85837127663781805736280084) (lf 774706005782396958) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5637734469) (lf 1157552657516003348) (lf 5637734469) (lf 5637734469)) (node (lf 62129453998121) (lf 882786895388770324) (lf 62129453998121) (lf 62129453998121)) (node (lf 734172511369134104) (lf 1099009158747635782) (lf 734172511369134104) (lf 734172511369134104))) (node (node (lf 3288703013) (lf 7896107278036934131756) (lf 3288703013) (lf 3288703013)) (node (lf 61028331806795) (lf 115454224154657) (lf 61028331806795) (lf 61028331806795)) (node (lf 139104933028053) (lf 130849265975318) (lf 139104933028053) (lf 139104933028053)) (lf 819747502097350696))) (node (node (node (lf 42334217805837) (lf 1117002669690388552) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633159703) (lf 9298276008120105762874) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098997070629994644) (lf 909804095509020684) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1056889) (lf 8560235090792355086362) (lf 1056889) (lf 1056889))) (node (node (lf 99516339658901) (lf 6420178589958019465240) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228341807) (lf 141296639590412) (lf 4228341807) (lf 4228341807)) (node (lf 6241869909) (lf 1044913185855143950) (lf 6241869909) (lf 6241869909)) (node (lf 3514795) (lf 1098993765584617510) (lf 3514795) (lf 3514795))) (node (node (lf 34636696838159) (lf 837756400565698590) (lf 34636696838159) (lf 34636696838159)) (node (lf 1646665) (lf 111055640731670) (lf 1646665) (lf 1646665)) (node (lf 16846250187) (lf 882786895388885012) (lf 16846250187) (lf 16846250187)) (lf 981874339165716504)) (node (node (lf 3288719399) (lf 9298140892434703007788) (lf 3288719399) (lf 3288719399)) (node (lf 130855776895118) (lf 135247849472033) (lf 130855776895118) (lf 130855776895118)) (node (lf 69277286588502) (lf 115454224252950) (lf 69277286588502) (lf 69277286588502)) (lf 927836092177694764))) (node (node (node (lf 918828891648401546) (lf 963886881576763476) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8120639529) (lf 8855401037858544992332) (lf 8120639529) (lf 8120639529)) (node (lf 135254427492562) (lf 945832893064986636) (lf 135254427492562) (lf 135254427492562)) (node (lf 3522833) (lf 135247849472036) (lf 3522833) (lf 3522833))) (node (node (lf 5838921751) (lf 6420178592157042720796) (lf 5838921751) (lf 5838921751)) (node (lf 516157) (lf 1157562552583929868) (lf 516157) (lf 516157)) (node (lf 6375989279) (lf 1107963581577969678) (lf 6375989279) (lf 6375989279)) (node (lf 3391869) (lf 115454224416818) (lf 3391869) (lf 3391869))) (node (node (lf 270365) (lf 8855364989270316662824) (lf 270365) (lf 270365)) (node (lf 50033081294923) (lf 141297579507738) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507191861423) (lf 1098959680724058132) (lf 132507191861423) (lf 132507191861423)) (lf 1080953531236483100)) (node (node (lf 3288719405) (lf 9150512897748741242926) (lf 3288719405) (lf 3288719405)) (node (lf 14027432137) (lf 141302814277702) (lf 14027432137) (lf 14027432137)) (node (lf 136905775554793) (lf 137447141326870) (lf 136905775554793) (lf 136905775554793)) (lf 963877534318641198))) (node (node (node (lf 927828394321764490) (lf 131954482593904) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8254873627) (lf 9298239993616737894484) (lf 8254873627) (lf 8254873627)) (node (lf 8120901657) (lf 666610812592488462) (lf 8120901657) (lf 8120901657)) (node (lf 3490079) (lf 1098993765584617508) (lf 3490079) (lf 3490079))) (node (node (lf 102815008792731) (lf 8855401011470265925660) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548449) (lf 1157540562485264398) (lf 1548449) (lf 1548449)) (node (lf 1876163) (lf 693635708220522516) (lf 1876163) (lf 1876163)) (node (lf 878288798419763216) (lf 1071964470836248644) (lf 878288798419763216) (lf 878288798419763216))) (node (node (lf 1384489) (lf 783720901618548780) (lf 1384489) (lf 1384489)) (node (lf 5167996997) (lf 17247551524) (lf 5167996997) (lf 5167996997)) (node (lf 1153054011731607728) (lf 882790193923571734) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 918823944785068062)) (node (node (lf 11879653521) (lf 7379535399074901999670) (lf 11879653521) (lf 11879653521)) (node (lf 120410819158163) (lf 1157560358258262098) (lf 120410819158163) (lf 120410819158163)) (node (lf 68177976049722) (lf 1126035154961088534) (lf 68177976049722) (lf 68177976049722)) (lf 1135006073083625524))))) (node (node (node (node (node (lf 1335443) (lf 927841589735833654) (lf 1335443) (lf 1335443)) (node (lf 3624304691) (lf 918834387998048310) (lf 3624304691) (lf 3624304691)) (node (lf 8929206032956583854226) (lf 1157562558757945448) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135045111048782010) (lf 1098962979258662938) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 82209907429036952849072140) (lf 5756068777307456864272) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1126004373065261210) (lf 981902374967394390) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564368585) (lf 8559955861018387841038) (lf 14564368585) (lf 14564368585)) (node (lf 3359023) (lf 107756703334438) (lf 3359023) (lf 3359023))) (node (node (lf 120407060603019) (lf 6346436652957855711262) (lf 120407060603019) (lf 120407060603019)) (node (lf 1450145) (lf 1157559254183215118) (lf 1450145) (lf 1450145)) (node (lf 1990851) (lf 81368558256148) (lf 1990851) (lf 1990851)) (node (lf 819744752043212816) (lf 9224317900536851087428) (lf 819744752043212816) (lf 819744752043212816))) (node (node (lf 10920940896786848227366) (lf 7896026213243641315372) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 44535388872717) (lf 141302814277668) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443662547) (lf 1071941381091704854) (lf 16443662547) (lf 16443662547)) (lf 963859941058854942))) (node (node (node (lf 13423149208) (lf 981886984287633466) (lf 13423149208) (lf 13423149208)) (node (lf 134153036538004) (lf 927843786276061242) (lf 134153036538004) (lf 134153036538004)) (node (lf 134704470319301) (lf 666609713215078412) (lf 134704470319301) (lf 134704470319301)) (node (lf 69827243729007) (lf 7453367395972985421850) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 29139004497941) (lf 9297870661063897497616) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685107373) (lf 141300398063649) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608357357961242) (lf 7231817309306648477710) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3375445) (lf 127550328717350) (lf 3375445) (lf 3375445))) (node (node (lf 103914386186381) (lf 7896017198347805163550) (lf 103914386186381) (lf 103914386186381)) (node (lf 125908377247941) (lf 17247272982) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108474212521) (lf 1098959680723779604) (lf 128108474212521) (lf 128108474212521)) (node (lf 783715955561054232) (lf 9076843030437243453514) (lf 783715955561054232) (lf 783715955561054232))) (node (node (lf 499757) (lf 8855355984270085161004) (lf 499757) (lf 499757)) (node (lf 61028197556239) (lf 141304022384678) (lf 61028197556239) (lf 61028197556239)) (node (lf 9298276040563618513108) (lf 107756703236118) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 927848736896958504))) (node (node (node (lf 95117487743115) (lf 981896879892283468) (lf 95117487743115) (lf 95117487743115)) (node (lf 16510288055) (lf 8855365006862502707272) (lf 16510288055) (lf 16510288055)) (node (lf 48934106488855) (lf 76968364376076) (lf 48934106488855) (lf 48934106488855)) (node (lf 3416479) (lf 4697931812) (lf 3416479) (lf 3416479))) (node (node (lf 954848893111279762) (lf 8043492068447412797464) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 8523341879) (lf 882782497342234636) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 909805195020779534) (lf 8389369941) (lf 8389369941)) (node (lf 3457393) (lf 1099009158747635750) (lf 3457393) (lf 3457393))) (node (node (lf 86441664369572614550798358) (lf 7895981175048344272936) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12101532535098593321030) (lf 134149076582422) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 8389238829) (lf 1098959680723894292) (lf 8389238829) (lf 8389238829)) (lf 878288799225069596)) (node (node (lf 7449468943) (lf 1135001672554086444) (lf 7449468943) (lf 7449468943)) (node (lf 5436465169) (lf 1157536168062566468) (lf 5436465169) (lf 5436465169)) (node (lf 136356019716278) (lf 909834881834975254) (lf 136356019716278) (lf 136356019716278)) (lf 1135001675037114412))) (node (node (node (lf 43432789811215) (lf 981902377450422358) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416622761) (lf 9298276018015710412876) (lf 12416622761) (lf 12416622761)) (node (lf 16510542034) (lf 1107962482066341900) (lf 16510542034) (lf 16510542034)) (node (lf 3490073) (lf 1098986069003108388) (lf 3490073) (lf 3490073))) (node (node (lf 12416393365) (lf 7895918118056491204636) (lf 12416393365) (lf 12416393365)) (node (lf 499745) (lf 78067741761550) (lf 499745) (lf 499745)) (node (lf 729169) (lf 1071934784022298638) (lf 729169) (lf 729169)) (node (lf 3359103) (lf 1071967769371164722) (lf 3359103) (lf 3359103))) (node (node (lf 1319065) (lf 981877086199955496) (lf 1319065) (lf 1319065)) (node (lf 129206509478091) (lf 1157559254988521498) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407344681134) (lf 8781596016378737475604) (lf 131407344681134) (lf 131407344681134)) (lf 878294296917508126)) (node (node (lf 3288702993) (lf 9298239972726016966702) (lf 3288702993) (lf 3288702993)) (node (lf 16174948497) (lf 141304022384710) (lf 16174948497) (lf 16174948497)) (node (lf 136905641107641) (lf 1044950569250865174) (lf 136905641107641) (lf 136905641107641)) (lf 95668451393582)))) (node (node (node (node (lf 319503) (lf 963877534855512118) (lf 319503) (lf 319503)) (node (lf 31339638579237) (lf 963870384271835190) (lf 31339638579237) (lf 31339638579237)) (node (lf 51132995625029) (lf 1157560360539963508) (lf 51132995625029) (lf 51132995625029)) (node (lf 2072701) (lf 882790193923670042) (lf 2072701) (lf 2072701))) (node (node (lf 97316511015053) (lf 6862873421732043227152) (lf 97316511015053) (lf 97316511015053)) (node (lf 1548349) (lf 9298276023513268551766) (lf 1548349) (lf 1548349)) (node (lf 14564270233) (lf 78067875889166) (lf 14564270233) (lf 14564270233)) (node (lf 3408193) (lf 130849266090022) (lf 3408193) (lf 3408193))) (node (node (lf 6862900449933387776138) (lf 7527046288075924013086) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1614019) (lf 141297176576020) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 1071938082556788756) (lf 16443580645) (lf 16443580645)) (node (lf 927831143100301328) (lf 1107996566926999622) (lf 927831143100301328) (lf 927831143100301328))) (node (node (lf 127555698294953) (lf 7896044227642150830124) (lf 127555698294953) (lf 127555698294953)) (node (lf 112713566560397) (lf 137449758998564) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007157) (lf 2550431766) (lf 2007157) (lf 2007157)) (lf 1080953531370700830))) (node (node (node (lf 10403045515) (lf 102265521160250) (lf 10403045515) (lf 10403045515)) (node (lf 65424767508519) (lf 9298122885732774887482) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311307415701) (lf 9002677717688710758412) (lf 119311307415701) (lf 119311307415701)) (node (lf 115457138711704186634747966) (lf 945840589646643226) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 46182978224149) (lf 9298239956233342550032) (lf 46182978224149) (lf 46182978224149)) (node (lf 12685058205) (lf 141303216980001) (lf 12685058205) (lf 12685058205)) (node (lf 138003407855771) (lf 8781343811501069385742) (lf 138003407855771) (lf 138003407855771)) (node (lf 3359067) (lf 137447141326886) (lf 3359067) (lf 3359067))) (node (node (lf 846764701413228692) (lf 7379535385880762466334) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1026937276696404162) (lf 17247289366) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1117024664621449416) (lf 81368558387220) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 837759151089598488) (lf 9076897078030818508882) (lf 837759151089598488) (lf 837759151089598488))) (node (node (lf 103365905588364) (lf 8855364991469339918380) (lf 103365905588364) (lf 103365905588364)) (node (lf 114912858300559) (lf 141300800766002) (lf 114912858300559) (lf 114912858300559)) (node (lf 9298262528114529304756) (lf 130849265991702) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 92369916510248))) (node (node (node (lf 112711552835723) (lf 112161125810252) (lf 112711552835723) (lf 112711552835723)) (node (lf 3825655861) (lf 9298239987019668127816) (lf 3825655861) (lf 3825655861)) (node (lf 65426781003847) (lf 909804095509135372) (lf 65426781003847) (lf 65426781003847)) (node (lf 3547567) (lf 134148203528228) (lf 3547567) (lf 3547567))) (node (node (lf 30238650343447) (lf 819738703521300504) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819325111) (lf 141296639983628) (lf 12819325111) (lf 12819325111)) (node (lf 8389369885) (lf 1098956382188912654) (lf 8389369885) (lf 8389369885)) (node (lf 3408249) (lf 1126034055449444390) (lf 3408249) (lf 3408249))) (node (node (lf 855771900802187406) (lf 819747499614322728) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 128107668906181) (lf 141304022384662) (lf 128107668906181) (lf 128107668906181)) (node (lf 8322121772) (lf 7748515297854340235284) (lf 8322121772) (lf 8322121772)) (lf 819744752848519196)) (node (node (lf 104465417232526) (lf 7600896323561772761134) (lf 104465417232526) (lf 104465417232526)) (node (lf 7583965257) (lf 1157555959272161348) (lf 7583965257) (lf 7583965257)) (node (lf 2039929) (lf 1098986069003108374) (lf 2039929) (lf 2039929)) (lf 837765199141748782))) (node (node (node (lf 87420906365067) (lf 1135024764781297750) (lf 87420906365067) (lf 87420906365067)) (node (lf 16711622825) (lf 963883578411368526) (lf 16711622825) (lf 16711622825)) (node (lf 8120901719) (lf 9224254819355742208012) (lf 8120901719) (lf 8120901719)) (node (lf 3440925) (lf 130849266253860) (lf 3440925) (lf 3440925))) (node (node (lf 1269787) (lf 6862963500321660567580) (lf 1269787) (lf 1269787)) (node (lf 96718788214909369626001440) (lf 141296773939214) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1777873) (lf 9224281842053018107918) (lf 1777873) (lf 1777873)) (node (lf 3473791) (lf 1108000964973576242) (lf 3473791) (lf 3473791))) (node (node (lf 2953117733) (lf 1116985075021316136) (lf 2953117733) (lf 2953117733)) (node (lf 120410416439435) (lf 8657354788) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584161841) (lf 9003083046053221351444) (lf 7584161841) (lf 7584161841)) (lf 810737553727979550)) (node (node (lf 11879702701) (lf 7896026217641687826484) (lf 11879702701) (lf 11879702701)) (node (lf 49483795300435) (lf 1157559258209747018) (lf 49483795300435) (lf 49483795300435)) (node (lf 9445854497302006923448) (lf 1071984262045827094) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 918833290969448500)))) (node (node (node (node (lf 581671) (lf 1135007172595253302) (lf 581671) (lf 581671)) (node (lf 64324987412517) (lf 1080963974583681078) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327672045589) (lf 639588115316588556) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389566557) (lf 1071941381091803162) (lf 8389566557) (lf 8389566557))) (node (node (lf 14026940557) (lf 6420178585559972954128) (lf 14026940557) (lf 14026940557)) (node (lf 8389107771) (lf 1080983765792981082) (lf 8389107771) (lf 8389107771)) (node (lf 51133398278219) (lf 909805195020648462) (lf 51133398278219) (lf 51133398278219)) (node (lf 3522881) (lf 107756837699622) (lf 3522881) (lf 3522881))) (node (node (lf 15944730714125) (lf 8855211861385427648542) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412161093) (lf 945837291111456788) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908841) (lf 693635708891643924) (lf 1908841) (lf 1908841)) (node (lf 963877532305375248) (lf 1108000964973576262) (lf 963877532305375248) (lf 963877532305375248))) (node (node (lf 475180) (lf 9297996777246626889772) (lf 475180) (lf 475180)) (node (lf 114362968211596) (lf 10805100582) (lf 114362968211596) (lf 114362968211596)) (node (lf 68727329169461) (lf 111055640756246) (lf 68727329169461) (lf 68727329169461)) (lf 774711505823563816))) (node (node (node (lf 24740957921293) (lf 954873083104755784) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424633258023) (lf 9150666026733141884986) (lf 65424633258023) (lf 65424633258023)) (node (lf 972894631594852500) (lf 76968364261388) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2105473) (lf 1107970178647900186) (lf 2105473) (lf 2105473))) (node (node (lf 99516339626131) (lf 6346382606463792283672) (lf 99516339626131) (lf 99516339626131)) (node (lf 16980091037) (lf 1157503178955145228) (lf 16980091037) (lf 16980091037)) (node (lf 137453652033690) (lf 882783596853886990) (lf 137453652033690) (lf 137453652033690)) (node (lf 3440993) (lf 1126010965704917030) (lf 3440993) (lf 3440993))) (node (node (lf 17044242358287) (lf 8043618172535514284062) (lf 17044242358287) (lf 17044242358287)) (node (lf 5839069255) (lf 141300398063638) (lf 5839069255) (lf 5839069255)) (node (lf 1117024664621220008) (lf 1098959680723795988) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 927831143637172248)) (node (node (lf 12617883788) (lf 8855401020266358947884) (lf 12617883788) (lf 12617883788)) (node (lf 114363102478478) (lf 141302814277682) (lf 114363102478478) (lf 114363102478478)) (node (lf 69827109511223) (lf 107756703334422) (lf 69827109511223) (lf 69827109511223)) (lf 837764099630121004))) (node (node (node (lf 112711552966797) (lf 1117005968225271886) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825639465) (lf 8855365009061525962828) (lf 3825639465) (lf 3825639465)) (node (lf 65426780905495) (lf 1125976880844144652) (lf 65426780905495) (lf 65426780905495)) (node (lf 3440913) (lf 111055640870948) (lf 3440913) (lf 3440913))) (node (node (lf 3691241495) (lf 1134990677437808664) (lf 3691241495) (lf 3691241495)) (node (lf 12819292319) (lf 1157555955514064908) (lf 12819292319) (lf 12819292319)) (node (lf 8523604055) (lf 78070023602190) (lf 8523604055) (lf 8523604055)) (node (lf 3506553) (lf 1098986069003108402) (lf 3506553) (lf 3506553))) (node (node (lf 104464343359630) (lf 7600959370658021179432) (lf 104464343359630) (lf 104464343359630)) (node (lf 15638143177) (lf 1157532866709061658) (lf 15638143177) (lf 15638143177)) (node (lf 62129856700463) (lf 945837291111759892) (lf 62129856700463) (lf 62129856700463)) (lf 927831143905607708)) (node (node (lf 1071961176731410574) (lf 8855355985369596788782) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027448521) (lf 1157562556342026308) (lf 14027448521) (lf 14027448521)) (node (lf 113643749955258445950812216) (lf 130849266253846) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 927848737299611694))) (node (node (node (lf 113811198713999) (lf 1135039058432458864) (lf 113811198713999) (lf 113811198713999)) (node (lf 3959840795) (lf 1117005965742243918) (lf 3959840795) (lf 3959840795)) (node (lf 5973385241) (lf 9076842996352382992396) (lf 5973385241) (lf 5973385241)) (node (lf 3408159) (lf 1044946171204288548) (lf 3408159) (lf 3408159))) (node (node (lf 50031738740763) (lf 7822338307344378200092) (lf 50031738740763) (lf 50031738740763)) (node (lf 2105535) (lf 1157532865903755278) (lf 2105535) (lf 2105535)) (node (lf 140751985574048) (lf 9076842997451894620174) (lf 140751985574048) (lf 140751985574048)) (node (lf 878285499884830736) (lf 1108019656671526962) (lf 878285499884830736) (lf 878285499884830736))) (node (node (lf 3154452519) (lf 8043564137036567134252) (lf 3154452519) (lf 3154452519)) (node (lf 8634058124478159274122) (lf 107756703219745) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507191877809) (lf 84664811470870) (lf 132507191877809) (lf 132507191877809)) (lf 878304192522305566)) (node (node (lf 11879686313) (lf 9150666023434607001652) (lf 11879686313) (lf 11879686313)) (node (lf 120410953392339) (lf 1157555960211685458) (lf 120410953392339) (lf 120410953392339)) (node (lf 69827377979451) (lf 1108016358136594454) (lf 69827377979451) (lf 69827377979451)) (lf 981883685752750132)))) (node (node (node (node (lf 13490266265) (lf 918836589504331834) (lf 13490266265) (lf 13490266265)) (node (lf 103366442524820) (lf 7896107285733515526202) (lf 103366442524820) (lf 103366442524820)) (node (lf 102762974726248130400518164) (lf 9002650696090946486284) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153060609606975676) (lf 84667093368858) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14161191059) (lf 7526983229984559317008) (lf 14161191059) (lf 14161191059)) (node (lf 4094009373) (lf 9298276037806919712880) (lf 4094009373) (lf 4094009373)) (node (lf 50033349713947) (lf 1107963581577740302) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490121) (lf 1098986069003108390) (lf 3490121) (lf 3490121))) (node (node (lf 85837127663781805736280076) (lf 7379481342685233922078) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5637767237) (lf 1098959680723755028) (lf 5637767237) (lf 5637767237)) (node (lf 66527500509225) (lf 81368558370836) (lf 66527500509225) (lf 66527500509225)) (node (lf 734173610880778264) (lf 1108016358136594502) (lf 734173610880778264) (lf 734173610880778264))) (node (node (lf 401453) (lf 9150485875051465343020) (lf 401453) (lf 401453)) (node (lf 52232104534087) (lf 141301337702438) (lf 52232104534087) (lf 52232104534087)) (node (lf 139104933028021) (lf 134148203511830) (lf 139104933028021) (lf 139104933028021)) (lf 837761900606865448))) (node (node (node (lf 24191134990349) (lf 109962102554696) (lf 24191134990349) (lf 24191134990349)) (node (lf 93696104730989123407757334) (lf 1116994970625966138) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 945832893064855564) (lf 1761367) (lf 1761367)) (node (lf 1056881) (lf 9076843004048964386842) (lf 1056881) (lf 1056881))) (node (node (lf 117108525703317) (lf 6641539518842936737816) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228341791) (lf 76968230133772) (lf 4228341791) (lf 4228341791)) (node (lf 6241869901) (lf 1071934784022020110) (lf 6241869901) (lf 6241869901)) (node (lf 3539297) (lf 1108000964973576230) (lf 3539297) (lf 3539297))) (node (node (lf 52228882882575) (lf 8855419026968287068190) (lf 52228882882575) (lf 52228882882575)) (node (lf 57729259987013) (lf 127554154201110) (lf 57729259987013) (lf 57729259987013)) (node (lf 137454927306954) (lf 81368558485524) (lf 137454927306954) (lf 137454927306954)) (lf 1116982327987077144)) (node (node (lf 3288719375) (lf 981879285223211052) (lf 3288719375) (lf 3288719375)) (node (lf 1712209) (lf 141303753916466) (lf 1712209) (lf 1712209)) (node (lf 65978684325942) (lf 127550328553494) (lf 65978684325942) (lf 65978684325942)) (lf 954857689941966892))) (node (node (node (lf 918828892453707914) (lf 981901277938794580) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8120639513) (lf 8855419052257054507084) (lf 8120639513) (lf 8120639513)) (node (lf 14497276114) (lf 1044912086343532556) (lf 14497276114) (lf 14497276114)) (node (lf 3375385) (lf 137447141163044) (lf 3375385) (lf 3375385))) (node (node (lf 1253401) (lf 6641539521041959993372) (lf 1253401) (lf 1253401)) (node (lf 516153) (lf 1157506477624295438) (lf 516153) (lf 516153)) (node (lf 8523603999) (lf 7453367389375915655182) (lf 8523603999) (lf 8523603999)) (node (lf 3416479) (lf 130849266253874) (lf 3416479) (lf 3416479))) (node (node (lf 270361) (lf 9150512894450206359592) (lf 270361) (lf 270361)) (node (lf 5235114059) (lf 1157536165243994138) (lf 5235114059) (lf 5235114059)) (node (lf 131957436268750) (lf 1107966880113016852) (lf 131957436268750) (lf 131957436268750)) (lf 1116982328255512604)) (node (node (lf 3288719401) (lf 9298086850338686091310) (lf 3288719401) (lf 3288719401)) (node (lf 16174948557) (lf 130852689133638) (lf 16174948557) (lf 16174948557)) (node (lf 136905775554777) (lf 945866977925742614) (lf 136905775554777) (lf 136905775554777)) (lf 981880387217866798))) (node (node (node (lf 927837190414786698) (lf 1135043456478969976) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 138001394393243) (lf 1080980467258097748) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564384981) (lf 666610812726706190) (lf 14564384981) (lf 14564384981)) (node (lf 3522847) (lf 1108000964973576228) (lf 3522847) (lf 3522847))) (node (node (lf 120407194837147) (lf 8855419025868775440412) (lf 120407194837147) (lf 120407194837147)) (node (lf 2105533) (lf 1157552657113350158) (lf 2105533) (lf 2105533)) (node (lf 1876131) (lf 81366276554772) (lf 1876131) (lf 1876131)) (node (lf 756694357259911184) (lf 1098986069003124804) (lf 756694357259911184) (lf 756694357259911184))) (node (node (lf 26940786663461) (lf 6862999537914772619308) (lf 26940786663461) (lf 26940786663461)) (node (lf 42336231399437) (lf 111055640756257) (lf 42336231399437) (lf 42336231399437)) (node (lf 9445818464106941382832) (lf 84667093172246) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 918841536971112478)) (node (node (lf 16174686377) (lf 837769594705231926) (lf 16174686377) (lf 16174686377)) (node (lf 133605361377491) (lf 1157562557281550418) (lf 133605361377491) (lf 133605361377491)) (node (lf 69277487677498) (lf 84664945770522) (lf 69277487677498) (lf 69277487677498)) (lf 98966986276916))))))
set_option maxRecDepth 524288 in
private def p29738 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x191450b86411432287209dc0350c8a285c3218a1b022e281428c84790c82287409d854111560154503492d89e20c2c18280ec9037191450b86431436045c50285190c82287440d8a0d0b2224b44c4c32f1f4a144c601492d941a13d43208a1d0c8a285c08b8a050a82281c1cb8035072200b43218a1b0a32206440d84f106160c142a1898900aa015c45588f1125a097c12d88cf13e2002c05980ec941f144c198494f805a002a09dc641143a0a8c2678645142e0f4c0f681610c86286c31b830b027524b63208a1d0546133c3228a1707a607b40b08643143618dc185859108ea04ee2ed86cf0da2191c324866d0cae1adc08f808709da03bc09d806302aa24b208bc645142e190450e900b0c8a285c3218a1b022e146c4a7801d1156007c4679011201e283c7fe4f4b8066002a507c645142e0f4c3218a1b08fa057c3208a1d006a022c32a86570cb2191c324864b0cda198c34986b901c605044788057143105063208a1d0c6e0c2c17b84cf054613b408f82ef028203bc7a541178c86286c3228a170c82287440c881b09ea13c42a185411312281c80a9013201a0e441cb802d006a015402b88ab11e205840f684cf0546402432a86470cda047c09080a5022e10dc2378a0f07f2002a80ac6432022286a809c6431436283423a8641143a164431b85db0da2192432b8645142e1504503854313120c2417f900f0372402601a805511560584804501184ba097c4a7801f119d403e0f581ed129e0074455500d8c8a285c3208a1d0642402e2a08a06822f03bc3218a1b0c8a285c3208a1d0c6e13d4278830b05fe029421e812f0b1e23c42ed81170da2150c2a086491312281c32b839700aa22ac0f6900987a6022a803c6cf200b1b7c36e50038b2211d426385db083a1aa436746698c9e19a2800cc1104f22eea7ffc30b05fe04cc04e81309ffb191450b8641143a0c2417f8543036a26227fdc0a100153fc62c68ff09ff32f9c1d08c0c9fef00bc08a4ff5850a04527f9c37f06c13fc63208603095e27327f7c0a11fdb00bc0054feb843605ca7f4c63d08de13442764fe785de17647d8869094273ebc09049ff8b7216d447889ff01ea284a0aac2f702a90406082810100153f9628883309fc700ac02e4fad89da3eb420f4fe18c7212f42fd8fdd89da3f743184fdf89da3e547eecfa90d653f6e0b284f69f7f096c31e8fbe8dcf1b9c37486da9f7f0a442fd8fbe9fb3059415482cf0619287e16a824093fb27f406d8a1e9faf100c25a4fd586020bcc0e74fd38b0a14327e8c48708712b2e18783d71f8a13dc1b284870661160632283e30b012b265648acb06193f3e2c482449f9b19142c04fcb86ca0eda7e4c09d01893f1e2b5855a9f8b0f5c1db4403880610142c684b89f870d941ca4fc1861e0cba7dfc6311f573eac1774fbd876e0eec29d85609f7714fc2864fb9846a34e27dbc02b00b13ed62c485c491ab18e431e88d49f67193c35f4fb18c921b427d7c4ed0cda1b7c35a441b897a134423583ed09da106c7d6c6b50d531b7c35446bb8c9a1aec2764e7f9ce6114473f4fab8d1a3ea637486e69f4f0d9425a4b7b891a17ba5bccb7b16f20c327d2c511065d3e8e2198220972307dc15681ae971f2e3c5c8830c9f4316242864f9f855a08827cec2ad03ee0c320a7c163029d3e6e13b8e869f330b3c14146358c72135c31a4f978a7214327cac6390c693e4e36f866c9f2318fc2b882ef0d8e1b243494f8f8c7618fc2a54f8d8d821a8e37486a293b319143208a790aaa29ca4bdc64112f627627c4c30b05ee042c0a94f8787320d8a7b6c6450c863e224e6c9cd0a7219147b6855e9eeb0e8c1b14f6d85ee273429c864105fe3dd44e68f8707663db27c5c33d067e0cb45ea4f8785ee273429c864105fe3e1c25a4a158c8a190c28e851f14293e2628e851f15113e1e2c68f769f0b14e479fc6450abd273632082ff05ee3cfc4e68f75850618227a9c21702e53d2e0a9892c9433150c4c449cd94323dd424a8f3f06120bdc5d981d11e962ee4321830505ee16245df8243038a27347a983f49f0710441f94f818176002a7bcc43f07e93dae2cb83f294333dd47bc85850b12286400b8bda943328645b38c0f1ecf09dc7b34a199ed60bdc182824314313dfe0e281949433125450c4f7d88220c7a50cc6430c82081c50c83f2939b190c0e289cd13963dee2da83f49ef33cfc7a5c6411e953dde14186049eeb3cfc320858d1e973d2c3024f6b846e3daa7b9c01717b13dc660583a117c93dbe321830505ee09042e34a198b2a165c50c4f6d801e005c57c4f6b846a2d327b4c09f00153d9e11b820a816f02dc0054f658c86190418282ff0b523d8410f4f63842e08227b0c6430c8210ac2d34f5f843208227aec02900fd3d6e1bc83609ea716e47a7c5bb13d53d362dc8a7692f719143208f4f12f53cfe32085010a7a3d2c3038f4d092a0bdc18481d10a020d847ae81c51ea63d6c79f4f5d9e9e06527adcbb91eb309dc1054f5780523d56046807e9ea7190c11585c7181608dc5dc4f5195f23d1c5674f4f8c8a19042a2854713cd3d365af8bed038a066413b8bae92f725ec2a089789e970bfc17b82829e930e842ad4f478a0a140c7a04f45832e3d0e0d28b889e8300a40054f3f838a2d9279ec45f0b893cee009801716753ce60e281989e6f0f3c0f5851d0ae1) (q (ReplayFast.packedGroup 6 0x403c54888d701aa2d32327c4f50c9e1432328cb650ad62d8a327c513072d1346268827d04ee2f02326c64f0cfd13465b5827916a909260268643147e146c4aa41398ad6013617f804d0616191409c890102623ffc43d887d206e002a09cc139009a13d47fe8395140904e609c864504922a5c0198b2f0d9e12b432284f106160c1404e8f8901da250c46980d108be2a32254c1b52061092609c80330c8a21ec43e84f1049213445468ffb08bd092632086451546092451d85f909510926124864785fe0bdc14244a9827203bc1ad86410c8a2a8c15184cf02ba190c5508637060a0bfc25486af0ca219ac36d811d0c3202942c78593044627e2124c495027203bc1ad8b2f0c82191455182a3099e0574278830b060a0bdc2f9853d0952180c35785890b1a194412284610cd6045c546811d01aa029407688d282730d6c59786450c820c2c18282f702a6250c09c8a9701e6191c46980cf022e09245b5853d1f9e180a124c6410c8a2a8c17f82f7049119260ae89f10239191e32282f70616054c4a184d501e6190455182a3099e0574278830505fe03b4052811d0cd6194435784a9049317cc2fc8248827319043228aa30546133c0ae804d09ea13c418583050272191c46980ed014a270c08e8b670ce6406432686e30d1e0e5a323cb2f0c8a0bdc1858153128603443218aa108fa04e424a864115460a8c267815d0c8e29fc2c880a9023a19bc32483f50d56107209cc13906da406209cc1390d9f191443d887d0015191e32282f7165e0c2c0a989430c822a8c3218aa10c6e13c423e825f01a22a341fb8461096e16cc2f982870b1e164c21a8a1d13f10a1e15184cf0c32401c2eb41398c8a0bdc597830b02a6250c0788a3b0272190455182a3099e190c550863709e20bfc14385f30956028c05286e114fe02ec05a89f911a6164c12d847d01a2186454686dd08c2191c2d986cf0bad1b86320864515460a8c267815d009a190c55086370b2211d430c86dd0dc21b8c32386490c9a198435a86ab0ce613b420f8ba3070e28141b28a75078e0f0c4588a51003a006c4b588d304ba0392347c2a3099e18dc2c78513205e1a3a7fec04d06120bfc0da8ffca06f13d418482ff006606d41ca90319ffa26b2030c1b100c124b60af892ca05f190c320842715df161c2d346638da6198a558c09d00150556185802902a927fe18582ff01f604ba124c28714750136322804d11a62cbc8188aef10fa21ec005902f0c822a8c3218aa1206a27e42c98a19009a2cbc32288d320622bbc43e887b001640bc81a864315421904278830b06120c1417f82f7027609242d484f90a1e144c0c7843700420ff405083f91ede0234301812f050e2a341208ae513fe2c22124c64509e20c1417b85830b0e09242308ab0a06b0c1417f821ea05f1914185830505ee02740a9902ea0670c1417f822095df19043228aa305fe0bdc014802b005a2bbc4e6828909722c2c51d85f9152d40c65978645009a234c185830505ee018c0ab902f9286033c1208116965f3cec5974fbd8c8a13d47de85649f47057c072808b0cc61b4c32b469182be1b4436b86490c9a195c3488667010e0bbc09e80e095632a3406a8116938719043228aa30c862a842c8859314fe03044fc468b8dd21a2a026c0350c8a21ec43e804d00160c2c18284f101da029432086451546190c550863705ee027404f80b5016602c40a98a7f13f204ec4808943098e164414e8ab117462d9c33980f30c9a2a5c371868f896e17cc30c404d86160c1427880ed014a19043228aa305ee00a40ab89430d1e2404026804b1f4626b2347c15b005600d432086451546190c550863705fe133c1518ba30cda191c34788cf138640bc4b5825d03ca0bbc16282bf022e3e6451d502f8c8a007c00c8a511162079c1e8815d0caa022a816cfaf023d40ae12f85d701ca1b5c814c6bd0ccd409e018800aa0272f745f583a118013fb604e8fec97470a8c0904b49813e101250ccbbb17460c1417b8b49048228624adc64512b61464809495b8c8a256c52846b989da021c32586b8a04b40843595023811a0eda325c64b0cb140863748674a03f13c404f845e925b03944968120a03b190c2c185c5087e0fc20aac02b02a9406e18282f7048140664d69017919e3ff280ac6430c8213fc28485a8a01314bc0c74ffd8c8a19047fe90091545404e28f896aa0232f541be8bf092b7146c4ad500f8c86190455285b91521403632186410b52402e06185a6a01315144e34ffd8c8a15047d1c5471385299618282f70489287618282ff1f46087a50dc3530659286611a8116942f193c32e49ad919e26b2506c273032d281e321864109e216a409d8587086d26b63228a650c8229a42a189ac940b0bfc184864514ca19045348543036a26b24f8c0e5125b19b436f866091e3192c36348cf86120bfc0d848ab8c8a190c298801f0a5d16c62ed834902831b54364869c827716c427d85aa822f19143208a1d142e28643228a170c8228748058643143604ec467825f02be045c50284790c8a285c1e7881b006a015c02a88f1115607b480486550cae196432386490c9619b433186930d720504071481b86120bfc0dc46858c9e1a1209dc81b0c86286c18482ff140e283449680c1017e27c4478825b027606e2506c81b0c86286c3208a1d0b2627c4060892c940f) (ReplayFast.packedGroup 6 0x74348801f14d2002c45988d70796058412f847d0112197432c86990d921afc33280e5014a10e41fc83fd15222a7425f8fe8819b011c03186410c862a94026830b05fe00a40178131120a057406685190a3629544b8801d0d22007c45988d707a6097c23e80890cb21b2433281d701c904fe1ca832a819b2edc023864105fe0bdc01780cc8233088c5db821913f503361418b6304ee2902024c38f005a016a023c6410c862a944418885009a0c2c27882ff05ee011c28c851b14aa25c4348801f003a235c459815f04be11f41e980cd01163e8c32d865d0cb2029435e86990d921a5435f866501c6055c4a280d11522117c08c85a5014a013c320830505fe012209ec22913f5046632082f70616055c4a280a50c6e0bfc55b8133027a04fc48282ef023213b2066c035009a19043218aa5008e146452a851b12e20074459801f11ae13d4278851706b2013c0eb825d037240cc0648fff019906e601a864106120bfc19081b884bb013c320830505fe2c841148b0f13f6085c58841d7809e1904185830505fe029409980498452241405389fa808f0db4348841706a6138c32080471166058402486bd0cb6022c01a864109ea0c2417f8397037306e4534803b138d0126320804711660db420b835309c61a4402686370d9615c42a881d6808f0db420b8353009e19043218aa5061613d4184809b003a006c01a897111ae097423e8049008e2a0420d89c700a22414273829b206627ea023c641009229a43218aa508fa00d40278883110a13c421e8435014a027c0058045008e24144e384cd053e24b2024c6410c862a9423e8035009e220c44284f100920154029800b138e241414f84e7150210f404f843489cf02a4264892c89c7013c3208643154a013418584f509e20c2427384e307a60f2c4598a690136007400d805500a600d44b888d7138e241412e829f125a02a4339441786da1a4402686410c6e0c2c27a84f106122bfc1ac8bdd082e16c42b883d3078a0f2c4598a7914d2026c1c783b68b63190436386c90b62235c18584f1060a199c07645b18cca1b545568bdd0c82190c552863709e2097c23e85d901c616cc22b85b08d23013432081eb03da25c400e88b2882f190427a855107520eec53c41d789ea0c2417b81d686db190434e88d714aa220c442841700460db400544178c820bdc1858157128a013c819869113f61b6c3688b27082e2baa36dc04f14311b4632082f70616055c4a2821b161a2b7c20bc13f082d0db627a83090616026c320836c8d3b190417b830b02ae2514322864309e20c1407686670a6e0064459869d15d6190446781a5138d1a76320830905ee01940e789ec8d23190c18282f7013e407c12085cb1201199e32082f70616055c4a28883110a13d457f8bdd168204dc5b1809d001600cc348441782b619043218aa508f2013428c83cf009e18dc278825f01a22a4423285b30bb21b4436a86d70da61b2435e86b70d3a199c276834901ca105c18a8673814a10f454041d78776075c339469197d60edc1d18a788ce7190453c804d13da155c3208a790c8a27b42b28069160919be365866d8d7a196a327c1ed07a6021a2d8c4651521055632181548b57160c2e241558c8a14ba027c64102aa27ec027903486db011c024841b138d0cbe18584f1060a03b446b41558c820554027858f0c862a940268637041a096c503831506da0cbc52a436d879e146423c85b0865f05540278a070c82190c09d8321203105563208155119e271a0aac64106da05540278883110a0c2c17f832f0b4b04bc2b6c02b1ff50cbe1b6850f0336144c27a841b072200b402c8641120a0cbc2d289fb009e190c552804d0ada295428c8b87163a05ac05389710032235a2b6c50f0c82190c552804d003a0cbc4b885a50a3627ec0b58b8688371904026854514d10db6289881b0db90cbe17f804f060a1904321887c82ab144c02786410c8613c418282ff086e21f2027c6410c862a944418885009a13d42789019009e13e427d85130a1e193c1c88359005a29540058519013e407c5ee80bb97ea2d042288a90809f013c2c38f64809f0cbc32084f1060a0bdc027858311561174121866e809f0cbc28b8641110a013c80c80bb0db622c401a80a51106190c36f900d005a05540248905096a2514459866d15390cbe320804f0176271c3218aa5009a13d4278835914aa14644a140bba03202943208883110a0134321863709e20c5436784331502169c19785850b060d4c05d845d153a2a441f68aab17ea15b420d40bb896612dc1b68ab0809f013c40d40b38166002a027d019014a163c3208643154a220c442804d06160bdc01a804f00aa015c459890503da0f4c339800b013e054c4a289010b0602ec54085ab08ea02cc46b825f1f4502ee04f89010b6601341e981ed014a19043218aa50c6e02ec05a89fb11ae096c14d847d0d22175a36fc5a91f02169a339c6412032013c4418885156119b602683d303da0584320863709ea130c079811b16be19cc33686bd0dbe1b2c32a8571010e15441d38063077229e24a1c1a5170d24063208643154a13c418282f708c2091454881170b72036c5a648d3834a2e0a458c04d0c8200ac55888830a861f2243ec21f02751b8618282ff043e405236ed0310db713d41cb46cf8a2640ba347c6e30cff1af4339466f822e))) (q (q (ReplayFast.packedGroup 6 0x138e0b484e2809f059c02740cd86220332327c1610c9d283e1878a0e94ef0c3c7f24a7586262d224ecc30f1f490dce33589d8825f0594097432d861e0cb204dc169013504b60b2812c82570594095413182ca04c20b1c31106e5055e0b1815682a7058c0a9457f8c8a15fa2bec6450af915ee322857a8af319142bc432b861e0caa198c30f06611016189840488030c4c2004a6f8c7e3cda194c30f0651101e189840688130c4c204437786220dda076c16701d929062c38f6086e30c441b8437586220dd2312c6410c4917c632185f08bdf190c2f745ed8c8617b22f5c6430bd517a632185e882a3058c0a846238c82188a30fc6410c3d1876320861c868b0c3c1a2432f82ce0cba340c6d30d0116fe307860a80d7082c1038217042a01ac103820d041609cc763858514820fc42df83f50816173c24a85ad09f21832520c4531b5d01ae13981bb034a290403546a38ad20e642b1469785de13b47d9869680d70d8c03586a294db392c7248e431c9a14e4537819904e629b41fa849514ea16fc2e8860d0b0a393a537ce4d14de29d611c8d8e94df06ec1058273032229a4536c4531b1d29a652083f494ab06940ca468d8d1a0bba529c2ef0d321a5a528ca2f002e29360098d94949700a4046805c9493004c6ce4a41892a28ee29c86090c1e152c2b48560946315a42b14a2f834a06540bb816e8d470d841fa8363145e0f04225844f07561a8c3534a2f86c20fd41f9838106fa110c20f4a2b8306289e0d2816e9163082c45883f4944b023403d465b838a332a0ecc56b1d4d074e0e982f503b1045e08b866b0cb51b0636086878dd21a1a50ec37d1789286e0088af09413190c2e3822b141128660088b0a92df12541b14117822e190c4b741398c4e04e250acb0908ae2b82505c95907422bea504c20b11520fd205dc6410175281602686450c822812503c6111805281651285f714e5280e5f08be517ba2f9c4ff86270099241632084b10b12180a0b6c21702d923be4778904940313d4278832306b1045e3218a011e9a045a500c5b50b76282a4ffc56b17c125263088598925b191449689490a3e146c52349498c8a190c538851d149123be4a488ee93f712b41bb49f98c8212ac30149498b7625224f6c5bb041525be4b78a6e92b7256c605492d8c8a190c49649e38962180a4f0cbe713c6304a4acc9ed13c22f82477c64311de25624f8c1a5032d27b61d383a917b1278e2278bfe92b72f842278bf691df190c4ad8f6d11dd27861d18bec93bb08540b9495992b6293428d895892cf190c0268a9b0a36259a4e5c4b9014212ca4e4c6450c82013454a85f71465271e24a83f49387129431886b10d7a1bc24dec6110bf922ce32088b3115228c42fa8a2e9347189c2ff4991867a05f429b498b89460d8a459c641116628aa4bcc4a107e9252e4a585ca92eb29dc4ee855514e125c60d1819692df28242db8a6c92b719144ad496b837606624b4cbeb20260d8a4b1c39903761592455c6450c861904455496197ba00545a0495b92c23db452549058c8601344ad89050a3a294a4afc6df17cd2576250895788a20fd24aac555033125363358645144a1554513494b8456082a4a4c6450c86252450a8a010a36280a4a4c6450c86252c4a68519129125162fa8362925b25744af851912ad2416321895b12dd240611a820a8cb7190c32d89010b6e16d44e449018c86196c08b85b913c523be28c896291af303c5fe86cf17a922ce54285f7150d22c62dd85fe91572a7c4b4851f149d22a62fd85f9008d221602d80fb00f521f613e819890370df45ab46df802e2e9a36ec9790aa625d236dc98b11de00e445446d58bea265a368c37906bd1b1e7b98b9a8d3b0cfc18d469187062b5a33ac9910bee26f2339c38315b919ae2ac85570099199e5b2827d181919964d686450c82295c279c5531346150c52c413389e60abc099465d83f2026a32dc9cb1e9e278232cc0e7019118860ab81148b630adc31145a587aa3f2a172c1490cea1ba4329866b010e0b9408f457187ba13da273c63f0ae1138e1f2809a8953168c310441b82ca04ca20bc1f903690db6810865e868b144450d432f84ca013a12ec48107ae13da114c15b078201b427690250295075e2398317068906e623880d101c105560ae829f006e048209ec217043634fa08cc5870626027c2158406819b00b41b8404f890a03b2023c0cd009e011c01486411106221418582ff05ee2ac4005809f0506054c520894509a224042c486050c0e14f425a404f808e00a4031864111062214026830b05fe023400588b3009e05840f683d301122414329812f020227fc08186e901de29044a28a9d0cea0afc26a814881771624302404f8176013c32084f1087a2a0412e80a9065d033618482ff095213d41cb80bb81760d4c05d851102a902ee0238063009e19043218aa5009a0c1417f8119150211d405d85190a3629544b8801d003e1a4445988d702c20f4c044825f0cb21b2433280e5014a02ac09e40bb819a1904441888517ba06e458e80bb001506e632081191502190c552804f180616544fd830505fe0294111411983720464066864111062214005411997ba190408c8b1d0177027c80f80ba8233013c6018641060a0bfc0528118837303340238063009e19043218aa51106221402684f10a32146c52a89710642) (ReplayFast.packedGroup 6 0x14e43618f4d06f215dc79b849506c60e645158ce11eae31aa1bdc53906f618122c0c3d706b2121c24084008aef14e47f881bb1e0a12541b183990aee158a181c32d0662121c1a684f702ce0c1c0b48303031e00822bbc581065610842bb4f05837628ea558c08f0b1a06940cb819503762ac47548f2b18ba392c203849506c20d8c7ba8383073233347ab8c609c9710a42138f4e98bb028470b82771d1d2ac60478ab1034a14e42c686c306f206540dd819718ba0cb419585130852108472584210a7212541b183991e7e158c2bbc57709ee0c1c7e6457787ce15dc0128eb9804609b40c74e4b84e61634305862505f60be40c780ed004d018618382fd02ca05a40304c5d8a7206940ca81bb173a3cfc2b185818b020f8c183835109ed2e7629c85b307320d8c24a84550d47120423244558b1a0c4c5ee8401000e0c94286408f80d6023c7828a2b1d35023e0358e4b011e28ac78980151bcd023e0478ea486f7183c2b285690a95023e18781a5032e065415e82731f1e14e41ad86a306f20e0c1c0837b18ba023c75c832d065613ec27f851308163af42cc8feb0c1e34cc30586b70969023e5ce81bb067a023c19d8455088a3d9434484ec811f0e641d18563199216040478f5c9ecb00440b781df0391383e7cd8e0e9e9f3b1c7f58d349d733ae42e88ebd0a260cb279bc1a5032a06ec0cb827314753cae74e8a2b1e11392e0358ebb14563caa5eec58d08112dbe047805896db08742d64aa18472082a548c1a918912a2600a8d928b830e841af45bd87be15f2292c3d90af9125e00a8d9a874b07dc02e439d8ad61492118c35313b108a624f83f283b3102c1f941a7867a0c62035ca5103b208a42f9806b1c9a2db45b78e4506fa2c741d2839d06c2363c24b845307e2103420886b50d763ec437181a70ad6154c2e085bd0462176a0d3c54d0a92069c30c406b83b208a40d2806b032a2ab41be844b9d2e0e84225406b834a01ac5d08e9d0a2e0df44f88195057a05cc0b7831b0a9a0a4412b81df079e3e420ecca5103b122160f981d08c1315ac1b081990a921254139860f0c0f182428086068d83071c0ca41d98452076453b4463998a384462d802f011a221453f41d9952206940cb8195057a076428b851108c62ab41bc8a1f07e1118e75483f508c60d7c2a680110736078c27386c10391118e550835d067a0cea0ecc1a5032a01ac556806b07d616cc1bc83f108160cc41958513067a0d341a88ba70af2118c2f48ea703b23aac2e88a88974f0e8419d4aad86be155c2a646c3834a3cda11dc67d05dd08a611480130d86005c6ca422f847608bc34b4a978a720694351832986f20d12114cf4f04520ca453bce47146300546c743298a7206941948a9708972c74558432994ee069429c851108960e64518837906ba392c1944a77834a14e419e835314ee2a5e1cc8a3106ba0fd253bc33b163a3a5a50fc40b06611b0e0d28197032a09cc0dd8a9688970d7c1bc8ba70651110e5378619200a1b0a114cf4f0a72113c22184530896391c0d28aad1d2e08a42c28e891ea63aaa114c511034a065c1ad8e890452287c7e0832d08160de41f9849517b9287e50f8b491a5e02741a58207041a085c755843314ee032c09183949ec3369413b8d789e9f1544528806a9e9b06a41c18f3797ba12541b04e4f834a05ca725c40b07dd2f760cb854f04e616fa5e0c37d1ef92e9e20583f097470df45cdc49f06c10a0613f828106192e6624880c896f70b5c0ab4b63954a157a5abc37d16ab104c18f4aad86fa2ab418f4b4d82fa05ba351c19506be15340dd86a2969308541034b2f83760652518c1950a9a06ec5184b2788260fc2590c217040d2c761be835e962300ac587c30f00152c3620883f08adf15bc0cf854c845338445cc849f04ee0d841b180f903320e04164822896131aec3784aff9d122b7e00a8da4950309cc5404ab19d2e00546d34aad87da0d82555c37d063d29b60d483830a9d01ae03583eb14d92a961cc835e95470cec1af833d15430de41964a9d80560274091811294d30df418d406b834a01ac0ca8197037609cc5488a691d1d2a5e29c8a3b0ace12547c34a91889e114c6d44a8d893e0d8a543c20d02e52a1624f83f495030fd424a860c80d701ac0d28197143f080c0b9406b834a01ac0ca4a0f8866283a172c15d05c918860508620942705745094a0b85823f824fdc2c11f7d04fe187813e850f18ec14349898c7a40aa374c263143d100e18984028da7154450546c98c76400a35fc30f13111af601989fa83af0f240eb41b982be06e235bc02b15611a661338f9c8bb718f42ed45d98c7a176208fc15d023d04760ae811c8237057408d412182ba0482318c6390c6118ce31c86328c5b18e4316462f8c7218ba042c1610109175e31e85d681170584045408782c2021a072c15f01c903860af80e081c7057c07146198c761862344c6990d111ac635e86b08d3f1af434f467d8d7a19f2352c6c90d491ab636986ac8d571b4c355469b8da61a6a357c6e90d5d13b635f84ec8d6b1adc27646b38d6a13b234ac6b309d90bbe34a82ee8d271a4c17749c38c76134c2fa84c1138529fe1878f40828b056c0a2414782b6051a0a4c15b0291050e0ad814281130584044414b82b6052a482c53d120912a632084a894f3190c5bd45b18c8216c232ec1690cb9)) (q (ReplayFast.packedGroup 6 0xc2417b81cf1f79288e320864510f221dc2f9833d0c8613d4278858b0b8a14343238a3911522a544e589530a923f0453e831717d62f141c18f7515aa3d1c57a4599841a160c2d441d983b2166428c856b0a8618442a08a3f0bee17d44b185f305fe0bdc14285f30c8613d45118a3507221b3c2594a3f8be613d417f82f7135a0e444b186cf050a12cc51f4963920630222ccc1d90a3217cc19e86430c8213d44b1856b0a8a299c1c88fc10b3212cc54c849d138a2fda2ccc40b09ea19043218a6707221b3c2cc8c09138b19141af8361073222a44b5856492c715ac2a7837906fa0cb45e789039dfa126e322819512c60d8a0ecc51717d62aa428c83cf0be60cf4321863709ea3d6c2a186130c2a18442a081d917de27144d686cf1f820e545f484b3081600d402b8a9b1206128424d811f07e23e4c23686b29eb70cf419683790a9e06945c041d98bea18445f786cf17d207647e0496f84f206624b6c64112de180a455c33d0c861904455851d0a3225b24b3c21b02e125960b78b8092a70fdc2594951a03a2ffa124c951049222a44b349518c8a190c3208951115217d451c8a3d0a36254a4a8c641139228d428d89650bee254251ac6430c822a642fb8a34947f190c54d88a9147d3d3e278846095fb0ecc0088afc9e9b300419f8be0920b191418482f703a2073c1d9855e81770bfc17b80bb120a0a0a4fcc58d13f13d260be819b02dd2e7e0c18b9e9e6f10441f74f2b86fe0d7a789c7ab0f5e15543cc4f058fce154c3f049e5915206624bac9e50c8a190c4ba49e78aa6279a77ec8a9032d27461b284b2939f27444e749d5977609dc5b349d18c8a27444ea4ed38bea0a1a753cbfd0c4e2ffa4e8c55313a125f6322897c9cc31254139860693d717445f249e58cd6191432189e50aa627aa5f5cbeb17b20cfc5e34e4b97ce2f5c19f8c0692fb391436e897c95ab0c2418282ff05ee2b54567833f159139163358645135e15544d94b2788a22c9a721c2790415383e2c98c089ab704b409882af01913386154813098d70acc0da4c5f85b2053a57bc56b0a992bd657a8af709ed31762c684af0142101a5a0c26504852cfe5a08b3f0619311e22983f08ad315a40ca4bdf8352065a5cec2d305052b4e25780a117b92b4611e8c909587005c769456d862615b2558c3131fdd2ab61d18b1c952f2b4c568830c94eb0eac7c684e6947715f42984a2b87be3f324e6c39100b5267e0d48194928f104469b46a3891603b232dc3a306bd17a67d5863288c7158c100807e864b384404e8d2e811f12541f9406b88322aaa030c06b011e018419285e9032a196c1af83610742125473084630b1a251a32dc37d0a8a3d2473045e9864a0184035858d011e17a41af8361074212547308aab0816118c20345e980c20714192808f06fa39122b4c35f0a8a156a231c0a10d450c96030806b011e0c940ca8199035209cc231835f06c20e841d3849519723134723865b014217a42b4465b94fe1414515446383360de42a2855b07420e9c65c8a4b18990c96030806b011e07140e38e4719660c941d0835f06c60e0c24a8c4717ba29fc21f84ff154501ae047806b1cda112e00a8d98811f018404781a5032a2ab41be81c50895023e4cf8061034a0654556838306f2071c0e281bb032e023c00380a11ec2005423182771d11023e0d28195032e09cc0d28aad06f20d142c681a5155a0e0c1bc81c7038a06ec047856b0a96183c32d83a106c6268624a86068cb7331462d8f571e8e0e644b7860a811f3a9c62f865b074229fc7a384ff011e0cb24cfc061034a06540e2806b1d4a261e00a8dac86530df41944947880e1b0e2058aaa8d4736542f4ce03060639522bbc60d0887180c15586248697110c02d424b867e29a2123c24b05e6091a030c34b002e01822b4cd771ece364222ac4951eb5110e15981b080c30d2c0308a4c86f709dc7af434b80c229da194c361092a101c205831e864b02846ff8d8f1c860c0e11c8f58811f0cf419d8363087e023a0c0c4271f81023e24a845480c317cc0d2806106fa0d842a7854d06360c7c0b9816f097a0a742cb844280c301ac04781810b6601841818325002e3bf2192c1a5032a06ec0cb82730b1a28ec24a836307320dea181c1a50b1a14441a2837906c2153424a85690d460c8421084270a6614bc13785ec80c301ac0478181034a018474e8197032a09cc0dd8a3b034a065c2578e0e80c316340d2851100c2392c0cb8c5d080e12541b0837906610186288858d0a721b0c7a68379065a0d2c1a78b9d1e7e13dc0308ac28303060474d80171df506060d28197032a0af40dd8a971d76070c0de8cf1030231cc1948aa51ead023e0d285b3011e0c4c2c68ab1032e065413985771e5631ac24a84af06c20d8c4e6837914ea10a4210842707ee33842f4832509f20c0a192c5b3128e267c192850d0c0a189417882f9056a090c3e485bb0f69251e2d986050c4a0bc417d82f9056a063c4a3824302ea261a4cfc3330c0a189415a899f0b6a268253ac32b0662144c5ef8a751ab52f7e240801717be0d3427b4181834a0e0c021804114da05bc1af854d02ba0a8c1e3818303023e42635c1a50b1a16cc63584f91e0a1a8e20086a31f813c1621484271ab7005c670cd5b1fd63c72635c1a5032e09cc515c58d0c1915de0d28195038606ec0cb82730b1a) (ReplayFast.packedGroup 6 0x2782194c6450c8213c417f82f70a02160c2c2858708ba0a14194855f0ac20e640dd835f06c606642a285471152278454543298966145c27a83b514060ca42b583a1174e28144f0432989e2117419443198c8a13d427882ff05ee0c6428085830b0a161c22e84b3050a06540dd8561076a0b7c194c95b1166303218cc6c70c8619042d383190626290436786e10a1a190427a8195032e06ec139833b076a14fc16f8607179e0ff4194433b8c8a14e4481856507f62a9218cc6430c82169c20586c7033e191418c8903032a065c24d81bb04e612542b2860707322f9c1af833b07f60d044f043198c8619042d3840b0d8e067c27a83b505be2fdc0cb827308662f3c1be83188867190c32085a708160c3c21986e10a1a14fc4d083f285bf06540ecc30905fe06c4722419f8c8a07640cf85390ac2157c0dd839905be1b1a0cfc30905ee067c27a83b50ba607444ba45d389ea0ed419e851717c23d345e7832d072a0c2417b8011160a07447ab41d983b20cf428b84f517e6392c2e98fc108160cb41ca8be70c8a0d7c1cc8ff90666159479f83f1037614145ff81990ada13422e9c379065a0fea2b7c1a5138113060e28ba487f306ec16fc641033239841b142a186120c1417f82f7034a2e3a111c1a503522b020cfc4c10542162432185c509e2117c32182a1098216242e38641033e125430382ff044631747cc42238542190c26085890b8a0fe4320819f092a180c29c833d04462f645f082df0ade0d7c1968a1c8adf0d74335860885bf2f6427a8379072a0d7c01a89591ea1088e27a84c10c82067c24a82a10b12180c29c83b50a3e146419e85170c8a0c2417b833f04462fb416f83951e8e2bec0ea86d30853071c4ed42238c8a190418482ff044610a41ae8a730a8e06c44d744298c8a295c19684288447088c27a8379072a0e4400885c10ab729fc58244c18542145c28c851f0446076419e864309ea2fcc7258be7061e3f04205832d06f20e54260858b0a1a17141fc80111e8e2c2a260cbe717fe0d7c19983f086831b3c4a842a18a3201340ec833d0a2e0a847258c131f8217442da840b18221b3c1f88bfe8543067c24a8519009a1914320860704e60a8428085070b0a0d042608bf10ab63e2c2af8379154913062e885b704162eea1a0c9eb17c50a86320819f092a181c1398519009a190c30185390ab617442db82a117c616a4106820517550a8629c855b06820cfc28c85d309ea0ed4320819f092a181c1398479067a145c27882a10022065c0cc832d035206ec57a8f5715a90b7e19e82de85430134269863709ea0de41ca86cd15522fb42a4856f0a9a18ac26082a10d2d1b36008835f03320e840dd8f571609156e27a83b50a3201340cf84d308f2076432286410c6e2acc5f88be518163dc41a08a730982156c35d82cb0de218c2323c6cd1f5218c221bc6b7086d16ae20d810e844719141848305031e1eaa0cfc519009a11e419e86450c8218dc27a84f106120c1417f82f7044615242a5837907920cb4468819f035216ac1be838115920d8c26d84ed142e2f147ba808b15ea023445745ab8a2e0cf41bc82de8447147c19e822306f2151c19689650b330df40ca8363093619ac5e7442987422f3a1fdcbf306fa2f5a111c36103b22fcc28c833d09ea0fec1c88fc10816088c5f786cf07e62fa2111c40b0c86163c2e8859317e216242e2843f04460fbc5f442238c8a0c1417f83f70852088c4fa43fb867a145c16fc32d17d5076619e86450c86190427a85f303b2013443c85f50c220b7c2cc85ab0722297c25983fb06c22bbc5f743fb8c8a13d41c88a5f09660134321840b07f6254c2e28a5d0b6a0c7c5ea45ab9f82206c323840b062a1b3c2d5843f07de0d845f445ab809a19143218a830b6a16ac1f988d6903717cc25986cf0c8f0d845f745998c8a190c27a8a9310ea29844e584b9072a2c441c842df90f2076402685f70be6191432182df0c8e28da16fc87903b201342fa85f305fe0bdc16f80ef09720a244e443ff8c4e302216fc33d03b20de443c832d0c220134321864105be136c314901110360df41ff859917dd206e0268945178d0ffe43c854706fa05cc5c042df867a0de443c832d1036234423c83c90c2618dc35982df1f260ffa468caa706fa2aa240dc81b16bd0ffe2f9833d03b2013443c85f50c2618541ff86110a2e23441be8bea91a312cc02686450c8619045e38bd30706161c2d3811f12a6171447e85b520210ffe1bc864511fe0cb408f838907062f1a16fc8790c2611e431b83c90d760de430881d9009a17d42fb85f3067a191427882df07fe12cc19690110b6a118454143ff90f20de40ec804d0bea0cf432283ff02120cb480885b714ca28421ffc37910f218440ec804d0bea17dc2f9833d0c8a190c32089c9065a40442da8a2d07fe254c2d38a29062e2f4a16fc6d70de201342f986450b66175c16f825f04b63e542a888d109660424189858b10523eea468c645060a0bfc46889f5017a087a43cc1d90be6191432082ff05ee21e42598a95115228fe1428a389447057414f803d205921e632086430c8a076454f8879067a21dc28b8a23147e14342c3854906f20cb480885d117de0df45e94a3f8a02190432281d90be628fc3238a38947f190432281d910f221dc28685f30a7e22a454a84b90c8a190443b8ab1146b)))) (q (q (q (ReplayFast.packedGroup 6 0x114c5a74433892a0c2c27d86430b8a10fc21983f517fd10ce27c80ba86d313ec27c864113c50c2e27f836915620c2a1b4c369086615944aa84f913f210cc2b282f705fe0a2418480470a86126e0d889988867126c09a843309f227e417f82f70b020a2429383650a7e15962b2827d164600545ae456589f227e44af453f8c8a190418482ff147228842a381b11325149e27c89f905ee0bfc09a85810512013416686450c82149c04f84d1025e28e451988f30bea03cc5b5452789f6102427c89f905ee0bfc14483eb06b613c423285b309a2013432286411472270c519449b89fe0bdc24d85270aca14fc27c89f90c8a19044a08589095a24fc2fa895e8b131914320894105fe0bdc1448b6b0bee24e22b2c49b06d2154427c89f90c820c2417f85650b122dac328850f16ce06c45a98611034a246a2c4c5650b0313e44fc82ff05ee00cc25680a11fe9159627f82f70a7d149e27f82f70a4e14fe0ab8ab102a5149e02680470a860c2417f81b11239126e27c89f905fe0bdc07781530512126c268893c893713e44fc82f705fe03bc144815306d21914320849b128224e42fb895e8937155443e895e861713e4185853e86d3149c219849b06de13e41b4853f06120bfc0d884ff09fa0bfc02f8f69025d149e27c83690a7e27e417f82f70a4e0a24268830905fe13d4031809b0262003418482ff036a2af40d486da8a4f13e41b4853f086627e4278830905fe0bdc14481b50a4e15941d98ae515f22c2c55b846504fa28540d4898e8acb199c7a245278c8613ec2e3822b09f227e41b4853f09a210cc2c485650a4d126e27c83690a7e27e427d864309e20bfc17b8375000200c42048289093611942e384d10456174c2c0449b85ee054c5a18b65160a04dc24d453f806612b41ba4369886614fc18580630766149c2c4430b88660d94050836909fe13f418582f702ae188408081108a7f13e44fc84fb0c8614fc2e3822b09a216642e9c00d04162cc22ccc4330b1214fc29385818c8613ec2e3822b086615961d9820b15e114fe27c89f905ee0bfc144815308660da41b2837909f613d42788309060a11942048401013e0c9c12284d101da04bc21e83970a1e16040d880590aca162429f89fd1c9602344598a1515f116265a183b315c11596278846505ee054c184830505fe159459f8b3b0d3a2cda2b2c2f705fe0a2429f89fd026e392c5ae8b6908ae22ca29fc93512520354460449b981a19043338937127617d449e443389f227e427e82ff05ee1af414484f909fa1af479f89f90936144c21482230865126e24d84f909fa1af44fc84d0893714fc24d82f709f213f435e81531e7e13d418481d5006201f40b1808d072d14fe27c8f3f1e89149e00a8be0893725344e7443385fe0c240d882f7051219143218641060a1344110898d1332264c4ca899712fe154c7074429805a0e3c0b143fd8042149c01143f9836201620cfc19f06530e84335831994aa2df20cfc55106b6067c27a83b50ad6145c2c786450c86190418482ff14e629c42c88a6b1f8e06ec0d8851512fa0c9c2a38a5685bf1914363819f06320ca41fc855f0a720b7c1bc849b1432004448181a515d50b7e322855f0a7215940dd82df0dbd0fe618c86c709ea0e641db86d109350ca618c819f0d8e13d41fe837906520e641db802907f202345f3805d0336240a194c6450abe14e45f3832912050ff60cf86c70c8a0ff42af8539138a2f9a1fecaa50d8d0fe632283f88633067c363831907320d7c190c64507060c8456e83f98a720fe42b043198c8a15942af81bb0a720c6433983218446240a18cc99f15ba0b7e4f28360833f0c6436384f5076a067c1ca82df06420e0c56742df86120bfc0da82df07420ff433242df86120bfc0da86430c8218dc56b8691155e0d7c0d489ad07360e7c4d584291351067e27a83b50632067c16f86c68853184430b85d10baa2c2431642df8c8a0c2417b82df06f210cc4ff8be109362be40ea83a70851126e18482ff093510ce1bc830905fe0ff421983a3160a126e014808d03620172219c64106120bfc21985450a8206c44d844338c8a190c3208a7114e617443088c0b181a16242e2843f15450ff6322864107f90c86322864113fe2f845318a570c2219ac3048ff885bf0c845f082df065306945be43218b820d7c1d18b051eae06ec7a1819486331b1c18c832109ea1b1c18c8be30c8a19041bc838315b20ca41da8c0907fb15ac1d08a730a8e07647e3432997c619042a88011160e00a4046805d0336258c0cb849b1cc23042190cbe30c8a0d7c1cc83a1181227142af85391821067e363819f09ea0e44278851706b20c8419483fb8c82166424a819704e622a430383fa8653191432083fc86430c2417f83290362266a18cc19f0a2e191432084f509e20c6419086cf07220d6419483fd8a8a151c52743298c8a1904521854314890c86321819f0d8e0c6419484f11e7a067c36383190652190c32083210b4d0cee22783f086430ca420585170c8a190427a84f106760ed4219856b07fa29cc523854706b20c8452b443397ee256c1f843fd834a0d061d08b7c8677191417f82f706760e642b28f3f037614e4259828503320d0445489c50a8a27221a0cbff13c20fc219dc33b0a7225b219dc4f108ba191432082ff05ee0a141af85450a8e0d8c5458a391152) (ReplayFast.packedGroup 6 0xc8632286430641162620a83f28b03137c1668fdc8ad30b34319455b9f5218ca2a4c0a1095e044229fc3f7096914de282860489eb14142848603021a1812279c08d004510ce0d6817287f7023402d4369823e193c1a9c64b0ce10d062b58bf68653067c50f42df9e76067c16f89610d8e067c32286430a5e0cf41a98a6917290a8611a8206851314c40ecc17d144d067e14481d9033e13e4322864109f60a843028bf30ac206ec4b78bae854313e41398645033e09264b5856083b313e4322819f0abe0e6436884f90c8a067c2af839909f615840dd896d03b20a840ca41d989f219140cf855f0732262c0ec824916a60694481432188662982124c2ff061206c427c8645033e15842af828909ea3f8c03b83b683b3076427c8645033e157c1cc832083b313e43228b63033f0a240cf83691701067e14484f5033e1444287839103b20bfc18481b10c8619046048b89179e0df40d289ab049226a20ecc19f05fe0c240d884f5051214441c881d906fa26b4322864109ea0ed433284f306520d020ecc19f05fe0c240d884f5051214441c8830505ee2de40d281d9060a0bfc18482f716f2069414483fa8493164418f41d9935a19144d3855306bd067e0cf851303b22e241248bce83b314dc2b581d88a6f067c2898b8704922f320ecc309060a067c27a82890a260e44467864505fe0bdc026853706fa0e0c5bc8ac9034a292c1dc81d503b21b72124c19f0c861904361813b041a09240be81708a6f0c24144864509ea0bdc4d3822314960ee40ea86650cd6275a219c6430c82299c2a189a8833f0da45c48b8b033e2e1a1b4c1a5169a0922194c1a5134d0c8e7d886b4835706ac52942498512092427d84f90c820ca43028273064619ac1a081a503250d061a08b8086470bfc18481b1051213d41da82490c8a190419189b114e615ac2a28a59072214444a1432385fe0c240d8828909ea0ed412483690a8e19941c883230a2224b44a143698c8213e427d83290c06125417f830903620a2427a83b5049219144d7856b0a8219941c8851112d10ca614486c704920ca417f830903620a2427a83b504920da472283730542151c308866507220c8c193892d0d7d0da62b48248863300ac091805e84932e240d28319171210cc6068c0105122fb427f8a0d049212544e58be11eea0da41b0855b0d2110ce27d84f90c82181413989f086d30a245f68bcf06fa13d41c8831918021914321864117121454555831b081622ac09d820d02e605c42a1851f14c10c662888bcf0c8a190c29b833d051229a45f64289919e0a22185c51d02dd0a2618584f90c8a0a245f0856103760c62185c369051213ec27c86450c8614fc2b0830b0b8a02ec21f8bb914123032185c28909f2191429f8561061610cc1b484f108ba256c7a189b70a8226942a485110a1e2f3c7be8c088a93190c4dc8645136e30045008519133914fe1b4830b09f61524597853f089e159229fc433165e150c32284f1061613ec27c854908ba151c52e804d034a190429f855f07660d943018a83002217d4585453f85122e22219c289061613e4322853f0b0210cc2b045818c820bfc17b858101762ee41428c0d04f2265a2c0c64109e211744ad89ba8a93190c2788f3c8a7f0a2427c86450866149e2b08f42886713e44824369861613e41448bf717b6191457e855e85130c2c1b488d305110da627c82890a4e10cc2b5854906f20da4111802d06ea125429f4369886615ac1b4804d0c4e1594144452786d210cc2b5804d0c4e0a242938565834a2e32293c56b009a17d429f443386d20a24219850f0a4e18440d28b8a8a4f0da402386270866143c278830b0a2210d414486450c82149c6078bd5082229f42a2831e8a4f0da427d86430b8a10fc50484330a1e2eec27d83690c86171421f8a090a222c345d44437808e191432089e713bd10ce4a1828986d20a2480b852706d20c2c144804d0ad6011c308843709f6190c21985c5087e143c5048bba886f2fd42878bfa85130c2c21b828917ea2e0c5cf816e85130c2c1b484370be613e42788309060a0bfc17b85110a1e10d45e58bfb170618442a7837907120a2454b8feb02e612dc58c820d0a97048c04e80ca886f10cc21b83690a7e17d42a7453f89f6190c7bc85c4886f0da427d86430866171421f84f906f2271c144c5f30c820c2417f82f706ea00cc0168289036a19d445486d488670da42f9830b09f2190418482ff05ee10cc1bc90170c4e3a9c21b8375006600b41448b69036a128433a44378be610cc80b8ea70c4e1904278830905fe12dc21b8c0f0c2214fc2888bd5086a10440d889b48a7f30142b5854a886f13fc27e86430c8213c42898bd5171a0e240b98adb041a10dc09d44338c8a190c2198627008e184429385110a1e2f4c5c5816f13220c6a293c04d0ad6190c32085270a262f345c38173063e0834205813a8a4f0134023856b140d10ce57b8c050a9e143c3088c0e86d313ec27c864106d2180c219855106120bfc17b8033006200b45b5814f05122c2c0ea8add036a071c0d4890912e603dc4bb443389f6190427c83690c060dd41bc82a10866144429344338c8213ec27c83690c060c2c1ba8379054210cc287852795ee301a219cbd717fe3df46084369861613ec27c864105fe0bdc1b48f77096d0da6219849506160da45ff8c1307ea)) (q (ReplayFast.packedGroup 6 0x18260b481670045181e10a82088bff137c16681488bab0a8c30c411f823e0d4c04344f787b613da0dbcc7d026e345a0d9c1b305f606da2e9c027004212041f2817a8ba307b41e984e68b970c447e24599879a131435a4571861e0c441c8456f84be175a254c2b10951159629d83b302c5149e22883f08a47148c29383a707523b6a293cee707463b7a291ccdb19ae0e8466c44f783e601dc04d44f18abe159c0fa8fcc89a3099412044c187c615fa24dc3d5077111862e385cd090617c222ec33f063910de2558bdc87ff120411543ef874e0d8a1b9c2d302ad0d9e0fb82a702d90d0623f817a865312ac1ba432185a604340a9430d80520234525805b06130acc0974305890617ba17fc47f07ee118217bc461085603b216fc0a708e20382146c03902350a2e15a8622851312440764281892217c212ec4ff0a61092607483510045011e02382808457011c2b84227808e0972112c0471595088e0238fda833f011c34c4193808e3f620bdc04709ed05b6023830c822f09e413e8d1881770a2c178828c809b089c17c8224808f190c322819f008e045c2c2816d1716069402682491805013602381170b0a08ac0b68c0905be14f432082ff05ee2bdc1bc804d0c0e0dd40198282809b064c16f80470a7a02ec08b8585045605b4604856b009a2eec607849509620fd44ea89ec82db08ac02381170b0a0b7c29e89f90c8a190c32084f106120c1417f81b1044205b40bd85d105122e242b589c113ee2a7c11185470b2e0c8453d838f08690a26144816d02f617441828047022e161417f8221061206c432181a5042e2612144c16d02f6174417f8309036208ac322864317722dd42b5856e82f7067c322864302f62dd41448bb684932d34298417b85be011c0cf86450c8619044b0853102fa05ec124820b04e609dc30384b116a509263218645033e14c40be817b02da08dc5b8416d860a011c08b858505fe088418481b105be14f405d822b033e19143218c0b177e15945c6816d042e05f44c185310ad63012115c0471f0a0b7c1d98a348327011c16f853d13f219143208bb3032615840dd819904e609dc30384b116c1064e16f80470a7a27e427880bb08ba045c2c28bfb17fa064c5fa85d1060a0bdc1a085230a4205f419e824311dd064e3218645033e14c40be82df008e14f44fc81170b0a2fec5d98b8302f706940b64139826e08e4495411785be011c29e864105fe0bdc301860509620a0a023c13912be09e416f81170a02011c79f83b314362eaa09cc1170a021914124804792be0c2417f82f702f60134023828502722ee42a18372827305ec023804d12be0b7c18482ff045640642a18193036226cc1b281388327257c194817b008e01340c986130c2a150c80c82ff05ee0a1418489990bfe06d402a80570942071c01a88ad06d223d2115c66b032705ec023804d0a8606520bdc329022e05ec2c1895f032618445dd85f50bee190c1fa843f1295064e115843f0326257c45483f5065108ae0bd86432036172a0c9c19305fe0bdc14286450c820c241f7419385fe0bdc08b817b050a160c194895f0c8619046048bb90c2209e451e8643041608ac2e58209087e16541f8417b8326302c0bd85b707fe257c105836682f70ffc321864105fe0bdc142817b14790ffe4af819318160ca445485f71ef60ca41f586430c823d3c4ad8a8e82f7064c194895f0bea05ea0c9c95f0c4e13044af86270aca257c1b3827903250dae2a1855503250ca608b895f06d60ca42c3858b086e0ffc607443786d6045c194858b12be0d9c13c8611086d0d9e1b38bb8886f0bfc17b811706520a141b5858b12be190418481b1132e06942b2862717110ca61b5895f022e1914320830905fe0bdc5fb83290b062fec1428bb30c2209e41f7ca390aaa07444e9436b808e01344af830905fe0bdc1b58543050a2ecc1b9c27909350dae17f82f7022e0a142c38047009a257c18485430c22400424d43678c4e2efa194cea717ed05ee60588b1177104e645485f7137d045e08b895f05be0c440cf864106120bfc17b8285027205ec28681b10f6e1f242fb87c682f7045c16f853b12be05ec3088c091772190c0cf86410b5208340d3895e82f7045c16f853b12be2ee413c82ff05ee0a1409c8641061206c44cb41398b320b7c32289050a4d045e4af82df0622067c322864106120bfc17b8117115204e428681b1050a1edc4148543105904e64af811711520b7c17f82f7027217d402690190a860d9c142894d032504e64af81171152154416f830905ee05ec0e8813906ce25ec0cd819282f7257c02381171152191432082ff05ee155451f413986e610da08bc95f022e1844023862705fe0bdc1428643137a09e42688bbf0b8a171c21f81390ad615545db819f0c8a190c298817d12be09e4115817b172504e64af861105be0c440cf86450c82272443b84ad0a1a2ecc1b58f3707de0ca45d4411792be067c3218641027217142e985a9041a045c5df81a784f2082208bc6430b8a154416f8311033e0c2418282f70c4e406412181d1022e0d9c1b288730a1904e60cf86430c823dbc2e985a70b52102c106895f0272069c13c85d4834f13c45d486cf08b904e64af819f0c8a190c2ea8279177e04e43138bb7202e069c29745d592be268c1048bbe8ba7257c60790011345166616f853b1e85) (ReplayFast.packedGroup 6 0x5c22dfc5bf10360044456830b000205942a6c4fb09f200042a68377127e108c200848512e5206e2df850f009238f44a28eea8b7f143c02480a1013a359409d8eea8b371a745444439892a3daa1fec273092a16fc2cd402d802200b2024c04901730e3c008830a809301241fe80151b2604ec6db404987d613e4085881b08520e3c185806307760f5c1ed8439065602e4024481b8216206c1fe80151b263734008830b06f22612085c011115a042c185481b80220ff4004800706160e3c40d88730d6e00546db8d93126e35f2439c9931a39206e008830b071e0ff4439850f002a206a439c0151b95206e6e785111be11afe04680208ca3000440d4637811a016230ac0171b610ff600883fc8c1309dc0cb43fd861622b4057850f06f20c6c1bc833d067e13cc304893f01d22d5400a8d0c861b104446b410b811a000427c83b306ee042c2a6430b915a092600084f9011a292c02d845d016204a4010816f83ee06c20b3c4111b3d028e185831a805b02bc2898965015e00b41bc869d0a1e24d2016c0a3013e23f427c802d014613f427f86b7013e12540578167096e00541fa843f089e258c64f4167815e143c27c800102c6028c0b3851306b218240bd41678002025c18680b100b5028e0518873034a249c0b389dd0c29059e49389dd1909028e27c802d015e144c28783eb0492059c051816f19aa320c09dc1a513b9028e000848b01d6124405184b10206017c316828b027505be0d2816f02fa009c19e831d0826321c0c18c7e82cf02bc287851309f200040b1845d02ce0ff222ec0010c6e24f20b3c167000213e40b183db02f50ff61248001061a088c1ac805f1e92009a124cc7d196e32f4209845c815f000427c80af115a0234124808d12fa0ff40b380e9127d09260b1805b075e02c411183fd04921452186c09705430f5c01140af89f20c3405088ad011a1afc31b837912fa0ff406f8167127e0d5c242802502fa19440578e6d1aae3c544c78efa815f0a840578eff16aa3572057c0af1a9a25ec18f42a19caa39c468f8d950542391a328c43b0ca225b44698d691bd23bb447a8ebc91a7259c6858d4311a634ca4b6ce591a46366473e8e49054308641504651809a19444b68977132a104c6e78e9f11ea3b5a4cac31f1b9e3b5c228821513e525b6057896d0822264e6828d3d11a634b24b6c31f1a0a34f4228821713e502be10d8415015d1946328804d12da264c6cf8b271ccd264e18f8e531b26086422889f2821700041b2810b00f918de000802d0206016a186c8ad09f60234186897d01460ff40b3854d0c6e24fa2a6c3650a992646209831c8d8f1b1c012498f84361064057498d92c200824c5c21b1c9d26260f9816c92e7089c279454d800225ca185c30b0a9926160d28af693071a74686497d871e14524bdc411082635724bbc0151a2125d6209896a92e702347ab807d12df0b640a9496d802a33fa4b5c00110f125a617c81b092cb005464949638bbe3ed24b0c0ed091e00924afc123018d256e1ea839092b307ec100805c92ab12dc1bb42ad855a06c24a9c221055e031a21ec47f087925461528220929b025c02e494b84ee03741054615802a18524a2c27713e1250e1aa80249283042449c493f871a05ea49ec05b0612017249dc2f302ad24e6154812e926f09dc7b14935802a326a2e0c37d0b8124b6315817a92570354057492989de10f2493c0151921249616c8566919727bc49280d11195247626586ba921332ac65783a1195123364848927019e233248dcc9104ee322a484c0db01aa22fa482c05b05660172481c2d902ad1b6632686d891ff0f6c1dd48d7842e235a47ec015193123d610a82a091e7005c66b4615813e31ea255c48501910ca625583290c2a0dda477ccb300263232456c8ad11523312470c0131b19235e18f859b0a8e05ca469c2351641234613c89f0919f09e47b148b38bc21712457c2171c9d22b600b88ab802a323a454c013192921e627c881a90e70054646408f811e0dda40dc3f3063e1254370c37906e905a60af81688b3f057c2cf42f7890a0bda2c0c15b0b011b7e2668a228dbb134c50546db89a627ea345c2bb0d1516660b085988dab057c4c4443987aa10e233ac1e30ce91b4e29c8fa0851b133414642df84b20b7a333c47d0ccd175626785d4816b122c05a46d18a72157a2b7c47d0add1b3e13280ec865314f419446bd86261af2366c2d702a519061598640850309c4140428984e20a22363c26d01d91b0e1ed809a887313bc1eb832d0656144c21c46bf80560e3c024810306e91ad617a830104811a6623c85190bb11a5e158861e8d2707bc0e7469183c6139a345c291049e1a4a33ac55709cd19ce6728cf5074233aa338c1f10cd70b540e7466784be1762332c0e5083e1aa4330402d805a0dd21a9c3530115182e28785dd0a5d167e12f847d1fcd15a6312860a87f3137c2b443078b3e189217ec66301c908fe346868b047d05a606782530476052a05ac0b501d9059618382fd02ca05a41fc41b7836e33fa328c6511a4e104c73346518822105468e464582ba05840ad889100362382321c017002a2ca201fc15d02c200fa320c057083510b6216817a8c6f121424584008c5b0ab410f462b86ea0f541bb462187b215fa30bc1b30f7515de29e85768c2b0f542c68bdd0682101a309c41307e5))) (q (q (ReplayFast.packedGroup 6 0x1a1a4b2c23504723afa07cc4a104fa25e406c80f892c7003c65049359b1a027468a49278bba182c29a81ff0a4923f62c188fc920314b453c464d8c9a1bca47ec5dd0b5923d6687809d1b0d235e0078c9691a7006402d48af8bba1712456c2791c3521e668780131a691b96664800d1b591b8e0098dde8d6f004c76446879b1608d470c40a38c1e08342d7402d805a028c3438d071b72027434ec5bf1afd1a1e343802d014604ec6dc4687805a028c6ca46139b52003c64a4607843239c22dfc9451b29082e13b820b02f206622c4c9451b2d14860078c9c889b003c646444b847a3522051c013014600b472341418bb205041a343fd9496309a051c3fd128a004c01680a301423842051c0a3005a3a92220c2f50361103e2588374817302e470f40a381460ff6016839b80263a221c2c0131a5502e604e8d3e814702e45ab838501720df45d1802d01460dea1c2c0b906fa2e6c1c280b9005a38c42878bc11c690e1605c802d013a2f046ae850f1ab10dee68f809d1c0502e627c8001017210441bd831f06f2184c24a8375005a0e6c7af82791e210dee1bd80b9082200b46aa809d070a38b21cec01319990e164a583f086f702e4208896a817300b405c89751cd604ec05cc0b9128a00b413b89011c8d042e0098e46817302e4085830d013a004c709430d802634c2085c02d0216380c016809d1a3d042e1bd802d00022d645ad830d092a0ff4719856b10f2103420783f508a611340518385062e1aec1ce85210dae042a1fec4f90002028c1bc816307660e7e00688ac86f702740168001061a040c0518379071230ac02d800d011a22b2186c4f900020dd41bc80a3834a028a05cc02d0172143c71a850f005a059604e8d5c817300b4718802d013a3562035c4b50c1900b601680b902c900b60358015005a144c05c837b13163702016c06b0a26005401680b9061a21cc6dd430d81723704186898b1a050c3604e8d7a80d702e400a8db7073e0c341fe844b017201ac1bd43fd81722f046de80a11af50e7e186837d01723704287869d1b7d0dee6de809f1a050c3605c802d1b7502e61cf830d0172005447e80a50dc603bc1bd439f861a00b400a839f10e6365a1cfc015061a00b46cb830d017216fc6bb809d19fe16241cd849d1b450e6e10c841509f613e42c483fd1ebd0c36457830c8703340404e8d78861b04ec00a80b9005a1a1c18685131bc2181c24f836306c20fcc1cd839f07022a14220841f0d522d145a386b2861b02e400a8687061a00b46e38d7d093e0d8c1b083f307360e7c1c08a850882107c3548b3516661aca343c8d7013e1b92303c8d3061b027446b424b8c4a181205cc0b9002a0c34016824b1b2d02e6343827701723d7c00a830d1b36143c6cf40b9861a005434380b9005a365c22588fc81731a1c186802d01722e8c3034687802a0c3401686b70d0e10645558d968d0f1adc00a830d0d0e0cfc4c886e39aee02846cc46878d6e0054186802d01721a1c0508b571b311ade00a830d005a1adc47f824b0dc51a1e4938e048cd31a1c0e446078c0e027c3348d268dc72f04371809d11ea249e2878e068dc723d42878d26861b04ec1868015128a1ade35b809f0dc50c6e19a831a861b04ec00a830c90e7127c1b1833915090c360168927061a21ca493c24b128a23fe684809d1b0121ce47f809d128a21ca47fcd0d0a1e344247eccff013e366247acd25013a381235bccfd01de0284371444b882208a20c2c0151b55042e0c285d6817339e42878e76805b042c0b2802d0172027c050810b002a0dee2df8cff06f635da016c02d0216059600a8d90805b02e404f80a1021600b400a8c3519fe35dc13b844b02ca366a225c50f1ebe367a05cc10b0172112a303ce7d0a1e39ea085c0150d6222bc00a802d021630e46e0850f0a2636fc0b28db68217005408586b70142027c46988d704ee181a35bc10b002a02e4372410b802a02e447a81a30d6e027c0b982151a22143c08546b782ca1ada47ac015005a23d40508945186523d601680b9002a30fa46bcd050a263442469cd890a2635f2439cd890a1e3612372cde90a263722371cd0b013a360a35bcde90a1e379a05cc01501721ac600b8da48b7f364c2898d9e8a2b0b4c0a945118826059e18e833707e1042e1c489828173059c2df810b002a02e404e8d7704ee2f7a05cc0150d6233fc0268d930a22005401680010366145427c8d9f043210540d480b90b111ac62898d9282cf16fc085801502ca366c287816707120c7a334c50f1a4916fe085802d002a30d22cdc1fd0d85153601084e3004d117635886e28217005422e809d0a9a143c28889450215153600a854d034a25147a98d888a9b00b42898945186636140b28d7c88bb005422e8017034605cc10a8d00892f19a4372445d802a00b409d8c22864f0854617430b835a3d4a0b2c3890d39042e6be830d1b1102e64c08495064e0dd2016c0b9005902be243848b09e5012600a8db0805b00b400880ae805b143c085802d00920c2c1bc81650b3639920b2c10b00920c2c1bc802d0d3a0592124c4b106ed05962878496809300b40248e630a1e01241248e7a805b042c00085bf01420c2c0b2854d00590c2e04f84f90002058c185845d00c623fa2dfc5bf0092002400382491daa04ec6a786b7128a38a2124c02d04920de434e481b842a) (ReplayFast.packedGroup 6 0x2dc025815f02c2056c44488bb00a2024463540b7807e012c0af816102b622e415789230e3e1c84444808d016e04aa491c2af11a122e601f804b02be05840ad88b9011a222403d877f04ca02c43748960917322e4132813112430bc4120477f82c2056c37d86fd00151dee0ad801b0656224c3bd8785062e1df43bf800a8f0b1e143c1800a8ef71de43bd800a9173056c0af89951182064445e88bf0dd226cc45c491f925e064448f4893958e068c5bb477192660644491476792420644498403f807e012c01486cf834a06a455f403f809600a40b0815b007e22541598130807f012c014809118d6012c04980310052057c0ad88bb003600fc0968393017e04fa01fc15b009600c4014890f007e2ae41c18b3c807f005401f8acc8097056c4db804b0d9e006c44980bf0ece01143b8890d12222684195890f062e2696579800d166526861f088c905f6026a3b8c9a1034626923b3c04b136e1b3c00c8893017a02c40ad877713721d9c4d387709373056c02589b70d9e224c0588777003202f4132800b0ede1d9435a816b03262d445b982770801224e4db84d105e204ba3bbc7690ed6002a200c7750eee002a122c4010b160912367c16102b61b3c4ca889a8d9f012c0b0815b112a26dc0c888970ce2224c012848f0d9e02f44d38898809726dc15989b90262012c0b0815b0dfa1bec09780b1001526de0af816102b622244db89b98566014409849b782c2056c0af8889117626544608191117a0b544dac1f3039d26ce0b58b5104ee2dca4d8c2a905051976028865c83ab057c0ad81d5032222f2464c053026107560b0815b02be22240f984f700a6230c0af815b05aa07542ae8545119126be0108263132526b65c28b1b042a2ed24d5c2d7029d26a616b80fd029d269e0b589a0934b2ad40068ab893470c5c4c249a1964a003457346d387ce1b4a4cfc31707da2f224cec3131ff5266e4cd8bc9162e10645fc499b93362c4c20a8bd0933710442098b1e9333014c1cb4993856605b40fb8992932f03f44cac2a91f31264e0fc802093230b240a448cd8a1e10ac2c3840511fa162423248cb919a232a4c7c0c101d9262e6568ce9094633ca4c2c9851316127c2508f0293173c1c2518f00930b38ac714849d1c4d260e73f8da092db3b2c70b84a31d6525ae4b58ec11c2a128c758496b92d6128424e8e1292d725b470d495d86ca12e24a5ce17026e36ba4a4cd9d1d06115c7374947928e3a6c74f84151a59251e4a489471a65252620c84131d7924d60a9807a92570a4447a48ff87ce15fa47ac2570d19234605e812e8f1b01d40a846898d121bca369c201013519d616a81f502d9194623f892c8b9f169c158821e86630cc47e045c187ae16fe1ed80228a87213430b8543109116265cc85ac8b030b5c121453d83e20092293c0bb050a0b4c088451182460442198c3ff0661140627f826704d614d2207c7ed0fe20ccc3fa439b86823f021b8c1ad0f710cee2a1884c86530e3c196431d8386071c75d43038fc21ec42a187e482d30b140b4427b8c721602124c53d065108a61e2867481bb00cc06e40b9806602e2105c123021d06d6134822081f3005407c416583ee0ad40da410b854e0a0a07cc9450215028e09b878c805b0c4481340018452028c07c820b0002104c5ab833b1bc500060168009000e000436980a302ca03e4105851111fe170447a420b82ca028c10580f916ae374a07cc0f90453059405183810146059400b820a840f0cfc7794165840e028c0b28db8840f059405186b082cb028c0b28001040e14f44398588840f05941148945014600040168009000e081c7e98d9e845325140518001005a00240038fa11b41081e2278b0c82cb16fc051c0150145037629e840e817314f412440a3840e028c06e8edb16ae02e206ec165014603745ab8e6a81bb03740b2c20700260c92051c0a3040e02e407cc0010a7a25aa051c0010a7a25ac000853d040e00b4328841101f21614051816508a62a045504207802a0004103853d00262e8c7514207802a081c000802d0012001c11484111fa63b82114c007001200b40008fa1188e08a43288f0e840f251410383031ce5081e000802d014700240038fa08003028c0008207126a14446ee42078002081c00a8ee4840f00540008e750002028c71c809d1ac20376209821507e224ac103400181ba0e6c6dc827b082600b40008b571b7625ac280853b07e20fcc21f844f092a0c7c18e8dc306f20cf419f83711b7e171449385cf129237021cdc39b0a2209ea1cdc0dd11a236521bdc47f0b91037606e827b0826149c1cd40dd84f6104c06e83f084f709ec051837b002e0e021bdc01504f7028c13d837a916314d430ac1ff0af909ee05188d10171037606e8e42841735fc04e8d0682cb38dc04e8d5e81f3059471a40a381f2028c6ee80150146004c75740f9802a260c051c0f90146257435840a381f2082c00a861504f6128401688b1014636ca105c4a11f06082a30ac01701f1082e07c80150c2903e610580f91b71028e2c180a307e5082e105894b1b5117f60098db88147102c10480a30bf9260e00b8db493030e84546497d89423c424bdc0171bb525e600a8eac92ef098c1214975804e008c0fe818e92e71a040c3494b929625e24b6c49f1d6d0ab60fc82ac92d7104c32846e58dca004c6f449678472)) (q (ReplayFast.packedGroup 6 0x139e3df803d1085139601b80390f750ab6001805b055a017a270c2730411129e6888d37046a351a044c1ed0111117608882a9050910be15b812e885b0cb41ea834687ff12e4204439b866a0dd402980c686db0564202436787ae0f8c3684331906220cc286415982b20cc2096c15902590d1e0ac839a827f056409f434182b219d219ac1590ca10cae0ac892c861305641a0430582b2264a124c15904910bb60ac893e85d7056421642e782b2174a171c15907fd0a1e0ac8366808f0564023422b82b208aa113c159044d08960ac8224833f05640cf417b82b205ea0b6c15902d90a062fb8286848b00c42b241d5834618220c4c1c30f6105de11885f082870db40a1415982b205da0c3c1a50a9d05de5cb80151655056600b8013167104fe217817a826709b4027410789122e62082c4890809040e242848b08090406245898e81f7331c66683a11989033613e82791c0102d617982f1043d02ce13480bd01d9027e26b85f70c621b9c30c4071817e013a022c0451c5a25f47854045808a3c642518e2e808b127c24e8e38807f0c447a54001808a09940378045007e0002025c333068d00fe16a84d08003057401f815b008a0584448801911b2012c04980910c8a0334474809f01660004376815b02ba00fc022864502c2224400c88d911ba13ac27482ed05d60b8c27080710c860d1a038c6a10d0a061c0e28f9511d900060ad815d007e0114025864502c22244049801911b2033447480910002238c07d88ec800305740ad87450e8e0584448826500e2002c05a88e5013e0004059c5b3048d027e28b8fcc80031aac34d86811f6205740ad87450e8e13ac27484e505da0bac0c483490bb200044758289014a02cc04f841d11be085c5d840fb9f6200fc0ae815b11ba01140b0889100322364025864500c6099427584e905d60b8c2708559048e16cc7ca86ef0d4a0eac19988e70202170c2ec88ea819b05740ad88dd09d613a417682eb0a3a03340c381c509ce1b2c34f8017068d033634086c514de1554476404b808a00fc0ae816102b6033402588910c8a006436988d911d2147407d88e30d8613dc0fc88dd11b6040c34086c514de071c0d48ab482070bb417581870312070c0d18ab481f7056c0ae88ed0a3a13ac27482ed0aa6139c365869f066a0d1a066cb7b008a00fc0ae816102b622443228019012e025446c80cd0a2e14747e688e8819b057401f815b008a0584448801911b2025432280cd020605740ad88d909d613a417682eb030e1a0c34f8337068d0336022803f02ba05640b0815b019a025c07d88e7090a05ea081c66b02ee2372080c5170a3e23ac2e18304819b2dec448404b81f6011601f815f02ba056c45a82d702ae05740af803f02c2221c02288b7011a1b3a022c15d02be00fc0b08887011a06ca01fc03f05ae012c022803f00df0b5c120404582060404022803f0602098c2a6806f01fa3382037c02100e601bc0af80b7816202dc066800a820700fc16b80450566090418081ae820300fc07dc2d709a1011601f82d709a200fc16b815f02c2011404680290dee1bd4005804b81f6054a022c03f05ae05640258095008a05b4093814e808b00fc02580951352011402882d702be26ac07d80b10202002c0e780b682033f54066c72303221c9a05bc72503221ca2058c72f0e62002a025c03f05ae057c0ac8161135e00844458671111a06444cb888e807f057c025815b02c2222405880531186014445d808d007e048c09387210e3e056405b8101118e23040c881d5117a2314066812d06ba098458a8bad117e08545bf40b182b6057c02580b118d61b3c45d40b182c2056c0af804b111207e40f988bb117a0644460803f02b6057c02587210e3e0402025c26500960bd4120404b807e012c0828123024a105c083815904ca04b400d80bf01d202c40ad8193123e040c3bd83e104450416025803f02460412095c1f7035d04160b0815b03661b3c44a410382b60414019812b1126015c081412d85aa2622095c32b07c204fa083c01b003202fc09184eb09d20bb4175815b0eee00cc01786d3120e243448889170a3a041c1a486a10d3e1a1436581871efe29ba083c315062e243c02bc3e10725012e02582650d45012e095810700ae006c00c804b007e056c096832b04623f043208513120e24344858281135a147c48c412d865e09940ad841b05e20acc3b4876b016e091409683e1072d04b60ad8913121a243c48a899f122104ae0258265026603b2083c04b0d9d040e3b383170ee1015e025832f04ca00fc0b0815b1146106c15482b7055e226c351815b02c2226445386fd0df603bc27282e71142165c05b88a50bf2015c22e8618816f041c081800a80af139427085f907da129a025c03f04ca0cbc025805702c2056c05b86fb0dfa04044b0889b0dd2064444b40b7807e0994197804b00ae049c0ac808d00360254029819302da0b540ad891f0ece099405b86a30ee102de20583170656269202bc02b02c2056c44a87690ed6244c00d80530ada002c486890f020602d448a89110656267a025c03f00560cbc132816102b6015c028889f0df6228c076848f09162274195899d11420c5c5998bc908a22f0a01fc16102b6012c01f80b702561ddc096808d06122252096c03f016e04ac096877782b602c43bb877f11730acc02884168257) (ReplayFast.packedGroup 6 0x1c6c00d8917107e075c42749fb95d22bb4581816b1efd27d60ad863913561bc47d4867d13f607ac036855913fa32fc6668cdb0fd61e7c108817f041e1a320f5c7cb0f3227d40f581e50fc21a043d849fd80da156415f827719b527ee41087f10f4a1f540ef892a93f33ed445b850913ef09042e649f58f9e24ac3cc49f388b21ab433c49ef9f6a22dc28485cd0a0a18144f6c2cf048126c608489b08c9b2234166864c90ef15142a3887693d70f6c01248d991b23c142ac855710f514e62b9853893d330741c48ce2931311cc236885a8a7314e436881cf0ec30ec40bd4729899613343b040f58e5203d4078878a909b21343dd89890ea9279e168860493cb0b4c086814e93c70b0c16389e893c3005469749df82ea155c666405580aa105a1d5c3330755090e1678242826b04d421f889901b61cb24eec48308bd276e31c89d989be246247cc16108da23e24ebc453047a20324eacca5198203e464749d38352305a22ac3270432085c612410184d204020b3c3131b5a0c3c6d38da902ce0c4c6d6830f1b4e0c446d58455174635e222ac30f1b4e36a41888dab08aa152e61b831b86fe0c6c1af4455862636b41878da70826340420583111b56152c1068da51b1e08240b9827303362a7422a8318939f00a404689349397048c7db496f80fa25bc03f49c99cfa086472c444f9a0e113c68948fb91f634446e784131bd123ee47d8d0b0832372247dc4150822341231ac5bb0c6923e61e886b2889f113c68548f791f623dc26384c911f123de47d88f7099e296a47dc4c50996133447d49c584fe18124e1c31100ea0eda4e0c59d086926fe10a821b1b8126f631c8fde860f0ac418340a7814e02a43f949bb83fe063a2bcc89d1a0513c628284f10af126e618b84c508ed24661e484c5123117a631c85e8936f124413885ee9367348c6b482171a8518d61638634864f314c1938c64935f0694627455b8c720b042ad892a935b18e426b85bb1fbd26ae1668630935313bc22f4665824603120aac1e702a911de23b8664934f0f5c1f2807c934b0ebc0b149a180f2240a4cfc02916dd16362c683131f2d267627783b6932f07bc0d84995842a3bb42098ed69327094c06a80e0931f03cc08e498983ce133c0aa497f85a20a1a4bec3d502f5258624685ec86f712241bd495385e20bec0e745858b0a179c2188b6c8b17162c202845b02f524fe130824305e20882499c02700420f941ac493192a60322497c11106e6044a27dc2fb06020882019c4fb095a00cc20444f99ab6031a019c4fb09f212b4019892d866a101a48fc485018d2456049807c921f161c2158404920f135c48748df89ae241a1a9c61f0d2e0adc065415582aa00dc1a945398a7215821b7c13100ba0dbc01483b88d13165448a41c99f2a1a240e443c5878a29d21d5c3c50aae08a47c683aa8cdf227446f8d008ba312040bd452b8ba219bc04443cb8c7215541e58fde898307fc29584c0923311cc18b8fac922f0adc464434f869e276248ac25b0bb5244e2ce85f0922300e450942bf857e0522487c5b50c61222e2ce85ec846328ac118839688eb033c071c25301c50b7623a888a823f0b8416e811e921b00a452582b300b5242e24882710bd9241e2dd863081130f4c04448ed834a06a462648eb890a05ea474c3d51f85239e15282d102d9239624688e387ae05ea45bc26f04e222dc462817a91bf08e47dc48dd9d8e085c74748db86023f3246cc7d510aa155442c40b7800e000c05b48d385220a7441648c78de219f42ff48c580420f9401348c389fe15cc29948c199663d8c66748bf80d203ea45ec5050ae6158a45dc5050ae6157a45bc26f04e2123401348b5846e229e6dc844f1b7922966e18da1042e37ea3d1c1b10f461eac2a28796914720d41f2870e8acb1eec2b2884c914320443fb8203104d20de23b847b106d060627f8180913f1e640b587b0913b08d411b8d1291371ef419987c09133226440680cf0f0d226606880d50ee51d5e3a9875b06661d5a44bc0ab014e1d6244ac0771fa922466d48db3089e36b214dc295053e0a6c4bf427584ea137c448489383fe1214136817b0ae6063a448c27704f219360a3864d0c61223e31f81eb0d19223626c84df10e1222e2ca825b0bad22262288f2c910f005c771445d800e000c05d82d108b920ce11a87cc906319347ca47718a12001c3b8477f8a12001c21284048ef7203419988028eef07c40e74771890e1204202476b92f636ca3b3c3d500b91d1e05680ab0e391aae35587b28e6321fc43185950ff9173e28484ff009a09a42e74729800e000c41380f308011c9627f83dd07be14ba390c00701d2031a37ec7ab0f5a14643d046f785560a1237ac82f0ab21f3a373ce5706fa394a367c1a9184903360668e5f04ee382a347c68f02391b2e0d287b28c2f06b41c186168d8b128c35246ab8f7e02b43a446a584fa209a34fc1f70d0b0a9c0d746838006234a340c2b50cff07ec0d846759a96085c6ba4527800e000c293467180b606ca328c1ef03a119160098d108c87142400384ff0b5e032c69b4637800618da320c00700060a9429341d78666075a304c60918d209dc622460984fa09e462145f9834a312c1be8c4e8acb207c42785f7035215922e9c00f029515b6177867f023915960d28c5689d720b44158591104513a63ac83170ea9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x91c3f480070922041c09a872d058302ac227425b916e091c284800709fe242c2f68961026a041c2448fc1080a23ec405410b848e14143e681910f6a1a042b0881303c615540858948837f06fc10a82171ab906fe3038d1e82ff030c0bf825b037d0afe3ff85b50ff509ee00b8e8c84b7115c35841bf82fe030c070804b037d083e2da85b9103107ae44085bb102906fe1238509000e36e40df8453026a206476e85b5080a205408089b712162334144417f8186012c0bf8247101a06fe6dc823d1d1106f65688cc082ff005c56f40e384ce2542061c0e10096030c6e180d701c503c61f3855e81c7030c02582bf1b8620340718e2515a60bba071c04b01c2030c15f80071b86038c2f98819101a04d428480ef026e3374078874f01e6204430088171dc6133c228844704f63bbc1df8145820605ea078c003055204c414182d11449038e40681350a12001c282860510023b8c2288eef15a6101471280f10e9e02fc21740c381c2012c06180e301c2012c06b876a8187030c070888d009617cc0a2817f0d0e06f46d98277104a20bc411846b13561bb4356801708b106f606d8277104905fe0258007018603840a28003021e05fc41280db0ed505fe101876b019e036c39d87f5017a0a242e74145837a012c0bf8eb501861414284860d037e1254070888d1eb205120bfc04b01861414284860d037e1254070888d02fe07ac0a2c3f507e6004c007801708d627cc0a241eb8096001c284850502fe181430780031ca238640878a6d18c6048c5a48d38837f001c28484051d7e005c78b41bd8a0a142430684b1009605fc70c80131b1505fe13b8121848e2002061c0e1111a012c28485050be6030c0908605057e206440689ab0dda1bc43798fa91f6219f44008275026a04043f48291059a18e40ad82770bfe018c0bf824d04da3f5452981bf03d505fe08087e90916001c00186a3111602fc40a810f08de096c70482170bad048606180e10096038e2f98247101a0364071410b841e08442f440e3911a091c40c89ab0de219f41668db30c9a052c07780630386038c3e640c381c2012c162812110e2036c6d9822d018605fc077810b0f9206946d0410b9b66000c153810b05ea0b440d787e70386289464f417f84e621c44468d8b028e19dc33c90051f6205fc2c782c10b3a06f444042c18a1214142f98603110604242ea876282ff229410440c38a12001c00185050c0a20bc101827701861ffa090c5f302fe04820dec46f0bad05fe20580cf01b608d439d8e5102021fd410a82170cde3b3421583f112c9048644689ab0de219f416285d31b65038e16889530505038602585f30f0e1e541238773058e237c376866301c21c7c44c847101c50386025879501c21e0c16083610f0e17cc1238773058e237c37985bb0c7204043b7817f046a0484756417f848e1dcc1278b4b1b6636841088a53037a06740bf876d0ed21d94136897e82431e1c12387730b7608d42288e51070e085410b866f085604821b0c7870be6091c3b982c711be1bc42dd863909ae001c5de8dc311321c7c2458ee308a2111c1c3843717ba05ec77484950c020efc1b0891d0f250b063c385f30f2a012c1238773058e237c37985bb01c21e0c31c8509000e000c282860508020b0444c871f02021dbc148824f04062ef47498e5d14a606740bf87690eca1a0400c878f03da1bea160c0070006100412387731b86080c13b876f0187362c2d1804d0186043a070c7950f0e012c28480070816101416080e10f160fb412383878f0e1dcc2dd8eef1d7e08d46f542c18f2a1e1c02585090a0a17cc3028793058222dc1218773058e16ec46f86eb0dda401433183870b1e165c4a8876e870f090c3b9879308d6102c28484ff024216bc15285d5043e1d1405280bd13261c7a160c79308161e1c28484ff0b4e1e442c885b502433bdc76682471bf608d43b940e1800e142420584050f0e11ac3ca863909ae012c00185f30c02100416083cf0f2216d448386eb0dda1bc47c986a91f62198c16e876f02421c7c12388990ade097c6f5841501c10486158840b0b9e09a405280bd04421d142c7815d052a132435d8121083e0efc01a8387062a0e5c3be43cf8f2a1e1c02583cf0b76091c3b943cf860e1dbc00380030c021004284840b080a1e1c02582bf0ee6080c6e182ef9dde114477142bf8096091a12bc3ad075e074a025cfb5116e14242e6892104ae3ed44f782bf03ae012c284817b12fa3ed417785cc875711ac4c4883885df0f6445b86b5031e1e8a15fc5df0c49095e0258fb511ca05f44f58fb511ca05f40bd82298922009a0ebc5dd0c49012e7da88b70a121734282804b13da1832025cfb513de0c1c28485cd0b66001c00185050be618044fc82b905e20bd416a85670102012c20087870f2a1e043b7876d09ae18c42ac86ef11e2075c3b281df0ab62c040e18ba083af22dc0c785170a5208a43c7404b8a0a159c45b888d03ae063c28b852d0a52236412b89ab0dda1bbc378869b11e219f402587d5106a21541e7869080970afc3ed87d108da0f0c02542bf93fa08a44144257911a21c442c87e7107e21ec03683aa83af22340ad85050ace0c1c4fa8871105e21643ff87af0fce0a4412b81df00da27ec4958a5305de4084350866d057e052c07780f101a21d8c3a1842f026202fc01a8865010a) (ReplayFast.packedGroup 6 0x22dc277850909fe0f1416c84590a6627dc2f743c58096097429e83d507ba16d40d9854f000601fc1e280370c020a8409882f1029d0f1646c87c90f821f0c3de87b90f62135c0f6889b00d20f122dac1b3004a116446c8c710d4219c229ec04b0466097445b84ef0a1217cc29e85cd0bde17b42da81b30d1e139430c86990d43069462846998366139430c88ed077e1a6446c83d70d4221ec43587191076212440989e30eba18e426b816108da237c2668b088d43151442785550fa51a6600185050c8e058c4d783a110aa1a462a288408c3314242e687c90f821f0c3da85bb18f21a442a986470f79139630c84e50f751a3e2848505054204c430d82a90c0916d627f800300ba016c15982a103620bd40fb81ef029e14cc1eb807e8a7b08cc45b806f00950a86284850501fe03f4306425d8a0a0972119c04b0a0a08cc12ec5610abe0ec416c83d707b614f40e74233809614242e282a1041e07ac00185050be616d4347823311b20b64328845904ba1a641ee816300ba0d343508e8118ee185c79346a1800601742b587191092156c3e1451b90ae146c42a4699809614242e282a1041e07ac2da868f0be608cc46c8459004908ce28485c5041e07ac2da868f07aa0f5c119864780f2074a119c4ff0a5e0cb40f585090b8a08cc7628ea11d5a0cfc41f883b0aaa1f42119c4ff065a07ac28485c504661a847348e73067e07143e8423389fe14bc0f585090b8a3bcc0e287e70fb61f8c3f087cd0fa2135c12a82330c8e1a62350c4ff0a5e000c0c186fd04da063c0fb805d0d22005c47646918f921f0c2aa87b08d1f3c7c00b8ec8841f0b5c5a041eb841e07ac43646879dea3a0c78f8d710cef085420745b587b619e446c80190a0a000c1f083db02c60f9427f832d0a5e16d404980970a3a3c947848f1b19ea31d41d18f2a8b6b13fc29785090b8a16d2150c04b09fe0a841f2852f0cee23122dac7af0f5a1ea437e85b51e6119e616c88848cef07f40c7809312750a860258505118a008c1aa83d70abe1164150815705e60bd40c7420f841e21c42db880c88b30b6422c451d8cee21d428e883c8cef146c28f883a8543000c150807e89c31cec39984e10e4519c644d87b889cb186427287488c3319c401b86188ce31be401d87548cdb069436746638e0e080c384464d877a215440988290ff2080c29146198e1a1396272803d0e01183e1ee83e10049150e2a185a190ee16821b4c4e506d1181e426870c8117022c0f681e10fc118063a4875711d917560ff84468ba71ea43cb87a509c21e822dec1f503a116be13680228b431f0c2a087c68ab700ec2fc454f8e2a1c04387870b09c30ccc476436181aa0d82265c2b30ce112963a7846b102d125e13b819888e30ec4001850500fe0f9c2b1446f92f208d472e81831de511ae2ea84cf0d1d11660f881d084b7096c647445388a61db403486fa88a701b40338702889f22dc29489ba8893000c28287730eda05d422483e507ae0f7437d878102c622fa224c78f09fe1de4299851d040a332a223c3e707c60092222ccf703861f3220fcdb30386327a20ec4c3097e1d52209c509092217240038103079e13fc2458fc10026370c6d08deb1ba203a422785cf082608543f943f38b5a03a42e743cf91220f3c75684511d7d0f3e22984571d490e1e11b823d114d0dae247817a86c3224445a876a85bf370411b8dfa858337ac11b8dbc853b0d5c0bd425b838a32720f9c00303a2074c0f9807c84b312344ba4135826a226438f422389fe14d41f1825c840b070c0e38ec281b3081406c8cc0840b070c0e38e8e82ff000c0bf41b983a61f6a0bfc09300f503660e28cda8187142427f82af043e402c11040619af208dc6c5404b8a12141402580c302fe03644388247101a16dc43680610fea0c1c270860480c3091c4068239046e363c28480070a0a080c4128215042e19bc6d8890f1b5a01844e3860280c3363c00185050c1e180403081a51b561b842a7410b8fce16d43f140e1905e16d441540d982fe030c070888d0096091c10781eb01b2042c2dd8205041a096c2c781b90c021674408880b08d60fb425e82230d4e107405280ab05121cb2111c5f30d5e018425241b9848e083c0f5810b0b760814106825b0b1e0b3445b888d0a1213fc28285f30c0616bc40b8489053a088c0dc80ed128204d4396874f0baa125c16f41b98b1e001c48781b8844709cc33b867d200a1bc42ea86190c661d3c1b584cb0aa226c4409880505ea16f20dcc40b092a16ec16682470be6088c80283f3037211242228dd48447091c2ea874f017e04d42e98890837302942dd863902b6198411186b3099e1d3c05f872d04b206e2111c3bf02f508162dd82730409042e123820f03d622dc2848007103208dc11c810b0ffe25442d084051121042e6c78007042a085c3378db1121e224206cc0c30096091c10781eb02fe14242828605060e036440c882f04061ffa06cc0c30096091c10781eb0a0a14243028307116e05fc070888d02b6001c2f98639059a16ec40087e904ee042c12d858f0b3a101440583610bde0b0414480a501960364319855103a6088c03181db03e205243ce902112550366378867d01b2051a111c00303a60e1c4d38222870f13fc0018803123220144be85bd00fa006429942c1848e202c3f48007026a1cb406482c086c3)) (q (ReplayFast.packedGroup 6 0x4fc25284e504650f061b0806f02f612442458fb50e4202b6037817b091612442e780eb00961604056820f082502b627f85090b5a21b4406875b10b61fd405683958b2a129a1b0c2a1009508ce2a383ce83f701d4011416589fe01bc0bd81fb091a12247e08491009608cc0a680eb048202e428480070006141415085cd09ea031c183836105f60ad430d85eb0722017c01385290abe074446c816486c301bc0bd80eb091a1244312829f8bc625d212ac00303f207bc03f41fb809608cc0a680eb048202e456980ef00de05ec23485f304aa07ec150829f02da267c1ca836110da1d6c43888510f82168c422429f8a12141430d89c483f7012c119814d01d6000c28281fb0abe19447aa81b284ab14240258233029a03ac12085c915a601bc0bd84690a0a17cc0f5829f0c323e7c12a81fb0abe194446c8f1f111237da0fdc5090a0a1a040fd80470c09095628485c903d621b4406887110a21ea43fa8255058e136c45286310dda11bc7d885170bb10a7e0258233029a03ac12081eb054201bc0bd84690be60f04436880d0eb621c442887c10c7a09540ae82c709b60a7c31886ed0de63ec452985d903d2145c278886a8783012c1508233029a03ac12080b915a603bc037817b0be60d8431b839486c314242e483cf03d611a4001805f0bda1324272807306c21f143af803d10950d86001805f079e1324234863d04aa0d843de87490f621eec3e484db02ba0b0c2ac83c1099a3f7a1b0c8ed0bd21d5c24783610e3917a60ae829f007a21043e9884f09b60b0c2ac81dd0bd117b640a880710321d3c3da88050b4718f426d83c10dbd151e1c384c9988208d463344a590de1f042a3884488c707742b64457846a0bba09fc0a5102e1ed425285470b222014405813f07210b7e3f1882b03221f1212ec5090b920b7c22b85ec84b3000c28281cb08c508ce037817b01d608cc7da84910bc20962053c5d3014e1caa119c23300960a84037817b01d61424282858102ae0dcc15c82f105ea0b6430284c90ce209742d1822084bb01bc0bd8487091214142b3804b05423f2412e467182f6142400384ff018e087c338848d0b5a17ba338c007018e14142b3817b09261a1c32d88d8899311a4247848b082620e442d875b10e221443ed815d09920f0c26d8559137908ce02582a115a601bc07585090a0a16cc119810d0c0a16040bd820f0b66001c28281eb02ae0c1c244810705b214cc2b385d30ce2236469a8d0f13ae359a338c17b091a196e2278026841f16cc248820f03d508ce0038003125d03ae119806f01d605ea300c94710461efc0c887d88447139411145ef8a1217242f685ef0e7e1cac39c872d0b2a174c25345ef8bde20543f4880b0b2a02ac6b945ef81aa36cc2bc88a5014e1d322f6c86d101a216c3fa85950e8e129a22bc361102a1fa440585950156357468884571ae50b7e28485c90e761cfc39587390e5a0f3c2ca85b91e423cbc22882de8bab376c452840e878b0f3c1c380d51bb636846e186770af108ce11982f300960a840a942eb890e05ea119c2f9116e01bc025850909fe08cc175826102f60f14312857b0b59174e3a388970e7116d62e282468af7121c01342eb85e6012c0ab857b00e60bac03788b70a121724180850503d6159c3b5857d11b21ada2bdc23300410bae11982f30096055c03a802084bb15f412e4233809601bc0038267018a08cc17582f3011a055a299c7f50fd20e1c1e742eb916e098c13383010136063400e807300ea3f3412ec5050ac614242e481eb11b21a1a119c00704ce03141318509116e17240be82f9060206c4037800300b208cc12e84e503d6319c62a881b1861097645b850909fe23a41cb83950aee0bac2d6423380060be418081b100b20bcc037804b04660e5405c81528467000c17c83010362016428488b70b9213940f5822398c6004c620406f80de0f9c1f1802300de17541f383d90096000c11182330af6189417885330ae609722bdc04b09c3142428286050642180a119c22300de0f641f3804b09c208cc45d85339376111a270c22300de17541f383df0096000c340861b09c2017434744e187be0f9c33f84e50006017428283d90a1205b416b82d90b9a159c03f857b088e14a40f58c63001e3082111c06f07c60f9c1ef83d900961424001830105f222dc132826d036217140f5822300ba174c1e286250d1e139462a8c63030631da1e2c2f905e6142428286050c060434141425d83a201fc0ab42338a12141430282d30b6901be277804b09fe08cc12e83c507ca0f841ed8679065a23642f6830700de14cc00c8093012e054456982a11f9227040b2c5050006058c0b286010bde13840538d630c2e30b2270c4e10e6d17be5248e4c80df012c11988b709de142403745ed80960f1428485050c0a180c04989e4878b012c11988b709de14241e2851700df01bc2f745b58a12000c28286050c0604344f28b9d00fe14f617d81d080df01bc2e643c58a7a0f741ea8379009608cc12e88b709fe000c1e2838d0b6a016422086190ca214cc46c807f0bd918662848505050e07dc30282b502d917b667a8f250cb63c6a220c2f1088116d61ee83d50096000c15085b500fe05422dac04b054208cc12e88b709de142400384ff0a0a0b640e8845905f614cc0978b9d0be2243c03543c58a7a0f74025823304ba) (ReplayFast.packedGroup 6 0x22c28484ff0a0a148c102848302f6181446c860d06de0adc027420585f20bec27f852f031e0bdc10287cf113e080c72d41f98122022c02581f908de23640018081094a017c369843709ca306c60f8c17126e3052252c00700060aa449c828302620bcc02e895107ce05ec23f84aa88df07e4237804b09fe12940bd847f090214ce7e08390894b0f7c46c446f8096142400380030a0a09240b183c111b20f7c0bd41f980060244040804b0a12001c23781f904920f040bd83e1086e02b665780ad19b50f0624184a483f311bc0fc800301220204025800709fe13d4271843707c214cc0bd839308fe12140298483071603141e045338006020427a84e30a7e0aac14182f312a214cc291453f802239ba299c21700223c72291c7cb0fe201b43b744e3815a32ba237c1f900060244040846f0c4a000c048808103f214140b1846f05060bcc4a8808b0096142400386030a7e013c49c813101920174242809702f511be045804b00060bec17c82ab054a0aa402f818909ca026c237804f800e032c02783c088df13fc282804b0a120dbc30141f98116024427182fb055211bc0fc44e380960244045828305e60bd44a884e30a4611bc02580030a1214140b1853f0c4a180a291c0030116001c06580c9026211bc00d805c89c71204097822b03f3000c040805f09c610dc2728c1c8117012c04581f907cb12041f2817a88831dcc403806d0f9907e604581f90882148c4b489748a5319bc1c2c3851a05148e0d9808b012e23ac025451d890605ea27ac52301b21f52220c1b3011613fc025809702f6120c29a818d08821862258cd2d038a3542045c04b01161126240848500450f4e2be852e85ef147437e42b5838a32ca0b7c1c5199d022e25882b502de1104025802505c614a41e984f502f6000c0d9805b0ca212c434082b5004a00840258509069a26a404580bf065e24a42ce81b10b8e0c0417b408b804a0efc282800302c6016c46c833d0042024403d80350be63174141893d11a2039c0b6824103b61124326815b0c7e14cc04586530c963ea41fc88190ffe1a2c41745338e0a228c331852289eb13d4025452989621a04048804b0006141422084f10d26158c27ac227004913c63b0807c89c30fe431787910b6e1dca1e9c4b1056a1a040d980350dfe265c3d583d303da02443b285f30f32019404386531f523c4c1fc87ae896305ec22084b108de138445b861900491386392802503ee3ae2258c1b30882000c02d84a78a12141430189b10c0911be171804a88a70f541dd4393868e0e4a21bc4530f021c3c03287d4837f1dd438480650f9d02b667c8937197d02460488151009602b421b81be815b06fc056804b0a12120c23784af0949046e33090291f261b5c08d874d0ebe1a243ac44a58b8e119a237c09102a1075e0bd8485013607f417341bf8122141428483730c1902460df80750096075c24084ff090a120c23f8073000e14142b382e7011a024429788d912ea0be4133865908360f060538878812306fc04881d700ea1414039856709de15f2150c2010af9075e0df809302f506fe056804b0a120f0424281bf0b8e11920dfc04b078212140df88b7004a1384150815305e20bd423281d7031d0a8602583c1037e12142708307004a0a2445b8509000e141415080cb1226062c023860d086f12bc22f436f88fe0dba1e0c1bf00450e2e284800709fe031c2d3804c86df0fdc29f843507160cb208ecfaf02390d8661481a31a3509661fb8fd083c7078c0f6870284471ef43e185530f9106260d98c1d0d42062463040a78ba6029c3a641bf8006012c240817b07ba06fc11382f502ae09541f1825900fe11640a9830105f60efc173804f08be029462e842b00e21894107c5a10c0d06fe025848102f6089c28480030a0a0d9c09f807f02a20dcc30684af135104fe16c81d0815b012c16b824100df0994035c26305cd012e037813f015a012c284850502a214540df83b300d506fe282892502a501be056806f02f6012c28480070a0a101421181530a2a0bc4125413d837e3b8409e8e5482cb013439d873f0e561ccc3a087370b260ccc0df8ee0827f012c037817b015a145428285090c0a054c17882f505ae1834003813f086e12540b2878d1f4e083c2e6822308820dba111c00300b606bc111420f841e07ac246802282cb14240a982d70b9a0b6417a815102f6000c282896f02c6245c2be88d906c2001c10781eb09120c1c063816486c33c7c6fb89571e59059628485cd041e07ac29984890ba621e209fc04b015a14240a985050a2a1834178860500de05ec2858007096a3f5c211862481d7201c3e68559103102b602582a1027e01bc0bd80eb0096142400384ff015a05942468487018e18b42d68fb50b0207ac2f74165815a059402581fb08dd02b609f806f02f603ac24580ad0e4218b2056c06f02f6123c2458491000e032c7da80ac84bb142427f84a4827f0d84037817b01d6142427f83c1091e1234243813f04ba1296026821f0c36169a12ec0eb009611bc0a6824115a6142427f85ad04b90f060b2804b06c211bc03a83c088df0594037800700060edc258892e87830f0401142df91d20cb209fc36102ca2b4c077806f02f603ac0258007000617cc06280c7091210c47da822112a21604178828f0562044c0ab84b100ea01e402c82df11d2))) (q (q (ReplayFast.packedGroup 6 0x12d2271c04b0a12001c0018249078113464bb82f10c4912c60258481090a120c277806f0036022c001850508b60dbc37484b50ace0ecc1b2805f094b075c01143b980de006c0bd83b905e20bec17c8539031d0e5600384ff0a120db4277848308b60e44123804d0006017c1b084b110450d86001805f048e013425283610f6a1f141ca87b286c3091c02683610cde1fa43a7803d08a912c63df87f31016080c1b044ab8006017c33687be894f101c233446183fa008a21ec63b0c7a21fa19dc77d109e231c1fc406f809601bc24082270036022c04880030a0a05ec1ee89a707c6158c4a986250b421eec19d884887fb165c39842998f620a643e5432f8ac20f642b3406f80de0cbc01343b98a121414125432f8096121419788b708ca0dbe28485c6865f006c025850902f61194461846084b30adc253406f8036012c003850500de0bcc16a85610ace0f6412c832f004d01be2688026808f191469b401b8096006c037801b0d6a006c2848505008e05b4167824a84b305ec18484851261037612c836f0611021e26f814a808f248400dc08b0096001c001801b044e021c023805d00be0f6c0bd847f090a0ff41dc80dd087a0324498846f84ce009a21ec12f085e0bc425343fd8096006c0458003010e011c02e83db02f6121411384f287a7086c4ca43c78f7e1f643c1880b0e722184432829903ba0b142db863d0b3d0c9e3b787e90fe61cac06788fa82df01dc0e94047878e011c27d816e808f012c045801b010e011c1e38327044e13fc19680910a12001c0018505018a032c242843507ee152430682d10a7a0a0a193c4f709ca089c27f832d009a0f4c21e80a7090a05ec19382570fde17e4355432788aa0c9c10d8c4887a701342728c29184a115436543c7808e012c00d8227010e022c04883c702f611fc24184850e42008c02681d7014e0f4c27f832d07fa12c423784e7094a0c5c01e87b8894b01343f78805072a212a237c4e90ea50ff63d8874b007a1f4a1e9c3fd0026308a1e3c3db07b205fc2728189034207a63d881b58fc215143e941a1838e071460c40478342142428281e90316011c02581a1003613fc00381b507b613bc048800300f6012c0038003077a0ad6124845e84ff070c72641f98ed2019438041e98342012c00d822709fe001c0da83db004609b40c782f505f6189425341e58f621c0c01d87d2836b089c0bd847f0906121401181fd07a6063c17c82670cb2106a0d0c04b0036089c0b8c02505ce0f6c475416f8a121414023c04703a1021e025801b044e13fc1ea8347072e021c025801b07aa05ec242822702d3014c01140b986ca0e42043c04b0036089c1ea84ff068e0e5c045800300b20234284849b06ca15da027c48505cd006e04885090a0a006c0f9804785e218944f3401b811602440018081009e03bc00d804701721ec43b687d50f9a1c0c16284dd078e079c0a4867b0c96021c0d182a08173006c0278091011602e413980030102079411d40b98006020411d81f902de001c087816902e202e405b825b0342033c0c8876882e31fac0c887b281730abc0da40478036013c05c800301220204045804b000e011c08a810f092a13d40f48171047507a63e687cf04061f2c02682af0442099c05e82e682e307e40b4817101f60d8c6634199838a338a0b4c7b503222002023c00301220204027801b01de09cc13f8047049a22dc0cc81e9036a0a840b481e582de068600180811ec603620b4c00301220204150808b0f621db43ea87cd03ca1f8c39384dd0c7a06840b442a1996632d411d88331919066613980030122020400d82a104760662150c047116e006c02780030122020404581f90f621db43ea87cd03ca1f8c44f829909ba18f413681690e4d07e606c821702dd07a600180910102022c3e587f10ede1fa43d987fb0476056c16284dd03ba18f44c8902103421a32023c01b009e03bc00180910102022c4a8804703fa08040f481f902de08ec10b87f90fe21fa44ef879a84770ad465f416f82de33e20fcc7b10eda1f543e687cb0f321f840ad82c509ba093c14c888f204205220f4ccb501b2227c3e5401b809e02e40018091010213d40488441009e000c0408007003609cc101810f0a46013427d82af036a088409182670a99006e00d819883cb022c3d881db03ca07a402387990fc2063447f401b8122110402780b90116071c16181f900361e043b481dd04761d940ba8eb307463aa211dc08b01221da421b85f303fa011c12688b704da099c3c8871f0a4618f40af82990d1a3ea427087948037071c0488441086e013c045806d0f7a006c42a823b008e22dc15088b710ae007400c818d106a1cdc28c80cf1bdd0a8627f87a50a6205d428d8ec28477071c21b81fd09f61e94291817502d6393200dc4ff07ce08042bf8047116e063429a87a5003605d439b80cf1b5d07e611d8774809f024402781f9086e0f9c150423b80da20820fcc00301220204045846f03f2000c04880810116138c25284ab0f621db43ea87cd09ba0b140ad829304ee32946518ae3029208b40ce823a895709dc0e28ca482e305d40b844a58f9e0714460446f996a0364056c1a50f61013e02780030122020446c80ac809f013c31281f90a1214da027c1f90a12141402782b10c0908160bd8485004d013e17c804b03f2024421b83e50882) (ReplayFast.packedGroup 6 0x12c02b847f009e1f6426284810fa20c5c242872709061f8c12f801b0b1e029423b404f81f6006c284804b00ae120c27f847f0b4e186c0488485017216b4045848109de0d1c234858f000e17cc0278267043e02941ca802312ea07f428b852f0a4a05b42a882b9133207e40f482cf04761eec3be884b109e207c0ee83f90c7a090a11dc23b107e220411e8864847718e411d87790f7220f440e83f903ba090e12f82931f5508ee11d87910f0608f612f89b8847718e426f83f912321bb44308fb104be176a0fcc0b90e3e1ccc39c88d50e86276439a41e9825a039432f90291f521b5c27085db110104b6129825f1029013e025804f00ad03ee0258057090a0b9c07d804b00ae006c24184ff0a1211fc2d68449090213bc282826703fa063c29785670c2903ee025805709de006c24184ff0a1211fc2d685a70c36112407d806303ae12041a38007000606ec7ea812d043e0f041b783950246092402981e9092e295470180171bfd07a60f48a550dce39746c8823d100907a60068da481f7012c04880570036120c27f850908fe16b42d3861b089212042778347090a001c00185050be603ec29785350a0207fc30a821f02da15441ca856703760d0447381cd078218340eb8249095e014c0f48497198205b40e681bb092e23ca0f4cca719560df419d40fb85ce099c4ba405780ae012c07d8227032727ac0bd40fb83f2064c07d8057011602440bd860f000624540e981e8832707e407d808b012213fc001850502f60f9c1f183df00fa0cb40b181d3032507e602b817b0a0a111c2af41b5834a274a0c9c00300ba1ec43e9855b0e0503ee02b8505037606d407d8563088e05ea07dc17b000602440dd81b5010203ec02b808b0c1e000c2828163129a13fc0c98180836b015c0bd81f9009503ee0dd80570122012c07d817b036a07e611389ea836b14142b183e7086d03ee0d0808b012205ec0d2876903f201b41ed87bc80df27c411d405780de06ec02b8091009610fc00380030a0a05ec0bf80fb04920cac24a81b5048607141fa8cc884870fd467841b5800e000c124804b087e0fd418e41a1838e09fa07dc09100de06ec0bd817f0116015c02584ff000603ec11383db07aa0174196818103f2071c0d486a0830306ec11d81b5034206b43dd83830712337a07dc0fb012201bc0dd817b02fe022c02b804b0006060419e83e507ba10dc02e823b036a06842ab87bd114600ec42041b599da185c0c4418181f6024403781bb02f605fc00d808b00ae012c21f8181036a151412181bb086e01b41f0877c836b012c21f80910116006c02b806f02f603ec0c081bb036a10dc1f08690836b015c048806f037605ec0bf823b0096006c04580fb087e06940c0c1bb02fe13fc3b487b90f7a01b42ab8ced19ce06d41f087010496338c7e0818108160fc4678424b867e14aa0dac4ff065a1eec1be8ce281f7024403781bb02f605fc0458057009613fc00181b50496096426083d907ce0cb421b805d047606943dd87bd13d2071407d4259837605fc27f80030f1e1f0c4248259044e0f6c196805d0ab61c6212cc85500da090a125c1bb02fe126c1ef83e10f8610dc121c1a5047506d6025800700060ad2037c04b000e000c15a808b00de1ec402b809102f6090c1f083e70369090e0bf87b10486126c3ea8437034a32fc65d83a11971090e38187b109fe000c02e87d30ab6064e1a6832c80df015c00d8091009613fc00181d303e20744179818f02f6269c049807d124e119202bc0910096000c282805702f603c41ec856103e23f540c782270036012c305846480af02440bd85050abe159c00180f111763f544dd401b80de015c00d809104b103763d9872301561efa05cc15b02be1c7a02bc509009611fc02b80a5009a121405380dd025e31741e080b900de142428282630486134430240b980ae0294026804b08fe121405380dd090601bc284850506de1ad413181930495015e02b80dd00de006c04880b904b30cbc1dc40dd85e2096205cc6250096121423f805700de142400385050c0618144a080e3019101661fe87310b221fea02bc0dd00de02e4168805704c6090202bc0b900960244045801b00de037402c8367065e120427f84ef068e110c16889b5090611fc284800700060f0412484f300ae0d8425540b98096024400d806f01ba0cbc2418509000602e417982f904c60a0c2e3854908cd02e600d85050ace02e41d9804b0122022c03780dd00b20d9c197848109fe13bc1a38443090611fc2798057095627b41b0c5090b8e0d8205cc5050036159c0258091011601bc06e8367065e120427f84ef068e110c23085090006026c02f84b105e2189405c44b18116000c037804b0122006c06e832f09020d9c23084ef09fe0d1c221809b00be14142b085670a1212c40b682ab017302e430144b1831a3f32221c48100450cbe001850502f603c416f832e81e30ec407884f086cf0374037801b0122012c0018505090a006427888930ac20b7e168877680b301bc06e80e3000e0314001808b00de006402c801b000e012c1ca84b109fe110c1fb8309112610d41b382df0da1110e2848505088512c600380c7019609a44a8439588fe247a06ec04b000e0ee424280dd08fe031a06ec04b07721414284860d0c0a001c0018091021e01bc04584ff01ba12c426884e3072a)) (q (ReplayFast.packedGroup 6 0x1c284840509a207ec085827b003612dc26080fb08fa1dfc0038509080a108c02684890b8a02ec12384ab03d6045c4658dc281f7042c003850904f6006c05681bb096e101426085050176000c0b1807f096203ec1f0881d104220940bd83330efe108c194410b815a06ec13d84c10036001c0018505096e0fdc08583650322020403f83e10736159c475815305e20bcc4648395043e08020c8c4c104f6042c1b280ad037614142b380d88217142413d801b096e0fdc00380ad0982000c2828163044e06940bd8103035a091408582e712ea0be413380c9025e088a085c01b0176130413d84b707ee001c05681a50b1605ec12381bb035a09140a880030a0a058c27f8227021614bc16d85750a6a1424081818d004605b40eb827d0cba04a415781d901bb03740dd8191016e0a2e41180ab0fd509f60038395055a088e05381d99a56070c64041ad898202b40d280030a0a058c0dd83bb035a07642be4201814e34ac0e28d4483b3000c17a8201126906b6260827b003612dc1fb8007015a06942c580030a0a058c0bd83bb048e14240818227021606ec05d84ff0a5e008c03a82db035a0bdc4e7897509f2356c13380a7070906b619d801b017612bc7798ef10c4e20ba0d2c0030a0a058c01883ad01b1042e0018505090605ec085846b00620362085c48302f606ec001850506ca0e841ef807f0ac60362056c4c1003602ec0018505015a042c0d68163034a120c17681d8834b02b400d80bb0216000c2608505035a058c171881d1056088c0bd82ed07be1c940d988290f6e14640d28e5a844709ec085801b096e02ec056845b048e20bc40085b7040f221c74941ad803602ec056827b021612dc1fb88230a12001c27f836d12ba089c40f881d062e0ad2085c01b017602b43e7827b09821424003810b035a095c25b8105820a05ea0d6c01b017602b44128821067206b20ecc1b30f6e069454841ad867621f470f416f83661eda085c01b017602b441287cf04f6130428480070b8a03840858257096e05ec20283fd0ee2040c76c881d02de081c771410b904a208419c8ee2815b02b40858003098214142588162821702b413d833b0036142400384b7080a06b43f385f70fca042c2ce861c821702b43ed833b0a121714085827d1c4906b619d801b04f6257427f84c1000e142425b840509a20cb41f283f904ae05ec081877f0912108c0b7804d022e12bc19f87ec815b09ec260833b0036142400384ff096e0fdc1b683e5015a257411384e104ae05ec2c5810309060fe4123816f044612ba0b7c4ff0a5e1574066c16f004502b619d801b019a06b43f385f70fca0a2c05641ad803609ec00184c10a0a058c17183f9019a0cec28484b7000e13fc1fb836d07ca06b40bd858b0906091c0ec8223867e005441f8803107a16dc6e141d984f61304066833b0a12006c25b800709fe0fdc1b683e5000614140b182e3035a05ec24184af03b214d20d6c01b07f2000c282816309de0e341ef83e106e218240d9855f067e06b43e1870103a6088c031852a89c31f4c3ec83170fa113461eb82ea8963006c13d84b7000e142420283f9019a13041b280fb09620bb41b88609036606b444d44b18036001c284840507f21dfc211804d022e103a1b8c01b05da18240d9837084f7134426084c30676006c05d84b10d4a128413d44d18982130c19d801b0176387c1fc8edd0997128441344c38a12001c0018505125a1022260c33b003602ec21484c11db6130c41384a31c3d130e00d83f8898310a419d801b017612c436280171d1512c600b8e0c895f0cec13e8e208937006c30e4117819a0cec13e849b022d033600d80cc8957013400380030fd6100441280b101a2340c4df8d908937086c7114429803612e2194c04d003602ec1fc813d0fd5089627f80030a0a0ca41c7842906ea08941a8847c8677006c19d8e94892f07bc0e882f1036111f61d7817a88ef071c0e28cc688d714ec0b183ad02f5118600d858c8893132c0d8440382f6120c2448402884301cc62f43fd884205ea1fcc3f904ee09f477243f99c3e09e471c435987ba0d62018c03113490f9613e82791c390ee610d89c887570234486423f965a08fa17ec47d05f90e86241839b87c205ea1c4c46d13590df600c872b00150d9e017808086c3120422f420b8056082a1a5c311129d0cf625981148677004c6e2432b8026235a18ec0131b810b9624284f2856b2b0c7434297802634b213fc8b10a5d066613f8199198509fe0e181c71d39072616581c8813f0a5c04f425d88621622030c96700c108c61ef823080b3102c02c4259854611aa125c1f7031d0926261898e810f0b34043424388160eaa11ec09d0cc908ee1ef839083d3160c45741dd8912222a08fc2c711bd028628788fc8067028401940fb890e08aa05cc11f05c902460d981f70695015e2e689dd0b8d013e10a8cbe80970f84299401b89fe1424025801b00ae11fc24184850b5a077402780fb0036012c02b848309fe12042428585011713fc011897502de1574297404f81f6006c284804b00ae120c27f847f0b4e186c2d6808b090213bc1a3848508d2001c0018505009e1ec43f187270fa2097c04887d307220e5c1b280350172087c052839b0e060f440f38fa28123012c02b848508fe120c27f8509003616b404881dd84ba02e613382e68123) (ReplayFast.packedGroup 6 0x1a5c3f5412f8216006c05d81d90f9e019c07b8227103a01bc27f80030a0a114c1ba832d103e12dc1fb8199062e208a07bc06d00ce006c05d8509000e054407b840509a2042c41280b5103a0cdc309410b80360fe400a81b681ef01b40a8801b017603dc05a801507f102d60038003016a02c207bc06700da054403780c102f603dc08586b503b21414001801b096e0dd405d81b7025e0e3c36181b3037e06d43db412f8a12171400388b70912177c411893111f5042e28485c9116e23942f0897481ef006c25b806d02a202b405d824701a206dc4138801104a01841e782c1046e12846fe40d1913204d439d406f80ce01bc1db40b5904a0344200406f80da1704033406d82a202d4036806f00ce02b428484ff03a6095c2ae817b090a123c248852f0b8a0764030881503d6204c40185191c7d02d6036806f00ce042c05a800f01ed02d600d80bb0f9e06fc0e183db028a130c413817b1c2a121424580b4821701bc03380ad003602ec6588ca504f21f3c0e28caf075a05140bd84c3104e12142458cad016b20941f6882280db01bc033801b017614240038003085202d40368401104e1f3c0ad84d50592042c6558cb102923294571849d093240840e2898b07fe0edc1138ca9077e0f6c1ec881d0d2a1c2441483430a55042e05a801b017601b403381bf07b60eda036c01b00de01b205ac06f003602d41fc801701ef02b400d88ac816b074c033855d0036254c05d8829016a006c05d8067103e0f541db40b580361504311882c80df019c056801b0176142400384ff04ee01bc21483b7104e0f6c1eb83d5103a0cb440f815101ea1d4405a81bf12a604bc05f84071346208a05ac01b017602b413b806f00ce10a441383b707b60f6441483d709fe0f54196881f02a2001c001840109aa03d43a884bf0e1207b431f8161077e14242a287b7056604bc09880bf006a101c41186b9130a10344c5406f82a202b413b801b0176019c2848007016a040c0bd83ad04ae1f3c1ed81bf00dd02d60568277003602ec28484ff096e0304413817b090a122c2488825104620ac1f6815101ea1d4449180b50b5a165437240c18036000c28284b70c5502d63f5876f01ee1fda033c0ad00ce09dc033801b00db02b413c8cb1001e386a033c067003602ec0018505104201b40b18377016a1f3c0858145071a03040b74145803614240038145096d03060cd80030a0a058c1c683e107ba03042a7410b91d60e341f081b30e121edc060c069036902d6282800300da058c03381d30abe02d41ef88ea816b006c05d8825000e000c62f840102b6254c4cb87b703a615440568509105e02d431c82cd1002173406d85bb0c6a36cc6d086f3033a08b40d5406d803612e4033810b090a006c05d88271042001c001815108021374284882f00da0b340e989531faa02d42a88801035a1bac7c9816901da101c0528119018202fc30f87eb0ea2234c12441ad803602ec41380ad0a12001c3198f950bea16cc11b85b7105a25ac41581dd080d042e00381510a1210240b440b58a0a074c4a98fd50682157a036c01b0176208428287cf0ace1bd40368caf19da1b1467d40678216006c05d80070006019c05880b50972209a05ac01b01762084003800302a2100405a8495035a006c05d8821000e000c0a884010f9e01b428285670dea24243628cec835b20843e7806d0036141466981c50ace33ea05ac495000e000c00d80bb02a210040ec8801019e06b405a89631b6906b66c08c8b074635fa05ac01b01761b141958daa80cf06b40a8810b016a06dc0fa81d9000e142424a8409080e11fc056801b04ee09e471d8cb11c3608d4403877306ba019c402839b0e0d07d6056801b04ee09e471d8cb11c36070c3ea83a307f106de0568277015a006c13c8d8c816b06b40a8810b036e246c21488530f1602d403687de816b14140e9855f1faa254c056801b017607d41a081cf114202d408c82208403006c13c8df8836f042c00d84b9036d076635a866a836f054408580ad0a0a214c39e878b019e204435a866b0ace1f7c0368277121106b6085815102d304a400d84bb0176001c0018169104e10040d681b70946128437141b7836e127c67981371bd906de67781371bc906b600d80bb0976209c09488e1035a004c6c141ad893a06460098d8082d304a4056801b04ee09e44704129803612ec05680bb12d6209c13b88ac8217006c001850506ee12dc282800302c6042c0bd822b07c2008a085c5050006058c003877102161dfc1ca842509f204a446480228217006c284800709fe042c2118405090616b42d382b10c45042e3b8801b01f60fe40568509000e01340858405081e122410185b5022f1dec403410b809a1414001837702a21dc40b1800707ee116c08580a702d2356a085c247009a006c056866f0ee61fa40db8e430ce903ee3b8850500060ddc056801b0176001c40e80b1104203ec02683290fd60ccc41283f708b6208c12380ab0cde200207dc4ef015a006c05d8509000e13fc21184050b16208c24182470b4e2004217866f01521d42056c505015a06ec07d80d90ace02b407d80d9021609ec260801b01761424003800312ba12dc235840502061dfc2118151009a12ac08b87f50e561dbc0688da50386324207dc27b0982006c2848007096e03ec23e8103021609ec00d84b701f6)))) (q (q (q (ReplayFast.packedGroup 6 0x1b642ec404589fe1214132817b01260f648048024807b0ac4157838a8063042c00d80bb0062019c41780450f9e07340a980610a1200f42e385cd090600c403380030a0a0152030c03d0b6600c42a88067015a006c05d8007000601b417082e900c220ac366882f0802011426f87cf1f2a07343768fb10482099413080b10fd60bf410c856e80c3006c05d8061105d01b600d80bb105e00f42d980310aa2019c056801b0176001c0018639008a1f3c0e6806110561b34200815b09be0b347ca86ed1f523ec4120824d04ca098434680b10fd6084c2b740618062019c00d80bb008a1f3c0e680f2808b00f42d980310aa2019c00d80bb0a0a06ec16584710ace15841d9842902f6209c2698f950dda3ec402288e5089e08a2022c01b017600c403383b30852209c0bd803d0b66142400384ff000620ac2e28227090a0d1c22d881d01622614022833f0ccd00f600d80bb007a0184366880080c3006c05d803d105e00c428280610ace019c1d98429104e134c3e780750e1207840b0847102f611a416585610c721544056806d046e08b40ba8f950f3e1bb4379844f03fe3ec4529882b0bb2175c28b8213031e099c3f5406d803602ec01e882f00621414030856700ce0ecc214882709a61f3c03a870903c211c42a88063000e072409485b7080620aa030c03d00ce01e4039806c807b006c05d882f003602ec01e81210006006c05d803100ce14142dd85b7104a20ac241805581e205ea01ec0070006006c05d8401059a137c018855100ce018c7ca86f10cfa021c12380d7100100c6033801b017600c4412803d00aa2084030882f00de034c40085bb0672376a037c01b017601844178031104a01bc07085bb116e1604400406f80c2006c05d8055104200f46fb815305b21bd2030c0550062019c28485cd01ee034a02ac0310a1201542e6801b017600c44128055100220bc2dd84d70c7202d4033806311ca2074236806108fa05ec214806f077e0f6c1ec83d5104e1f3c3848829103e03340b081ed097e1ae2030c01b0176200401e8031015a14240038489080a01846fe8deb096e132a05ac01b017602d4415406f8062006c05d8509000e10a41ff812900de209a05ac01b017600c44128055100216e401e8db31e7237da02ac03101ee00c4284805501ea091a02ac01b017600c441280070006100426c803d00ce018c15c82f105e60bd416a814b0f9e408433e86f1048e20bc31c882509b2056c00d85090b6617147ca85551052188422781e90f3e088430f81df0fd6234c47a403d803602ec018882500ce02b428480070006015411a88010d6a030407b80b501a609941cc842907fe090441382f105aa1f3c03d8045038a023422881af026231cc79187b70ea200f41af40f7848e142416b80f58b8a03ce45b824081a7000c07980808183006c00185050182034c4aa40f385aa07ca069c01b017602b402a82351002091c01880670a1211f42e288b70922090416b80b48183006c05d80ad00aa08d440082470062019c2848007080a030423e84890b89030600385090812019c001850501e5015601880670a12001c001850500aa030420480d301e7058c4b783e102f605143bf80fa81a700c4003850900aa0304202801b01762094033800308fa040c24480b10b8a035409040c18062006c05d8825000e142427f83cf018205ec2e288b70912177c248848d10463f04498894680ab006c0188509000e0ffc094403180ce01540bd80930062019c036c00312dd00c602a817b077e006c05d80310f9e20bc31c806700c6001c001847d044e0f6c1ec83d50c8e12e440e87091052207c200882702c207b425f82cd09be01b439780cd0d72193c23c86531056408445b814901ea1d4423980711045033640f803b092e1eda036c16108f613b450b808880ab006c05d80310f9e121424080cd003602ec0018007090a00c43e780550a12120c2e3847f00ce14144b784670842101c0f984b905e203ec0b188c90729015600d80bb00621f3c16a806c806300c4123803100ce06ec00186cd0102037c03682f305e2006c05d8007090a02c4241882b04be11fc411840102b620bc165863900f605fc282845b076a12dc1ba88271192015425e80c70ea21edc10f80f301520a6c231406d890a01ae03582408063006c05d806d0e5e1214069803102f5037e0bf817a81a7006c05d8179100101be00d806f038a3ccc2518e4080df0714794406d803602ec40080d300d900c600d80bb105e06ec03380310972209c4b686f50aaa20841ec88288063000c2828031075e0f8403f406d858602b40bc8daf038208246c7825302be037c0568007000614141068217042a08446d88d01047e01b406485b302520bfc19a406d9b1e001c10682151a0210ac0644067803602ec003800300da054408580b1080204bc40080cf00ce074c3e7825b038e070c4a5406780da006c05d810b01ee019c113806f075a05ec24181690f9e3f540454169803602ec08580f700ce01bc1d6817b08fe208c24184ff044e0d1c001806d000e02c40a88401025e2004067881d015a0dbc233841f098608dc4ae8da7062e207a097c06d003602ec0018007021602c403380f7044e207423d8151080201bc0ec82470b8620bc3e785b310560b2c26f825f025e15441d68f9502f61bb423f8fb11046175c16e858f09d6) (ReplayFast.packedGroup 6 0xf54635854280df000402281930a12001c27f84910206122c29a85c51f82091c0f5841301d21ea4436883910b6173c28f85ad0fea3a041e98d6c808b01dc0338509000217341398045004e008c0fe818f07b601bc0bd808b06e6034405681eb13e23682045c07700ce142400085cd008a009c01181fd031e01bc0fd80d1015a021e0f5876a80ef0114013802303fa063c1ed806f000213fc0bd808b048e01dc05081fb015a021c13f40ad8116091c068800709fe12242f18fc11262013405840a183fa055c2cd81cf0141022e28488b280ef0bc401183db02f6011401381fd031e01bc00080310036142427f824700ee022c297849305b605341db86d3044a188c05685a90862087a056c031044208f421d4077848e0bc401183db02f6011401381fd031e01bc000800709fe113c24485e31f8224c411080ad00ee240c06880b1864e23ec452885b101616ec43240ad8062141416d8561029a0eea022c027031a011401380ad11b5021e018801b000e000c0fd83b30679011600088b7004e02b40bd849304c614242e481eb0b5e225402284f303f6021c0688431114a36842198c40815b0f6c2d7408780c20be40188007000613cc0fd85aa80df01bc00380010a12102401884ad080a006c01183db076e05ec0fd84230b8a091c06881eb1bf6370c6fe88cf1b4101be00085bf00dd01c617d805d0c46150a037c509000e0412022c505010d0006000820513d6000600084ff0062006c0038003008a1214136801902f60f641ea806f00e214bc0c782f505f607dc0ab828500ba02b4087407184da0f541ec80ed006201c409281230256006c056c5b10a8501c61ea83d9077e029400c80070d06032c1838b91041d01be2428031000e000c038892f07ee117a022c0450b7e05ea022c0010062001c277847f008a257c252404580de11fc24184ef000213fc0188007000602b44ba80230a5e075c022815705e202c449785a50cfe017a058c5090062001c07f84a68157037405b87d901561f2a022c01b09fe120c0568975000213bc01181d7006a062c28b808b08fe01142168509000e028405882f1043e16b430f80b5128219742038327078e23ec0098946816b11fc2418469006203bc00380030222029c2d288f70182046c09680e4816300c4003800302da0a1c15481110b4a017a050c031000e000c08782db014102b60008fd5060213bc282818d1f9a021e2b083ba80df120c022836e80ab005c09e4045800213fc21680310036142c2848007000607645bd82470d6a170c0338263022a043c2d9818f0a2e14bc1ec817b061211a4242845b0b4a008c0eb865d0b62257c2d380c30c02005c09e87ed06fa1fec3f783c904be0502000c0310036001c0018055037601bc12386b50b86019c2d98045010e098c120800103f613cc17880df1fee043c234847f08b6274420d80a51262163c0fc86d511021e4441e886113b6212a043c06f048e170c35a8045004d01be0b880870a1201bc22785c680df02b427f806f02f6120c242852f12e901be04380ad00aa06ec018801b0a120efc27783d507b626a40bf8023029a03b405285c700de17c40c7811905f607dc07f8623041d01be28485c7014a0f6c1ea83bf0062000c0c585dd02da2414092806f050e0aac107406f87aa00c400d80070006044c1fb83530196067c03740a1824e05b2043c0a102f612140568055037607ec05882db05e213fc0bd8483090a25d429780270316145c279847f08d2018c01880ef010e038c10f858f014a08c40fc812d01ca197c81490210dae176c44085ff0f21021e0bd847f090a120c2348063006203bc00d8509000e13fc00180c90b5a106c30f8111014e119c1f584ad0726030409680e5016a197c04390210bfe2062058c0a102f6121401380ad12ea062c28b84f303f611fc241846900c600c400384ff000605b414780b1054a0aac1548111014e119c1f584ad072623dc05d80c18e7201640fc40bb806203bc09680b50c92021c3a740b1815a02840bd8485004e25d40c5816d0a2e07ec23f848308d201540dd8063006203bc0038003021e0c1415782b708ce0fac05b812d016a021c40a87e9101602c440b40b5800e000c3c8876f0f0a1e4c058c0ab0d9102b6018800700060be445b806106de02840bd848508fe07ec01384f3021e099c064841a814313bc2324089913a112c2bc406d80360a2c03687e90ffe1ff411a82370bee37f2036c2030156202a033c06113d9015603387d100c600c4077806d03f61c9c3b6847b010e01543e64087858a033c0a1847480db019c031803101de1214036817b0f9e01541ec83d507b61f343f087d30e06009431f81ed0112058409986550c9602947c9868b051a1f2c05e874a80cf01dc03c801b0062001c001806700460094139848504da04cc0f8810f02f611944be818f04160494059807107b231ac050861f00df16842b2406180360182036c063006203bc00d848502f6037c1ec83d507b6053408680fd0fc2009438182850fbe1d2c20e826d050e0a3c1b440678062006c003800300f201dc0118025090a09b409981f1031e05ec23284f103a20f641ea82f105a2182c40f810f0416187c63585a080c30bcc17c828480ab1ad412385c3008a16cc031803101de07ec01380230dd2098c0c783db06121f8c39387e70eda145c41b825f0bfe)) (q (ReplayFast.packedGroup 6 0xc240f585090b8e1dac05a8059061207ac000801b095214242e380a1015200c40bd80bb090e122c30f82b71f9202dc05c840f017e3a4c72882171d9902fe04482351dee086c72e40bd80360f3c7498ed104f2209205dc0010816142400384ff02f609742438423016e02e420780bb1b863bbc17783f0817719bc10182151306209205ccddb1d5a08d477140b780021fa408b8d5f1dc6085473940b5814201642848241016a0c242da40b58036142427f82f904c216b430f40b18036000c0038031014202a42d8810e8153006c37b40a180360bc4311409f80ee06f411c825a8117000407587b503463072027c001000602043f480eb0882013a03bc7e70fc616dc3e64075842a1fa2037c50909fe122c1f9404f809e322202cc49b116e05ec2468491053d00e602c80390fe5011617a82fb050900e602c87310b26218200fc01b1dee09e479a40198fea1fac3f987cb057e1ffc3fe8059057a131c04f40018032091c2848001044e23942e240198002089c284801911ca172200cc001044e007c01c801900020114037877100ca36cc6d0818306ae37ca037c8e30001011600083d702f600e40be80190002123c3b8835700420f3c4bd8019079e00e40008227026a39fc03a81831206111201cc00107ae05ec000822700721e7402281eb0ed600643b88013079d00e600c800107ae089c0bd80390ed61dc4032c457079d00e60f585bb008a1eba00cc001044e21c400082270032007e47281ea80330004113801f0f52006428485cd07ae00e41b5803a8073219c018801b000e000c08986410a4e1fd415382ab0f8221bc0b585f51d09007e00c85090002089c2e68039008a07ac00f803a808b22dc480403b90ce14242e6880d003600ec41285fb1df23b4411a8dfc8077219c26985090b9a2034163803101de006c07e80d108ba1e1c6d981470fb60714418403987ae00c400d80070006044c293806105f60a740c740198a12000411385cd101a0f5c00388e502f607ac24784870e76216c00c80c70eb602a46a4889d1a71006628485cd0062042407f882501a21e1c13a8dc2800300c407784ff00020114037801900ee00e4045869f01420cb4058871510e221143e083cd0c7200ec05a810d02121e1c3ad888d099a1b7c05c846900c6019419781b8816b006438a88450076000c28280b481631a7c28485cd0032001c0588819109e20fc38d87c9079211b401d80b7081208ca05bc03101de043408487950ec6136406d8abb0dbd02c634f85090b9a006401880b70b7602c408484e50992318a058c509000e102405840b789ae18e427f832d006203bc001850510061c1c40287b508da0f2401d86df0e9e042405ac3750bf102c61e785bb08ae25ea045c08b01430f540bd8077008a01bc00c80010036142400384690922040c24580e903d627442e7841310721c54438886d10b61fd443383d102c218e416e84bd09a60c8a045c039008a01bc13680190062000c28286831fc603f4084812312fe01ec1ba899d01d900e6022806f003200c4001808b007202447f1408b80ee011403780190002006c284800709fe0f540bd84690922040c24580e903d627447e085cf0826219c2d688390e2a21c4412885b13360f4436e40398a12000403b85cd008a01bc00c800709fe0cb40458039081610141e780a1016e02c43858707062e16ec05a40b7879e206441f8387062e3b6411a8dd0816314242e68007081610141e78243016202dc40e40b182c2090c1e684c50c72135c35d86f10a121734003840b080a0f3c05b8803023e09e405840b789ae18e42cc869b079a14242e68317016e07ac05a40b7936e145c1a440b580263742050c509000201dc2e68007081610141e78243008a01bc00c801b09fe141419888050e1a207c42783d10b76058436e8413108e05ec259847d04ae1f4c20f8235034900e60458509000201dc2e680450072201440f8843109e16ec08087ef0406081a01cc08b008a01bc1368019006203bc01c870b0e361c24389846d079218e426b81010d4602fc38280a50df20a440ae84cd023900e603b804500de09b401880ef02c202d440c8865105e122c08086a3017e0aec0bd87ff014a1d8c1ec8203049e0a4401c84cd10f62b1405040b58116142400080770b9a0114037826d003602d426680b70b76104c07680bb0ea21ca43ac80b10952080c3a640bb817a02fc41187f3040602c205bc80b0e9e02fc35140b58116135c31c8077008a01bc136803101de02d4401880b11f21a8c05f8f93014a0a343a740b58116135c1e681610a12000403b85cd008a01bc1368031000e000c2dd82c7082603b40bd83d9016a2074414882308da0e2405f83cb0aa2043c32387ce816b09b407680b1040602d405e80bf0fe502d613680ed014a0f3405a810117221efc0aa8758816b135c31c83cd0fda1d342368295122102c62dd82068117142400080770b9a0114037826d003200c40778715101a21c4422882502c218e4163808b10b6122c08086a302f61fd405280bf07b2093c148875b10d61334050c1ed0ad9022e38a883907a2211427f832d0006090c2628317011602443e0408b8c72058400d803b03ce0a4c6368c5918de18a41174077808a01bc13680010062006c28480070006091c35a8067048217140c782f105ae1244144844f0c1605ec087820b0c3e) (ReplayFast.packedGroup 6 0x1140c7852d003e13cc342817b09120d3c1cb8542803f006428e804d003222dc0238045031e14b400f8001003201342278505008e0b7c2b188b7008a063c01d82d3059e2364068817b0bc637d200fc047008a006445b804d0046026c000844f0a0a0b7c018801b09fe000c14282870552017c027810d06ee007c025404f800214142b1806701a223642908dae808b006c022404d804e015400c404780760064023817b000e00c40018115022622dc0008505091a12240118975004e22e42f1844f1262157c22c805300c1011e023801902f6123402c80190076011c01880ff02f6013c0038489018e123445b800112ea009c2f1844f009a029c030c8d91add013e24680010a0a013c2468059920601cc01140478032147445b817b091a122402380ad12e9013e32d85628077006400f803b0b1e006445b803d0036001c4988047009a013c3fe80590c2235aa02cc58f009a00f43fe87f30822184445b801b09fe354c7e0848d02ed013e00c8047116e163c0038931007600f427f804f00c2016468e406189fe085c69e80599f820156246817a809f163c00d89b30002000c282841110c6013c10b8675063e0de40b180551a82127442f4055892a163c7b589b2809f10e400d8d290002000c282837710be1274690403b8b1e006401e801b014a013400f803b10c61fcc10c821b0c22397a01dc0190b1e029400f8047009a106420a83b9003200ec023c509000e1474202403b803205ec00084ff091a120c7e0840f1df5007e244817a803300f402a804700320b5c033824704820be4131826116f605ec00f857b0071007e23484ff0a1216a42d9803b0af6007a01dc01b1a8e35d413c882b0daa1cba00fc0a70d7e106a00cc04700aa00f4018850909fe006424a80ff02f600ec2d4801f0b920dec22d843f0072029c1fa8d68803f00ec023801902f600c407f832100aa00f400f8309014e022200fc4ff0a1216a400081eb0bde121c0b2806b016e0354412886d10de1fd42c9801e8077011c00c817b08d200c407f832100aa00f4000801b0a12000c282804d0716163c211840b06120dec25981eb017a00ec027808f0581013e05e801b00ca08d4412886f10e217dc77c403b8e5a205440b881910021d3c09682808033015401e80310036142400384ff0006006402685a702f6121c01d8641022500ee23780c28033011c00c803d0a120154018800702f6240c0398061016a016420481eb01fa00ec027876b090e01941778e7f00ea0222030c5090886172200cc03d09fe14242d48055003205ec02c837b0072029c322864280b311a427f85090b52000400380b5081207ac2f78fd102ca013c096886d10de21c43ad87f510ce164c7694019808e00f4284805502f6171c01880fd0a12001c05a840903d600ec027876b090e0bbc73f8019042a0222027c00109fe14242d48165078a02da023c055007a00c400d8509000e13fc00180470222045422e80610552030c14285a9059e171c027817b016a03443b5404f800214142b38003010201dc06c804f013e08dc29181a1038e2372029c04d0155011e02a84ff0a1200f402c83090b4e01342e8817b007201b402380a70002006c0018505048e1ad4013845b0dd212cc040802302c6014c04d406d807a015402c83090ba205ec27f85090b4e013401c846902b210f40008031003614142e383c10d7a021c044808b00da3b3c13c8e9081170a2c397406d803e0c7411b806d0e59022628485c709fe169c026801b0116022440a8817100220643f485930bee35d2045c4ff0a12169c00d8d371a5634ec13c84ea810f013424a80310212029c04380350a52000440388171032200c3a782a3099e136c1e18a12810f021c045804d184e30a422a80890fd1022e14b8ff30619021e6848c231fe6341202cc50900b203442e4808680d700042ea40598a1216d202ac03d0062142400384ff00b20494091808b00aa03fc05480b10b4e032449884fb04c206bc2e8806a81630bac054c0270062016402a80ff0116048c092803d0002142400384ff004607f420b809b06ce02a418485a70192099c49840a98a121ba4035c0d10b9207ac0584055800e00c40458003022a142405480550b8a01ac2e34055800e00c40458003022a02a402c8123024a00f4000824702f6055c05a877f03d600ec02a82550162076c180806501861cb440a8801103220443f4815f0db50156123816d035e015405882ef1cfe01944008b21003d02d6284800708fe129a058c01b1bfa370c6d08c4104f2068c3db40a980620164091803d000e0bcc17a814d018605ec04d80c90143121c011408b8062016409181250002006c28480030a0a03f4084828508ba0bd416780810ace06bc2e3809b086e0a84045809f19ba334411a8c9e80b305ec00380c700623f241ca84870862109402c846f127e083400d895103d602f40098dfd034e370a02cc5090b890156284800709fe087412e403d80b202c405a80a1015205ec24084850a12171c018800708ce101c07f80c70172015401e802680ab001c06385090b8e13fc2d680a7011201543f440b9800e031c013803d014e2784680403d807a099c10f40a9816a01640f580a10a1213fc0bd80a9017202ec2d6403b807621c205dc01b007a188a05cc01b000e187c34b82b7019217ba054c01b00de1872050c0b500b2))) (q (q (ReplayFast.packedGroup 6 0x23403180e7000a00d403e871105b2074412081db03e202cc40480850f4e145c12889730cad008e1898a51000600740748311004625f402a84b48047000c52880e90626059c00e80211342009c00f802306c5009e00480050a21008e24f80151d49008604683130a0e001428183111eae01ec1da845f07aa01540528515096a0f3c306896b10d10076188808f077a003e0e9800f0fae00440e38ea8801f003c75183a71d51003e1d483a31d65000e1888003011a003c04b8009061e00841c8801c8043066c0288a8701890076001808d14a20c64045400380060074187800500460084013818f06b20e92013c021000a022401183550ae1000e004800509de009c0018023004203241ab806b0ae20172013ca5106260c3c188808d001e009c243806d0135009e04a801d009a13bc27e802704fe063a026c009091a12240138023126202542f1818e803b002400e804d04d6041a026c01d0626019405a800f05e629442838311009a099c130802705ce1724243816702ae0f3c036805f0141013600e831300ca02d417c82f314a2002428384fd0a060c4411e825d003e0a0c25a80a30ad225aa00ec065016a013400e40b585e6001404680a700f608f40a9404d86260024187826b016a013200ec00f14a20c4c1878311003a009c133823d0137017c04d401d861e001405b818d003a0d6404440b786020c3c27e80211266025c51d40b5861e09bc13885e501690266189830f0a0e13f42d68098816b179c49940a3811e059c0a780a280cb0bcc03240b3861e001404a81ef004a0d6402e40b18626141c05680a90b92117c1b082e4815b09bc13886be81570c3c1888391075502961898507011a273c05280568153099413186be814f09a413386be814b001416a82d700f502861238e8d1c2a332409c8ebe813f0054744409988ce251c1e7885c81270054751407780ee3aba03fc02f00fd017e02f8ccd198a331c4c08ca480bf026402f809281373ac47528e9b155a332204cc0931eea0fbc75440939d6611dc52a40918102023e4558cc481172754040c01101010226048805c805302340148f57076a13bc1eb8006805301cc046802903a20bc416c81b100fa256c5254073860207c40394087830a3a8a040c00d1b5101de00a8db480eb23b40cb4073811a2632038c1a90d8101be00b8a3080870964021406586020742007c8ef001e0192036c09d12bd01ae133824a80cf0f6c4e14065801a363a030c27912e1017e24f801e80b300bc0004055805e048c1fd4053802e17f2027c0131ba5013621a80c8809728bc5264047945e004c2264031801e22a200fc031003d00060008b0e808b00047f6403f800200fa016c001005900f60008f40807700045584039800229fa005c001001500de000850c8063005c0098d7e803f384400a8d7880370644709401980020d2a003c6c70045000e24580a08003006400383dd07c200941ef80390036000c00f8623000207c40fb83028003006c001801f0c46006400383df0072000428281b1009e0c0a00fc019000e0f741f08023004a09b417882fb12a6063c28b80528007006400383dd07c2009400083df0006141403f807d0abe1162003c001006e14142af80370032000400d8003000e074c049807d05b204fc3288070800f00642778031000600ec003801f00b6048c01e80ed0602013200fc03b0366001e00c803700020fa41a6800300721f4c2828163000e007a01dc00100721f5401b87e1008a000c2828163000e006404b8093031215ac01d4045806e000c000850502c6001c01c801906aa0d141f48097012606cc0e987b10bf21f4a01bc003000214140b180070072006427f83e307ce111c0258573008e0cb404887d3003f01742fc87b0800f00e400c8035008a007c00383e70ae6011c0d981e4803f0064022801f0002000c28283df07c200dc03f807d0abe04fa01bc01907be0004282804f003201141aa83e100460f7c00f8517006a00e427780010fc21c0c02982b905e206bc3d880370e9602cc3e5829911b200e4381816103c600641df80010a563e4421b824f16f61f32029c00100320f7c1f080390e061f840ab843711b214aa022c0390032000400d80030a0a012c00383dd07c2008c012826d031e0bd402281f10f9e01fc2b18157086e236466d827919f5013e2af81d2800f00d400c80310036001c00181b30a86188c2d882ab05e21394087809302ad01360018448808f00641f380010062000c0e985bd029a01f201cc0190002000c0dd8039012601fa01cc0010376006402688bd0062000c282803907ce0f7c2238163068a02447f18047038e060201cc001009a00640dd88bd0071011e00081bb0032013445e80d9008e10dc1b98053009e0802029c001104201a4384404f801a011e00081bb0032013445e8046809b06ec00085050096158c01c404b80320f8c1f38447004609b44dd4039800206ec46c8039008f0e7412d4039838600e201ec023000600641ee8091118900ee339803b1e4a0e8c78d403b87520e9c786403980223aa200fc0190132062c4a140198076007c00c8047051207ac0bd803b0a12007c00c80470512172401e848b091e01bc2e7803900d602dc76682351ded011e00c80e902f5007e01d80190a12091c00f85c4807723ac00c401f892205ea00cc03d003222dc023804d089e) (ReplayFast.packedGroup 5 0x21c0028ba31c21002e005801c801f0044047400d8052009a005c0170026391c00980170016006c006808f18b6003c011c1d51c21003e0d18313008a003a00dc00b00060e7a009c0130015005e00a800b8016005c6e980230b0e006c019869c8037006c00580171bae374c29d8313006d008e00580171bb2374c01180331b2a24dc6bf40238036005c6eb84611bba233c6ca401b8016005c6e9802b003232540388c3a802f009c001800b005600ec61e801b04ee065c0d1806e8017002c18a80390045002e00b8d8f1b4e002c0038937004e00946bc4017802e008a01cc015002e009c001854b1b4d00d60018046804b009402c402d804a00fa015c0250059000e0128002800300940004019804a0062014c039004b00a401580251c8e251409d8324804b00a404f8024805700540124029802600965288d8f14a236944a2813b0701008e5288da880430e640208195010601a40dd807f011d00760298afe801f003c0b9400b884e144c0058fc0801f34bc10a8e8880170d441a6817a801329447444005813a00ac002400780923aaa001c00300790016005800380062944040400394a2023c00180051eae073400383130a0e02c41208056800f2944189816708ce091c1e7880f002a3a2411c8eac800b001400e8003001202942818311000d0026002801f003a000c2a88a51062600d42338247079e1f740078063011a0022007c313079e119c0b3808f026e05443c440098626119c1e78717101e078404282c30cd2194a003c56107b20eda002c311004600840128a9d000e00240118005004a044c0938003022a2a740108a51076205340bd80af0ae20174007816d03ee2632007c0a7001d0096010801d00060c3c0028311004a0ec403d80ff1399009601080050b4a172c044802480430c4401040238622008400e8003005200142818023024e013402e8561000a25640d8404d86220c3c4ad402380120014011811080530014281806701fa016c2b0830f062208ea011c00500b601ec2d2401d8732000c18783110046007401383b100520e4402a402994a2007c01483111d1603e40b3402986220c3c1898b1d1d362a3474c402794a20242011c00506220b6403380790d261d9c1db401d86220074010c09720450076188801d000f26742e58006803b000c52880050762072c0e684f1015605b405380af001f141c05680a90b8e0262001c311001e0ef4001830f0051003e528800306220074007808e803b00140468f5700fa0b6403981d080072944002800301d20074046802100460e6403e82d903a207bc4e58152804729440b38311004e008c049402794a2000c074801d0042)) (q (ReplayFast.packedGroup 3 0x21a000c0050002002c4c34001800a00040088015011e000c61b4001800a00040d18383128a0d7c010801e80030c6c743800110e63834017800e800b001400c804b1c8e068c0038e970012004c1bf8e8904ee0d7c0108e108013001403a40078096391c0038077000a00640308008800f012c00680070096391c002801906160022006c5f30096391c00280190346163c0068d2f141e0de474489450086061a006c009009604ec7234005806a002c009835b1d4a003474b8b57000a34ba00ccc5b145e313200bc02b0121004e00980870012391c00c8c5b005a008a009c031002600ac04340138056013a002c00b1d4a) (ReplayFast.packedGroup 0 0x528800114a229da000c001002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29738 : (runProg 6 (evenMask 217) (s29738,get4 s29738 0) p29738).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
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
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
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
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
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
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h66 h68 h75 h82 h83 h85 h89 h99 h110 h111 h115 h118 h127
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s29738 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z4470,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1247 96),Z5668,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2130,Z6660,Z2130,Z2130⟩,⟨Z3141,(R (R Z7400 u82 82) u89 89),Z3141,Z3141⟩⟩,⟨⟨(R Z352 u67 67),(R Z4726 u127 127),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1508,(R Z5852 u127 127),Z1508,Z1508⟩,⟨(R u112 Z2273 112),(R Z7042 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3510,(R Z7555 u82 82),Z3510,Z3510⟩⟩,⟨⟨Z650,(R Z5189 u127 127),Z650,Z650⟩,⟨(R u96 Z1652 96),Z6153,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2515 113),(R (R Z7175 u75 75) u83 83),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3990,Z7741,Z3990,Z3990⟩⟩,⟨⟨Z991,Z5436,Z991,Z991⟩,⟨(R u54 Z1932 54),(R Z6372 u82 82),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R Z2892 u118 118),(R Z7299 u75 75),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z4222⟩⟩,⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z4522,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R (R Z1355 u82 82) u89 89),Z5721,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2164,Z6899,Z2164,Z2164⟩,⟨(R Z3207 u110 110),(R Z7438 u89 89),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u65 Z450 65),Z4777,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1534 32),(R Z5870 u127 127),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2314,(R Z7067 u75 75),Z2314,Z2314⟩,⟨Z3660,(R Z7595 u83 83),Z3660,Z3660⟩⟩,⟨⟨Z697,Z5226,Z697,Z697⟩,⟨Z1749,Z6224,Z1749,Z1749⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z7207 u82 82),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z4056,(R Z7794 u99 99),Z4056,Z4056⟩⟩,⟨⟨(R u21 Z1100 21),(R Z5472 u127 127),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1989,(R Z6433 u83 83),Z1989,Z1989⟩,⟨Z2988,(R (R Z7318 u75 75) u82 82),Z2988,Z2988⟩,Z4274⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z4590,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),(R Z5752 u127 127),(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨Z2191,(R Z6930 u75 75),Z2191,Z2191⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7484,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z501,Z4926,Z501,Z501⟩,⟨(R u32 Z1576 32),(R Z6048 u82 82),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2351 48),(R (R Z7096 u83 83) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3826,(R Z7617 u83 83),Z3826,Z3826⟩⟩,⟨⟨Z743,Z5308,Z743,Z743⟩,⟨Z1824,(R Z6272 u75 75),Z1824,Z1824⟩,⟨(R u54 Z2748 54),(R Z7240 u89 89),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z4114⟩,⟨⟨(R u21 Z1152 21),Z5503,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u48 Z2032 48),(R Z6532 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R Z7350 u75 75) u89 89),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,Z4346⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4662,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1440 96),Z5811,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z2238 u75 75) u111 111),(R Z6967 u83 83),(R (R Z2238 u75 75) u111 111),(R (R Z2238 u75 75) u111 111)⟩,⟨Z3433,(R (R Z7522 u82 82) u99 99),Z3433,Z3433⟩⟩,⟨⟨Z588,Z5063,Z588,Z588⟩,⟨(R u32 Z1629 32),(R Z6108 u75 75),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2460 48),Z7131,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3876,(R (R Z7702 u89 89) u99 99),Z3876,Z3876⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5404,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6324,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R Z2835 u115 115) u127 127),(R Z7264 u99 99),(R (R Z2835 u115 115) u127 127),(R (R Z2835 u115 115) u127 127)⟩,Z4182⟩,⟨⟨(R u32 Z1209 32),Z5574,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2071 112),(R Z6588 u99 99),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3086,(R Z7374 u75 75),Z3086,Z3086⟩,Z4406⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4484,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5681,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2135,Z6692,Z2135,Z2135⟩,⟨(R Z3155 u127 127),(R Z7409 u82 82),(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩,⟨⟨(R Z378 u4 4),Z4734,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R Z1516 u85 85),Z5857,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2280 112),Z7049,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3543,(R (R (R Z7579 u83 83) u89 89) u99 99),Z3543,Z3543⟩⟩,⟨⟨Z654,Z5208,Z654,Z654⟩,⟨(R u96 Z1656 96),Z6164,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2519 113),(R Z7180 u75 75),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z4006,Z7755,Z4006,Z4006⟩⟩,⟨⟨(R Z1015 u4 4),(R Z5453 u127 127),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u54 Z1943 54),(R Z6388 u82 82),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u113 Z2930 113),(R Z7304 u75 75),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4538,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1359 u82 82),Z5734,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨Z2171,(R Z6906 u89 89),Z2171,Z2171⟩,⟨Z3223,Z7446,Z3223,Z3223⟩⟩,⟨⟨Z472,Z4802,Z472,Z472⟩,⟨(R u96 Z1548 96),Z5922,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2319,(R Z7073 u99 99),Z2319,Z2319⟩,⟨Z3708,(R (R Z7601 u83 83) u99 99),Z3708,Z3708⟩⟩,⟨⟨Z714,Z5247,Z714,Z714⟩,⟨Z1759,(R (R Z6241 u75 75) u83 83),Z1759,Z1759⟩,⟨Z2672,(R Z7214 u82 82),Z2672,Z2672⟩,⟨Z4068,Z7813,Z4068,Z4068⟩⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),Z5478,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨Z1996,(R Z6496 u89 89),Z1996,Z1996⟩,⟨Z2994,(R (R (R Z7323 u75 75) u83 83) u99 99),Z2994,Z2994⟩,Z4290⟩⟩,⟨⟨⟨Z277,Z4606,Z277,Z277⟩,⟨(R (R Z1411 u75 75) u83 83),Z5765,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨Z2199,(R (R Z6948 u82 82) u89 89),Z2199,Z2199⟩,⟨Z3333,(R (R Z7494 u82 82) u83 83),Z3333,Z3333⟩⟩,⟨⟨(R Z509 u66 66),Z4933,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u32 Z1580 32),Z6062,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2361 48),(R Z7100 u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3830,(R Z7628 u83 83),Z3830,Z3830⟩⟩,⟨⟨Z748,Z5353,Z748,Z748⟩,⟨(R Z1844 u4 4),(R Z6284 u75 75),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R Z7246 u89 89),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩,Z4130⟩,⟨⟨Z1173,Z5526,Z1173,Z1173⟩,⟨(R u48 Z2041 48),Z6541,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3049 u115 115),(R Z7355 u75 75),(R Z3049 u115 115),(R Z3049 u115 115)⟩,(R Z4366 u127 127)⟩⟩,⟨⟨⟨Z310,Z4676,Z310,Z310⟩,⟨(R u96 Z1451 96),(R Z5816 u127 127),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2242,(R Z6991 u89 89),Z2242,Z2242⟩,⟨Z3439,(R Z7529 u82 82),Z3439,Z3439⟩⟩,⟨⟨(R u68 Z606 68),Z5069,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u32 Z1636 32),(R Z6115 u82 82),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2467 48),Z7145,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3881,(R Z7710 u89 89),Z3881,Z3881⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5413,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1901,Z6344,Z1901,Z1901⟩,⟨Z2840,Z7275,Z2840,Z2840⟩,Z4194⟩,⟨⟨(R u32 Z1216 32),(R Z5583 u127 127),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2079,Z6604,Z2079,Z2079⟩,⟨Z3099,(R Z7380 u75 75),Z3099,Z3099⟩,Z4422⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z4494,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1312,Z5698,Z1312,Z1312⟩,⟨Z2144,Z6708,Z2144,Z2144⟩,⟨(R u54 Z3163 54),(R (R Z7414 u83 83) u99 99),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨(R u68 Z385 68),Z4751,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u32 Z1520 32),(R Z5862 u127 127),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2287 112),(R (R Z7057 u75 75) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3616,(R (R Z7585 u83 83) u89 89),Z3616,Z3616⟩⟩,⟨⟨Z666,Z5215,Z666,Z666⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6192 u89 89),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),(R Z7185 u75 75),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z4020,(R Z7775 u99 99),Z4020,Z4020⟩⟩,⟨⟨(R u21 Z1044 21),Z5459,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z6400 u82 82),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2958,(R (R (R Z7309 u75 75) u82 82) u89 89),Z2958,Z2958⟩,Z4242⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4554,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1370,(R Z5742 u127 127),Z1370,Z1370⟩,⟨Z2178,Z6915,Z2178,Z2178⟩,⟨Z3234,(R Z7455 u99 99),Z3234,Z3234⟩⟩,⟨⟨Z486,(R Z4900 u127 127),Z486,Z486⟩,⟨(R u96 Z1558 96),Z5942,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2341,Z7081,Z2341,Z2341⟩,⟨Z3739,(R Z7605 u83 83),Z3739,Z3739⟩⟩,⟨⟨(R Z721 u110 110),Z5259,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R Z1763 u66 66),(R (R Z6252 u75 75) u89 89),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R Z2676 u115 115),(R Z7219 u83 83),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z4080,Z7838,Z4080,Z4080⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5486,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z2013,(R Z6505 u89 89),Z2013,Z2013⟩,⟨Z2998,(R (R Z7329 u75 75) u83 83),Z2998,Z2998⟩,Z4314⟩⟩,⟨⟨⟨Z287,Z4626,Z287,Z287⟩,⟨(R u32 Z1418 32),(R Z5785 u127 127),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2204,(R Z6955 u82 82),Z2204,Z2204⟩,⟨Z3341,(R (R Z7499 u82 82) u83 83),Z3341,Z3341⟩⟩,⟨⟨Z519,Z5047,Z519,Z519⟩,⟨(R u96 Z1600 96),Z6074,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2402 48),(R Z7105 u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3860,(R Z7632 u83 83),Z3860,Z3860⟩⟩,⟨⟨(R (R Z772 u75 75) u111 111),Z5368,(R (R Z772 u75 75) u111 111),(R (R Z772 u75 75) u111 111)⟩,⟨(R u68 Z1859 68),(R Z6293 u82 82),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2787,Z7253,Z2787,Z2787⟩,Z4146⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z5538,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u48 Z2048 48),Z6557,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3054,(R Z7360 u75 75),Z3054,Z3054⟩,Z4382⟩⟩,⟨⟨⟨Z330,(R Z4690 u127 127),Z330,Z330⟩,⟨(R u96 Z1458 96),Z5832,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2249 48),(R Z7005 u99 99),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3455,(R (R Z7536 u82 82) u99 99),Z3455,Z3455⟩⟩,⟨⟨Z621,(R Z5137 u127 127),Z621,Z621⟩,⟨(R u96 Z1643 96),(R Z6128 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2482 112),Z7154,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3885,(R Z7719 u89 89),Z3885,Z3885⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R Z5417 u127 127),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1919,(R (R Z6352 u82 82) u83 83),Z1919,Z1919⟩,⟨Z2865,Z7288,Z2865,Z2865⟩,Z4204⟩,⟨⟨(R u96 Z1232 96),(R Z5597 u127 127),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6624,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3104,(R Z7385 u75 75),Z3104,Z3104⟩,Z4438⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),(R Z4510 u127 127),(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1317,Z5705,Z1317,Z1317⟩,⟨Z2156,(R Z6888 u83 83),Z2156,Z2156⟩,⟨Z3181,(R Z7421 u83 83),Z3181,Z3181⟩⟩,⟨⟨(R u68 Z398 68),Z4771,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨(R u32 Z1530 32),Z5866,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2303,(R Z7061 u75 75),Z2303,Z2303⟩,⟨Z3620,(R Z7589 u83 83),Z3620,Z3620⟩⟩,⟨⟨Z690,Z5219,Z690,Z690⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6208,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨Z2645,(R Z7191 u89 89),Z2645,Z2645⟩,⟨Z4034,(R Z7781 u99 99),Z4034,Z4034⟩⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R Z5463 u127 127),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1977,(R (R Z6415 u83 83) u99 99),Z1977,Z1977⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R Z7313 u75 75) u82 82),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,Z4258⟩⟩,⟨⟨⟨Z262,Z4566,Z262,Z262⟩,⟨Z1376,Z5748,Z1376,Z1376⟩,⟨(R Z2185 u110 110),(R (R Z6921 u75 75) u89 89),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7460 u99 99),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z492,Z4921,Z492,Z492⟩,⟨Z1572,(R Z6037 u75 75),Z1572,Z1572⟩,⟨(R (R Z2345 u110 110) u111 111),(R (R Z7086 u82 82) u99 99),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3761,(R Z7612 u83 83),Z3761,Z3761⟩⟩,⟨⟨Z737,Z5264,Z737,Z737⟩,⟨(R u3 Z1783 3),(R (R Z6258 u75 75) u99 99),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u113 Z2718 113),(R Z7225 u83 83),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4094⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z5496,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R Z2027 u111 111),(R Z6520 u89 89),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z3009,(R (R (R Z7344 u75 75) u89 89) u99 99),Z3009,Z3009⟩,Z4330⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4646 u127 127),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1425 32),Z5794,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2214,(R Z6961 u83 83),Z2214,Z2214⟩,⟨Z3395,(R (R Z7515 u82 82) u89 89),Z3395,Z3395⟩⟩,⟨⟨(R u3 Z530 3),Z5057,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u96 Z1606 96),Z6092,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2408 48),(R Z7120 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3864,(R Z7695 u89 89),Z3864,Z3864⟩⟩,⟨⟨Z777,Z5376,Z777,Z777⟩,⟨(R Z1865 u99 99),(R Z6313 u99 99),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2807,(R Z7259 u99 99),Z2807,Z2807⟩,Z4162⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z5557,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u112 Z2064 112),(R Z6572 u99 99),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3077,(R (R Z7367 u75 75) u99 99),Z3077,Z3077⟩,Z4394⟩⟩,⟨⟨⟨Z346,Z4716,Z346,Z346⟩,⟨(R u21 Z1484 21),(R Z5837 u127 127),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2259 48),Z7032,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3463,(R Z7543 u82 82),Z3463,Z3463⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5163,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1648 96),(R Z6136 u99 99),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2507 113),Z7167,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3978,(R Z7732 u89 89),Z3978,Z3978⟩⟩,⟨⟨(R u3 Z953 3),Z5427,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z1924,(R Z6362 u82 82),Z1924,Z1924⟩,⟨(R Z2887 u118 118),(R (R Z7294 u75 75) u83 83),(R Z2887 u118 118),(R Z2887 u118 118)⟩,Z4214⟩,⟨⟨(R u96 Z1241 96),(R Z5649 u127 127),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2113,Z6641,Z2113,Z2113⟩,⟨Z3115,(R Z7394 u75 75),Z3115,Z3115⟩,Z4454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4474,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1255,Z5669,Z1255,Z1255⟩,⟨Z2131,Z6664,Z2131,Z2131⟩,⟨(R Z3152 u127 127),(R (R Z7402 u82 82) u99 99),(R Z3152 u127 127),(R Z3152 u127 127)⟩⟩,⟨⟨Z353,(R Z4730 u127 127),Z353,Z353⟩,⟨(R (R Z1513 u85 85) u89 89),Z5853,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2274 112),Z7043,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3514,(R Z7562 u82 82),Z3514,Z3514⟩⟩,⟨⟨Z651,(R Z5191 u127 127),Z651,Z651⟩,⟨(R u96 Z1653 96),Z6155,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2516 113),(R (R Z7177 u75 75) u89 89),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3994,Z7747,Z3994,Z3994⟩⟩,⟨⟨Z993,Z5439,Z993,Z993⟩,⟨(R u54 Z1934 54),(R Z6376 u82 82),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u113 Z2921 113),(R Z7300 u75 75),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4226⟩⟩,⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z4526,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R Z1356 u89 89),Z5722,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2165,(R Z6901 u75 75),Z2165,Z2165⟩,⟨(R (R Z3208 u110 110) u118 118),(R Z7441 u89 89),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨(R (R Z455 u75 75) u89 89),Z4778,(R (R Z455 u75 75) u89 89),(R (R Z455 u75 75) u89 89)⟩,⟨(R u32 Z1535 32),(R Z5871 u127 127),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2315,(R Z7068 u82 82),Z2315,Z2315⟩,⟨Z3680,(R (R Z7597 u83 83) u99 99),Z3680,Z3680⟩⟩,⟨⟨Z702,Z5228,Z702,Z702⟩,⟨Z1750,(R Z6236 u75 75),Z1750,Z1750⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z7208 u82 82),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z4062,Z7799,Z4062,Z4062⟩⟩,⟨⟨(R u21 Z1101 21),Z5473,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1990,(R Z6440 u83 83),Z1990,Z1990⟩,⟨Z2991,(R (R Z7319 u75 75) u82 82),Z2991,Z2991⟩,Z4278⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4594,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R (R Z1408 u83 83) u89 89),Z5757,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2192,(R Z6935 u89 89),Z2192,Z2192⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7490 u82 82) u83 83) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z504,Z4928,Z504,Z504⟩,⟨(R u32 Z1577 32),(R Z6050 u83 83),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2352 48),(R Z7097 u83 83),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3827,(R Z7619 u83 83),Z3827,Z3827⟩⟩,⟨⟨Z745,(R Z5309 u127 127),Z745,Z745⟩,⟨Z1826,(R Z6280 u75 75),Z1826,Z1826⟩,⟨(R u54 Z2749 54),(R Z7241 u89 89),(R u54 Z2749 54),(R u54 Z2749 54)⟩,(R Z4118 u127 127)⟩,⟨⟨(R u21 Z1160 21),(R Z5505 u127 127),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2035 48),(R Z6533 u99 99),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3035,(R (R Z7351 u75 75) u89 89),Z3035,Z3035⟩,Z4354⟩⟩,⟨⟨⟨Z300,Z4666,Z300,Z300⟩,⟨(R u96 Z1444 96),Z5812,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2239 u75 75) u99 99),(R Z6969 u83 83),(R (R Z2239 u75 75) u99 99),(R (R Z2239 u75 75) u99 99)⟩,⟨Z3434,(R Z7524 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R Z590 u4 4),Z5065,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u32 Z1630 32),Z6111,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2462 48),Z7133,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3878,(R (R Z7703 u89 89) u99 99),Z3878,Z3878⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5405,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6328,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R Z2836 u115 115),Z7268,(R Z2836 u115 115),(R Z2836 u115 115)⟩,(R Z4186 u127 127)⟩,⟨⟨(R u32 Z1210 32),(R Z5576 u127 127),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2073 112),(R Z6592 u99 99),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3092,(R Z7375 u75 75),Z3092,Z3092⟩,Z4410⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4486,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5684,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2136,Z6696,Z2136,Z2136⟩,⟨Z3156,(R Z7410 u82 82),Z3156,Z3156⟩⟩,⟨⟨(R Z379 u4 4),Z4736,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5858,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2281 112),(R Z7053 u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3572,(R (R Z7580 u83 83) u89 89),Z3572,Z3572⟩⟩,⟨⟨Z657,Z5209,Z657,Z657⟩,⟨(R u96 Z1657 96),Z6168,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2520 113),(R Z7181 u75 75),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z4010,(R Z7769 u99 99),Z4010,Z4010⟩⟩,⟨⟨(R u68 Z1034 68),Z5455,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1951,(R Z6392 u82 82),Z1951,Z1951⟩,⟨(R u113 Z2933 113),(R Z7305 u75 75),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4234⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4542,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1360,Z5738,Z1360,Z1360⟩,⟨Z2172,(R Z6908 u99 99),Z2172,Z2172⟩,⟨Z3229,Z7452,Z3229,Z3229⟩⟩,⟨⟨Z475,(R Z4848 u127 127),Z475,Z475⟩,⟨(R u96 Z1549 96),Z5926,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2338,Z7074,Z2338,Z2338⟩,⟨Z3710,(R (R Z7602 u83 83) u99 99),Z3710,Z3710⟩⟩,⟨⟨Z718,Z5252,Z718,Z718⟩,⟨(R Z1760 u66 66),(R (R Z6242 u75 75) u83 83),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2673,(R (R Z7216 u83 83) u89 89),Z2673,Z2673⟩,⟨Z4070,Z7819,Z4070,Z4070⟩⟩,⟨⟨(R u54 Z1113 54),Z5479,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z2002,(R (R Z6500 u89 89) u99 99),Z2002,Z2002⟩,⟨Z2995,(R (R Z7324 u75 75) u83 83),Z2995,Z2995⟩,Z4298⟩⟩,⟨⟨⟨Z281,Z4610,Z281,Z281⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),Z5775,(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨Z2201,(R Z6949 u82 82),Z2201,Z2201⟩,⟨Z3335,(R (R Z7495 u82 82) u83 83),Z3335,Z3335⟩⟩,⟨⟨(R Z510 u66 66),Z4979,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u32 Z1581 32),Z6064,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2362 48),(R Z7101 u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3831,(R Z7629 u83 83),Z3831,Z3831⟩⟩,⟨⟨Z749,Z5359,Z749,Z749⟩,⟨Z1856,(R Z6285 u75 75),Z1856,Z1856⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R Z7247 u89 89),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩,Z4134⟩,⟨⟨Z1184,Z5529,Z1184,Z1184⟩,⟨(R u48 Z2044 48),Z6544,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3050 u115 115) u127 127),(R Z7356 u75 75),(R (R Z3050 u115 115) u127 127),(R (R Z3050 u115 115) u127 127)⟩,Z4370⟩⟩,⟨⟨⟨(R u3 Z319 3),Z4678,(R u3 Z319 3),(R u3 Z319 3)⟩,⟨(R u96 Z1452 96),Z5819,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2243 48),Z6995,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3451,(R (R Z7531 u82 82) u99 99),Z3451,Z3451⟩⟩,⟨⟨(R u68 Z611 68),Z5070,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u32 Z1637 32),(R Z6116 u82 82),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2469 48),Z7146,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3882,(R Z7712 u89 89),Z3882,Z3882⟩⟩,⟨⟨Z894,(R Z5414 u127 127),Z894,Z894⟩,⟨Z1905,Z6348,Z1905,Z1905⟩,⟨(R u54 Z2841 54),Z7277,(R u54 Z2841 54),(R u54 Z2841 54)⟩,Z4196⟩,⟨⟨(R u32 Z1219 32),(R Z5585 u127 127),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2083,Z6608,Z2083,Z2083⟩,⟨Z3100,(R Z7381 u75 75),Z3100,Z3100⟩,Z4426⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z4498,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1314,(R Z5701 u127 127),Z1314,Z1314⟩,⟨Z2145,Z6712,Z2145,Z2145⟩,⟨(R u54 Z3166 54),(R Z7415 u83 83),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨(R u68 Z386 68),Z4768,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u32 Z1521 32),Z5863,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2292,(R Z7058 u75 75),Z2292,Z2292⟩,⟨Z3617,(R (R Z7586 u83 83) u89 89),Z3617,Z3617⟩⟩,⟨⟨Z669,Z5216,Z669,Z669⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6193,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),(R Z7186 u75 75),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z4022,(R Z7776 u99 99),Z4022,Z4022⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5460,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨(R Z1972 u110 110),(R (R Z6408 u83 83) u89 89),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2959,(R (R Z7310 u75 75) u82 82),Z2959,Z2959⟩,Z4246⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4556,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1371,Z5743,Z1371,Z1371⟩,⟨Z2182,(R Z6917 u75 75),Z2182,Z2182⟩,⟨Z3235,(R Z7457 u99 99),Z3235,Z3235⟩⟩,⟨⟨Z488,(R Z4903 u127 127),Z488,Z488⟩,⟨(R u96 Z1559 96),Z5946,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R (R Z2342 u110 110) u111 111),(R (R Z7082 u82 82) u83 83),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3758,(R Z7608 u83 83),Z3758,Z3758⟩⟩,⟨⟨(R Z723 u110 110),Z5261,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1770,(R Z6253 u75 75),Z1770,Z1770⟩,⟨(R Z2677 u115 115),(R Z7220 u83 83),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z4082,Z7851,Z4082,Z4082⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R Z5487 u127 127),(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z2019,(R Z6508 u89 89),Z2019,Z2019⟩,⟨Z2999,(R (R Z7330 u75 75) u83 83),Z2999,Z2999⟩,Z4318⟩⟩,⟨⟨⟨Z288,Z4630,Z288,Z288⟩,⟨(R u32 Z1419 32),(R Z5787 u127 127),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2205,(R Z6956 u82 82),Z2205,Z2205⟩,⟨Z3392,(R (R Z7512 u82 82) u89 89),Z3392,Z3392⟩⟩,⟨⟨(R u3 Z520 3),(R Z5053 u127 127),(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R u96 Z1601 96),Z6076,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2404 48),(R Z7106 u83 83),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3861,(R (R Z7688 u89 89) u99 99),Z3861,Z3861⟩⟩,⟨⟨(R (R Z773 u75 75) u111 111),Z5371,(R (R Z773 u75 75) u111 111),(R (R Z773 u75 75) u111 111)⟩,⟨(R u68 Z1860 68),(R Z6296 u82 82),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2795,Z7256,Z2795,Z2795⟩,Z4150⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z5540,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u48 Z2050 48),Z6560,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3061,(R (R Z7362 u75 75) u99 99),Z3061,Z3061⟩,Z4386⟩⟩,⟨⟨⟨Z334,(R Z4706 u127 127),Z334,Z334⟩,⟨Z1466,Z5833,Z1466,Z1466⟩,⟨(R u48 Z2253 48),Z7018,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3456,(R (R Z7537 u82 82) u99 99),Z3456,Z3456⟩⟩,⟨⟨Z622,Z5144,Z622,Z622⟩,⟨(R u96 Z1644 96),Z6129,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2483 112),Z7157,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3886,(R Z7721 u89 89),Z3886,Z3886⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5420,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1920,(R (R Z6357 u82 82) u89 89),Z1920,Z1920⟩,⟨Z2872,Z7290,Z2872,Z2872⟩,Z4206⟩,⟨⟨(R u96 Z1235 96),Z5632,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6628,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3105,(R Z7386 u75 75),Z3105,Z3105⟩,Z4442⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),(R Z4512 u127 127),(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1327,(R Z5706 u127 127),Z1327,Z1327⟩,⟨Z2158,(R Z6890 u89 89),Z2158,Z2158⟩,⟨Z3191,(R Z7422 u83 83),Z3191,Z3191⟩⟩,⟨⟨Z403,Z4773,Z403,Z403⟩,⟨(R u32 Z1531 32),(R Z5867 u127 127),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2307,(R Z7062 u75 75),Z2307,Z2307⟩,⟨Z3654,(R Z7590 u83 83),Z3654,Z3654⟩⟩,⟨⟨Z693,Z5220,Z693,Z693⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z6209,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2646,(R (R Z7204 u82 82) u89 89),Z2646,Z2646⟩,⟨(R Z4046 u127 127),(R Z7783 u99 99),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩,⟨⟨Z1095,Z5464,Z1095,Z1095⟩,⟨Z1978,(R Z6420 u83 83),Z1978,Z1978⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R Z7314 u75 75) u82 82),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,Z4262⟩⟩,⟨⟨⟨Z263,Z4574,Z263,Z263⟩,⟨Z1378,(R Z5749 u127 127),Z1378,Z1378⟩,⟨(R Z2187 u110 110),(R (R Z6923 u75 75) u99 99),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7467,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z495,Z4922,Z495,Z495⟩,⟨(R u32 Z1573 32),(R Z6039 u75 75),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2346 u110 110),(R Z7087 u82 82),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3762,(R Z7614 u83 83),Z3762,Z3762⟩⟩,⟨⟨Z739,Z5266,Z739,Z739⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R Z6260 u75 75) u99 99),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u113 Z2719 113),(R Z7226 u83 83),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4098⟩,⟨⟨Z1148,Z5497,Z1148,Z1148⟩,⟨(R (R Z2028 u99 99) u111 111),(R Z6524 u89 89),(R (R Z2028 u99 99) u111 111),(R (R Z2028 u99 99) u111 111)⟩,⟨Z3018,(R (R Z7345 u75 75) u89 89),Z3018,Z3018⟩,Z4334⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4650,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1426 32),Z5800,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2218,(R (R Z6962 u83 83) u99 99),Z2218,Z2218⟩,⟨Z3397,(R (R Z7516 u82 82) u89 89),Z3397,Z3397⟩⟩,⟨⟨Z531,Z5058,Z531,Z531⟩,⟨(R Z1624 u127 127),Z6096,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u48 Z2409 48),(R Z7124 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3873,(R (R Z7697 u89 89) u99 99),Z3873,Z3873⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5381 u127 127),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1871,(R Z6315 u99 99),Z1871,Z1871⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7261 u99 99),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z4166⟩,⟨⟨Z1201,Z5562,Z1201,Z1201⟩,⟨(R u112 Z2065 112),(R Z6576 u99 99),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3078,(R (R Z7368 u75 75) u99 99),Z3078,Z3078⟩,Z4398⟩⟩,⟨⟨⟨(R Z347 u67 67),(R Z4718 u127 127),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1485,Z5847,Z1485,Z1485⟩,⟨(R u48 Z2260 48),(R Z7037 u75 75),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3464,(R Z7546 u82 82),Z3464,Z3464⟩⟩,⟨⟨Z645,Z5176,Z645,Z645⟩,⟨(R u96 Z1649 96),Z6140,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2508 113),Z7169,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3982,(R Z7734 u99 99),Z3982,Z3982⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5429,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u54 Z1927 54),(R Z6364 u82 82),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R Z2888 u118 118),(R (R Z7296 u75 75) u89 89),(R Z2888 u118 118),(R Z2888 u118 118)⟩,Z4216⟩,⟨⟨(R u96 Z1242 96),(R Z5652 u127 127),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2115,Z6644,Z2115,Z2115⟩,⟨Z3121,(R Z7395 u75 75),Z3121,Z3121⟩,Z4458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4478,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),(R Z5671 u127 127),(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z2133,Z6668,Z2133,Z2133⟩,⟨(R Z3153 u127 127),(R Z7405 u82 82),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R Z374 u4 4),(R Z4732 u127 127),(R Z374 u4 4),(R Z374 u4 4)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5855,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2275 112),Z7046,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3515,(R Z7566 u82 82),Z3515,Z3515⟩⟩,⟨⟨Z652,(R Z5192 u127 127),Z652,Z652⟩,⟨(R u96 Z1654 96),Z6156,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2517 113),(R Z7178 u75 75),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3998,Z7748,Z3998,Z3998⟩⟩,⟨⟨Z1004,Z5440,Z1004,Z1004⟩,⟨(R u54 Z1936 54),(R Z6377 u82 82),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u113 Z2924 113),(R Z7301 u75 75),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4228⟩⟩,⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z4530,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R (R Z1357 u82 82) u89 89),Z5728,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2166,(R Z6903 u82 82),Z2166,Z2166⟩,⟨(R (R Z3210 u110 110) u118 118),(R Z7442 u89 89),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨Z459,Z4779,Z459,Z459⟩,⟨(R u96 Z1546 96),(R Z5872 u127 127),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2316,(R Z7069 u83 83),Z2316,Z2316⟩,⟨Z3684,(R (R Z7598 u83 83) u99 99),Z3684,Z3684⟩⟩,⟨⟨Z703,Z5235,Z703,Z703⟩,⟨Z1752,(R (R Z6237 u75 75) u82 82),Z1752,Z1752⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z7209 u82 82),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z4064,Z7804,Z4064,Z4064⟩⟩,⟨⟨(R u54 (R u21 Z1102 21) 54),Z5475,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨Z1991,(R Z6444 u83 83),Z1991,Z1991⟩,⟨Z2992,(R (R (R Z7321 u75 75) u83 83) u89 89),Z2992,Z2992⟩,Z4282⟩⟩,⟨⟨⟨Z275,Z4598,Z275,Z275⟩,⟨(R (R Z1409 u75 75) u89 89),Z5759,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2197,Z6945,Z2197,Z2197⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7491 u82 82) u83 83),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z506 u66 66),Z4929,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u32 Z1578 32),(R Z6059 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2359 48),(R (R Z7098 u83 83) u99 99),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3828,(R Z7621 u83 83),Z3828,Z3828⟩⟩,⟨⟨Z746,(R Z5312 u127 127),Z746,Z746⟩,⟨(R Z1840 u4 4),(R Z6281 u75 75),(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u54 Z2750 54),(R Z7244 u89 89),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z4122⟩,⟨⟨(R u21 Z1161 21),(R Z5507 u127 127),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u48 Z2038 48),(R Z6536 u99 99),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3046 u115 115) u127 127),(R (R Z7352 u75 75) u89 89),(R (R Z3046 u115 115) u127 127),(R (R Z3046 u115 115) u127 127)⟩,Z4358⟩⟩,⟨⟨⟨Z308,(R Z4670 u127 127),Z308,Z308⟩,⟨(R u96 Z1445 96),(R Z5813 u127 127),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R (R Z2240 u75 75) u99 99) u111 111),(R Z6989 u89 89),(R (R (R Z2240 u75 75) u99 99) u111 111),(R (R (R Z2240 u75 75) u99 99) u111 111)⟩,⟨Z3436,(R Z7525 u82 82),Z3436,Z3436⟩⟩,⟨⟨(R Z591 u4 4),Z5066,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u32 Z1633 32),Z6112,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2464 48),(R Z7139 u99 99),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3879,(R (R Z7704 u89 89) u99 99),Z3879,Z3879⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5410,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1899,Z6336,Z1899,Z1899⟩,⟨(R (R Z2838 u115 115) u127 127),Z7272,(R (R Z2838 u115 115) u127 127),(R (R Z2838 u115 115) u127 127)⟩,Z4190⟩,⟨⟨(R u32 Z1212 32),Z5581,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2074 112),(R Z6596 u99 99),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3093,(R Z7376 u75 75),Z3093,Z3093⟩,Z4414⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z4490,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1307,(R Z5692 u127 127),Z1307,Z1307⟩,⟨Z2138,Z6700,Z2138,Z2138⟩,⟨(R Z3157 u127 127),(R (R Z7412 u83 83) u89 89),(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩,⟨⟨(R u68 Z380 68),Z4737,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z5859 u127 127),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2285 112),(R (R Z7054 u75 75) u82 82),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3614,(R (R Z7581 u83 83) u89 89),Z3614,Z3614⟩⟩,⟨⟨Z660,Z5212,Z660,Z660⟩,⟨(R u96 Z1658 96),(R Z6172 u75 75),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R u113 Z2521 113) u115 115),(R Z7182 u75 75),(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,⟨Z4014,(R Z7770 u99 99),Z4014,Z4014⟩⟩,⟨⟨(R u68 Z1035 68),Z5456,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1954,(R Z6396 u82 82),Z1954,Z1954⟩,⟨(R u113 Z2936 113),(R Z7306 u75 75),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4546,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1362,Z5739,Z1362,Z1362⟩,⟨Z2176,Z6913,Z2176,Z2176⟩,⟨Z3232,(R Z7453 u99 99),Z3232,Z3232⟩⟩,⟨⟨Z478,(R Z4858 u127 127),Z478,Z478⟩,⟨(R u96 Z1556 96),Z5930,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2339,Z7075,Z2339,Z2339⟩,⟨Z3719,(R (R Z7603 u83 83) u99 99),Z3719,Z3719⟩⟩,⟨⟨(R Z719 u110 110),(R Z5257 u127 127),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z1761 u66 66),(R (R Z6243 u75 75) u83 83),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2674,(R Z7217 u83 83),Z2674,Z2674⟩,⟨Z4074,Z7828,Z4074,Z4074⟩⟩,⟨⟨(R u54 Z1114 54),(R Z5480 u127 127),(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z2006,(R Z6501 u89 89),Z2006,Z2006⟩,⟨Z2996,(R (R Z7325 u75 75) u83 83),Z2996,Z2996⟩,Z4302⟩⟩,⟨⟨⟨Z282,Z4614,Z282,Z282⟩,⟨Z1413,Z5776,Z1413,Z1413⟩,⟨Z2202,(R (R Z6950 u82 82) u99 99),Z2202,Z2202⟩,⟨Z3337,(R (R Z7497 u82 82) u83 83),Z3337,Z3337⟩⟩,⟨⟨(R Z511 u66 66),Z4985,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u32 Z1582 32),(R Z6065 u99 99),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2363 48),(R Z7103 u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3858,(R Z7630 u83 83),Z3858,Z3858⟩⟩,⟨⟨Z764,Z5360,Z764,Z764⟩,⟨(R u68 Z1857 68),(R Z6288 u75 75),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R Z7248 u99 99),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩,Z4138⟩,⟨⟨Z1194,(R Z5531 u127 127),Z1194,Z1194⟩,⟨(R u48 Z2045 48),Z6548,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3051 u115 115) u127 127),(R Z7358 u75 75),(R (R Z3051 u115 115) u127 127),(R (R Z3051 u115 115) u127 127)⟩,Z4374⟩⟩,⟨⟨⟨Z320,Z4682,Z320,Z320⟩,⟨(R u96 Z1456 96),Z5825,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2247 48),Z6999,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3452,(R (R Z7532 u82 82) u99 99),Z3452,Z3452⟩⟩,⟨⟨(R Z614 u75 75),(R Z5072 u127 127),(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u32 Z1639 32),(R Z6119 u83 83),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2471 48),Z7148,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3883,(R Z7715 u89 89),Z3883,Z3883⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5415,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨Z1906,(R (R Z6349 u82 82) u83 83),Z1906,Z1906⟩,⟨(R u54 Z2852 54),Z7281,(R u54 Z2852 54),(R u54 Z2852 54)⟩,Z4198⟩,⟨⟨(R u32 Z1221 32),(R Z5586 u127 127),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2084,Z6616,Z2084,Z2084⟩,⟨Z3101,(R Z7382 u75 75),Z3101,Z3101⟩,Z4430⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z4502,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨Z1315,Z5702,Z1315,Z1315⟩,⟨Z2146,Z6886,Z2146,Z2146⟩,⟨(R u54 Z3167 54),(R Z7416 u83 83),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨(R u68 Z391 68),Z4769,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u32 Z1522 32),Z5864,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,(R (R Z7059 u75 75) u99 99),Z2295,Z2295⟩,⟨Z3618,(R (R Z7587 u83 83) u89 89),Z3618,Z3618⟩⟩,⟨⟨Z670,Z5217,Z670,Z670⟩,⟨Z1712,Z6201,Z1712,Z1712⟩,⟨(R (R Z2574 u82 82) u118 118),(R Z7187 u75 75),(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,⟨Z4026,(R Z7779 u99 99),Z4026,Z4026⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5461,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6412 u83 83),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2962,(R (R (R Z7311 u75 75) u82 82) u99 99),Z2962,Z2962⟩,(R Z4250 u127 127)⟩⟩,⟨⟨⟨Z247,Z4558,Z247,Z247⟩,⟨Z1374,Z5744,Z1374,Z1374⟩,⟨(R Z2183 u110 110),(R (R Z6918 u75 75) u82 82),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3236,(R Z7458 u99 99),Z3236,Z3236⟩⟩,⟨⟨Z489,Z4904,Z489,Z489⟩,⟨(R u96 Z1560 96),Z6029,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R Z2343 u110 110) u111 111),(R (R Z7084 u82 82) u89 89),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3759,(R Z7610 u83 83),Z3759,Z3759⟩⟩,⟨⟨Z724,Z5262,Z724,Z724⟩,⟨(R u3 Z1772 3),(R Z6255 u75 75),(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R Z2678 u115 115),(R Z7223 u83 83),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z4086,Z7852,Z4086,Z4086⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5492,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R (R Z2024 u99 99) u111 111),(R Z6509 u89 89),(R (R Z2024 u99 99) u111 111),(R (R Z2024 u99 99) u111 111)⟩,⟨Z3005,(R (R Z7331 u75 75) u83 83),Z3005,Z3005⟩,Z4322⟩⟩,⟨⟨⟨Z289,Z4634,Z289,Z289⟩,⟨(R u32 Z1420 32),(R Z5788 u127 127),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2206,(R Z6957 u82 82),Z2206,Z2206⟩,⟨Z3393,(R (R (R Z7513 u82 82) u89 89) u99 99),Z3393,Z3393⟩⟩,⟨⟨Z522,(R Z5055 u127 127),Z522,Z522⟩,⟨(R u96 Z1603 96),Z6080,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2405 48),(R Z7118 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3862,(R Z7690 u89 89),Z3862,Z3862⟩⟩,⟨⟨(R Z774 u111 111),(R Z5372 u127 127),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u68 Z1863 68),(R Z6308 u89 89),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2796,(R Z7257 u99 99),Z2796,Z2796⟩,Z4154⟩,⟨⟨(R Z1198 u85 85),(R Z5541 u127 127),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2058 112),Z6564,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3066,(R (R Z7363 u75 75) u99 99),Z3066,Z3066⟩,Z4390⟩⟩,⟨⟨⟨Z335,Z4710,Z335,Z335⟩,⟨(R u21 Z1477 21),(R Z5834 u127 127),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2254 48),Z7023,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3460,(R (R Z7538 u82 82) u99 99),Z3460,Z3460⟩⟩,⟨⟨Z628,(R Z5147 u127 127),Z628,Z628⟩,⟨(R u96 Z1645 96),Z6130,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2484 112),Z7159,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3974,(R Z7728 u89 89),Z3974,Z3974⟩⟩,⟨⟨Z941,Z5423,Z941,Z941⟩,⟨Z1922,(R (R Z6360 u82 82) u89 89),Z1922,Z1922⟩,⟨Z2873,Z7291,Z2873,Z2873⟩,Z4210⟩,⟨⟨(R u96 Z1236 96),Z5643,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6632,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3108,(R Z7392 u75 75),Z3108,Z3108⟩,Z4446⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z4514,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1349,(R Z5707 u127 127),Z1349,Z1349⟩,⟨Z2159,Z6897,Z2159,Z2159⟩,⟨(R (R Z3205 u110 110) u118 118),(R Z7434 u89 89),(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨(R u65 Z437 65),Z4774,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1532 32),(R Z5868 u127 127),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2312,(R Z7064 u75 75),Z2312,Z2312⟩,⟨Z3656,(R Z7593 u83 83),Z3656,Z3656⟩⟩,⟨⟨Z694,(R Z5221 u127 127),Z694,Z694⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z6212,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2647,(R Z7205 u82 82),Z2647,Z2647⟩,⟨Z4050,(R Z7791 u99 99),Z4050,Z4050⟩⟩,⟨⟨(R u21 Z1096 21),Z5467,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1980,(R Z6421 u83 83),Z1980,Z1980⟩,⟨Z2984,(R (R Z7316 u75 75) u82 82),Z2984,Z2984⟩,Z4266⟩⟩,⟨⟨⟨Z267,Z4578,Z267,Z267⟩,⟨Z1380,Z5750,Z1380,Z1380⟩,⟨(R Z2188 u110 110),(R Z6924 u75 75),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7468,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z497,Z4923,Z497,Z497⟩,⟨(R u32 Z1574 32),(R Z6040 u75 75),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2349 48),(R Z7089 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3763,(R Z7615 u83 83),Z3763,Z3763⟩⟩,⟨⟨Z741,(R Z5267 u127 127),Z741,Z741⟩,⟨Z1818,(R Z6261 u75 75),Z1818,Z1818⟩,⟨(R u113 Z2724 113),(R Z7238 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z4102⟩,⟨⟨(R u21 Z1149 21),Z5501,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R (R Z2029 u99 99) u111 111),(R Z6525 u89 89),(R (R Z2029 u99 99) u111 111),(R (R Z2029 u99 99) u111 111)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R Z7346 u75 75) u89 89),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,Z4338⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4652,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1431 32),Z5803,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2236 u99 99) u111 111),(R Z6964 u83 83),(R (R Z2236 u99 99) u111 111),(R (R Z2236 u99 99) u111 111)⟩,⟨Z3399,(R (R Z7520 u82 82) u89 89),Z3399,Z3399⟩⟩,⟨⟨(R u3 Z532 3),Z5059,(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R u32 Z1627 32),Z6100,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2410 48),(R Z7126 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3874,(R (R Z7698 u89 89) u99 99),Z3874,Z3874⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5393,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1873,(R Z6316 u99 99),Z1873,Z1873⟩,⟨Z2823,(R Z7262 u99 99),Z2823,Z2823⟩,Z4174⟩,⟨⟨(R u32 Z1203 32),Z5563,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2067 112),(R Z6580 u99 99),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3080,(R (R Z7369 u75 75) u99 99),Z3080,Z3080⟩,Z4400⟩⟩,⟨⟨⟨(R Z348 u67 67),(R Z4720 u127 127),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u21 Z1486 21),Z5848,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2261 48),(R Z7039 u82 82),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3465,(R Z7549 u82 82),Z3465,Z3465⟩⟩,⟨⟨Z647,Z5179,Z647,Z647⟩,⟨(R u96 Z1650 96),Z6144,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2509 113),(R Z7173 u75 75),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3984,(R Z7737 u99 99),Z3984,Z3984⟩⟩,⟨⟨Z989,(R Z5430 u127 127),Z989,Z989⟩,⟨(R u54 Z1930 54),(R (R Z6368 u82 82) u99 99),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R Z2890 u118 118),(R Z7297 u75 75),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z4218⟩,⟨⟨(R u96 Z1244 96),Z5653,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2116,Z6648,Z2116,Z2116⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z7397 u75 75),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,Z4462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4482,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R Z5679 u127 127),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2134,Z6672,Z2134,Z2134⟩,⟨(R Z3154 u127 127),(R Z7408 u82 82),(R Z3154 u127 127),(R Z3154 u127 127)⟩⟩,⟨⟨Z377,Z4733,Z377,Z377⟩,⟨(R Z1515 u89 89),(R Z5856 u127 127),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2279 112),Z7047,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3536,(R (R Z7578 u83 83) u89 89),Z3536,Z3536⟩⟩,⟨⟨Z653,Z5193,Z653,Z653⟩,⟨(R u96 Z1655 96),Z6160,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2518 113),(R (R Z7179 u75 75) u99 99),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z4002,Z7753,Z4002,Z4002⟩⟩,⟨⟨(R Z1014 u4 4),Z5448,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1937,(R Z6380 u82 82),Z1937,Z1937⟩,⟨(R u113 Z2927 113),(R Z7303 u75 75),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4230⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z4534,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R (R Z1358 u82 82) u89 89),(R Z5731 u127 127),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨Z2170,(R Z6904 u83 83),Z2170,Z2170⟩,⟨Z3222,Z7445,Z3222,Z3222⟩⟩,⟨⟨Z471,Z4782,Z471,Z471⟩,⟨(R u96 Z1547 96),Z5914,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2318,Z7072,Z2318,Z2318⟩,⟨Z3707,(R (R Z7599 u83 83) u99 99),Z3707,Z3707⟩⟩,⟨⟨Z705,Z5241,Z705,Z705⟩,⟨Z1755,(R (R Z6240 u75 75) u82 82),Z1755,Z1755⟩,⟨Z2670,(R Z7212 u82 82),Z2670,Z2670⟩,⟨Z4066,Z7806,Z4066,Z4066⟩⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),Z5477,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨Z1993,(R Z6448 u83 83),Z1993,Z1993⟩,⟨Z2993,(R (R Z7322 u75 75) u83 83),Z2993,Z2993⟩,Z4284⟩⟩,⟨⟨⟨Z276,Z4602,Z276,Z276⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),Z5764,(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨Z2198,(R (R Z6946 u82 82) u83 83),Z2198,Z2198⟩,⟨Z3331,(R (R (R Z7492 u82 82) u83 83) u99 99),Z3331,Z3331⟩⟩,⟨⟨(R Z507 u66 66),Z4932,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u32 Z1579 32),Z6061,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2360 48),(R Z7099 u83 83),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3829,(R Z7627 u83 83),Z3829,Z3829⟩⟩,⟨⟨Z747,Z5321,Z747,Z747⟩,⟨(R Z1843 u4 4),(R Z6283 u75 75),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u54 Z2754 54),(R Z7245 u89 89),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z4124⟩,⟨⟨(R u21 Z1164 21),(R Z5508 u127 127),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u48 Z2039 48),Z6540,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3047 u115 115) u127 127),(R Z7354 u75 75),(R (R Z3047 u115 115) u127 127),(R (R Z3047 u115 115) u127 127)⟩,Z4362⟩⟩,⟨⟨⟨Z309,Z4674,Z309,Z309⟩,⟨(R u96 Z1450 96),Z5814,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R (R Z2241 u75 75) u99 99) u111 111),(R Z6990 u89 89),(R (R (R Z2241 u75 75) u99 99) u111 111),(R (R (R Z2241 u75 75) u99 99) u111 111)⟩,⟨Z3437,(R Z7528 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u68 Z605 68),Z5067,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u32 Z1634 32),(R Z6113 u82 82),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2465 48),(R Z7141 u99 99),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3880,(R Z7708 u89 89),Z3880,Z3880⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z5411 u127 127),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1900,Z6340,Z1900,Z1900⟩,⟨(R (R Z2839 u115 115) u127 127),Z7274,(R (R Z2839 u115 115) u127 127),(R (R Z2839 u115 115) u127 127)⟩,Z4192⟩,⟨⟨(R u32 Z1215 32),Z5582,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2076 112),(R Z6600 u99 99),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3094,(R Z7377 u75 75),Z3094,Z3094⟩,(R Z4418 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4492,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1309,(R Z5697 u127 127),Z1309,Z1309⟩,⟨Z2141,Z6704,Z2141,Z2141⟩,⟨Z3158,(R Z7413 u83 83),Z3158,Z3158⟩⟩,⟨⟨Z382,Z4740,Z382,Z382⟩,⟨Z1519,Z5860,Z1519,Z1519⟩,⟨(R u112 Z2286 112),(R (R Z7055 u75 75) u83 83),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3615,(R (R Z7584 u83 83) u89 89),Z3615,Z3615⟩⟩,⟨⟨Z665,Z5213,Z665,Z665⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6180 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),(R Z7184 u75 75),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z4018,(R Z7774 u99 99),Z4018,Z4018⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z5458,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1957,(R Z6398 u82 82),Z1957,Z1957⟩,⟨Z2946,(R (R (R Z7307 u75 75) u82 82) u83 83),Z2946,Z2946⟩,Z4238⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4550 u127 127),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1369,Z5741,Z1369,Z1369⟩,⟨Z2177,Z6914,Z2177,Z2177⟩,⟨Z3233,(R Z7454 u99 99),Z3233,Z3233⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z4899,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1557 96),Z5938,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2340,Z7078,Z2340,Z2340⟩,⟨Z3733,(R (R Z7604 u83 83) u99 99),Z3733,Z3733⟩⟩,⟨⟨(R Z720 u110 110),Z5258,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z1762 u66 66),(R (R Z6244 u75 75) u83 83),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R Z2675 u115 115),(R (R Z7218 u83 83) u99 99),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z4078,Z7830,Z4078,Z4078⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5484,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2007,(R Z6504 u89 89),Z2007,Z2007⟩,⟨Z2997,(R (R Z7328 u75 75) u83 83),Z2997,Z2997⟩,(R Z4310 u127 127)⟩⟩,⟨⟨⟨Z283,(R Z4618 u127 127),Z283,Z283⟩,⟨(R u32 Z1414 32),Z5784,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2203,(R Z6951 u82 82),Z2203,Z2203⟩,⟨Z3339,(R (R Z7498 u82 82) u83 83),Z3339,Z3339⟩⟩,⟨⟨Z518,(R Z5001 u127 127),Z518,Z518⟩,⟨(R u96 Z1599 96),(R Z6068 u99 99),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2364 48),(R Z7104 u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3859,(R Z7631 u83 83),Z3859,Z3859⟩⟩,⟨⟨(R Z771 u75 75),(R Z5362 u127 127),(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1858,(R Z6292 u75 75),Z1858,Z1858⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),Z7250,(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩,Z4142⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z5534,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u48 Z2047 48),Z6556,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3052,(R Z7359 u75 75),Z3052,Z3052⟩,Z4378⟩⟩,⟨⟨⟨Z328,Z4686,Z328,Z328⟩,⟨(R u96 Z1457 96),(R Z5827 u127 127),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2248 48),Z7000,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3454,(R (R Z7535 u82 82) u99 99),Z3454,Z3454⟩⟩,⟨⟨Z618,Z5091,Z618,Z618⟩,⟨(R u32 Z1642 32),(R Z6120 u83 83),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2481 112),Z7151,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3884,(R Z7716 u89 89),Z3884,Z3884⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R Z5416 u127 127),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1912,(R (R Z6351 u82 82) u83 83),Z1912,Z1912⟩,⟨(R u54 Z2853 54),Z7287,(R u54 Z2853 54),(R u54 Z2853 54)⟩,Z4202⟩,⟨⟨(R u96 Z1229 96),Z5592,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6620,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z3103,(R Z7384 u75 75),Z3103,Z3103⟩,Z4434⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4506,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1316,(R Z5704 u127 127),Z1316,Z1316⟩,⟨Z2155,(R Z6887 u82 82),Z2155,Z2155⟩,⟨(R u54 Z3175 54),(R Z7419 u83 83),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨(R u68 Z392 68),Z4770,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u32 Z1523 32),(R Z5865 u127 127),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2300,(R Z7060 u75 75),Z2300,Z2300⟩,⟨Z3619,(R (R Z7588 u83 83) u99 99),Z3619,Z3619⟩⟩,⟨⟨Z676,Z5218,Z676,Z676⟩,⟨Z1723,Z6205,Z1723,Z1723⟩,⟨Z2628,(R Z7188 u82 82),Z2628,Z2628⟩,⟨Z4028,(R Z7780 u99 99),Z4028,Z4028⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5462,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z6414 u83 83) u99 99),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2965,(R (R Z7312 u75 75) u82 82),Z2965,Z2965⟩,Z4254⟩⟩,⟨⟨⟨Z261,Z4562,Z261,Z261⟩,⟨Z1375,Z5747,Z1375,Z1375⟩,⟨(R Z2184 u110 110),(R (R Z6919 u75 75) u83 83),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3264,(R Z7459 u99 99),Z3264,Z3264⟩⟩,⟨⟨Z491,Z4906,Z491,Z491⟩,⟨(R u96 Z1561 96),Z6032,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z7085 u82 82),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3760,(R Z7611 u83 83),Z3760,Z3760⟩⟩,⟨⟨Z735,Z5263,Z735,Z735⟩,⟨(R u3 Z1774 3),(R Z6256 u75 75),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R Z2679 u115 115),(R Z7224 u83 83),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z4090⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z5495,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R (R Z2025 u99 99) u111 111),(R Z6512 u89 89),(R (R Z2025 u99 99) u111 111),(R (R Z2025 u99 99) u111 111)⟩,⟨Z3006,(R (R Z7343 u75 75) u89 89),Z3006,Z3006⟩,Z4326⟩⟩,⟨⟨⟨Z293,Z4638,Z293,Z293⟩,⟨(R u32 Z1424 32),Z5792,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2209,(R Z6958 u82 82),Z2209,Z2209⟩,⟨Z3394,(R (R Z7514 u82 82) u89 89),Z3394,Z3394⟩⟩,⟨⟨(R u3 Z529 3),(R Z5056 u127 127),(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u96 Z1604 96),Z6088,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2407 48),(R (R Z7119 u89 89) u99 99),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3863,(R Z7694 u89 89),Z3863,Z3863⟩⟩,⟨⟨(R (R Z775 u75 75) u111 111),Z5374,(R (R Z775 u75 75) u111 111),(R (R Z775 u75 75) u111 111)⟩,⟨(R u68 Z1864 68),Z6312,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2797,(R Z7258 u99 99),Z2797,Z2797⟩,Z4158⟩,⟨⟨(R Z1199 u83 83),Z5555,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R u112 Z2061 112),Z6568,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3075,(R (R Z7366 u75 75) u99 99),Z3075,Z3075⟩,Z4392⟩⟩,⟨⟨⟨Z336,Z4714,Z336,Z336⟩,⟨(R u21 Z1483 21),(R Z5836 u127 127),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2255 48),Z7025,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3462,(R Z7540 u82 82),Z3462,Z3462⟩⟩,⟨⟨Z634,Z5158,Z634,Z634⟩,⟨(R u96 Z1647 96),Z6132,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),Z7161,(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,⟨Z3976,(R Z7730 u89 89),Z3976,Z3976⟩⟩,⟨⟨(R u3 Z942 3),Z5426,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1923,(R Z6361 u82 82),Z1923,Z1923⟩,⟨Z2876,(R (R Z7293 u75 75) u82 82),Z2876,Z2876⟩,Z4212⟩,⟨⟨(R u96 Z1238 96),Z5647,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2110,Z6640,Z2110,Z2110⟩,⟨Z3109,(R Z7393 u75 75),Z3109,Z3109⟩,Z4450⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z4518,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R (R Z1354 u82 82) u89 89),Z5711,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2162,Z6898,Z2162,Z2162⟩,⟨(R Z3206 u118 118),(R (R Z7435 u89 89) u99 99),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u65 Z441 65),Z4775,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1533 32),Z5869,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2313,(R Z7066 u75 75),Z2313,Z2313⟩,⟨Z3658,(R Z7594 u83 83),Z3658,Z3658⟩⟩,⟨⟨Z695,Z5225,Z695,Z695⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z6221,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2648,(R (R Z7206 u82 82) u99 99),Z2648,Z2648⟩,⟨Z4054,(R Z7792 u99 99),Z4054,Z4054⟩⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),Z5470,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨Z1988,(R Z6424 u83 83),Z1988,Z1988⟩,⟨Z2985,(R (R Z7317 u75 75) u82 82),Z2985,Z2985⟩,Z4270⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),(R Z4586 u127 127),(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨Z1385,(R Z5751 u127 127),Z1385,Z1385⟩,⟨Z2189,(R Z6925 u75 75),Z2189,Z2189⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7477,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z498,Z4924,Z498,Z498⟩,⟨(R u32 Z1575 32),(R Z6045 u82 82),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2350 48),(R Z7091 u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3764,(R Z7616 u83 83),Z3764,Z3764⟩⟩,⟨⟨Z742,Z5303,Z742,Z742⟩,⟨Z1821,(R Z6270 u75 75),Z1821,Z1821⟩,⟨(R (R Z2731 u85 85) u118 118),(R (R Z7239 u89 89) u99 99),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z4110⟩,⟨⟨(R u21 Z1151 21),(R Z5502 u127 127),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2030,(R Z6528 u89 89),Z2030,Z2030⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R Z7347 u75 75) u89 89),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,Z4342⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4654,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1432 32),Z5807,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R (R Z2237 u75 75) u99 99) u111 111),(R Z6965 u83 83),(R (R (R Z2237 u75 75) u99 99) u111 111),(R (R (R Z2237 u75 75) u99 99) u111 111)⟩,⟨Z3432,(R (R Z7521 u82 82) u89 89),Z3432,Z3432⟩⟩,⟨⟨Z565,Z5060,Z565,Z565⟩,⟨(R u32 Z1628 32),Z6104,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2411 48),Z7129,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3875,(R (R Z7701 u89 89) u99 99),Z3875,Z3875⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5394,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6320,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R Z2834 u115 115) u127 127),(R Z7263 u99 99),(R (R Z2834 u115 115) u127 127),(R (R Z2834 u115 115) u127 127)⟩,Z4178⟩,⟨⟨(R u32 Z1206 32),Z5564,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2070 112),(R Z6586 u99 99),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3081,(R Z7370 u75 75),Z3081,Z3081⟩,Z4402⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4722,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1502,(R Z5849 u127 127),Z1502,Z1502⟩,⟨(R u112 Z2269 112),(R Z7040 u83 83),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3467,(R Z7550 u82 82),Z3467,Z3467⟩⟩,⟨⟨Z648,Z5183,Z648,Z648⟩,⟨(R u96 Z1651 96),Z6148,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2510 113),(R (R Z7174 u75 75) u82 82),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3986,(R Z7738 u99 99),Z3986,Z3986⟩⟩,⟨⟨Z990,Z5432,Z990,Z990⟩,⟨Z1931,(R Z6369 u82 82),Z1931,Z1931⟩,⟨Z2891,(R (R Z7298 u75 75) u99 99),Z2891,Z2891⟩,Z4220⟩,⟨⟨(R u96 Z1245 96),(R Z5662 u127 127),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2121,Z6652,Z2121,Z2121⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R Z7398 u82 82) u83 83),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,(R Z4466 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29738 ok29738)
