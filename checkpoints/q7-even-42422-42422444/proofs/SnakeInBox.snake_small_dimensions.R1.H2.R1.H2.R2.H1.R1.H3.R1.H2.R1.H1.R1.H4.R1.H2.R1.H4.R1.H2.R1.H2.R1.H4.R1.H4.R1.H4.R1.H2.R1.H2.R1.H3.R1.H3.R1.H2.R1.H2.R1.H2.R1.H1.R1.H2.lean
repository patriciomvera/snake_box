import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s33164 : Store4 := (node (node (node (node (node (node (lf 1335435) (lf 3342697) (lf 1335435) (lf 1335435)) (node (lf 16174686377) (lf 7822320286348798918672) (lf 16174686377) (lf 16174686377)) (node (lf 5436465169) (lf 9372062982216054931510) (lf 5436465169) (lf 5436465169)) (node (lf 68727329169461) (lf 891787497708077064) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9731956873) (lf 1144003925214478352) (lf 9731956873) (lf 9731956873)) (node (lf 4228341811) (lf 8855220868584682405918) (lf 4228341811) (lf 4228341811)) (node (lf 5973401685) (lf 8855392031758801862734) (lf 5973401685) (lf 5973401685)) (node (lf 68727732068443) (lf 9002902898769591320590) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 14832345243) (lf 963864889196724268) (lf 14832345243) (lf 14832345243)) (node (lf 2105535) (lf 9150512894450206359592) (lf 2105535) (lf 2105535)) (node (lf 6376054863) (lf 1157560353694859278) (lf 6376054863) (lf 6376054863)) (node (lf 3252619) (lf 9003074042152501477402) (lf 3252619) (lf 3252619))) (node (node (lf 97318121824421) (lf 963886879429279828) (lf 97318121824421) (lf 97318121824421)) (node (lf 50033081294923) (lf 9150404811357684154414) (lf 50033081294923) (lf 50033081294923)) (node (lf 1621357445551554600) (lf 1157536168062566468) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3359031) (lf 1098986069003108402) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1171595) (lf 3506545) (lf 1171595) (lf 1171595)) (node (lf 64325524299813) (lf 8043492068447412797464) (lf 64325524299813) (lf 64325524299813)) (node (lf 16174948497) (lf 8855401027962940342330) (lf 16174948497) (lf 16174948497)) (node (lf 1135041811574325428) (lf 6051225688587089690638) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 12282224793) (lf 900809546141335580) (lf 12282224793) (lf 12282224793)) (node (lf 1548349) (lf 7896161313535881281566) (lf 1548349) (lf 1548349)) (node (lf 14564368537) (lf 9298276025712291807322) (lf 14564368537) (lf 14564368537)) (node (lf 1144052860663447738) (lf 6125057707475405668378) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 1318945) (lf 1135002774548742190) (lf 1318945) (lf 1318945)) (node (lf 178126521434181) (lf 7527055302971760164908) (lf 178126521434181) (lf 178126521434181)) (node (lf 778333) (lf 1157554856941944858) (lf 778333) (lf 778333)) (node (lf 3440913) (lf 1062939679261081636) (lf 3440913) (lf 3440913))) (node (node (lf 1417261) (lf 7895891089861657165840) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 8043708253324154880046) (lf 1679437) (lf 1679437)) (node (lf 132507057873069) (lf 1157560357721391178) (lf 132507057873069) (lf 132507057873069)) (node (lf 3293509) (lf 135247849914418) (lf 3293509) (lf 3293509)))) (node (node (node (lf 94568470151306) (lf 3219847) (lf 94568470151306) (lf 94568470151306)) (node (lf 11437512784544570728486) (lf 6862900449926877265948) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1777877) (lf 9150512912042392404040) (lf 1777877) (lf 1777877)) (node (lf 136905775440087) (lf 738668411193950222) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1777817) (lf 900809546275553310) (lf 1777817) (lf 1777817)) (node (lf 12685058205) (lf 6715398561528040243240) (lf 12685058205) (lf 12685058205)) (node (lf 14967070875) (lf 1157503178686709768) (lf 14967070875) (lf 14967070875)) (node (lf 139105067245805) (lf 9002758790178584969242) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 160532187676709) (lf 1080963977066709046) (lf 160532187676709) (lf 160532187676709)) (node (lf 179226167328839) (lf 7822320301741961707564) (lf 179226167328839) (lf 179226167328839)) (node (lf 1810593) (lf 1157533966891794468) (lf 1810593) (lf 1810593)) (node (lf 3473695) (lf 9224281854147646013476) (lf 3473695) (lf 3473695))) (node (node (lf 3154436111) (lf 7379454313390888255504) (lf 3154436111) (lf 3154436111)) (node (lf 14832738507) (lf 9372062977818008420398) (lf 14832738507) (lf 14832738507)) (node (lf 8523472943) (lf 7231763262812585050120) (lf 8523472943) (lf 8523472943)) (node (lf 3342667) (lf 9076897070334237114436) (lf 3342667) (lf 3342667)))) (node (node (node (lf 113811198713999) (lf 3539327) (lf 113811198713999) (lf 113811198713999)) (node (lf 8120639529) (lf 8043699236229295472668) (lf 8120639529) (lf 8120639529)) (node (lf 14564384967) (lf 9298086866831360507980) (lf 14564384967) (lf 14564384967)) (node (lf 66528306077785) (lf 909805195020877838) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 120409073885339) (lf 918826693899681832) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325111) (lf 8043618178033072422952) (lf 12819325111) (lf 12819325111)) (node (lf 6241755165) (lf 693632416597884942) (lf 6241755165) (lf 6241755165)) (node (lf 140204310257855) (lf 9076680874462378754074) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 100617059377319) (lf 1080973872671359048) (lf 100617059377319) (lf 100617059377319)) (node (lf 99135164195684672269221896) (lf 9371909854331165917228) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676933) (lf 1157554857747251238) (lf 15906676933) (lf 15906676933)) (node (lf 3522857) (lf 9076680881059448520742) (lf 3522857) (lf 3522857))) (node (node (lf 3288719377) (lf 7822203192758487072784) (lf 3288719377) (lf 3288719377)) (node (lf 6375989263) (lf 9371864822732938641460) (lf 6375989263) (lf 6375989263)) (node (lf 140753663295664) (lf 9076491713382424199176) (lf 140753663295664) (lf 140753663295664)) (node (lf 3408225) (lf 9224480056511715786868) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 40133852274697) (lf 3342701) (lf 40133852274697) (lf 40133852274697)) (node (lf 63225610018867) (lf 9371864802941729341456) (lf 63225610018867) (lf 63225610018867)) (node (lf 7583965257) (lf 8043681238323460374586) (lf 7583965257) (lf 7583965257)) (node (lf 13724936101522781667380) (lf 1107960283043086344) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 114910844559503) (lf 810737553325326360) (lf 114910844559503) (lf 114910844559503)) (node (lf 8254873651) (lf 9371765731446508404766) (lf 8254873651) (lf 8254873651)) (node (lf 5973385289) (lf 9372062995410194464846) (lf 5973385289) (lf 5973385289)) (node (lf 69827243696187) (lf 8707773007988211138574) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 52228882915343) (lf 1144008874291871788) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105533) (lf 8855392010868080934952) (lf 2105533) (lf 2105533)) (node (lf 6375989279) (lf 88521021210650) (lf 6375989279) (lf 6375989279)) (node (lf 3449251) (lf 9224470999834437779482) (lf 3449251) (lf 3449251))) (node (node (lf 101716168319113) (lf 1117010366271782998) (lf 101716168319113) (lf 101716168319113)) (node (lf 181425459019851) (lf 8043618181331607306286) (lf 181425459019851) (lf 181425459019851)) (node (lf 16846250187) (lf 1157559257807093828) (lf 16846250187) (lf 16846250187)) (node (lf 3350935) (lf 108858631045170) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13624270987) (lf 3211639) (lf 13624270987) (lf 13624270987)) (node (lf 12416622757) (lf 9371765728147973521432) (lf 12416622757) (lf 12416622757)) (node (lf 14631485652) (lf 9371927876426256826426) (lf 14631485652) (lf 14631485652)) (node (lf 69827109511255) (lf 7305604285601620901902) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12215107736) (lf 963859940924637212) (lf 12215107736) (lf 12215107736)) (node (lf 8389107771) (lf 9150566932148176764958) (lf 8389107771) (lf 8389107771)) (node (lf 1794139) (lf 9372063014101892137072) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 7453223280784909303834) (lf 2072701) (lf 2072701))) (node (node (lf 270353) (lf 918833290969448500) (lf 270353) (lf 270353)) (node (lf 125908377215173) (lf 9297942734051098345516) (lf 125908377215173) (lf 125908377215173)) (node (lf 761937) (lf 1125984577425514522) (lf 761937) (lf 761937)) (node (lf 3408153) (lf 7453367401470543560740) (lf 3408153) (lf 3408153))) (node (node (lf 7315365933) (lf 7600761199080276983824) (lf 7315365933) (lf 7315365933)) (node (lf 59928551710789) (lf 9371873826633658515502) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057627309) (lf 141303753916520) (lf 132507057627309) (lf 132507057627309)) (node (lf 3227975) (lf 1126029657402867762) (lf 3227975) (lf 3227975)))) (node (node (node (lf 112161730035856) (lf 3375485) (lf 112161730035856) (lf 112161730035856)) (node (lf 16577454263) (lf 9371720694350722990108) (lf 16577454263) (lf 16577454263)) (node (lf 16443416773) (lf 9298122893429356281928) (lf 16443416773) (lf 16443416773)) (node (lf 140204310192311) (lf 9224110705267177717774) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 50029859676187) (lf 963859941058854942) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091037) (lf 7822203205952626606120) (lf 16980091037) (lf 16980091037)) (node (lf 16846119067) (lf 747686057956655112) (lf 16846119067) (lf 16846119067)) (node (lf 9445872513900345131228) (lf 891797393312727066) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 125906229502117) (lf 918836589504331834) (lf 125906229502117) (lf 125906229502117)) (node (lf 117661570236615) (lf 7600977387255553949740) (lf 117661570236615) (lf 117661570236615)) (node (lf 2105553) (lf 1098968476816801825) (lf 2105553) (lf 2105553)) (node (lf 3195173) (lf 9224480012531250675748) (lf 3195173) (lf 3195173))) (node (node (lf 3154436111) (lf 9371702673355143708688) (lf 3154436111) (lf 3154436111)) (node (lf 130306960629957) (lf 7822239241346715402292) (lf 130306960629957) (lf 130306960629957)) (node (lf 1648386740366983214) (lf 8707502788712033533960) (lf 1648386740366983214) (lf 1648386740366983214)) (node (lf 3457357) (lf 9002920943954426413126) (lf 3457357) (lf 3457357)))) (node (node (node (lf 113811198828687) (lf 783715955024183312) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639129) (lf 8855419025868775440412) (lf 12416639129) (lf 12416639129)) (node (lf 16577667287) (lf 8855401037858544992332) (lf 16577667287) (lf 16577667287)) (node (lf 113643749955257345633878072) (lf 1107963581577969678) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 120409073868939) (lf 981877088682983464) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819292335) (lf 7600959370658021179432) (lf 12819292335) (lf 12819292335)) (node (lf 16980353243) (lf 747686058359308302) (lf 16980353243) (lf 16980353243)) (node (lf 1153061708849987774) (lf 8707755000186771390490) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1035927981128999074) (lf 927853684363739212) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 119310502125765) (lf 9372062976718496792620) (lf 119310502125765) (lf 119310502125765)) (node (lf 15369543845) (lf 141300398063666) (lf 15369543845) (lf 15369543845)) (node (lf 3309867) (lf 9076707902657212792870) (lf 3309867) (lf 3309867))) (node (node (lf 7583703085) (lf 7822230214356251344912) (lf 7583703085) (lf 7583703085)) (node (lf 113813078204559) (lf 9150666023434607001652) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679219) (lf 7305649318299359805448) (lf 7852679219) (lf 7852679219)) (lf 3514795)))) (node (node (node (node (lf 92919001391241) (lf 3285391) (lf 92919001391241) (lf 92919001391241)) (node (lf 3959873587) (lf 8855419019271705673744) (lf 3959873587) (lf 3959873587)) (node (lf 14027448521) (lf 8043699252721969889338) (lf 14027448521) (lf 14027448521)) (node (lf 136905641205973) (lf 891787499989942280) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12147990681) (lf 963859940656201752) (lf 12147990681) (lf 12147990681)) (node (lf 138001394393243) (lf 9371783745845017919518) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973286937) (lf 9298239993616737894484) (lf 5973286937) (lf 5973286937)) (node (lf 13946297033705831219258) (lf 1062927584633618446) (lf 13946297033705831219258) (lf 13946297033705831219258))) (node (node (lf 10551960982613844549646) (lf 900815593925050414) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1450145) (lf 9371927866530652176424) (lf 1450145) (lf 1450145)) (node (lf 17114587355) (lf 1157532866709061658) (lf 17114587355) (lf 17114587355)) (node (lf 3383707) (lf 7305658340891777351716) (lf 3383707) (lf 3383707))) (node (node (lf 828755251310133384) (lf 1135026963804553306) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 120410282221707) (lf 7600959373956556062766) (lf 120410282221707) (lf 120410282221707)) (node (lf 68727060930605) (lf 141300532576326) (lf 68727060930605) (lf 68727060930605)) (node (lf 3473729) (lf 1126008766681628722) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13758505099) (lf 3375481) (lf 13758505099) (lf 13758505099)) (node (lf 16443220149) (lf 7896134288639582126104) (lf 16443220149) (lf 16443220149)) (node (lf 1744981) (lf 9298276008120105762874) (lf 1744981) (lf 1744981)) (node (lf 69826975031351) (lf 9002704740385986658318) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14362787998) (lf 1134996726765027356) (lf 14362787998) (lf 14362787998)) (node (lf 4094009373) (lf 9298239963929923944478) (lf 4094009373) (lf 4094009373)) (node (lf 12765570287955624935450) (lf 141300398063649) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 68727732019293) (lf 9076536759274302636058) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1319057) (lf 1116991674574110772) (lf 1319057) (lf 1319057)) (node (lf 125358554284229) (lf 9297969755648862617644) (lf 125358554284229) (lf 125358554284229)) (node (lf 1827037) (lf 747687700647411745) (lf 1827037) (lf 1827037)) (node (lf 3375389) (lf 9224254832549881741348) (lf 3375389) (lf 3375389))) (node (node (lf 15906250925) (lf 8855139796094808195088) (lf 15906250925) (lf 15906250925)) (node (lf 12249124504285802504266) (lf 9371909855430677545006) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 9298240007368016167084) (lf 1157562559026380908) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3424585) (lf 891820485338775620) (lf 3424585) (lf 3424585)))) (node (node (node (lf 43433863553039) (lf 3473789) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825655861) (lf 7379508363183486566428) (lf 3825655861) (lf 3825655861)) (node (lf 16443482325) (lf 9150666034429723279432) (lf 16443482325) (lf 16443482325)) (node (lf 1117028512710705334) (lf 7453232281387094294542) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 3959676955) (lf 1134996726899245086) (lf 3959676955) (lf 3959676955)) (node (lf 4228341791) (lf 9371729708147047514152) (lf 4228341791) (lf 4228341791)) (node (lf 6241869909) (lf 1157533965012746248) (lf 6241869909) (lf 6241869909)) (node (lf 2089087) (lf 1098962979258777626) (lf 2089087) (lf 2089087))) (node (node (lf 1026919682362613922) (lf 981886984287633466) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1646665) (lf 9150503889449974857772) (lf 1646665) (lf 1646665)) (node (lf 1892581) (lf 1125990077601628196) (lf 1892581) (lf 1892581)) (node (lf 3326245) (lf 91266444836902) (lf 3326245) (lf 3326245))) (node (node (lf 104465417232550) (lf 7527046280379342618640) (lf 104465417232550) (lf 104465417232550)) (node (lf 1695823) (lf 7527172400960118521908) (lf 1695823) (lf 1695823)) (node (lf 7584194641) (lf 6051225685288554807304) (lf 7584194641) (lf 7584194641)) (node (lf 3359063) (lf 9224434995226674561094) (lf 3359063) (lf 3359063)))) (node (node (node (lf 927837191354318991) (lf 900809545336029200) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16711622837) (lf 9150666010240467468316) (lf 16711622837) (lf 16711622837)) (node (lf 16577650887) (lf 9298140910026889052236) (lf 16577650887) (lf 16577650887)) (node (lf 1153058410315284664) (lf 882783599270068238) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 981886983818403978) (lf 1144006675268616232) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 17114325167) (lf 7600977385056530694184) (lf 17114325167) (lf 17114325167)) (node (lf 16980353229) (lf 1157532865903755278) (lf 16980353229) (lf 16980353229)) (node (lf 1056889) (lf 909811794104107034) (lf 1056889) (lf 1056889))) (node (node (lf 22542605918217) (lf 1135019267223158860) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502109321) (lf 7822230230848925761582) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 141300800766002) (lf 15503777959) (lf 15503777959)) (node (lf 3506477) (lf 1107976775717945382) (lf 3506477) (lf 3506477))) (node (node (lf 11879702701) (lf 7822239221555506102288) (lf 11879702701) (lf 11879702701)) (node (lf 8191291231262545068174) (lf 9372080995515052818484) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007157) (lf 9224110701968642834440) (lf 2007157) (lf 2007157)) (lf 3228003)))) (node (node (node (node (lf 92369178460297) (lf 3408241) (lf 92369178460297) (lf 92369178460297)) (node (lf 11289920815357227335731) (lf 9372062961325334003728) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 16174948557) (lf 8855364999165921312826) (lf 16174948557) (lf 16174948557)) (node (lf 1135043461982748884) (lf 1098953083654569992) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 12080873624) (lf 1144003925751349272) (lf 12080873624) (lf 12080873624)) (node (lf 1126004373065261210) (lf 9371864810638310735902) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885015) (lf 9372081014206750490710) (lf 16711885015) (lf 16711885015)) (node (lf 139105067032763) (lf 9224434964440348983310) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 122608365592731) (lf 963865988708352046) (lf 122608365592731) (lf 122608365592731)) (node (lf 1613893) (lf 9298275998224501112872) (lf 1613893) (lf 1613893)) (node (lf 14967038111) (lf 1157536165243994138) (lf 14967038111) (lf 14967038111)) (node (lf 3293455) (lf 882795691481907236) (lf 3293455) (lf 3293455))) (node (node (lf 163831125229612) (lf 1135043456478969976) (lf 163831125229612) (lf 163831125229612)) (node (lf 1053962173398221003) (lf 9371846805035894243374) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1639378441600868396) (lf 1157562556476244038) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3178821) (lf 1107996566926999602) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11611119761) (lf 3473785) (lf 11611119761) (lf 11611119761)) (node (lf 31339772796967) (lf 9372026936926361485336) (lf 31339772796967) (lf 31339772796967)) (node (lf 1531287651155091524) (lf 9150503904843137646664) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 13798732086116386258998) (lf 738668407570071566) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 10330573028833030774792) (lf 783715955963707422) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12685107373) (lf 7379472340983537303592) (lf 12685107373) (lf 12685107373)) (node (lf 16846135515) (lf 141303619682337) (lf 16846135515) (lf 16846135515)) (node (lf 114852675792889672658419772) (lf 7305658335394219212826) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 29140078370853) (lf 918834390481076278) (lf 29140078370853) (lf 29140078370853)) (node (lf 1468220762757857351) (lf 9371765739143089799212) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1826977) (lf 882795691481792545) (lf 1826977) (lf 1826977)) (node (lf 3490077) (lf 9224263839749136498724) (lf 3490077) (lf 3490077))) (node (node (lf 15906349229) (lf 6198817656675055681552) (lf 15906349229) (lf 15906349229)) (node (lf 14027432139) (lf 9150666020136072118318) (lf 14027432139) (lf 14027432139)) (node (lf 9298240007367613317292) (lf 5682236760618164142088) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3162443) (lf 1107993268392362052) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1216014783430770703) (lf 3383707) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3825639465) (lf 9371783744745506291740) (lf 3825639465) (lf 3825639465)) (node (lf 12618104422856315822150) (lf 9372062992111659581512) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 66528440393817) (lf 9076545759876487626766) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 87421711769739) (lf 810740302842593320) (lf 87421711769739) (lf 87421711769739)) (node (lf 8523341879) (lf 7379517376979811090472) (lf 8523341879) (lf 8523341879)) (node (lf 6241820749) (lf 1157559253780561928) (lf 6241820749) (lf 6241820749)) (node (lf 8523800671) (lf 7453367395972985421850) (lf 8523800671) (lf 8523800671))) (node (node (lf 1324087980348211239) (lf 1144016570873266234) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 57729796874311) (lf 9298086849239174463532) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892515) (lf 1157533967026012198) (lf 1892515) (lf 1892515)) (node (lf 3309863) (lf 1125991174495420454) (lf 3309863) (lf 3309863))) (node (node (lf 104465350049934) (lf 6715398548333900709904) (lf 104465350049934) (lf 104465350049934)) (node (lf 43435743043599) (lf 9150485879449511854132) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129722695729) (lf 7305604282303086018568) (lf 62129722695729) (lf 62129722695729)) (node (lf 3391835) (lf 9224434997425697816650) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10035389081661512728584) (lf 963859940119330832) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 9150418326558640242840) (lf 8043537107742221467678) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14967038151) (lf 9372026965513663807564) (lf 14967038151) (lf 14967038151)) (node (lf 2056315) (lf 9224254820455253835790) (lf 2056315) (lf 2056315))) (node (node (lf 10478164998020239958042) (lf 837764099630121004) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1564861) (lf 9298077839840896450600) (lf 1564861) (lf 1564861)) (node (lf 6376087639) (lf 1157554856136638478) (lf 6376087639) (lf 6376087639)) (node (lf 2105593) (lf 1062934181703385114) (lf 2105593) (lf 2105593))) (node (node (lf 57727112224777) (lf 1080977171206242382) (lf 57727112224777) (lf 57727112224777)) (node (lf 972888033719779464) (lf 7600878309163263246382) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129453998121) (lf 141303753916466) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326259) (lf 891820483057057842) (lf 3326259) (lf 3326259))) (node (node (lf 11879686313) (lf 8043618164838932889616) (lf 11879686313) (lf 11879686313)) (node (lf 999912930287337614) (lf 9371873831031705026614) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727329415221) (lf 7453232278088559411208) (lf 68727329415221) (lf 68727329415221)) (lf 3178857))))) (node (node (node (node (node (lf 1327242) (lf 3178861) (lf 1327242) (lf 1327242)) (node (lf 16174686353) (lf 9371846788543219826704) (lf 16174686353) (lf 16174686353)) (node (lf 5436448841) (lf 9372080996614564446262) (lf 5436448841) (lf 5436448841)) (node (lf 13724936103172250681428) (lf 909801896485994504) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 11879456911) (lf 734172511369134104) (lf 11879456911) (lf 11879456911)) (node (lf 4228341787) (lf 7379508364282998194206) (lf 4228341787) (lf 4228341787)) (node (lf 5973401673) (lf 9150666037728258162766) (lf 5973401673) (lf 5973401673)) (node (lf 68727732068411) (lf 9076689875064563744782) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 1810589) (lf 981879287706239020) (lf 1810589) (lf 1810589)) (node (lf 1548473) (lf 9371873823335123632168) (lf 1548473) (lf 1548473)) (node (lf 8523604055) (lf 1157562552718147598) (lf 8523604055) (lf 8523604055)) (node (lf 3318163) (lf 9076861018447473901594) (lf 3318163) (lf 3318163))) (node (node (lf 101716168335525) (lf 1080980469741125716) (lf 101716168335525) (lf 101716168335525)) (node (lf 1486237360290627659) (lf 9371765740242601426990) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1621361843598065704) (lf 107760797417540) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3506487) (lf 1107993268392067122) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1269899) (lf 3178869) (lf 1269899) (lf 1269899)) (node (lf 93091568025198314593337380) (lf 7822176175558769311768) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8855378520966094717072) (lf 8855419042361449857082) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9298276040562678857908) (lf 6125012664882062114830) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14429708441) (lf 918823944650850332) (lf 14429708441) (lf 14429708441)) (node (lf 4094124085) (lf 8043735266125826129950) (lf 4094124085) (lf 4094124085)) (node (lf 16711885001) (lf 9372063002007264231514) (lf 16711885001) (lf 16711885001)) (node (lf 1144052860663316666) (lf 738675004639838234) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 270367) (lf 1144009973803499566) (lf 270367) (lf 270367)) (node (lf 178126521466949) (lf 7600842279266732589100) (lf 178126521466949) (lf 178126521466949)) (node (lf 778329) (lf 1098966830100152346) (lf 778329) (lf 778329)) (node (lf 3457297) (lf 1107975676205875236) (lf 3457297) (lf 3457297))) (node (node (lf 3288703013) (lf 6715317483540607893520) (lf 3288703013) (lf 3288703013)) (node (lf 44535388921925) (lf 8855364992568851546158) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104396091621) (lf 1157562556744679498) (lf 139104396091621) (lf 139104396091621)) (node (lf 3342661) (lf 137447141605426) (lf 3342661) (lf 3342661)))) (node (node (node (lf 112160656195722) (lf 3244411) (lf 112160656195722) (lf 112160656195722)) (node (lf 12416639143) (lf 8043492070646436053020) (lf 12416639143) (lf 12416639143)) (node (lf 14832804037) (lf 9298086864632337252424) (lf 14832804037) (lf 14832804037)) (node (lf 136905775440055) (lf 8707601871202370748430) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1269787) (lf 918823944785068062) (lf 1269787) (lf 1269787)) (node (lf 16980091061) (lf 7379481348182792060968) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356763) (lf 725164211529007112) (lf 138003676356763) (lf 138003676356763)) (node (lf 139105067245789) (lf 9076545766473557393434) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 99517413531813) (lf 1116992774085738550) (lf 99517413531813) (lf 99517413531813)) (node (lf 118211393167559) (lf 7896107278036934131756) (lf 118211393167559) (lf 118211393167559)) (node (lf 1777873) (lf 1157536165915082788) (lf 1777873) (lf 1777873)) (node (lf 3490079) (lf 1062939679261524004) (lf 3490079) (lf 3490079))) (node (node (lf 385063) (lf 7527028265980833103888) (lf 385063) (lf 385063)) (node (lf 15906480331) (lf 9372080992216517935150) (lf 15906480331) (lf 15906480331)) (node (lf 201219084517454) (lf 7305550239107557474312) (lf 201219084517454) (lf 201219084517454)) (node (lf 3375437) (lf 9224471022924181962820) (lf 3375437) (lf 3375437)))) (node (node (node (lf 96217938911371) (lf 734170311808974864) (lf 96217938911371) (lf 96217938911371)) (node (lf 8120639513) (lf 9371864809538799108124) (lf 8120639513) (lf 8120639513)) (node (lf 16577667287) (lf 9371873843126332932172) (lf 16577667287) (lf 16577667287)) (node (lf 66528306077753) (lf 78072305303566) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 102815008776331) (lf 927833893154439208) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819325103) (lf 9297996775047603634216) (lf 12819325103) (lf 12819325103)) (node (lf 8389369885) (lf 1157509776159227918) (lf 8389369885) (lf 8389369885)) (node (lf 1153061709118619870) (lf 9224254827052323602458) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 127005875314855) (lf 1117002669690388552) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754527527676485877768) (lf 9150666019036560490540) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676901) (lf 1157559255793827878) (lf 15906676901) (lf 15906676901)) (node (lf 3162411) (lf 891803992664358950) (lf 3162411) (lf 3162411))) (node (node (lf 7583703087) (lf 6715425569931664982032) (lf 7583703087) (lf 7583703087)) (node (lf 114912858300615) (lf 8855364995867386429492) (lf 114912858300615) (lf 114912858300615)) (node (lf 1153054011597390000) (lf 9224065665972369047560) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3440993)))) (node (node (node (node (lf 40134926016521) (lf 3162479) (lf 40134926016521) (lf 40134926016521)) (node (lf 3959857203) (lf 8043708236831480463376) (lf 3959857203) (lf 3959857203)) (node (lf 5436416017) (lf 8855337977568157040698) (lf 5436416017) (lf 5436416017)) (node (lf 139104933028069) (lf 1125974681821003784) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14026940553) (lf 837759151089598488) (lf 14026940553) (lf 14026940553)) (node (lf 67623924949019) (lf 8043618172535514284062) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901717) (lf 9372081009808703979598) (lf 8120901717) (lf 8120901717)) (node (lf 69827243499579) (lf 9002920913168100835342) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10551960966121102983182) (lf 810743601377476654) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 1515697) (lf 9371900844932887904296) (lf 1515697) (lf 1515697)) (node (lf 8523603999) (lf 84671052791834) (lf 8523603999) (lf 8523603999)) (node (lf 3482023) (lf 9224480007033692536858) (lf 3482023) (lf 3482023))) (node (node (lf 6789194545579406164104) (lf 1135024764781297750) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 120410416455883) (lf 8855274920576303972398) (lf 120410416455883) (lf 120410416455883)) (node (lf 137454793089226) (lf 1157560357318737988) (lf 137454793089226) (lf 137454793089226)) (node (lf 3375425) (lf 1062958370958917682) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13624369291) (lf 3252619) (lf 13624369291) (lf 13624369291)) (node (lf 134702591025317) (lf 8043618169236979400728) (lf 134702591025317) (lf 134702591025317)) (node (lf 1753300) (lf 9150666026733141884986) (lf 1753300) (lf 1753300)) (node (lf 69827109511223) (lf 7453178238191565750286) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14362591384) (lf 981874339434151964) (lf 14362591384) (lf 14362591384)) (node (lf 4094074925) (lf 9298140884738121613342) (lf 4094074925) (lf 4094074925)) (node (lf 67626206978123) (lf 9372081028500401651824) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727732084845) (lf 738675008263716890) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319071) (lf 927840490224205876) (lf 1319071) (lf 1319071)) (node (lf 125908377247941) (lf 9371729710346070769708) (lf 125908377247941) (lf 125908377247941)) (node (lf 729169) (lf 1125988427864424474) (lf 729169) (lf 729169)) (node (lf 3424537) (lf 882795693897973796) (lf 3424537) (lf 3424537))) (node (node (lf 59927477723173) (lf 7822122127965194256400) (lf 59927477723173) (lf 59927477723173)) (node (lf 59929625469003) (lf 9371900848231422787630) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104127590605) (lf 141304022384744) (lf 139104127590605) (lf 139104127590605)) (node (lf 3260743) (lf 1108019656671526962) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1171471) (lf 3391869) (lf 1171471) (lf 1171471)) (node (lf 16577388711) (lf 6862972507520915324956) (lf 16577388711) (lf 16577388711)) (node (lf 1745093) (lf 9371909869724328706120) (lf 1745093) (lf 1745093)) (node (lf 1144050661371723990) (lf 747675606824828942) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 3959660571) (lf 981874339568369694) (lf 3959660571) (lf 3959660571)) (node (lf 1564735) (lf 7895990182247599030312) (lf 1564735) (lf 1564735)) (node (lf 138003407790235) (lf 1157516372826439688) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445872513900345000124) (lf 909811792090644506) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 810742502202319010) (lf 927843788759089210) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 126457663258823) (lf 7896125292435443646508) (lf 126457663258823) (lf 126457663258823)) (node (lf 1712289) (lf 1098968477689872420) (lf 1712289) (lf 1712289)) (node (lf 3227941) (lf 882796790993535014) (lf 3227941) (lf 3227941))) (node (node (lf 97318524477583) (lf 6420241635954756255760) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906480325) (lf 7896026217641687826484) (lf 15906480325) (lf 15906480325)) (node (lf 201219084238894) (lf 9002650693891923230728) (lf 201219084238894) (lf 201219084238894)) (node (lf 3391829) (lf 9076707920249398837318) (lf 3391829) (lf 3391829)))) (node (node (node (lf 783713206245908618) (lf 810737552788455440) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16711622839) (lf 9150566931048665137180) (lf 16711622839) (lf 16711622839)) (node (lf 14967038151) (lf 9298122895628379537484) (lf 14967038151) (lf 14967038151)) (node (lf 136905775554777) (lf 1125977980355887118) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 837756402579759242) (lf 1080956280485314600) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12819292319) (lf 7822320299542938452008) (lf 12819292319) (lf 12819292319)) (node (lf 14832853149) (lf 1157516373229092878) (lf 14832853149) (lf 14832853149)) (node (lf 2105473) (lf 9002902905366661087258) (lf 2105473) (lf 2105473))) (node (node (lf 1035927981531652258) (lf 981896879892283468) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 110514274869385) (lf 9372080991117006307372) (lf 110514274869385) (lf 110514274869385)) (node (lf 1099008066820014244) (lf 108856349179937) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3326251) (lf 9224281855247157641254) (lf 3326251) (lf 3326251))) (node (node (lf 3288670225) (lf 9371756716550672252944) (lf 3288670225) (lf 3288670225)) (node (lf 122609439694991) (lf 9298239976024551850036) (lf 122609439694991) (lf 122609439694991)) (node (lf 8255365235) (lf 7453223270889304653832) (lf 8255365235) (lf 8255365235)) (lf 3539297)))) (node (node (node (node (lf 110511187435657) (lf 3309935) (lf 110511187435657) (lf 110511187435657)) (node (lf 63225878470707) (lf 9298239956233342550032) (lf 63225878470707) (lf 63225878470707)) (node (lf 16174948559) (lf 9298077849736501100602) (lf 16174948559) (lf 16174948559)) (node (lf 136905641074869) (lf 909801898499457032) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14295474329) (lf 1080953530968047640) (lf 14295474329) (lf 14295474329)) (node (lf 138001528610971) (lf 8043681222930297585694) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901657) (lf 9372026969911710318676) (lf 8120901657) (lf 8120901657)) (node (lf 13946306040905085960250) (lf 1098956382189453326) (lf 13946306040905085960250) (lf 13946306040905085960250))) (node (node (lf 10671579279) (lf 918829992434565166) (lf 10671579279) (lf 10671579279)) (node (lf 2105521) (lf 9150666016837537234984) (lf 2105521) (lf 2105521)) (node (lf 14967070879) (lf 891801247240732698) (lf 14967070879) (lf 14967070879)) (node (lf 3293449) (lf 7453232293481722200100) (lf 3293449) (lf 3293449))) (node (node (lf 828759099802173576) (lf 1117024659922944112) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 129207314800843) (lf 8855337970971087274030) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129722466349) (lf 1157554859894734918) (lf 62129722466349) (lf 62129722466349)) (node (lf 3506497) (lf 111057654333490) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11611119755) (lf 3408249) (lf 11611119755) (lf 11611119755)) (node (lf 16443154597) (lf 9371873814539030609944) (lf 16443154597) (lf 16443154597)) (node (lf 64327403610181) (lf 9372062984415078187066) (lf 64327403610181) (lf 64327403610181)) (node (lf 13798732086666477846614) (lf 9076491716680959082510) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 1253401) (lf 1144003926019784732) (lf 1253401) (lf 1253401)) (node (lf 8389107757) (lf 9372026940224896368670) (lf 8389107757) (lf 8389107757)) (node (lf 12765696389844770185242) (lf 141300800765985) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 68727732019261) (lf 9224110711864247484442) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1351843) (lf 1135006073083625524) (lf 1351843) (lf 1351843)) (node (lf 125358554316997) (lf 7379517379178834346028) (lf 125358554316997) (lf 125358554316997)) (node (lf 1827033) (lf 747687708901818404) (lf 1827033) (lf 1827033)) (node (lf 3391773) (lf 7453376408669798318116) (lf 3391773) (lf 3391773))) (node (node (lf 12684992677) (lf 9150287701274697891856) (lf 12684992677) (lf 12684992677)) (node (lf 12249124504285802504260) (lf 8855419035764380090414) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 8855504637150434525356) (lf 1157560360539963508) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3457353) (lf 9002902928456405270596) (lf 3457353) (lf 3457353)))) (node (node (node (lf 43433863667727) (lf 3506557) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825655849) (lf 9371765730346996776988) (lf 3825655849) (lf 3825655849)) (node (lf 16443416773) (lf 9298239987019668127816) (lf 16443416773) (lf 16443416773)) (node (lf 1144050110474928310) (lf 747675610448707598) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 6107160603) (lf 1144003926154002462) (lf 6107160603) (lf 6107160603)) (node (lf 8523341883) (lf 7379508369780556333096) (lf 8523341883) (lf 8523341883)) (node (lf 6241869901) (lf 1157536164036034568) (lf 6241869901) (lf 6241869901)) (node (lf 8523833463) (lf 1107970178647736346) (lf 8523833463) (lf 8523833463))) (node (node (lf 1026919682631049378) (lf 1080966176089964602) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933166964805) (lf 9371864818334892130348) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925349) (lf 1157562554194542628) (lf 1925349) (lf 1925349)) (node (lf 3162407) (lf 1062940778772709414) (lf 3162407) (lf 3162407))) (node (node (lf 96768768655502) (lf 7822194185559232315408) (lf 96768768655502) (lf 96768768655502)) (node (lf 44535523139655) (lf 7600959377255090946100) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584194609) (lf 6125012661583527231496) (lf 7584194609) (lf 7584194609)) (node (lf 3424599) (lf 9224471024023693590598) (lf 3424599) (lf 3424599)))) (node (node (node (lf 927837191354310794) (lf 918823943845543952) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12416524441) (lf 9372026939125384740892) (lf 12416524441) (lf 12416524441)) (node (lf 1761479) (lf 9371927886321861476428) (lf 1761479) (lf 1761479)) (node (lf 9445854497302812229816) (lf 8707745986390446866446) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 981886983952621706) (lf 783720904101576748) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 17114325151) (lf 7822338313941447966760) (lf 17114325151) (lf 17114325151)) (node (lf 14832738461) (lf 1157533965415399438) (lf 14832738461) (lf 14832738461)) (node (lf 1056881) (lf 9002920919765170602010) (lf 1056881) (lf 1056881))) (node (node (lf 57727112241189) (lf 1144026466477916236) (lf 57727112241189) (lf 57727112241189)) (node (lf 972891882211819716) (lf 9371756733043346669614) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 135255433986214) (lf 17247830066) (lf 135255433986214) (lf 135255433986214)) (node (lf 3162419) (lf 9076897053841562697766) (lf 3162419) (lf 3162419))) (node (node (lf 11879702697) (lf 9371765723749927010320) (lf 11879702697) (lf 11879702697)) (node (lf 936862535504150670) (lf 8043618185729653817398) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 68727597867123) (lf 747672308289945608) (lf 68727597867123) (lf 68727597867123)) (lf 3260771)))) (node (node (node (node (lf 109961364504713) (lf 3441009) (lf 109961364504713) (lf 109961364504713)) (node (lf 1482805) (lf 9372080975723843518480) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 9371873833230728282170) (lf 14027432081) (lf 14027432081)) (node (lf 1135043461982748852) (lf 1107960283043528712) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14228357272) (lf 734173611149213724) (lf 14228357272) (lf 14228357272)) (node (lf 1126004373065261210) (lf 8043708244528061857822) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384921) (lf 9150666044325327929434) (lf 14564384921) (lf 14564384921)) (node (lf 140204578791643) (lf 9076897040647423164430) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 12819095695) (lf 981880387217866798) (lf 12819095695) (lf 12819095695)) (node (lf 46734412161093) (lf 9372062974519473537064) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587343) (lf 88521021653018) (lf 17114587343) (lf 17114587343)) (node (lf 3326223) (lf 891802890870865956) (lf 3326223) (lf 3326223))) (node (node (lf 19998818348) (lf 1144050655733727352) (lf 19998818348) (lf 19998818348)) (node (lf 1053955576194228362) (lf 8855355985369596788782) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1639371844329504812) (lf 141300801011786) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3195205) (lf 1126010965704917042) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13758603409) (lf 3506553) (lf 13758603409) (lf 13758603409)) (node (lf 34638307680295) (lf 9372062965723380514840) (lf 34638307680295) (lf 34638307680295)) (node (lf 12544308438262711230532) (lf 9298077857433082495048) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 140204444672231) (lf 7231862345302922264590) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10330573028833030774792) (lf 810737553727979550) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12685107357) (lf 7527046293573482151976) (lf 12685107357) (lf 12685107357)) (node (lf 14832853147) (lf 141303753916449) (lf 14832853147) (lf 14832853147)) (node (lf 114852675792889672658288700) (lf 7453232287984164061210) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1315079681447624741) (lf 927841589735833654) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1468220762757857351) (lf 7600896322462261133356) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1810649) (lf 882795697723179044) (lf 1810649) (lf 1810649)) (node (lf 3359007) (lf 909817291662245924) (lf 3359007) (lf 3359007))) (node (node (lf 1062952877965025444) (lf 8043492064049366286352) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 121509793849541) (lf 9298239972726016966702) (lf 121509793849541) (lf 121509793849541)) (node (lf 8523751503) (lf 6051171642093026263048) (lf 8523751503) (lf 8523751503)) (node (lf 3195211) (lf 1126007667170279492) (lf 3195211) (lf 3195211)))) (node (node (node (lf 87420906365067) (lf 3408255) (lf 87420906365067) (lf 87420906365067)) (node (lf 3825639449) (lf 7896107269240841109532) (lf 3825639449) (lf 3825639449)) (node (lf 1540282755513507910) (lf 9372081006510169096264) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 66528440393785) (lf 9224119712466432475150) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 102815008792731) (lf 819747502097350696) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228243487) (lf 7527091329569755938856) (lf 4228243487) (lf 4228243487)) (node (lf 8389369941) (lf 1157560353292206088) (lf 8389369941) (lf 8389369941)) (node (lf 8523800639) (lf 882790196339834906) (lf 8523800639) (lf 8523800639))) (node (node (lf 161631296618535) (lf 918844286085726280) (lf 161631296618535) (lf 161631296618535)) (node (lf 57729259986953) (lf 9371873825534146887724) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925283) (lf 1157536166049300518) (lf 1925283) (lf 1925283)) (node (lf 3326247) (lf 7305793449980110340134) (lf 3326247) (lf 3326247))) (node (node (lf 1450033) (lf 7379481334988652527632) (lf 1450033) (lf 1450033)) (node (lf 6375989323) (lf 9371846808334429126708) (lf 6375989323) (lf 6375989323)) (node (lf 111225898279994892218925104) (lf 7453178234893030866952) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3539291) (lf 9076897073632771997770) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10035389090458612408334) (lf 981874338628845584) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1531963) (lf 6862963501421172195358) (lf 1531963) (lf 1531963)) (node (lf 16577716439) (lf 9298276018015710412876) (lf 16577716439) (lf 16577716439)) (node (lf 69827377979507) (lf 7453376396575170412558) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 1279072875734892573) (lf 900814494413422636) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 1564857) (lf 9371864816135868874792) (lf 1564857) (lf 1564857)) (node (lf 6376087631) (lf 1098956382188871694) (lf 6376087631) (lf 6376087631)) (node (lf 2105585) (lf 1098962979259219994) (lf 2105585) (lf 2105585))) (node (node (lf 57728185999369) (lf 1117005968225271886) (lf 57728185999369) (lf 57728185999369)) (node (lf 972891882211819656) (lf 7822239238048180518958) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 66527500509225) (lf 141304022384690) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391797) (lf 909834881834975282) (lf 3391797) (lf 3391797))) (node (node (lf 11879686289) (lf 9297996761853464100880) (lf 11879686289) (lf 11879686289)) (node (lf 1712209) (lf 9371900852629469298742) (lf 1712209) (lf 1712209)) (node (lf 68727597867093) (lf 747672311913824264) (lf 68727597867093) (lf 68727597867093)) (lf 3211625))))) (node (node (node (node (node (lf 1122313) (lf 3244397) (lf 1122313) (lf 1122313)) (node (lf 32439284441139) (lf 8043699229632225706000) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965261) (lf 7527172404258653405242) (lf 7583965261) (lf 7583965261)) (node (lf 13724936103172250681396) (lf 74773770420232) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 14026940559) (lf 756694357796782104) (lf 14026940559) (lf 14026940559)) (node (lf 8254906427) (lf 8043591150937750011934) (lf 8254906427) (lf 8254906427)) (node (lf 8120901719) (lf 9298239990318203011150) (lf 8120901719) (lf 8120901719)) (node (lf 68727731871803) (lf 9224263827654508593166) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1302559) (lf 1080958479508570156) (lf 1302559) (lf 1302559)) (node (lf 1548465) (lf 7896161319033439420456) (lf 1548465) (lf 1548465)) (node (lf 6376054815) (lf 738678859909857306) (lf 6376054815) (lf 6376054815)) (node (lf 3350935) (lf 9224434971037418749978) (lf 3350935) (lf 3350935))) (node (node (lf 92919941079177) (lf 1135023665269669972) (lf 92919941079177) (lf 92919941079177)) (node (lf 181424653697099) (lf 7527109347266800336942) (lf 181424653697099) (lf 181424653697099)) (node (lf 16846266603) (lf 141300398358596) (lf 16846266603) (lf 16846266603)) (node (lf 3359035) (lf 1126007667169984562) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1663115) (lf 3277173) (lf 1663115) (lf 1663115)) (node (lf 11363716799950966136882) (lf 7895981166252251250712) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14698602709) (lf 9150566947541339553850) (lf 14698602709) (lf 14698602709)) (node (lf 2023543) (lf 693632411296284686) (lf 2023543) (lf 2023543))) (node (node (lf 14429905049) (lf 927831143905607708) (lf 14429905049) (lf 14429905049)) (node (lf 4094124077) (lf 8043744273325080887326) (lf 4094124077) (lf 4094124077)) (node (lf 14564270233) (lf 9372081016405773746266) (lf 14564270233) (lf 14564270233)) (node (lf 1135045110511911098) (lf 7231862351899992031258) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 270365) (lf 819754099167117364) (lf 270365) (lf 270365)) (node (lf 117111747322053) (lf 7822203208151649861676) (lf 117111747322053) (lf 117111747322053)) (node (lf 778321) (lf 1157559254988521498) (lf 778321) (lf 778321)) (node (lf 3490065) (lf 1125990074983792676) (lf 3490065) (lf 3490065))) (node (node (lf 7315267629) (lf 6862891436130552741904) (lf 7315267629) (lf 7315267629)) (node (lf 59928820162635) (lf 9150512897748741242926) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104396091597) (lf 141303082745960) (lf 139104396091597) (lf 139104396091597)) (node (lf 3162439) (lf 1099008059235991602) (lf 3162439) (lf 3162439)))) (node (node (node (lf 112161729937546) (lf 3309947) (lf 112161729937546) (lf 112161729937546)) (node (lf 16577405111) (lf 9371657643955939688476) (lf 16577405111) (lf 16577405111)) (node (lf 16443482325) (lf 9371873840927309676616) (lf 16443482325) (lf 16443482325)) (node (lf 136905775308983) (lf 9002749776382260445198) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 2080612379) (lf 927831144039825438) (lf 2080612379) (lf 2080612379)) (node (lf 12684992669) (lf 7527055300772736909352) (lf 12684992669) (lf 12684992669)) (node (lf 16846119115) (lf 1157509775756574728) (lf 16846119115) (lf 16846119115)) (node (lf 139105067245757) (lf 9224119719063502241818) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 125905692598437) (lf 1144014371850010678) (lf 125905692598437) (lf 125905692598437)) (node (lf 127007486189767) (lf 8855337969871575646252) (lf 127007486189767) (lf 127007486189767)) (node (lf 2105561) (lf 141298250874916) (lf 2105561) (lf 2105561)) (node (lf 3522847) (lf 1098968476817358884) (lf 3522847) (lf 3522847))) (node (node (lf 516143) (lf 7600815242275805528080) (lf 516143) (lf 516143)) (node (lf 130306155323589) (lf 7379517383576880857140) (lf 130306155323589) (lf 130306155323589)) (node (lf 201219084517422) (lf 7453124191697502322696) (lf 201219084517422) (lf 201219084517422)) (node (lf 3391821) (lf 9224480030123436720196) (lf 3391821) (lf 3391821)))) (node (node (node (lf 113810124955787) (lf 734173610343907344) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416639157) (lf 8855401011470265925660) (lf 12416639157) (lf 12416639157)) (node (lf 1777879) (lf 8855392030659290234956) (lf 1777879) (lf 1777879)) (node (lf 113643749955258445950812216) (lf 1062927584633176078) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 120407194820747) (lf 954855490918711336) (lf 120407194820747) (lf 120407194820747)) (node (lf 12819325087) (lf 9371783751342576058408) (lf 12819325087) (lf 12819325087)) (node (lf 14832853205) (lf 738678859104550926) (lf 14832853205) (lf 14832853205)) (node (lf 9445881521099733975230) (lf 7453376403172240179226) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 819750800968704162) (lf 1135017068199903304) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 99135754527527676485861384) (lf 9298239971626505338924) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547845) (lf 1157560355305472038) (lf 16443547845) (lf 16443547845)) (node (lf 3195179) (lf 9002902911963730853926) (lf 3195179) (lf 3195179))) (node (node (lf 3288703017) (lf 7379508356586416799760) (lf 3288703017) (lf 3288703017)) (node (lf 114912858300559) (lf 9371900851529957670964) (lf 114912858300559) (lf 114912858300559)) (node (lf 7986913395) (lf 738665109035188232) (lf 7986913395) (lf 7986913395)) (lf 3473761)))) (node (node (node (node (lf 40134926082057) (lf 3211631) (lf 40134926082057) (lf 40134926082057)) (node (lf 63225878454323) (lf 9371873810140984098832) (lf 63225878454323) (lf 63225878454323)) (node (lf 7583965201) (lf 9298059835337991585850) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028053) (lf 7305793433487435923464) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7674638256168252850312) (lf 900809545872900120) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8254873627) (lf 8855274911780210950174) (lf 8254873627) (lf 8254873627)) (node (lf 5973385241) (lf 9298122900026426048596) (lf 5973385241) (lf 5973385241)) (node (lf 67627683373115) (lf 9076707889463073259534) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 10551960982613844549658) (lf 819750800632234030) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1515681) (lf 9150548923247225389096) (lf 1515681) (lf 1515681)) (node (lf 14967070935) (lf 141297579343898) (lf 14967070935) (lf 14967070935)) (node (lf 3514795) (lf 747687701452734500) (lf 3514795) (lf 3514795))) (node (node (lf 828759099802173604) (lf 1144031964036055126) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 129206509478091) (lf 9297996778346138517550) (lf 129206509478091) (lf 129206509478091)) (node (lf 1941613) (lf 1157562556342026308) (lf 1941613) (lf 1941613)) (node (lf 3408193) (lf 1098987168514752562) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10537279627) (lf 3277175) (lf 10537279627) (lf 10537279627)) (node (lf 12685058213) (lf 9371846792941266337816) (lf 12685058213) (lf 12685058213)) (node (lf 1786068) (lf 9298239979323086733370) (lf 1786068) (lf 1786068)) (node (lf 66528440148023) (lf 693632414920163342) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 117659959279768) (lf 1080953531236483100) (lf 117659959279768) (lf 117659959279768)) (node (lf 4094074909) (lf 9371927861033094037534) (lf 4094074909) (lf 4094074909)) (node (lf 67626341195851) (lf 9372081032898448162936) (lf 67626341195851) (lf 67626341195851)) (node (lf 68727732084829) (lf 8707601877799440515098) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1319069) (lf 981883685752750132) (lf 1319069) (lf 1319069)) (node (lf 116561924391109) (lf 7527082324569524437036) (lf 116561924391109) (lf 116561924391109)) (node (lf 663585) (lf 1125984577896005658) (lf 663585) (lf 663585)) (node (lf 3473689) (lf 9002893903664964468772) (lf 3473689) (lf 3473689))) (node (node (lf 11068532865974057410596) (lf 7895909104260166680592) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 59928820162629) (lf 8855401021365870575662) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127393965) (lf 1157559260491448428) (lf 139104127393965) (lf 139104127393965)) (node (lf 3293511) (lf 1126034055449444402) (lf 3293511) (lf 3293511)))) (node (node (node (lf 25840603766799) (lf 3416479) (lf 25840603766799) (lf 25840603766799)) (node (lf 1107989974287311014) (lf 8043564128240474112028) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 2007253) (lf 9298140907827865796680) (lf 2007253) (lf 2007253)) (node (lf 1144050661371723958) (lf 7231871352502177021966) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 6107144219) (lf 1080953531370700830) (lf 6107144219) (lf 6107144219)) (node (lf 4228341815) (lf 8855220874082240544808) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029609626) (lf 882780302412906504) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513899808129212) (lf 84669375070234) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8412526040113757855906) (lf 954865386523361338) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 126458200129735) (lf 8043699245025388494892) (lf 126458200129735) (lf 126458200129735)) (node (lf 9445732885817342951584) (lf 1157559255659610148) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3260709) (lf 891803990382493734) (lf 3260709) (lf 3260709))) (node (node (lf 105015105872015) (lf 6715389541134645952528) (lf 105015105872015) (lf 105015105872015)) (node (lf 15906611405) (lf 9371765743541136310324) (lf 15906611405) (lf 15906611405)) (node (lf 1974385) (lf 9076437670186895654920) (lf 1974385) (lf 1974385)) (node (lf 3424597) (lf 1107994367903989830) (lf 3424597) (lf 3424597)))) (node (node (node (lf 927828394321764490) (lf 819744752043212816) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12416622761) (lf 9298140883638609985564) (lf 12416622761) (lf 12416622761)) (node (lf 16577716439) (lf 8855419052257054507084) (lf 16577716439) (lf 16577716439)) (node (lf 136905641107641) (lf 7305793436785970806798) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 981871590655615114) (lf 1116985077504344104) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 17114325175) (lf 7896107275837910876200) (lf 17114325175) (lf 17114325175)) (node (lf 14832804045) (lf 882794047180668942) (lf 14832804045) (lf 14832804045)) (node (lf 1056895) (lf 9076689881661633511450) (lf 1056895) (lf 1056895))) (node (node (lf 1384489) (lf 1080976071694614604) (lf 1384489) (lf 1384489)) (node (lf 114912455614601) (lf 7379508373079091216430) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781959) (lf 108860308766770) (lf 16577781959) (lf 16577781959)) (node (lf 3391789) (lf 1062940778773151782) (lf 3391789) (lf 3391789))) (node (node (lf 7583703081) (lf 7379517363785671557136) (lf 7583703081) (lf 7583703081)) (node (lf 122609439662223) (lf 9372026952319524274228) (lf 122609439662223) (lf 122609439662223)) (node (lf 7986896947) (lf 738665112659066888) (lf 7986896947) (lf 7986896947)) (lf 3162467)))) (node (node (node (node (lf 110512261177481) (lf 3342703) (lf 110512261177481) (lf 110512261177481)) (node (lf 7717969971) (lf 9372026932528314974224) (lf 7717969971) (lf 7717969971)) (node (lf 14027448465) (lf 9371864826031473524794) (lf 14027448465) (lf 14027448465)) (node (lf 139104664330421) (lf 9076707886164538376200) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14295670937) (lf 1116982327987077144) (lf 14295670937) (lf 14295670937)) (node (lf 104466222637210) (lf 7600977379558972555294) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564384981) (lf 9298276022413756923988) (lf 14564384981) (lf 14564384981)) (node (lf 140204713140443) (lf 1107963581578412046) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 12819095707) (lf 927837191689322542) (lf 12819095707) (lf 12819095707)) (node (lf 2105505) (lf 9298239969427482083368) (lf 2105505) (lf 2105505)) (node (lf 14967038159) (lf 1157533966220705818) (lf 14967038159) (lf 14967038159)) (node (lf 3211535) (lf 747687705076613156) (lf 3211535) (lf 3211535))) (node (node (lf 828759099802157192) (lf 1135039058432458864) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 120410416439435) (lf 9150485876150976970798) (lf 120410416439435) (lf 120410416439435)) (node (lf 68726792233005) (lf 1157559257941311558) (lf 68726792233005) (lf 68726792233005)) (node (lf 3522881) (lf 1062960569982206002) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13758603403) (lf 3424633) (lf 13758603403) (lf 13758603403)) (node (lf 1098981675520925860) (lf 9298122867041077215256) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 64327672045637) (lf 9372080998813587701818) (lf 64327672045637) (lf 64327672045637)) (node (lf 13798732086666477846582) (lf 9224065669270903930894) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 1261056276323049480) (lf 756694358199435294) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 8389107741) (lf 9372062969021915398174) (lf 8389107741) (lf 8389107741)) (node (lf 104576584825608357357895706) (lf 17247830049) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366077) (lf 747682203894595610) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1368227) (lf 1144013272338382900) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 7527091331768779194412) (lf 1630279) (lf 1630279)) (node (lf 1827025) (lf 747687706754334756) (lf 1827025) (lf 1827025)) (node (lf 3440925) (lf 891802893152731172) (lf 3440925) (lf 3440925))) (node (node (lf 130304812884133) (lf 9297861653864642740240) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082885) (lf 9298140893534214635566) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298240007368015970476) (lf 1157562559563251828) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3490121) (lf 9224263857341322543172) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1215997190170869775) (lf 3539325) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 3825655833) (lf 8043618171436002656284) (lf 3825655833) (lf 3825655833)) (node (lf 1761367) (lf 9372026963314640552008) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 8707610878401625505806) (lf 2039929) (lf 2039929))) (node (node (lf 50031738740763) (lf 774711505823563816) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228309039) (lf 7527082322370501181480) (lf 4228309039) (lf 4228309039)) (node (lf 8389369947) (lf 141296371826696) (lf 8389369947) (lf 8389369947)) (node (lf 8523833439) (lf 1125984577425653786) (lf 8523833439) (lf 8523833439))) (node (node (lf 1368103) (lf 1116994973108994106) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 8043708252224643252268) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876131) (lf 882796790993436705) (lf 1876131) (lf 1876131)) (node (lf 3211559) (lf 1098969576328544294) (lf 3211559) (lf 3211559))) (node (node (lf 104465417232526) (lf 9371720687753653223440) (lf 104465417232526) (lf 104465417232526)) (node (lf 5436465227) (lf 7822320306140008218676) (lf 5436465227) (lf 5436465227)) (node (lf 7584161873) (lf 693629112761401352) (lf 7584161873) (lf 7584161873)) (node (lf 3539287) (lf 1098989367538286666) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1187857) (lf 927831143100301328) (lf 1187857) (lf 1187857)) (node (lf 16711622825) (lf 9372062967922403770396) (lf 16711622825) (lf 16711622825)) (node (lf 2023639) (lf 9150666036628746534988) (lf 2023639) (lf 2023639)) (node (lf 1153058410315055288) (lf 9002893891570336563214) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1286173) (lf 810742501865848876) (lf 1286173) (lf 1286173)) (node (lf 9371806279240076607646) (lf 8043699242826365239336) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16980353181) (lf 1157536164438687758) (lf 16980353181) (lf 16980353181)) (node (lf 2105599) (lf 9076707896060143026202) (lf 2105599) (lf 2105599))) (node (node (lf 57727112241161) (lf 963883580894396494) (lf 57727112241161) (lf 57727112241161)) (node (lf 7969930299079227113608) (lf 7379517380278345973806) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642313) (lf 141303082745906) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227955) (lf 9224471006431507546150) (lf 3227955) (lf 3227955))) (node (node (lf 11879702673) (lf 7527109330774125920272) (lf 11879702673) (lf 11879702673)) (node (lf 999913480378728590) (lf 9371846809433940754486) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 66528306159669) (lf 7231871349203642138632) (lf 66528306159669) (lf 66528306159669)) (lf 3309923)))) (node (node (node (node (lf 109962438246537) (lf 3457393) (lf 109962438246537) (lf 109962438246537)) (node (lf 33538661834789) (lf 8043483061248158040088) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948553) (lf 8043735281518988918842) (lf 16174948553) (lf 16174948553)) (node (lf 1135043461982617780) (lf 1125974681821446152) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 14228553880) (lf 783715955829489692) (lf 14228553880) (lf 14228553880)) (node (lf 137451571470490) (lf 8855364983772758523934) (lf 137451571470490) (lf 137451571470490)) (node (lf 14564368585) (lf 9298239996915272777818) (lf 14564368585) (lf 14564368585)) (node (lf 140204578660539) (lf 9224470993237368012814) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 14966579343) (lf 1080959579020197934) (lf 14966579343) (lf 14966579343)) (node (lf 1459212463857270853) (lf 9372080988917983051816) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14966972575) (lf 141297579786266) (lf 14966972575) (lf 14966972575)) (node (lf 3375377) (lf 909817289648783396) (lf 3375377) (lf 3375377))) (node (node (lf 19998916652) (lf 1144052854756982908) (lf 19998916652) (lf 19998916652)) (node (lf 1053962173263995018) (lf 9298077843139431333934) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1639378441399271468) (lf 1157554860163170378) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3227973) (lf 129749620686898) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13758734481) (lf 3539321) (lf 13758734481) (lf 13758734481)) (node (lf 65424633258023) (lf 9372080980121890029592) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564368581) (lf 9371864833728054919240) (lf 14564368581) (lf 14564368581)) (node (lf 140204444672215) (lf 7305649321597894688782) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1253513) (lf 819744752982736926) (lf 1253513) (lf 1253513)) (node (lf 16980091067) (lf 7822194198753371848744) (lf 16980091067) (lf 16980091067)) (node (lf 14967070923) (lf 639585916092006408) (lf 14967070923) (lf 14967070923)) (node (lf 114852675792889672121417788) (lf 747682207518474266) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 160531650773029) (lf 963870386754863158) (lf 160531650773029) (lf 160531650773029)) (node (lf 179225630408775) (lf 8043618180232095678508) (lf 179225630408775) (lf 179225630408775)) (node (lf 1810641) (lf 882795695575695396) (lf 1810641) (lf 1810641)) (node (lf 3408159) (lf 9002920925262728740900) (lf 3408159) (lf 3408159))) (node (node (lf 1433647) (lf 8855148803294062952464) (lf 1433647) (lf 1433647)) (node (lf 13758980293) (lf 9372026949020989390894) (lf 13758980293) (lf 13758980293)) (node (lf 8523751471) (lf 6124958618387998687240) (lf 8523751471) (lf 8523751471)) (node (lf 3244363) (lf 9076861041537218084932) (lf 3244363) (lf 3244363)))) (node (node (node (lf 96217938927759) (lf 3441023) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639541) (lf 8043681221830785957916) (lf 8120639541) (lf 8120639541)) (node (lf 1540295950055702615) (lf 8855365009061525962828) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 66528440295513) (lf 882783596854001678) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 120407194837147) (lf 837761900606865448) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341871) (lf 7822239234749645635624) (lf 8523341871) (lf 8523341871)) (node (lf 6241820701) (lf 1157562552315494408) (lf 6241820701) (lf 6241820701)) (node (lf 115457138711704186634616894) (lf 8707745992987516633114) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 161631833489447) (lf 927851485340483656) (lf 161631833489447) (lf 161631833489447)) (node (lf 57729259970569) (lf 9371900847131911159852) (lf 57729259970569) (lf 57729259970569)) (node (lf 128658297356450) (lf 91270270484518) (lf 128658297356450) (lf 128658297356450)) (node (lf 3424553) (lf 882796793409601574) (lf 3424553) (lf 3424553))) (node (node (lf 3288719405) (lf 7527055287578597376016) (lf 3288719405) (lf 3288719405)) (node (lf 5302214671) (lf 7822338320538517733428) (lf 5302214671) (lf 5302214671)) (node (lf 132507057660081) (lf 693629116385280008) (lf 132507057660081) (lf 132507057660081)) (node (lf 3318163) (lf 9224471026222716846154) (lf 3318163) (lf 3318163)))) (node (node (node (lf 82209907429036952849072136) (lf 1080953530431176720) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124083) (lf 8043555122140730982430) (lf 4094124083) (lf 4094124083)) (node (lf 16577650887) (lf 9372062994310682837068) (lf 16577650887) (lf 16577650887)) (node (lf 69827377979483) (lf 891790798524825614) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1286299) (lf 927836092177694764) (lf 1286299) (lf 1286299)) (node (lf 1564849) (lf 7822347321140702724136) (lf 1564849) (lf 1564849)) (node (lf 8523604059) (lf 1098956383061966862) (lf 8523604059) (lf 8523604059)) (node (lf 3187075) (lf 1107970178648178714) (lf 3187075) (lf 3187075))) (node (node (lf 89464347826477860678582280) (lf 1135020366734786638) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 972891882211803272) (lf 7896026214343152943150) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1621361844068098120) (lf 891820487016497220) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3424565) (lf 107759119401010) (lf 3424565) (lf 3424565))) (node (node (lf 16174686381) (lf 9371783738148436525072) (lf 16174686381) (lf 16174686381)) (node (lf 5436465229) (lf 9371909859828724056118) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867061) (lf 9076545756577952743432) (lf 68727597867061) (lf 68727597867061)) (lf 3228009))))) (node (node (node (node (node (lf 22541666230281) (lf 3309933) (lf 22541666230281) (lf 22541666230281)) (node (lf 3691421747) (lf 9298077826646756917264) (lf 3691421747) (lf 3691421747)) (node (lf 5436448785) (lf 7600959380553625829434) (lf 5436448785) (lf 5436448785)) (node (lf 13724918087124272185396) (lf 1098953083654127624) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 114908697059465) (lf 783715955561054232) (lf 114908697059465) (lf 114908697059465)) (node (lf 3959840795) (lf 8043600158137004769310) (lf 3959840795) (lf 3959840795)) (node (lf 5973401625) (lf 9298276019115222040654) (lf 5973401625) (lf 5973401625)) (node (lf 69827243696219) (lf 909805197034340366) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 34636696870927) (lf 1116987276527599660) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548449) (lf 8043735271623384268840) (lf 1548449) (lf 1548449)) (node (lf 8523604047) (lf 747686059164614682) (lf 8523604047) (lf 8523604047)) (node (lf 3416479) (lf 9076897047244492931098) (lf 3416479) (lf 3416479))) (node (node (lf 97318121808009) (lf 1080981569252753494) (lf 97318121808009) (lf 97318121808009)) (node (lf 181425459003467) (lf 7600896323561772761134) (lf 181425459003467) (lf 181425459003467)) (node (lf 15906726091) (lf 1157554859760517188) (lf 15906726091) (lf 15906726091)) (node (lf 3391803) (lf 909835981346619442) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10403045515) (lf 3309941) (lf 10403045515) (lf 10403045515)) (node (lf 11363716799950966136868) (lf 7600842268271616311320) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14631485652) (lf 9298140900131284402234) (lf 14631485652) (lf 14631485652)) (node (lf 69827109511283) (lf 7231817309306648477710) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 14429905055) (lf 954852741669879836) (lf 14429905055) (lf 14429905055)) (node (lf 4094124061) (lf 8855419026968287068190) (lf 4094124061) (lf 4094124061)) (node (lf 16711884953) (lf 9298276037806919712880) (lf 16711884953) (lf 16711884953)) (node (lf 1144052309766652090) (lf 7305649328194964455450) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 270361) (lf 837768497676632116) (lf 270361) (lf 270361)) (node (lf 125907840344261) (lf 8855220876281263800364) (lf 125907840344261) (lf 125907840344261)) (node (lf 761945) (lf 1107974029354909722) (lf 761945) (lf 761945)) (node (lf 3522833) (lf 7305793448880598712356) (lf 3522833) (lf 3522833))) (node (node (lf 7315234853) (lf 7526974222785304559632) (lf 7315234853) (lf 7315234853)) (node (lf 51132458688581) (lf 9298086850338686091310) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104396091565) (lf 141303619682408) (lf 139104396091565) (lf 139104396091565)) (node (lf 3211591) (lf 1108015258624950322) (lf 3211591) (lf 3211591)))) (node (node (node (lf 112161730035850) (lf 3342715) (lf 112161730035850) (lf 112161730035850)) (node (lf 12819292327) (lf 9371702679952213475356) (lf 12819292327) (lf 12819292327)) (node (lf 1810645) (lf 9371900862525073948744) (lf 1810645) (lf 1810645)) (node (lf 140204310323415) (lf 9076536752677232869390) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 32437673631771) (lf 954852741804097566) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091053) (lf 7600842277067709333544) (lf 16980091053) (lf 16980091053)) (node (lf 14698504347) (lf 1157515273314795528) (lf 14698504347) (lf 14698504347)) (node (lf 139104664527069) (lf 882790193923768346) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 125906229469349) (lf 900822190994817082) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023060679) (lf 9371846803936382615596) (lf 127008023060679) (lf 127008023060679)) (node (lf 1777825) (lf 1157554857613033508) (lf 1777825) (lf 1777825)) (node (lf 3178789) (lf 1107975676206317604) (lf 3178789) (lf 3178789))) (node (node (lf 385039) (lf 7822176171160722800656) (lf 385039) (lf 385039)) (node (lf 15906513101) (lf 7527091336166825705524) (lf 15906513101) (lf 15906513101)) (node (lf 201218144714798) (lf 639585920856735752) (lf 201218144714798) (lf 201218144714798)) (node (lf 3440973) (lf 8707773038774536716358) (lf 3440973) (lf 3440973)))) (node (node (node (lf 113811198697611) (lf 756694357259911184) (lf 113811198697611) (lf 113811198697611)) (node (lf 12416639145) (lf 9298122869240100470812) (lf 12416639145) (lf 12416639145)) (node (lf 14564384967) (lf 9371900864724097204300) (lf 14564384967) (lf 14564384967)) (node (lf 113643749955258445145505848) (lf 1098956382189010958) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 120409073901723) (lf 963862690173468712) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325179) (lf 7527172394363048755240) (lf 17114325179) (lf 17114325179)) (node (lf 14832853197) (lf 1157515273717448718) (lf 14832853197) (lf 14832853197)) (node (lf 1153061709118423230) (lf 891797395594592282) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1035923583082487970) (lf 1144024267454660680) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 114912455614661) (lf 9372026947921477763116) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547813) (lf 1157562554328760358) (lf 16443547813) (lf 16443547813)) (node (lf 3244331) (lf 9076689888258703278118) (lf 3244331) (lf 3244331))) (node (node (lf 3288702993) (lf 7527082309176361648144) (lf 3288702993) (lf 3288702993)) (node (lf 114912858267791) (lf 8855419039062914973748) (lf 114912858267791) (lf 114912858267791)) (node (lf 8255348851) (lf 7231862342004387381256) (lf 8255348851) (lf 8255348851)) (lf 3490145)))) (node (node (node (node (lf 1188989886728962057) (lf 3244399) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 7717953587) (lf 9298122862643030704144) (lf 7717953587) (lf 7717953587)) (node (lf 14027448525) (lf 9371846811632964010042) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028021) (lf 882780300735184904) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 417819) (lf 927831143637172248) (lf 417819) (lf 417819)) (node (lf 94905178124558541550665754) (lf 9297996769550045495326) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901705) (lf 9371909876321398472788) (lf 8120901705) (lf 8120901705)) (node (lf 13946306041455445950522) (lf 9224281842053018107918) (lf 13946306041455445950522) (lf 13946306041455445950522))) (node (node (lf 86441664369572614550798350) (lf 837765199141748782) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105529) (lf 9298140890235679752232) (lf 2105529) (lf 2105529)) (node (lf 14967070927) (lf 882794047985975322) (lf 14967070927) (lf 14967070927)) (node (lf 3547567) (lf 7231871364596804927524) (lf 3547567) (lf 3547567))) (node (node (lf 792726454291169416) (lf 1080983768276009050) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 113813212455051) (lf 9371783754641110941742) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727060930637) (lf 1157536168196784198) (lf 68727060930637) (lf 68727060930637)) (node (lf 3440961) (lf 1107994367903711282) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11611021451) (lf 3309943) (lf 11611021451) (lf 11611021451)) (node (lf 134702859460773) (lf 9371864807339775852568) (lf 134702859460773) (lf 134702859460773)) (node (lf 1786070) (lf 9372026955618059157562) (lf 1786070) (lf 1786070)) (node (lf 69826975260759) (lf 8707556835206096961550) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14362787992) (lf 1116982328255512604) (lf 14362787992) (lf 14362787992)) (node (lf 8389107765) (lf 9150666011339979096094) (lf 8389107765) (lf 8389107765)) (node (lf 67626072629275) (lf 88521021857818) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727732084797) (lf 9002749782979330211866) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1319065) (lf 1080962877555081268) (lf 1319065) (lf 1319065)) (node (lf 125358017413317) (lf 8855247897879028072492) (lf 125358017413317) (lf 125358017413317)) (node (lf 106390194915959185433296928) (lf 1157562553523453978) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490073) (lf 9076680879959936892964) (lf 3490073) (lf 3490073))) (node (node (lf 130304007577765) (lf 8043483056850111528976) (lf 130304007577765) (lf 130304007577765)) (node (lf 59929625468997) (lf 9150548926545760272430) (lf 59929625468997) (lf 59929625468997)) (node (lf 9298240007368016167116) (lf 1157560360003092588) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3342663) (lf 1126035154961088562) (lf 3342663) (lf 3342663)))) (node (node (node (lf 43432789811215) (lf 3441021) (lf 43432789811215) (lf 43432789811215)) (node (lf 1515577) (lf 9371729701549977747484) (lf 1515577) (lf 1515577)) (node (lf 16443449557) (lf 9371927884122838220872) (lf 16443449557) (lf 16443449557)) (node (lf 1144050661371592886) (lf 7305658328797149446158) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 50031738724379) (lf 1116982328389730334) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341807) (lf 9150368779262130241576) (lf 4228341807) (lf 4228341807)) (node (lf 1810525) (lf 1157532865501102088) (lf 1810525) (lf 1810525)) (node (lf 9445872510601273245884) (lf 1062934181702942746) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1026915284316102818) (lf 963872585778118714) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 126458200178887) (lf 8855355984270085161004) (lf 126458200178887) (lf 126458200178887)) (node (lf 2900082) (lf 1157560355171254308) (lf 2900082) (lf 2900082)) (node (lf 3309861) (lf 909818389160411174) (lf 3309861) (lf 3309861))) (node (node (lf 855780697969049742) (lf 7379472327789397770256) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8707854109071898132676) (lf 8043618184630142189620) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584194665) (lf 9224011622776840503304) (lf 7584194665) (lf 7584194665)) (node (lf 3490133) (lf 9003074066341757288518) (lf 3490133) (lf 3490133)))) (node (node (node (lf 927837190414786698) (lf 837759150552727568) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12416622745) (lf 9371927859933582409756) (lf 12416622745) (lf 12416622745)) (node (lf 1827031) (lf 9150566957436944203852) (lf 1827031) (lf 1827031)) (node (lf 1153058410315284696) (lf 7453367389375915655182) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 981886983952629915) (lf 1134999476013858856) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819226783) (lf 9371846801737359360040) (lf 12819226783) (lf 12819226783)) (node (lf 16980353237) (lf 882783600947789838) (lf 16980353237) (lf 16980353237)) (node (lf 1056893) (lf 9224263834251578359834) (lf 1056893) (lf 1056893))) (node (node (lf 26940786663461) (lf 1117004868713644108) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455598217) (lf 7527082325669036064814) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 141300532297778) (lf 16577781927) (lf 16577781927)) (node (lf 3457325) (lf 1098969576328986662) (lf 3457325) (lf 3457325))) (node (node (lf 7583703057) (lf 7527091316375616405520) (lf 7583703057) (lf 7583703057)) (node (lf 999913480378728646) (lf 9372062981116543303732) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 8255332403) (lf 9076536749378697986056) (lf 8255332403) (lf 8255332403)) (lf 3195235)))) (node (node (node (node (lf 110512261243017) (lf 3375473) (lf 110512261243017) (lf 110512261243017)) (node (lf 7718002739) (lf 9298275985030361579536) (lf 7718002739) (lf 7718002739)) (node (lf 14027432137) (lf 8043708259921224646714) (lf 14027432137) (lf 14027432137)) (node (lf 134705544077493) (lf 1062924286098735112) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14295670941) (lf 1134996726496591896) (lf 14295670941) (lf 14295670941)) (node (lf 137451705696443) (lf 8043699237328807100446) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564384969) (lf 9372026971011221946454) (lf 14564384969) (lf 14564384969)) (node (lf 140204713140411) (lf 1125977980356329486) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 14966579355) (lf 954858789453594670) (lf 14966579355) (lf 14966579355)) (node (lf 9445588753034933305504) (lf 9372026945722454507560) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587351) (lf 909815645750247450) (lf 17114587351) (lf 17114587351)) (node (lf 3244303) (lf 9224119724561060380708) (lf 3244303) (lf 3244303))) (node (node (lf 3959808045) (lf 1144046257687216240) (lf 3959808045) (lf 3959808045)) (node (lf 129206509461643) (lf 9298059828740921819182) (lf 129206509461643) (lf 129206509461643)) (node (lf 1639378441600868428) (lf 1157560357452955718) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3547567) (lf 1098989367538040882) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13758734475) (lf 3449251) (lf 13758734475) (lf 13758734475)) (node (lf 1499191) (lf 8855419023669752184856) (lf 1499191) (lf 1499191)) (node (lf 1531287651155116117) (lf 8855355999663247949896) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 13798705064518622036022) (lf 6125057700878335901710) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 1261056277933719577) (lf 774708756708950046) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12685107381) (lf 9372080983420424912926) (lf 12685107381) (lf 12685107381)) (node (lf 14832853195) (lf 141303082745889) (lf 14832853195) (lf 14832853195)) (node (lf 114852675792889672658419804) (lf 7231871359099246788634) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1351717) (lf 837769597188259894) (lf 1351717) (lf 1351717)) (node (lf 47834058006599) (lf 7822239236948668891180) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105567) (lf 1157516374705487908) (lf 2105567) (lf 2105567)) (node (lf 3473693) (lf 9076689887159191650340) (lf 3473693) (lf 3473693))) (node (node (lf 15906218149) (lf 9371648630159615164432) (lf 15906218149) (lf 15906218149)) (node (lf 130306155323595) (lf 9371927869829187059758) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298226494919463764140) (lf 1157562559697469558) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3539273) (lf 9002920942854914785348) (lf 3539273) (lf 3539273)))) (node (node (node (lf 1216014783430656015) (lf 3359103) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 8120639543) (lf 9297996768450533867548) (lf 8120639543) (lf 8120639543)) (node (lf 65426915254343) (lf 9298276015816687157320) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528440393833) (lf 9002758783581515202574) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 6107389979) (lf 783718705078321192) (lf 6107389979) (lf 6107389979)) (node (lf 4228309023) (lf 7822230227550390878248) (lf 4228309023) (lf 4228309023)) (node (lf 6241869853) (lf 1157554855733985288) (lf 6241869853) (lf 6241869853)) (node (lf 8523833407) (lf 7305793443383040573466) (lf 8523833407) (lf 8523833407))) (node (node (lf 30239724216359) (lf 1135009371618508858) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 8855364991469339918380) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925351) (lf 882796795087323174) (lf 1925351) (lf 1925351)) (node (lf 3227943) (lf 1107976775717503014) (lf 3227943) (lf 3227943))) (node (node (lf 855780697969049742) (lf 6641611572038928285712) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5302214727) (lf 7896107282434980642868) (lf 5302214727) (lf 5302214727)) (node (lf 7584161841) (lf 7231817306008113594376) (lf 7584161841) (lf 7584161841)) (node (lf 3359067) (lf 1107996566927245386) (lf 3359067) (lf 3359067)))) (node (node (node (lf 44531361898505) (lf 954852740864573456) (lf 44531361898505) (lf 44531361898505)) (node (lf 16711622809) (lf 9372080982320913285148) (lf 16711622809) (lf 16711622809)) (node (lf 135804653068487) (lf 9298239989218691383372) (lf 135804653068487) (lf 135804653068487)) (node (lf 1153058410180837560) (lf 9076680867865308987406) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10478164998020239958042) (lf 819749701120606252) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 96718788214909369626001440) (lf 8855355982071061905448) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1826911) (lf 141296774479886) (lf 1826911) (lf 1826911)) (node (lf 2105597) (lf 9224281848650087874586) (lf 2105597) (lf 2105597))) (node (node (lf 57727649128485) (lf 981897979403911246) (lf 57727649128485) (lf 57727649128485)) (node (lf 936859236700815496) (lf 7527091332868290822190) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 66528037642281) (lf 141303619682354) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277107) (lf 9224480013630762303526) (lf 3277107) (lf 3277107))) (node (node (lf 16174686383) (lf 7600896307069098344464) (lf 16174686383) (lf 16174686383)) (node (lf 999913480378695822) (lf 9371864823832450269238) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 68727329415253) (lf 7305658325498614562824) (lf 68727329415253) (lf 68727329415253)) (lf 3342691)))) (node (node (node (node (lf 109962438312073) (lf 3482023) (lf 109962438312073) (lf 109962438312073)) (node (lf 64324987412517) (lf 7895918115857467949080) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027399313) (lf 8855392020763685584954) (lf 14027399313) (lf 14027399313)) (node (lf 1117027413064843444) (lf 9224470989938833129480) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 14228553884) (lf 810737553593761820) (lf 14228553884) (lf 14228553884)) (node (lf 137451705688218) (lf 9371873817837565493278) (lf 137451705688218) (lf 137451705688218)) (node (lf 16711885013) (lf 9372026973210245202010) (lf 16711885013) (lf 16711885013)) (node (lf 1144052860663447770) (lf 9224480000436622770190) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 8191210140627843104910) (lf 1116988376039227438) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 178125984563269) (lf 7379481350381815316524) (lf 178125984563269) (lf 178125984563269)) (node (lf 17114587295) (lf 1062938033081122842) (lf 17114587295) (lf 17114587295)) (node (lf 3408145) (lf 90166933209124) (lf 3408145) (lf 3408145))) (node (node (lf 19998916654) (lf 5756068777307456864272) (lf 19998916654) (lf 19998916654)) (node (lf 1053962173398212746) (lf 9371864819434403758126) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 139104396091627) (lf 1157559258209747018) (lf 139104396091627) (lf 139104396091627)) (node (lf 3260741) (lf 134148204068914) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13758734493) (lf 3187075) (lf 13758734493) (lf 13758734493)) (node (lf 93696104730989123407855654) (lf 6346391615862070296604) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443449557) (lf 8855365006862502707272) (lf 16443449557) (lf 16443449557)) (node (lf 140204444672183) (lf 7453223274187839537166) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1515673) (lf 837759151492251678) (lf 1515673) (lf 1515673)) (node (lf 12685058221) (lf 8855211866882985787432) (lf 12685058221) (lf 12685058221)) (node (lf 16846151899) (lf 639585922534457352) (lf 16846151899) (lf 16846151899)) (node (lf 114852675792886373586534460) (lf 8707610884998695272474) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 160532187643941) (lf 981884785264377910) (lf 160532187643941) (lf 160532187643941)) (node (lf 179226167279687) (lf 7527172396562072010796) (lf 179226167279687) (lf 179226167279687)) (node (lf 2105565) (lf 1157532867380150308) (lf 2105565) (lf 2105565)) (node (lf 3440927) (lf 9076707901557701165092) (lf 3440927) (lf 3440927))) (node (node (lf 401455) (lf 6420223621556246741008) (lf 401455) (lf 401455)) (node (lf 130306960629963) (lf 9298276001523035996206) (lf 130306960629963) (lf 130306960629963)) (node (lf 7583948847) (lf 639585917232857096) (lf 7583948847) (lf 7583948847)) (node (lf 3293515) (lf 9224434994127162933316) (lf 3293515) (lf 3293515)))) (node (node (node (lf 113810124972175) (lf 3506559) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825541145) (lf 9371846795140289593372) (lf 3825541145) (lf 3825541145)) (node (lf 12618104422856315822150) (lf 9150512914241415659596) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 66528440295481) (lf 891790796242960398) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 120407060603019) (lf 900812295390167080) (lf 120407060603019) (lf 120407060603019)) (node (lf 8523341855) (lf 9371765736944066543656) (lf 8523341855) (lf 8523341855)) (node (lf 8389369933) (lf 725164211931660302) (lf 8389369933) (lf 8389369933)) (node (lf 140204578889951) (lf 9002893898167406329882) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 161631833538599) (lf 963880282359513160) (lf 161631833538599) (lf 161631833538599)) (node (lf 99135754527527676485877828) (lf 9298122878036193493036) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443613413) (lf 141298385092646) (lf 16443613413) (lf 16443613413)) (node (lf 3457321) (lf 8707745999584586399782) (lf 3457321) (lf 3457321))) (node (node (lf 3288719401) (lf 7600842263873569800208) (lf 3288719401) (lf 3288719401)) (node (lf 5302181903) (lf 8855355988668131672116) (lf 5302181903) (lf 5302181903)) (node (lf 140753663525072) (lf 9002704737087451774984) (lf 140753663525072) (lf 140753663525072)) (node (lf 3375457) (lf 9224480033421971603530) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10035389090458612408328) (lf 1116982327450206224) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 8254890043) (lf 7600842271570151194654) (lf 8254890043) (lf 8254890043)) (node (lf 1777753) (lf 9372081008709192351820) (lf 1777753) (lf 1777753)) (node (lf 69827377979451) (lf 8707754993589701623822) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 12684861595) (lf 954857689941966892) (lf 12684861595) (lf 12684861595)) (node (lf 1564833) (lf 8855364989270316662824) (lf 1564833) (lf 1564833)) (node (lf 6376087583) (lf 1157559254183215118) (lf 6376087583) (lf 6376087583)) (node (lf 3219847) (lf 1125984577426096154) (lf 3219847) (lf 3219847))) (node (node (lf 89464347826477860678565896) (lf 1144027565989544014) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1663051) (lf 8855256906177794457646) (lf 1663051) (lf 1663051)) (node (lf 1621361844068098088) (lf 1157533969039278148) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3506485) (lf 1062957271447273522) (lf 3506485) (lf 3506485))) (node (node (lf 11879653521) (lf 7527172381168909221904) (lf 11879653521) (lf 11879653521)) (node (lf 5436465225) (lf 9372026953419035902006) (lf 5436465225) (lf 5436465225)) (node (lf 66528305913909) (lf 882780298319118344) (lf 66528305913909) (lf 66528305913909)) (lf 3309929))))))
set_option maxRecDepth 524288 in
private def p33164 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ec5fa89f3002628a21a3c6eb0dee1bd460186f9180243f483b8adf04c242ec8838bfb0df62ffc0f68b830b5e16344a285490a8a14ac242848f0bb62ff45fa881b064a1c242ae875d068e05fc0028374a2171bd437d8bff03da1bdc5c185af0b6243f42c686eb106a1c2440d85db081a442601e89f2a17717ec24584db0cd210dc85d8832a20f1bec37b8b830b5e0e842d881a121fa1bd437c8c0118062fec226844b1b4e36142fe83230f4641840a05077a09241da882d07b02b9440e3a791018fba1e8283bc6f50df61bdc5c185b1061e440c88047519a8a361409d875120ee0c8a881c6f50df2300437b90fd180617f46d35101a15a2f3287ecb830dea1be460086fb17fe251437b85490a8a15dc2ba8adf17ea44042af85b10b5e186487e832506e5440637a86fb17fe1be4600857517ea15dc56f8b83128a15242a28313061e4404881819306f615c42ae51038dea1be460086f70df62ffc2bb8adf061e2e0c88085b1215a15d45fa80170dea251404c80330005440637a86fb17fe1be4600857517ea15dc56f85490a8a0c3c18485610ac60df411a8005002a005c5e689f31452097409481ef081a124c87fc0bb0e561c24390807ea1fb1be437b8313061e157430d85710286063287dc4530c312e0e2c386f5128a404c5c150f9819e1a1469750f789c603ea87acdb5051235da879c31f0f33153c3cc883f0fd943c62fe823517992e0e37a86fb17fe152429b8313060207541fa8b830b7e2fe2877c1d502d543b60e18d60a1d70f5c6cc4c6f8df61be4637858f193543a601380f2a1cf0a5c079506d8dee1bd434f84c90dfd1d6e3ad906d067d43960138002a1c71bd428d854c89f3135c27c90c1a18203ea870c53707ed437e1808537023d43760118044a17b14bc85e843aa1b714bc36e88570fbd434e09684eb21a543663bd8226a1af04b415d82e1062d3f9e18582fb1fcd43560118002a1a7143c2a645e38df6178a868c4e509ce0cca867c78d05ed3fd62a78ff5033543362e785c6a197050c0ca50c9826604d40c5458b8b161572863c0230081431638787eaa1871c2441a50c18a5e1ccc42687e095832b7c16e8ac0a17f21343b650bd8fc242ee42687ca8fcf1c343f3852ea17314cc1f8485790b2215a69fc4a30ce934ee69f8d3b062d42de245843aa16b16142db50b388a608d284bd0970edd35466a88d53062d42c607d82270e6a42be41b877ca15b050c855c2bf046942a62b18569079d429e192837ca14b16142ae50a3850e3d2a850c2e10529427e09982290306054238ac71510821eea422c7dd10891d562a7875502b5427602c87170f51426e15a9094a13301643ab871790561c5a3c2c8590f09425e40f8736a12b1bbc27182f701f61e34849c84d0e654246225842ca11f213440c508d9056210a845c52f0fae21643ef47d190b21f42844c763100720fc4015041a0820e1a843c7630dfa200c2ce50858dfa200c2cb50838466054a840c6fb0dee1bd464585bd1909419637b8b291739401e832833c8f5b1f743d647018e02401a83fc1c1033d41f60ad813f20f7413c3a95079817a026a382c7050ed541de38287a2a0eb0e24820819ea0e740d419e50718e0a1d6a837c75b068241b638287aea0d7210438a506988e602c2833c3d9208541963d687dd0eb1418e1a88355065e362a821d0430a9d1ef641587bca0c31c143a8505f852a1a8282ec14120b7413c3b150598386066a82bc54f0eab1d5442087eea0ab05cc09f50538392057a37fc6ff0dee1bd480dd01b0d4141461eb8d96a0470d5419e4b318df21bd48114b2f843e2cb4597858f1661413e41f8746a09b40f41c3504b9fe61ef2824c6f90dee113430c477790221dda823c02100dd41163188bc0a0871fd4810d03f07112ca637d86f720422ca2806c7f1201941063b4903f8fba1efa81ec7bf0a9e1c0c3fa503b838640647f6501f8dfa1e641904b1b8df61be437a8b1b162616f456746ff8dee1bd42c2858920361a8c80f84a90aae1bfc690903b07121efc38187691fda0a1c6ba503b87a20f5c6c9876788e60d3a37fd01f09520554180831303a21bfc3f887010ece1ef41c381c32042066a81cc3d7071240de1a09035a0121eea819c387064640c63dc902f907e1e6237fd01f02aa0c0418981d10dfd40a637c86f5204b11c432550178042020403746ff8a7e12a42ad85570aa61be437b86f50a92070c81286ff0eaa1e9c40690290c9a40ac8178d15202e186422483cf1afe0ea46b78287170940be1eb815f0b96171c1a085cf0c6236a2816c16d02b540ae2a4853708e60d3c05883f500ca000a814c1c3204a1bfc3aa9027846e057a812c7650f76066c1c390218df61bdc2c985951775407e2ab86f90dea34640e19021203e408e23a864aa03f407c6d050218fe21c043b3819f050e35c280fc54f203b17b46b84b299652163c593501b86020c2414a50198eca1bfc3aa815aa02f36548068d96a02b156c809c021000540461d48322a01f069c0a0500d8bca153a805c7ef201321043d350078ece0672802c54f1fea067a801c82b0ecd40063808fff8fe2153a7fecd9507ae367a7fdc473085d3fe67f68ff78a9e3fd63b38ff390561fc27f8c7651fdf21043aa4fed8386067a7f5c1c302bd3fa61eb83889fcf04d40e74fe586260c3c0b0818c9fc715242a2834306e5) (ReplayFast.packedGroup 6 0x4dc37a86f718fe1bec63c8227000a0054504812903de103403f871f0e0e1db43bd8be102862d4c2c882b303591dee37a8227002e28bc00a8a090df231f437b8c7f0bfa3052113c6f50df231f437b8c7f044e17f42fd8be118ce050c04b8549062a0c4c024804700420232113c1370df21bd463e86f718fe152418a8313044e282404680210ef6298c02384e3056a050c5f0825d024a42c23bdc81b0dea25cc37b8c7f0df631e401c8c02844f206c37a86f718fe1bec63c822702862d4c2c882331b59089e37d86f518f210340f78129026e1be463e86f718fe1bac5f082af04ba305451782270ef61df438387090e3e1e3439a807b05ee2a6487b8a629533012c37c86f70dea0c5407e809321be187454c81071a49305637c86f518fa124c12e86f718fe0abc0948137044e1dec383910698072d4c2c88dad1803159c8414bff9ac2093411e810897fb153c825838495bf2bec2bb8da695130c7c881813c90371bdc37d86f518f2152429b83130602206c2af85af0b0e40540ea83f5173e16fc631481b8dee1bec2da881b000a20d437a89730df231f463f8c79062a369c65c85750aee30f457d8015002e000c5048a2f0046008401981ef04c6437c6928cff14c6426c0838a98906b1be437a8c7d0dee31fc2fe85fb17c2319c04b809514c628bc09284e3056a03ec249826301762076399884d0e51206e37c86f518fa1bdc63f881b0bfa2a245f0481b8dee1bec2da81b70df21bd463e8c7906260c3c0ca8afb0aee369c2af85af0b0a161c30d8dab1036008c2dc481b8dee1bec2da858d0df21bd463e8c7f18f21bac13081ed0aee206c01c8a6309c60ad45fe86bf0a5621442ed870b1039206e37c86f518fa1bec63c857703da09842c686eb1412010c20685db10361c2441a86690916025c6334a898dee1bec2da86f512e61be463e8c7f0bf6319c04b809514c628bc09284e3056a03ec24982630e661c1c39480bb15122bec0038a09005e000a544c6f7061e1bec2da81b7062606522dcc6790dea1bdc63f853f0a6e0c24180829b099a30543428c728b6b16e42a985b494a7000c5148143005e0072514c31310730c240dd47b399a2333c1aa8cd48ea319a41b2862390720d1e40f87b282131bd437d8bff0c462fd420486f9180215d437b8c03068e2ce42c886eb03d2176c40d87090e5604245148263024e123c05b43478dea1bec5ff86f91802188c5fa8575068e1bdc60190fd0dea1be460081091452098c093862317ea123c37d8bff0ea200f44f981ef223243c23b0c70f0ec11d4637a81091452188c5fa80092211042654486f50df230043a88adf012a024c5e68a5304ba042256fca890dea1be460086f715be300a3a8c75115121bd437d8bff0df230041a386f718062ce42c88dad15bf17f404a8bcc82131bd437d8bff0df230043118bf50aea123c37b8c030dd62ff4084858f13e600f45fb47518be22a2421886f50df62ffc37c8c010c462fd42ba848f068e1bdc6018da50b22163c59c8bf7221600f401f89f314a60424130825d15be2f340a18750a217114c544c6f50df62ffc37c8c010c462fd42ba86f718062fec2fd8a8917f30cc42b28da695131bd45fd853f0a920d1c37a86f718061bec5ff862317ea2a245fb83cf004a4452544c58f0636361a3e5c5650665188e2a4910b000a15141bd911b0dea1bec5ff86f71806188c5fb858f221600141a38549062a0c4c011802121be023467c8a8913e6013c5fc83430161188e1a386f5128a152429f91230dea1bec5ff86f91802188c56f857704c20d1c37b8c03128a1bac2a4853f17f617ec24584db0cd220cc38387cb08760c648904623a21600141a386f90dee15242a28313061e44348928dad06fa065419283270466188a892c3470dea1be460086f7180625142a4853f0bf62fec891c325224144361a386f5128a152429f910d22430f3c88fc0250005446e37a9115928a000a084c6f70dea300c15a84e30df62ffc20681ef02521be460086eb062a19a441988350e0e1c2439987210fc603e403d852f0186042402590df1511443637b86f518060c945fd86f9180217ec19386fb17fe442c002859116720c4c18781950286188c2e78da6a2170d1c37a86f918021bec5ff86f7180615242a28313061e44542bb8adf2216335c1be81950b22163c2b48b3917ee050c1928bcd0c4617f466c510b8dea1bec5ff86f9180244542bb8adf002a27cc00b8a29221a442c88d511d8056000a88dc6f50df62ffc20686f91802124c87fc12721fd446639087090e5602e288bc0350005445637a86fb17fe1bdc60191150b22163c59c8bf7007a00fc4f98a53025207bc27182b521e21c7c383873301f543c601e89f3025243c288ac3471b49444e19f91118642443e81787a4a21b09841318adf002e28a2885c1ed03de2b7c00a89f2a1fb2fdc2c78da4a1e3103403f43478dea1be460086f718060c3c18490fd068e158c2af90f11b4d441e39480b6a17707bc20685daa0ef0abc35f4bfd856a138c33486bf170720cc3aec84d109514b67fb819c868f1bd437c8c0120ee2b7c13086fb0dee2e0c2d785b121fa300c37590bb17f6441c88583470cd217f45e6852d19aa00f44f98007012a28a2296c6f50df62ffc0f686f91802098487e858d0dd600140bf875d0ebe1c24385881b0e5a176c2968409081a)) (q (ReplayFast.packedGroup 6 0x1bec37b86f5062a0c4c1808021004620d40e790df177a2acc0268a15006200bc11385b514121f3c6b048358dee1bd437d8cab0a7e14dc18483010042008c0128ceb0dfe0a6c2668d03185e1a1464f47cf8df61bd41898301009607040e78bbc8e771cac41b87208e1b049c41d870d10691c4638687ce81f31bec37a89970dee32ac37c8ca90dd6152429f8315000600840118025156a437c5398ab3024a138c15a87b30e6a1ce4384870d0f9a214c38880f918aa1afc08487cb0b1a02941e78c970632114c242843b19251c4637b86f50df632ac37c8ca90bf617f4649809517d903e637b86f50df632ac15a84e3024a1bac29f853705ae305407c87310e721c44386873b10a6043435d84ff0cf2133464f4c158dea1bec184830118291e0642c878098ab1bd437d831521be2acc18483011a4a30560638295185d2ad637b86f50df632ac37c8ca9006a00cc11385b50f962d9c0498595192617ec6d64a5f8b2a36b2399c7330f6528b63f4872e8bb7078c2ed45b98386357a09dc1c31ab100fe2a2854920ee0dd409d803f0df61be437a8315062618044b38c5518b2311c60a8da70bfa2f6c04a8a2d14be2bbc2dc8a032026023252fd0770c0215142a483750dea1be462c813b182a369c2fe8bdb0df61bdc189830f032a2ad42b18a5f0b61305683b85450dea15241ba86010df2316437d86f706260c3c60a81950ac6297c0db85b09ffb00a40014a5f8dea00fc2a2854920ee0dd462386f918b204ec29b858707de311452f8bdb0bfa3ff252fc1370dea1bec62a80970286297c5a3812509c60ad40f481ad212e1eca83bc5490a8a15841bd8d1588960cc2601c579180533160998002953336441eb8d9a945f092c32647b3856a03ea3d0c44b08aa10aa381c5fd20ed04ee37c86f70abe43ec09d8601945e1ecc6bf835b1b0904ee01f86f50a8a15241ba844d188d00fe300848b0bf62a6409d83a108621bec37b86f50a921514184830106e631cc6d38d891b2a30541aa89670e0635342b1803f028616c42c2829721ea303a01fc09f007e054a381c16d09b61bac18f87a10e061d3c858813c98e71be437b855f0c31305637d86f5182a15d46394c158df61bd460a8c54956b0c4c18790ca8b7315dc2dc4a638a5e043c51dc7470fbd2866218809a8c03180437c86f513362a6409d84db062a28ec53a82b50006286455a80370062431c01090de9433298c00286f50df21bec6548037006203ec5b48a190e6e07a4206807f0e471c2c3914a638dea1be437d8ca90dd615242a2853706ea3164244840914c6008486083f10a123222531c6f90dea15142a4837518b200ac5318d111a2a0d5c6624bef8e1e1f6a531c0c30df21bd418a83910052328c86f80c9156928ee37c86f51336445a300c6f90dea04940938a751476298c0488cb90c022fba54cc3cb0275205e40b874790b21cea2fbc0e5000504ee21890b321b21bdc37d85b50f96089c37a85490a8a14dc87885550ac60dcc09d85fb1b2a362418d8003004a00846cf8cff07e20f64622413b8a9215141b981a10df21bd4189830f06120c0454c8c591b12361469d85790bee180409d86fd8e8e1bf43f6c7ed0a9d43c63e586f70df6089c37c86f50a9214dc2d7858707de43c42fd8c89153235fc1eb8d80a1e3152429b83ef0dea15146ca8d891b3e0c6c1eb8373188943663e5822708621bec37c86f50a92151465485fb2166362418d837318a942ce2b0833295331be437a85490a8a0c6418d837318b11f2e11386f90dee1bd437585490a8a17c43e5844d0c3a08cc824855f1532361c6d2908f1b260dcc1aa8c4718b2316c26c848b216228a45a350b185661afc84dc84f212b1c243e68436a11f1134841c47308552a66824855f089a1bdc37c8a98a09702ec40e80fa905321044144065862a0d3c055806501b2437a54cc61d04662a641135025830a319a668c6f90dea15b43264ccf8046437a65bc6f90dea0c3c180824d0ada409263ec0bd015d28be3d9835d145d2a665148a098df61bdc37a8a09153232aa63cd10306412ffe6ba8daf061e0c045ff4c738af62c5a633c1330ace0542631cd8b0752368260ac57715dd298e37c86f70126024430e4a2d8a9215141be86fb0df21bd451c8a3b14c628b2601c00b19a92b7e04b86189533164c5b54a098df61bd45044a638aea1ecc6c28a2f86ae3642504c58f0b2a2d9a3e5c4530f9520d639780b68c9f092c327481b861e0c24859477d86461dee881813e8edb1c3c39345b9800e3352113c227103628a4113881b0dea1be463e86f718fe1bec63c8313061e2d4c2c88da50aea15dc61e8afb032a001400a86fb0dea31e4504840d10361bdc63f8b530b2232dc15981e90dd6011441a807f004a008c38f85b90e0e212c35c46b5a016153a113c76d04661be437a8c7d0df631e41138afb0aee206c4b986f718fe1dec2fd8c671b4a1ad43be8b9f10670c4c180878da02607523bec6f90dea31f437d8c79044e2bec2bb8cb50eda07b413086f718fe071404b909514c51dee37c86f518fa1bec63c822715bd1db637c86f518fa1bec63c822715f615dc4b986f718fe2f840a885fd0ace369a113c1370dea1be463e86f718fe1bec63c86eb044e30f424784090aea1db45a9814317c217f4157825d0cd220cc38390d88edb07a42c882b3035a176c847876c844f) (ReplayFast.packedGroup 6 0x356c0e18b890cfa2e3240ec6f501f220742df8c1a83af075c5c0c02519e92dae1aa831e96d316f462e41d78aae1bdc37a83090602008c82f80210046338c1bf853f0a6e0c24180829b099a340c0eb828d095e305a5aed04103392c762e085bf01f12a7e5378db483af1bd4189830119c6340c1eb84af19e615c42b681d71a021b4c07c85bf176d29fe37d86f5153e2a742de8a7e956f155c37b86f50d4203a434f4ab58a9e402c19e4a77844e1bec37b8c5d0b762d242c88c6094eb0f2c2d74a59972231142de8c3e8177049412f80ba948f171c1c28a3da07e204a51dc5110dd1212e5c09045175d0de6210820301190dde1bb854306f120d620b84e70a99206630a84ef0d951f2e15a86bc8f6f158419747b3892e1454208854c87670c6c20183b28e8b14bc51d81108e5b122418d83608e5704342598bef0e8903ee09484e101f51c2609282b101f513e6226842c80cb019401084f88c9f070c6ad45298eb6057227cc6f70dea267400140e38ada40a2032c84b0dee1bd437c8cad01f213e42bb8b1d01c60c4c18781950f6e1bd437b8017031a15c4384899d06120c0400190ef1fca1ecc11a834300ca026227cc0e30e12369c6a286f70dea0c3c18482351ae6087c5f8417f88e60d32071c84b01c614a437b86f5133a000c2a4831302fe1514187837d032615a439640e38dee1bd44ce800301f21524189831502fe023450d840d02521edc37c8cad0dd6151429b830106fa1cac1a18c99090a193c08f80d901c6039453b8c35194a0a9c27c464f8ad214a437b86f5133a000c2a48313062a05fc0468a1b0e121be46568ab70162092c327804d17860584396c151029e025401b83328e571edc2b885290dea1bdc2a48313062a05fc0468a1b0e121be46568c8b069e028c23e8ab7009e193e67f8cf70cae3402294c6f70dea267400185290a920c4c18a817f011a286c3db8a3d0012001c62d8b1d0c9e1cac1a187b302c220d4054472b906a02aa327c6f50dee1524189831502fe023450d8529000e2c7418781928a5305fc3db870919b21bdc37a86f9195a03e4189830f19aa15dc32b8b1d19b6064c23e864e82ff04dc37b86f50df232b407c800510962064294801500262c7451e857704c205fc09384930e5a02ea294c7090dee1bd437c8cad01f20c4c1808a470aee2c740c285291ac61f2c67f45298dea1bdc42586f9195a03e45238577163a005c51e8185143604a42948819000a0c4c18086630cc202ec39588370e4201f40eb81c7178505fe130817e948f291c0c28a49817a0062523ccf70dee1bd418983011abe1f2e0e487ca90971edc37b86f5133a152429b884b00060d2450ac02507e9212e23987b786260c042a4853707ee07543d94733877a009402147278e4e1e5c3db4529800a1bdc37a86f9195a03e42958529081a101450d8c7f002a004c01e803b163a28f45b58a7704c20ac4399481981f21bdc37a81ed03de2c7400a8a1a8f97075c5e147b38dee1bd464580f90b7e2f0a3b7c8210e4b1fa4392475183de103403d472f90761fa439780b9824e02e239ac4090aea123c3a847098dee1bd44ce85490a7e1f2c82485650abe4482383c45306611ae62a4853707e900c63e585f10dee1bd452c8a150f66009401a80310d722dac60087090e0e1c2e0d38d448e131c1c6d2844d18e51c1e37b86f50df232b407c8313061e15dc2ba8b1d18b6065400b844d01351ae62f880f90df21bd43758313061e1c2453a8a49136e07a415985910252103435c884b10a21c1c385871f10321dbc03f90bb035a00142bb8137032a291a384c7cb0be203e437c86f50dd6152429f812509c60ad407d86bf0e6a16342c88709079e2da43e6831908a642dc5ae47b3942a000a35fc4e30f66291435f4a1581f21bdc37a81350ab626744848cb7156a164450a4a5981f21bdc37a86eb0186008c07e8003133a22cc48481250b2229625dec47301552d9e1b5832e94df159464b4a5989c60ad435f80f7148b214c39cc7e90e7128e651c8a6f14b203545224a3994722a440648c2895cb2b9414682871af52c5e06a8d2e8e1f1c3c3a24ae59a5e0a246864ab58df61bdc539c55f0b611ae637b86f514ee1bac29f85370d7e1ae426a8679099a29ba52fc36b0039293e07c86f90dea30cc2bb8ae49473033c0638aac942b33445ff481d8dea293c37b86f517862edc87c8b8e8f9f122c09282630176207407b403f8b1a00fa3c7c56906611d7e15a84e30e53049407d40f98dee1bd437d8cab0df232a407c8a39024e124c1318ab50dea1bec4cb80030dee1bd437d8cab0df232a43948bed0bfa00cc01a8b670b6a089c3e58a5e8e5b1cb440f875e8e67049c82547298dea1bec3948b170dea1bec60a8ab30df232a407c8a3904c6124c09389970dee32ac3758309060202dc001872b00461c2414a878f185e0aa416882f703d6079450a802f16cd1ca637a86fb182a2acc3e786f9195203e451c82630926049c37b8cab0dd60c3c39490ad16ce0acc05b80a90e5605843848bbd0f1e0b6c0ee82f68e531f2c37a86f90df632a407c8a3904c6124c09389970dee32ac05b80030e5200d43838a7309c61cca64bc6f90dee43ea649c2f701721e3c62ac8370e55305637d86f5132e20d40014ab594e6138c3d9881d016d28263c782f6906b0c540108cce8f9f1bec37a89970006))) (q (q (ReplayFast.packedGroup 6 0x15fc1a88593221b208c1a550c59a721e2a85dc1790279417e0b6813ca06b0f441a7484da006413c4264c35858e1b3a42cc74f0ed2213609e819b108305b40de8166907f195c3f788290c6d17662ec81a50b3520de2b483329057195c301858f0af9209609990d490470f441c2481f87b20cfc81a838490230e841974805804603f407847e9895230d23eec3d906811cae091872a8d7f049435f47358de21cd23e7c4dd0f9d1f2e015905e8177123405d472d88061cb21d9c4d907651ed637787ca8e071bc438145db8de6176a01fc03f00c919a637886688ccf1bc433340f7824a03da36ec6ed0db901e609480788ccb1bc4332407f825201fa03dc12900f502d609380b4816f049c05b46bb8dde1aea35bc6ef0d6d1af637786bc8f131fa43da47438fd21d0a3bcc7890ef11c4e3ee87128f93207c3e447d3906e1f4a3e6c8370f991ec641b87b08fb321343ec47c5909a1f123c3c84d0f0d1f5e42c87d68ff7204441247f9905620123fac8410ff51fae41f88228fcb20fc3fc454f8fea153a297c7eb0a5d1f8e3f2852e8fc31f8c29747df8fc214ba3c9c7df0a5d0bde3c982f68f231e4417b410b8246042a086c1230219043e091810e80fb04a403e41118246044251dc6f51475206637b88189a7f1be469f475182521d42856c6f32175420613690ac8f2b2c74840408d826202322f0c6fb0bc1177e37d85de82cb04d40b24167826a059a367c6f70d9d19de37c867682d304d40b4416b826a05aa374c6f50dd119d637c86748ce71be433946718df219c2337c6f90cdd053e099814e82a304cc0a8414b8266052a0a6c1330299054e0998152823f04ac08f46e78dea1b9a372c6f50dc91b8e37a86e28d9b1bdc36646cb8dee1b2a364c6f70d910de609883788f170bdc29790c50f291e1617b828f0f0a1e2a885c78b05ed1e5e17b87970f294426089806c9fe70084040804498e705cc0ae480f804e31ca1fcc54f1fe6203a1f9c1c31ca507661fc853507e5074e0e982fd03b1441e1d4831ea20710c419050fda0121d2287dc3a91afd311634f88458952410a3dfc6f90dea03e4644857518891a4e34988450f7d43e680083d719e943de887833ea1e340d41c450ef8be617e45f450e986aa437e888833ca1b3443c18f4c1981f21bec37b8c190cfe3212865c11321d12cc601a8b30a18300d437c86f50c9a192c11b8455185d1c6e02c87890e35426684c815e8e331f7438c50b78a9215141948372a1632b94645c84719152e2e37d86f51715425e2e78d929883195c31b4ae98df62ba4620857b0aee30fa620c6fb0df2320c2bc8c40a0ef05d40ae505f898e0e7a5bccb790df21bd45d4862b1749412e37b86f5175f131434f482d902220b2563c6fb0df22b1c5d2857717452c0e07c8c890aee2c0a561c6f915852ba637d86f915d12e560b68754959f3fdc83f4ac3975e2e5456785751585411637d86f7174616445d35041868240a68048764a017069c0ce500187ba0f7c6c74fe5875241326acc6fd028134be3a5813c96231be437a80f9194615dc5884d258df61bdc07c8c9d0cfe308a68ec3410b8e344667187a8961317ec58447f18bce1aac2a78691211a1fc252cc6fb0dea2962686d00702bd329665287a899c720ac40748438bd61b4c4214cd19fde1e6a667c58f044d32de3cc8322995b12bc8214cab9a3a366c654c4af0711210e349900110852ebe37d86f9175d3296415880f0b95327e6448ba50b7a320a64ccd9b153241d264bc69f0d420c2418084c905292fc637d86f90dee2fc260dc7ad06812b2e37d86f915952e562bb857917292ebe5dc8acd0af62e4a5d6c11301612b2e5d78acb0aee2eb2423cb1d0df61bd460c85bd18351dae3b586930f12211a645c6fb0dea2e1c5c5cb8f0b762e2a3f9c7f30a9d31fe697808f1af52c0682b815c95ff1bdc37a8ba9174e19fc33e907495d32bfc580857515d12ec60e18d6697231b4c2e5484b8df21bd44254b7d8df61be45d28ba30aea2e42425c84b176218ac3148b7c97631bd437c884b021218b45d84c73822601ca62dc7bb0b962036420880c986b0f441c44c2fa0de057a60bcdb314de362a60ad05702bd1fde3fb854e8fdf1fbc2a74c1388aa0d025f8cca7162a15ec6294b858bd617bc6bc4b818d161a140324b298d121a0c0324b2787424132591c3d71b252ade2a8832e806b00d43d3c55900051ae637b8227182619f460841d78752344201ac025006a2adc37f86f50aae1bdc350827b0626075c025830103aa2e0437d86f90d72356c0e38571033e366c6c7876507be21045d18ba50f4e15d419e40358046009401a481d964e16ec59140358aa2155c37d86f717e216c4184830105360c4c0eb804b03aa2e0468c86b91b4636740e3881d051a2ca401a8b8497e3075c0258bf1004a1ae25f8c02517e12ffe2f58ffe97e30c24180829b0626075c02581d5170200cc40e4bef804a13325c0c02317012fb61c287bf0fba1da45dbc1c703352e060eb8bb70aae1bdc37a83150d421a7c13d84a9162f0f741c487bf0fba1da453fc1c7033d0c56189804b06020754184829b062a0f740e38b86862b0dfc29f8537099a0c5402590df0dee1bd40e383dd14fe2ea45d38ba10cfe2c5a0ebc02103ae2e045dbc37f00421ae20ebc02103ad207668c8da3051a14fc29b84cd0dee20743698da10ade) (ReplayFast.packedGroup 6 0x1fbc3de88291eb62adc2b881bd02ce05b432e8735075234f469c8f2b07521fbc3fa8fff19c60cd42e791690afe0d44247834b02f60f4436c85c28cbb2adc09a87351ffe1ef47a2865d070a45841ee8d328cbb3ffc8018f4503361fbc41487f519c61ef418c8ab70ae204d419a87350b26171c2e283d107b60f74376834b069e0d441b4836708aa34cc2be910f0cba35240bd8a6f089204848d24f458fde20a47ff87bd156e15c40de816b046e3d147adc38507a217041a784550c713d1655b85711ffe1ef40de816702da071c3f787f519c60c6419a87351e8a173c8b4857f06a2123c32b834b07a20e242e184a90db210b42248d489e8b04d4699d0131c812ade7ff87bd156e33961c38bb389523fea55bcab71ffe338c801873507523c3c0e1819b0b26171c1e883db07ba3cac1d48d391a7a1fbc3fa833502f619742be8351069615648da4ab78fde3fbc39a8d33156e458478a815f047a3c7a55bcfff200634cc0cd8ce30e6a16341d085930b8e0f441ee83811e8a2ecc1d0858d20262adc8bd855b06d20d9c8368f5a9767074c6728ce7156e0da41b385df22fa2eca7add1b3088646c255bcab706953d167ff8ce31a66400c0cd85930b8e0f7439a8f451c6d34ce7ff87bd0e6a06f40e181c71c6e34dc6998f45070a0e1c1e884a9085a110c21e9047010a46c27a2cd331a6e404c2aa91991022110c21e91889c1b066c6a5c7051029332609a90128fd30d448b4473599921fa47ff87bd034e1fe4801819b22a60ea40e381bd033a09ec3f6904f0fde20a42a787ad19c616343128d4b026a3d142ab8e0d000a3d6c1eb8389095210b421786a70d4a115436885170dd213bc8aa85c30c6618e417c82570d9e17c439a4f5ba02639b2706ce0d07ae0e24254842f0d4e145c37482fb05fa0bb40ca81649c1b383488b8fb09e8b468c6a5c7e91ffe1ef40d387f92006066c8a983a90386153c3d68f5b21460f5c217845522891fa67ff87bd034e1fe4801819b22a60ea40e381c3037a067413d87ed209e1fa47268f5d034e173c88b85991bea1aa48ab4cc999923ffc3de81a70ff2400c0cd91530742071c0de819d04f61fb482787ef0fea153c3d68ce30b1a18947a2813522ba15442ab917f09520e241eb85bf225e1664354832f235e0d446a58164a2bb3ffc3de87f919c6153c3d687ed209e069c801819b033a09ec4268f44a2a30f5c1c484a9085e11548ac4f45834e454c1d081c7038606f47a291510b9e1664354917507ae0e242e184a922b945d67279157a02e40541e8914d0d4945467b183f307ae404c2aa9187065d3d168ab83d7071212a48484d5da2ea3af2664cfff0f7a069c3fc90030336454c1d081c703861fb48278cc90fd315c47a284550fd20d3a664ccc90aa2156480991509993357488b844b085a10ac8d0832d097211846658cc923130d9c8d84d5d9abe35748c451b5a02638ea8d9c42d085611848be51b1a2fa1534235842ea35f1a9435082ed147546b6353869f057a1b3a8d5c2c30d9d46a61358672a34f12a421651a5a2fa10b28d1c1a7109946861b5834b07a20e141d0832ca3330cc4199842d0856125c8cc5195875246528cfc0d500b146761d48fff0a9e1ef4880919b870e12a48ca5199897e20d28cbc455067d461e1a8918706714656216843106451fa63f4842ea32711ac2a6472b89fe1caa8c8c4c90859463e1c2918d87a21d9a8c5c44708594626225842b085a0cb4230836722f944361a8910ca30f0e248c2c45522e1460e2258332a147069c7ff9003033a1324851518190061fb28bfc6a70d4a10b422184490d9e0be43748517085d45f625c84bf0a9945ee1888307025a04c40dd8048a2f3125c21550a3a1463ada8bbc6a50d9e0be43745175850e3d428b9c449085545c6254842ea2df04d486a516b8832178a887c5710cae443a7a2cfff0fde400c3de87f91052066c0ce81bd04f605ac11b86390da217042de916b0711352e0b691689a933d146a48d4b02f545b63d6833ea2d712a435186a90b3145a62e78580a2cf09ec402410181da04b4080854ca2cb1c643b4484d9ffe21343f6516383ea07428b0c5cf0fde153c7ff880d207e400c3fc85c5070e067c2cb86d1095209ec35486a282f71fbc7ff87f5101a400c3fc817aa2bf1c140cd515d8da21a8a82ccfff200641628adc17102790e9635a915886c3071c7fa417b8b9e0d841d281a503520eac0bd43a5838a1b6c2e243618b9e06740cd85990b360b3c0df84df055205ee1d2878b0fc6197c1a3857d0afe05ec1b0515987ae0d028abcf63222e37da8aac3d70671454e1c285bf0b3545460d38e5322a2173c5b383a10b35454672991171b79453e3a182f6a29b12a41c4514b9fe2066a8a4cf1b047a057a8a3c6b5067d45168a183411eb5450e1d48bfca2831264339513f817a007a89ed031070944ee126913984d202aa89bc1750ea944d61a88431066144ce7ff81c12006066a898c355067d44be8098e7ca25b07040cd512b81020072894c35b067d44962b481a1224a449e0b6814ea24b0e842c9832f06a21602415c569074220dc197843106a220aa891c35d1bb140de32b8606a04b0f6481b8384845f40940c2822f02ce05a41748316a2430d4419f429385220a4c18b511b894e027288cc22d02a5445e0d390baa22b0d5c19f510f8c6e08dc0b4816d0b06)) (q (ReplayFast.packedGroup 6 0x6fc2a4853722960fbc3ca8005002a005c8e591d50df21bd407c8c89141a28cc206836580fa098c249872118aa02e209dd1a50a92151429b914b07de00fc52c837b000a1bec37c86f70dea1bac5d48ba3174e2e9409d8ac70bae005400b89df144e04a4131849306ca2e845c382a905a6324a5d0c91516fb0c2418085dba1aa0a6a074c6f7174e1bd45d4891506120c0433f867d170e2e8414d80e900050d962b091c48277152429b914b07de46942b08364807f46942b0914b0a9214dc1f7835102760f5c01f8b7d06cb2bfc8e28daa807f04ec1eb91a50632152429b914b07de473c01f91c7183100fe2c686f90dea10242de85db19122084247878906ca001401f4c199b560c241808c18a39f152429b914b07de1e5409d83d706a246941ad87bf0b7a471c8e791d58cf619f482151cf99ba472e0e390171a05471e37d89790ac200d4852413b86a246942b085490a6e452c1f780351b22471c5be87bf027616f409a90a506120c046cc8c19852e30628e3c6fb0dee2c745dc857501f22eec8e28d990cf619fc80251c58df61bdc2c285af0b620e840d091cf03352ee658e86fb0df21bd45dc85bb178146962a4853722960fbc2a2837314b246948d7cd9b1b1e0d546c051a58a8a15241b9853722960fbc52c86010df61be437b91a5074216d40d091c507ae471c6c291af1b56161480b85af2396157c0cd8ba7174a369c8e9d0030be63ffa8e3c5450a920dcc29b914b07de29643008b7d202e472a8e2c5450a920dcc29b914b07de29643008d91238a471c5be51a58a8a15241b9853722960fbc52c86010dee1bd48d291c90b0a405c8e591cf23a3067c13d86a0a39f1bdc37a8769207e47361c384a90d3d472e2a2854906e614dc8a583ef14b214fc0e391c502b20d5467b51c99b3236341aa8daaa34b15142a483730a6e452c1f78a590c0246948d791c515fe471e1ee91c2a38b15142a483730a6e452c1f78a590c02071c8e1d01719e546be2a2854906e614dc8a583ef14b218041eb835515fe071c80b8cf6a34b15142a483731afe36141eb8b7d0f7e0e143ca91a38f7a19ec7ff51818d021a1c032517b8df21bdc09f91758436186a8a5d14b1725459e8a9881d1655454e58e86fb0dea2d5c2de8b5a9727161c01283c30735296637d86f514b22c745c985bb1731452e29b854907ee3dbc892c5551ff94366830813c9edf161c37d86f7078616ba69bd14b02b533561aa90d90679332e09985630ab9331e01a808102ce332c6638d3702ea3512665cf6f19aa05cc6654f6f82e205e46af4d5d8aaa000a3e2c7c50e3d33c6135867499db13942664ce99ffa047a55bc1f70bc520ae177811e8e6b173c8c0859a86d30f740e38d3282b333b4678854c81073ffc801817b01060da40cf827b033606843f787f51fde46bc67181330b1a1cd48bd85cf0b8a1b440ac816d029e052c2a9856722cd05660ac862b0afd1cd60bd808306d23ffc8d78f5d156e45821b4cfff235e04cc0e187348107020c69983dd02f615a40998fff0fde400c7f787f5033606840a7816d06d205648ba912522c10da60418d3307ba05ec099882b22c2404c72940838106071c0e1817b02660da41eb90131c9d0da60bd8fff0f7a0e141d091a4810705ec0e381c3037a15a47ff87ef0f7a1fe43fa882b070a454c1e885bf163a06840a7815302da09b40418368906f195c2bf43698c4a33a472983690afe195c72b482b8fda1fac3f787f51ffe400c09983a1106e4354415819d084e44947b7482b874220dc6ae882b234534ce7ff90030f7a338c69951c18342053a8dfc2e9237b09a412651bb87ae3de28dcc3d7070946de38087a8a36b070c3aa51b18d761d7486751af99c61ef480183dd038e34ce699819aa35710c48d34b9583822e5241bc449106d46962258836a32708f40ae478f85ca0a52361c4310855109e2b481a102a6086c1d08595106e10c430443698ad211243c7836906ce34fc8be8619084e1b0c8c951a39d820a1c7aa519b8aea0c728ccc455232b132421751278342449a8c7cf4b011e3ada8c4c4a909f1461e1d4919aa2ff0adc14a517ba02639c2823c4c91ff5020e80b90470106064a8bac23d2026398a8b3c6a70d4213a48d5515f8cae160a600c133180140b632b86049feb066c0d0902d029d2e565ca8ff4a2bb15a480187bd03360e140d083d102a60d2c136915786d6064a7fac14f03423fd28a4c0bd0139422e84584b2a28b08dc0ae512f83420672887c3d90709441e05e801aa1470d5c6ee4fb18952459a7adc41306953d161ae91069e4f1ef41c3422b8456319a6a4c7b9205e404255bc13307521cd68098e4c8db30d4422a834c8cbb457c3e0417b8cba153c8808fff0f7a05ec39a86d9070a0e1c1eb84a9232a3c9a36cc65d0a9e1eb47ff87bd02f61cd41d491511e4d19767ff8ce30f7a400c0bd87350cba04d436c819b156e34ce1c285930b8d2ade1eb83dd156d1b660e3865d026a153c3d68fff0f7a05ec39a86d8956f404c71e46d9a026454471e465d8fde3fbc7ff8ce30f7a400c0bd87350b1a189432e819b033e09ec36c8385070e0f5c1ee84a91c7a404c2ad917e8db3164c2e383d722923c4232ec54f0f5a3ffc3de817b0e6a070c8a88f1082f705ec55b85711ffe1ef48c78fff2006066c6718593231a171a0bdcab70ae206f40b582371ffe) (q (ReplayFast.packedGroup 6 0x2b8e2af855c8cbb19741c24a4f8cae367a419cae3149d00fe01f8833161f0c4c180813503a1293e5278b8116212b8e37d86f90dee2c3c5c0867d185a30c42bb8ae2961f1bdc6928c970aee2c3c33f8ae0992f1be437b8ca10cfe30925d8c5e71761322637c86f519462e046194c41806a0c4c180816903a130667fb8198982f1bdc37a8c09189e19fc6264bb994de367a5d8c5eb182d2ca6594918120e92ebe189830103a12e2e01a86f90dea465c3254acd86aa2ad241bc6570c651dae0718db28d5b1dac0cf413b8bde35da01fc6f70dea00fc09d8587159a1ab42af80e31b6620dc7ff900319c62ebc1f48b8b174247446da4baf972604ea5c5c3d107d22e845c848378dee1bd42f58baf1b691ab6356803f106e198a356c03f0276161c35686f70dea179c5d78bc08d5b1ab401f8837006a1fb48278b8b027a05b40b980e302ce35925c5c13b0df61bdc5c54ba98e9e04f241bc5e5027600fc01a87ed0fe61f944168ba91762195c14283e9141a05ac0b3823702da18d42de8836976304ec01f81c719ee0fa45c94ba98bca1fdc382813b0df61bdc0cd8b8b83420f0c2da46ad806a00fc09d858719961bdc37a8313061e0c2418086ad1a9e17943fb8fff0e0a338c6a2865717720a141f48ce7038e067c5c8827b0d423542566cf6f02752b2e2f28c40958f07240ad4ac38862420a426c8eb11e216f446b41bf924616ec48e413b8dea1bdc09d8585192d04ee5c581bf1aa600fc01a86fb0df21bd4189830f1b5604ec6b3818d038605cc5618acd16362b442dd8ac70686192c56586291b6d04ee0df813b1b1a2e2c6a98da3007e00d437d86f702ce05b45d8855f1b6a2f042a787ed109a440482781a1027e2ea42da4bc18bca1b625d8c13b171600d40b3816d026a06fc6c68d531b461bec37b855d17622f041d085b5034204f43a590030336071c80a8d02978306fc09d8d8d1716354c6d1803f17821e743d187bd20c20e1409f917b177217d46da4bc1806a152429b831f06a20d2c5ddd01507e92ec601a816702da1bec37b854f0fda2134880904f034204fc8bd85b51b6a2ea61d08bfd064617fc5dc4b8b837e04ec01f80350df61bdc09985630aba16146c68a9f0a9e44046d58b8b02ce061466e835d063e0e840db85b4971700fc0df8563026600d42ae8585153e2e2c8018da30df61bdc189830f1ace070c0cd81a10b6a0e840a78b9517fa064c68183d1202d2e960e1815a971706fc01f8133006a158c2ae85851ffe2a7e36c884b8bda35ea40dd0030f7a067c408cb1d07111dbe1848301014e439a2eac6f71a4a16f42ea8b888d5f1d743ef465ba15a1dbc3a846598f320c822eac5bd174906fe33c830906020a5c0df86ad1af236845c282890cb619621edd0210ed106fe33c830906020a5c01f80350dea152429b86250da606fc815876708e625641fa8bad15c906fe33c853f0a6e0c3c180824d08e610bc8b784cc827700d418783090602158409d855d0b0a0a5c357862507b6175411b824d02ce06fc40d88111aed206e2b086fb0df21bdc30c861b1036050c1e585b490231b4c37a85490a6e0a245c788470cc3404c1fa45d5806a05ac35783db0bd6198401f8561006a04ec2ae86d317522c740e185d487b71abc3308561006a04ec2ae858510220f6c54f48118ac200d409d855d0b0a08dc54f81bf8d5e18940df46af807e158401a813b0aba161435786d981c636da357c561006a04ec2ae858506120c0414b86ad170a35e46d082890d5e08dc0b58d65038619665c586588d5f1ab418c81bf182d1ab6071803e8cc300fc2b08035027615742c2830906020a5c330866381c636a2330cd731b560a242f78d9b0dea1b4c5c7865b963a19621edc6f9006a1bd4326803f02d6158409d855d0b0a195c2f28bb9037e17543f78285177200d40b58313061e20341ed884b17220d0c6d18fff15860634408915c87b720a43fa803507b6055c31986d90b0517562c28d670cb2356a1edc6d317610a165dc86fb0df21bd464f41bf807e158401a813b0aba16140df82851b4212b46d142858ac200d409d855d0b0a1bec37b82851b6e179432b87f70fe61fb45dc8705105a1f945fe8635074216d40d0819b0b7a15f41a8832e850b1bec37b85e7095a32ec3fb87050cb22c745dc83db033e198c33082850baa19fc2ebc5bb1775175637580f900ca175c2ea86ad0d5e1e2a32cc54f207e1fdc38286fb0dee2ff41c483a1170244bc2da44ad8bce195c36984058c6a071641687f2837f00d43758cb51b3636a46d585eb0da61fcc07c8065105a1ab435786350c72196c32c8455206a17ac7ff8ce30a9e40fc5fe83891722101425681c5037e1e2a5dac4550c6d2ea637c86f5178203e4189830f0aee15d4568915717312e9633f8bb482ff00d40bf4ba1838e33fa1c7c38f00052e1e6d586d31b512c0e882813c94eb1fbc3fa858294670f5c513d073070928360e381c319d503a637d86f522cd00fe8a591a5007e363c2b085490a6e0fbc37d86f70a8a0f2c2d7832f0b0a0dec6d1901719ea43e40e380e88277158437d86f70ab629d201fd14b0a9214dc1f78545007e29641bd813b07ba0f5c8e1413ba34a158437d86f70276161453a49df830a059a09dc13b0386152429b914b07de1e542a2803f14b20dec01a86f90dea277c0b385b91ace475458149df838e) (ReplayFast.packedGroup 6 0x451c6c94ba18b2616546294b8b8df61bdc61b85911875283601f803506260c240de91530376277c80b8a0c94e3050c5734a6594ca368480e8d8f14ca36843f790090fea00fc6ce82850b9e03e42be8629067d29966c78285171600d437c86f50f5e41c4326823714ca3fac6ad4a658df200d437a8a2e949f059c6ad428582fe0c4c18081d70a9214dc1f7828503a233240ea48238b2a066a358c0e31b6e35ec2f68fff0f7a208c31bc0350ecd15fe01f8db107420cbc3014083806a173c6508fff0fde338c3fa8829069a43342bf8455037a05b431b816702ae356c8a1808282ff0d440bf465f87422d9c30145d9807e0c4c1878309060236c40d38d508b171d9440685c683af075c1a880350696152429b83f50b1612a42ba857b149e1bdc37a8b510d460c2418090e5052913f60de90171741075e59881d688a7071c5d143598df61bdc64285f317f9075e0eb835106b247246db83310cae114c6da43598dee162c25486f50d4609ec2ba80f90df21ac432b862b0c4e0d646ca861b04361fdc3bc82191add0d66358835906aa15d407c86270c52197c2a4853707de1bdc2c584a90dea1a8c13d848f06a2151429f87f70fde1fb42a787052012200c81f84fd0bb21f740cf832f037a180480b81588bb30d4419791ae89fb03e427e803f0dd60e848dc8d9d1966165c2ec859b0db61354159878a8d63152429b83ef0aea03e42c584fd091e075c37d86f70dd632ec6d08d9720a20d648318c850742135452387e705ba217c36e458b8aea03e42a485370b16189c3588b311b42365c1ad8cdb20c60e841f79051148e06f40e390171a0128de41888570db9284e0c2801e8d63162c2ba857b149e03e431386b103ae0d440718db7146e284a527c6fb06260c3c0998135031a23aa51bc6f70dea0c241808a370d46435414a4a37806a2f9a509c0f90c4e00fc37d86f90dee152429f83310c320f3c6318db30be631da408c3130602074437d8d891ac60ea40e18b9a8d6300fc01a86f90dea36bc326864b08fa115401f8d9d06a2364c1ad8c8919ae0e848128cf90102029400d458b807e162c6ce8351006a1ac42a7903f192a0e22358c03f1b262c9c644458b8aea03e424783510df61bdc37585490a8a14fc29b858b0fda153c401903f0b2e16641d08403065e29940d286b107520eac1c483d10a0e14bc3b68ceb0c0235fc002906700fe05640408a128d630d441d0832f0df61bdc64e8035235e360418d8be71921162e2bd8351006a152429b858b0742165419786b10d661fdc830813d0696350c0998bbb0ab91ace3fb854f0e0a40fc408819a8d6346bc2a783a9207e3fa46bf46039b460ea46c6458ba09a0d4401f85490a7e162c68a83ce8b1715d41a880350df61be437b8c6d065e46bc1a680e3084a18645278da083af0d4437c86f70cf2180c07c9035186219fc33e867b0d621acc35581d70b1628dc538904d155f18646cf4a718df6152429f803f079e1fb48178c6d01f200d437c86f5086210943258c690c520c8c6c54a378662114c8268d9e8b1703e437d86f90a7e14dc64d8c2b099a038407380c314e22abc16f850b053303dc841873083af30c430180f90cfe19e437d86f903ae41cc61541d79862180c07c867d0cf214fc29b83090602075c06184cd053234920ebc3510c060e846189035065e1aac07c86f90dee162c2838a370752075c8ba8d9e946f03e48ea8d8083af40d41a88603074230c42ca832f01f2075c33d83a91ab2008c6628d428b1740d41a883a118620cbc0eb8a65091e100c35886eb0fbe162c8498a3694cb32c41d48cb283af075c68c4a3786a2180c81a80f9186219f435886b3146e1aac01a86f90dee29941d491af1b3e18645f3c4250699299607c80350df61be437b86f51b12186407b84250c9629943148c62946f1bec07b8a688b1740d461886b1091e1bac20187930e8e1f9c355860301f219f433f858b1862180c07c867d0df628dc06d80e1154e0b7c0864a37874240d461886ab0c0603e433e867f06a21bec37c86f71a4a0cbc63186291842109430c8c1f063636222c5c83b0cf200fc01a86fb0c4a1994131825d146e03844a9858a946f1bec51b809117cd420e3a3810c98631bdc37d8603132a30c2839c30906020a5a81ac6030cf200fc01a86fb0dee40d44ca858aa06b00fc6ce860301f231be33d867d0cfe1efe40d8ffe8c0700fc2e786030bde35d2301c60306a215d463785cf0a9e40fc3df4c8986a200fc1aa832f1b0d1efe01f85490a6e322459183ef23aa1efa644c67906120c0465091d5071212a414b8c88a0571b4c3195021807e17ac80ac0e31b5d328601a8c9587a20d2a637c5750df21bdc4cc8c318cf22d4601f80350b15294e3f587ec8287050c0dd46038aea19e41a8803f006a1be437b85490a7e0c241808603235e36041e7835d19a60d345298c7b063632542128ca117020a5c6184a53807e367437c86f70b221aac2c78b511b3e25bc113867d18de1094529861c8c074054810857506a21fcc3fd83310862180c2298d9ea043179c5dc5015807e36743558bb89fef08f46174f6f8512067a6b2c6f70dea359209dc5e7027535de0b9815a9acf0fd403380029acb1a7c35084a904f641d2675c0350695328e0c2814e8cc717943314c9f8bca153a64bc79906392c460b9813d20f6056a400d0711001))))) (q (q (q (ReplayFast.packedGroup 6 0x368c0d38b2916b22d6c33f829716752ca618e8395065605246a181a71b460c24189803f03761bec2a4854514ca1aac6cf856516370dcc54c91af0b9e2d12532c6fb0dee2c6a195c14906120c4c01f81bb063a1bec37b832b163a0f5c8758d41034e066c8018a65163701942dd8b6494cb0e5418e8a991ffe173c33d80f8865705241848313007e06ec1ca85490a6e0fbc18e853f14ca454c3ca85d90b2a1aac53b83cf064e0cac5748bf894cb05241848313007e06ec1ca85490a6e0fbc18e86fb0dee29942ec8b5916ae163c32e4a65965234cc18ec03f072a154c2a4853706260c046ce831d07de2c8c5328d651b622bfc62081d11586092c6d74ac3972217ac1fc4a65807e00d40de816721d90c7601f80e31b5e2b0c6d8831d14ca3ffa561c473007e038c6d79171108600fc1448d7494cb00fc1ca8d9d0aa61bdc37a869f0d4212a413d881a8bf346341c4431d807e17b46ba41c58bd607148154149872a15a40a4831d158615a42b38149007e0e5418e8dad14ca17e43f6803f0ad2407c6c345f98ad2159c0a4803f1b4a0e5418e85f917d215542a4853706a215e46758d6716353086880832097d300fc5f48dac8bf3052401f85671b5a0e542b4831d1b4a17e45f4c657202917e60a4803f0ad2361c1ca85490ace36b46d2831d14ca14dc3f687e50afa0d441ae8ceb19ae44ac1fa431d807e36946ce85490a8a14dc1f7837316462ba20a4c549072a14fc85485670ad21bec37c831d1b02367c6cd85cf18422fc42ca8c2b0be617e45b1814917d12fc66cd8d9f0df61be437b85490a8a329c5f8865706e630ee0718da098570e542b48d810a9214fc85485671b3e366c2e78c210aa600d437b86f50b2a1aac6d186a104f63ffc8018199149f06f40e18a4e98431bec37c8c2118ea2bdc2f985fb0af6325a18ec549072a14fc85485670ad2154c37d86f90dee1bd418e8da71b0a0ea411383d50cc6038c6d486d31b561a7c6188c7718ea30ac314842518d130c637a86f70aa61a7c25485bb0d6740f41c143d58a920e5429f90a90ace369c37c86f70a6e0fbc54c8c61070a317c81f85f30a9d0c762b38569072a1bec37c86f70b9e0c741d48d8914e20f54653865701c6318a1eac3a90ad2159c6c483950aa61bdc37a85950d56180c34f84a901c6318c2f286b2863b173c07c8549072a14fc85485670ad200d437d86f90dea1bac2a28c2118ea2bdc130857b186e0dcc6188cb9063a319424584db187636cc332864b10763f8c62e850707aa1f9a61dc2610da61b6c3138735056607948d8431d9b1210c418e80e3220236cc313854e98631bec37c8c750cae17cc2fd87ed01c640bc18e8d8a98571bec37c8c750bf63192610c6fb0df21bdc63b8af90aee31ea60fc02301fa011a607c55521a91c2e01f870b1b49175e03286fb0dee175c5d34c0d81f2163c0324c0b88621872603d05720a530160b8852897c700ac263839c9523067c8b280588f9719f454843958aa6412c189830906020e543e5829b15ca44940ea8c8a9777301c2dd8c0e872b15542a4839508e6000c01490e097432b941848301052e00fc37d86f718163034602858f1a42023c6ba43958aaa10bc1ca8002971711342154a718b9e152429f853706fe0fbc19c8a7107ae2c741ac90a90ad243ec5c54359807e1bec37c86f706260c240dd8d41034e2d941ac8b6294e30dfc19c85490a6e0fbc2e7803f0be21bec37c86f706260c246428c830bf617cc2fe8c811ffe2f8c85b8ce315d243340a381bd037615ac074832b0b2a3172532c03f0bca405240fc54906260c040ea853707ea207c1d08bec92b71fd48b4481f838e411227ec3d9144d114e010803f0a9215141898309065e0dec0408045198a06ea1acd1d303350ce62a4853707de13f419c8a6517760a1437d854506b20dec19783a1103e00fc37d86f90dee425c6298c5112b630fa1acc03f0df60c4c18083591742425c5388cf303aa0f742294a7186260c045384ba18df61be437b85cf07ae320c64285950be63ffc6718a0d21992e2e01f86fb0df21bdc84b8c7518ee31744adc6ab0be62c748b090ea86b300fc189830112b6425c1ac83dd19e629c680b8cc903a10d6637d86f906b1256e37d86f90b9e0f5c1acc359190513f65328bbb209215242a285371b2a256c1bd8a7107de173c1eb84fd148d29c62a4854512b60dec53290491b2a2eec37d86f70a6e0fbc2e783d7190a16545068e0d2199256e8248a6517760a146ca86fb0a9214dc1f7881f8b9e0f5c61f433994ca2eec8248285007e1bec2a485450a7e0f3c1b9833908aa207c6c483a90b9e30da40fc5490a7e00fc1e7854506e600d437c86f512b62e2c40f85e50c96318a40fc6f70dea3ffc35990030952067413d8b810d46180a19cc2851776152429f803f079e15141b9904914ca207c4ad83a91afe2e2c538833897171bec37b8ba094e317a46b443398fde1acc80483810671256e01f86fb0df21bdc1898309186e30ec61c8b8b0bfa15dc59f8a7117a1207e2a2854906e636546c483a912b6207c8098cfe97774124142803f1b5a2eec01f8d93067e40243f785e91ae92eee2a2854917760dcc01f90491b5a299414280350df21bd429b84550c9636bc32b85e50fde1fd42c18b2302da0fbc5744bbb807e41246d682851aea17a43d08bba97cf112c2154bbb807e) (ReplayFast.packedGroup 6 0xcae37d86f90dee31dc63a85fd17bd05de2a483950a7e05248548569010600fc6d681770b9e0614408431d810605240a38549072a14fc85485690aa600fc18e832b1b5a173c408432b807e179c19485cf1b6241b46b043298df61be437b83af17d617d4653431d8a920e5429f81492152020c2b48185063a05de01f86fb1b5a362466c85cf07520d7461b414982920cac19481771a990cae6d385e91ae505de0418149027605b42a986f70dea0ca46da869f0d4212a413d8177103634ba194c149063b17a42f2803f1af235d40718a70829300fc1ca85490a6e05246a38d4d1a8a29c41ac8cea8293052401f856b0aaa43542a7903f01060c4c1878195007e069c690831d19d62c8c1c4852f095e176218ec395006a152429b83ef089646820bbc03f034e36b20a4c7ed209e417c041c31d0c06052404180650b7a173c0bb832b06520ea46c285651b4e198c69941498c060c742e783951b36020c0328603063a173c0bb832b006a1be437b86f502920c9c6308c7b0686192c63586291b510c9e1ca803f0a9214fc19383ce8293020c03286030b7a05dc1ca86f90dee152429b8149190e2c645df8c5707ea018400e8c03142d052604180650c0616f40bb83950aaa1bdc2a485370292310c6b38b9682930c7430185cf029232d404180650b7a17440bb832b066a0e54375848f06be1e241a3883b0c2e15946d386631ffe30c43de8dab07061b5425587e28c2f0e5401f86f70a9214fc1e7856b15f217c4130866886bf00fc37b85490a7e14dc1af836306320f3c6308b9d15f20fd4030800b140d180e2a483950a6e1bdc37d808302ee32141acc3f50aaa404a041c149007e020c2b5831d06b205dc19485910b1e15241ca853f007e020c1e78227075b16f432e435986560d6407186f50dee154c34f84a9065215241ca853f007e020c1e78177063a0eb41d48c630a5e17b46b443ad81f21bec37c8c7515ee0e0c3dc87bd205e3ffc3138da9075a362a1acc0f9065215241ca853f007e020c1e7817706560c740a486fb0df2038c5c38359072a1b4c33d867d18c61aca1accd8d0c06354c63a8af706b20eb62bd831e86530cac07183951b420e5480e831d072a366c0bb80351ffe338c52790cc81070cac18e8149072a1bec37c856506520eb46a18d9b1b3e1aac6d185f301c6368432b8b131612020a1d6c32901f215940bb832b063a05242a986f70dea0eb46a686171b6a1a7c35084a904f6069c1ed819c8c2f1b4c3b543ad863a0cac0bb856506520eb4355861717823ffc3fb8ce320c243340de81491aa605dc195803f072a1bec2a4853706260c240dd85d921762afc5ab8cdd07ea331c52f46178aa61bdc37a869f09921bd437b8553203514be37a86f70aa631121d7c6fb0df243ba1d6cda70d56198c6d586f50dee154c350827b0d3e12a43df43298aca05dc195831d072a154c37b86f50b9e163c6cd8da70d56198c6d5869f09521aca0bbc32b063a00d41e883ad075e05dc5328327069505de2aa9013075e0eb42b2817707ba0f4419581490df61be46738cf719fe33ac194836b15d233021d7cb1d07a2155418983010f1a175a1d6c395007e1bec37b85490a7e0f3c1d78227075a16ec63b43af8a9214fc0bb83dd063a15542a285370752404c0ac43ad863a15241ca853f007e0f3c53280f9029205dc1e8832b0aa600d437b86f506260c3c184830106960d441d68d3b063e1e7488087bd0a9e19ec8e68d52875b15241ca853f007e0f3c37d8313061206ec0d38b4e86b309842f8879d22021fe42a7859b0cf6189c159813917be185c63284db09161aec5c186648357109434f417787a20cac18e8149072a00d437d86f71966350c1ac80650b76141c58a834b06a22c246c08d9b0df61bdc2a483950a7e00fc1e78c77075a0ebc37c8ca704c205dc2b581ab0862185c1908beb0f3a04e43fc8598835717c437b86f90df6329c03286eb19221874245821b0fce14bc41d86650c4e1b6c6ac81ab0f2d2c261ca836b1b3605e46694359872a05246a183d106560c7437d86f906b215946cd8d9f0b9e33ac194836b19a62ba60bc8b0916250d6618e8395007e152429f83cf06b229962dd8cce86b3052401f83590ad517ce2f28c3a86b303e41ca8d810a9214fc01f83cf06560c7437d86f91b3617cc2ca8af718ea15ec18f910106b2153a2f9c149007e0c4c18481bb072a366c07c81491a86360419586fb0df21bdc5b18abf0af60d643f68d59205e086c605832086b30e543138c3a86570c740a4803f072a154c37d86f70dea15242a28313061206ec195869f0d4212a413d8ae9163a2ca40d381990ed240fc1ac8b1b0dea1bdc2a9832b0d4209ec5748b1d007e0e5418e81491652069c0cc90030d3e12a43b4903f06b23ffc18483130376299437d86f90aca2a646cf85cf0be62d8a1acc309062600fc0dd83951652069c5328b1d07ae0e1c1d4858f1afe15941ac8d949653350c1eb8d4095d305241848313007e06ec1ca85490a6e0fbc18e86fb0dee2ba45ac8c850b9e1c2a574c14906120c4c01f81bb072a152429b83ef063a14fc594859514ee0f3c1938ae90e152ca637a86f70aa60cac350827b0d3e12a40a48309062600fc0dd83950a9214dc1f7831d0df6454c5ab85cf19310cae0a48309062600fc0dd83950a9214dc1f7831d0dee1bd4180832b1a86)) (q (ReplayFast.packedGroup 6 0x12a40749181095e005c14286790fde1fd45be883302da45a401f814481d319e4189830f06120c040998135052e063441940838656042433c8329006a14fc29b8083099a038c074813b0bd63ffc3de85f882770e840848329002e00fc6d783a918c62ec45b390d50fda336c099904f222e353a074c32901c604245c2904c8107042401f86f70a9214fc04183cf01d20e1c11391a318e103a619586790212020c00b828520e620cc60b85450a920df400a8d25007e14fc1e780e9026643540ac85cf0652042401f902102760ce20acc03f0dea3034614813b851a3482074c03f0cf2005c189830903763fcc86e8159209204ec7ff87bd07120f4418a4083802e020c1d09182810719e41848301010603a44b585da81070cac1d78083064a0e52041c017050a042419480350dee0d2c62683d101050e56084904d002e1be437b8394875f005c195828502121be437b86f5044e313c192904d072b186409d43399ffe31bc846869086570cac1e8863706510cae01f8da5021219e437b830906020cac1c28389195630345c0867d21aa0a5c4ab432b8f7a0ca407183948653005c19c832902aa16e4195439597fe36a2195c01706720cac6d5832902aa04242a4853706260c041f781d115322bfa1c1c28d033d0cae19583290dfe05542a4853706260c041f781d1101d0cae194815506260c040e785490a6e0fc400b8339021200fc6d28a990b72411419543298a9214dc1f780170672357c1c1839506520eba195c03f1b4a0c4c1808cf703aa0caa1d7c03f002e0ce46d281090df6152429f83cf1b0a0ea41138b690cb90ca61ca8383007e005c19c8da502121bec37b831306120ca40dd8b5916ae163c8a9865c872b005c19c8a9886530e0c09a803506260c041ca80170672364408485490a8a0dec19783a1202633dc19483d9037a19721c1c135002e0ce4189830103421c2c651901303aa0ca2195c1c70df61bdc5d3865d0b1e2e8a194c017067236440848cf707b200fc6d285490a8a0dec29b83f114b2207c19786008213042400b8328821304246c08bb90be600fc6ce8d9b0b9e005c14287ed0fca15f432b8c3a821300fc6ce8d9b0b9e005c14286fb0df21bdc2a4854506320e0c6cf85f302120df46288c530bf61962084c32b1a86042409a803506260c041cac78d13bd0e0e6b883830bda30ea1c1cd9b002e0a142a7910106d70e0c190432b9b36005c142832b20c20dac6cf803f1b3a005c37c86f70c36086c80743838dee1be400b84310c310dae18c803f1b3a366c2e78017050a17c42f9854f0fda44043f2832122d215f42fd816d17e10d7e144900482132ebc0844027804e44221acc5eb0a9d0cae00b86f90dee1e8c3fb83210be610c455741098c9e0422194c3391b35042601f8d9d0212356c00b86fb1b36173c48e8b5121ca1bfa193c2890bde2b3a084cd711ab633d40e083130602073c2a48537061e0fd4084824d01c6363c80090c0821300d437c86f5021219346d041098df608f45bc81090b762dfa14dcc27018e29b20acc03f0a92151429f853719f20ea40ac4149895e0a3483a4145a1aa3482074c6f7044e31c433f86b8810719ec5fe4017802e020c2a281490a9215a41be8373028a0c9c1ca80350a6e3fcc018c3f50ecd005e0a480830a921514189830f0612065400b803106e642dc2b28235013900c61848313007e06ec0a48083061e065400a832721ba00fc1ca808302da05241a885530dee1bd414d86a104f600c46ce8d9b1a8645a40d387010ff900c604181490dea1bdc2a9829b0d3e038c350827b095200fc0b68351061e0c4c0ca836b0ad60c240dd881b0ffa3ffc074870b22d2160c6d78627006103a61ca8313007e1554184800303760084074431d834e0ea4544429b8a6e0e5418083090536020c0a4803f061e0c4c0ca81bb064e15247f983f503aa42c20a4c083007e0c4c1848149028a06ea0a4c395007e05246ce808302da152429f8537063a15a42b390a9028e36046cf8d9b0b9e0ca43f687e50b020d748d7835919a50c761ca8149007e36742aa8d43034e404c074c5490a6e0c4c18083f503aa03a20bbc72706c505261ca8083007e152429f8313061e05242b28567079e065419581771b0e00fc6d285490a6e0c4c1808ff306be0fd40ea8a5882ef05dc2e7831c82ef05242b385651a8a05dc6c2431d81060c4c18781490ace15241ca853f007e15941e7832b032a1bec29b8309060203e418e83a91a76069c7f983f503aa283440e41778292159c2a483950a7e00fc2b283cf07521be437b81770c3a086c113808302da154c37a813f0e9e1d2c827903f0ff20ebc2e785bb0fda0e0c25491810d3e36aa1d7c31d0342166a1a3c6fd027d05de0a485650ace0cac21883a90a920e5429f803f079e05dc18e432b862600fc41c431d81060c4c1878195072a1bec2a4853706023fcc1fa81d514ee2c745cd41778a920e5429f803f029215941e783a9044e16ec89e90108293020c1ca803f0a9214fc0a485692152051c0bb8da51b4e36141d483d5044e0cac33180e318622e1a0bbc177063a020c0a48549072a14fc85481450ad205b401f83471b0e0d7c01f80350df21bd453a86571b5e192c22a854f0f5a45540718d9286bf00fc2a4853706aa0d746c98cd706b333ac7f983f4868f05dc2a483950aaa14dc538866119d5) (ReplayFast.packedGroup 6 0xcea514c39d081e0e7a50bc5850d821a92506c7f50e91281e20985e092d7147c372495b8b1246b22a6c40f045e10bc2a6842c90973ffc67190cc908f04c40968042908704c4095806c907704c409583e900d920e683d813c906b344c1ab8cc2906704ac0978bbc904b04ac09780aa903f02dc62a8a08903b0ad435d481b98aa02da40cc26d04ca05a23b5c35d0cae0c843b58582902306dc0a94801803e006424b841f02751ff61ef90228fe3101c26c87e08f7f0e8c1d387e08f67099c0f9816103251e5624e849506991e362b884cd0a1e06d6235834e835f06d40d781088f130ea4523477b85da145c32486e88edf0b0c40c476ba2021ffa39ac02907d20e6a393c6b10bc2108400e470b8ade1572380c37d06991bd637a86ff87ba0f7c7c346fb85e6147c08f46f989d21b3237bc1670aa2053a37ace5f07ae3982375c5110d3a1b92258c7930fae12c236dc2ed0dc917e628685f88db3146441546af8d5e1aea35cc18902a11ace1ae831e8d6310742f0467b830a197a331cf8906ae3df2330c4ed0275197e0a782bf02a1193e65181850aa205a231bc40f07e9189e24c86768a37146c373461d86ae0c7a30bc6d10d4d181613980a88c0715c40b545b98b72160a300c50f0a2a10ba2fdc4c5085d17e624b829c8beb0f741c445f38a3a07641fa85710822029c1a645db87ba175e1c4871500b11756098812f030a00622dcc7ad0ffd16562ab85510b6e16c420c85e08b2315842258333066210ac21683710a1a0a722bfc41d0bbd153624a85498a2a04ea2a2c4c5073914fe1d483848a6f3fbc804833f0c5a0572229c64523510fe624c867487ab11d421543af84ea19da1cbc2cd04a2433a1c9c4e30eba424c35e828d01ed0e36271859501ee291435e436b84ba17f433243298a2e0bb432486e4862f05d42c1880102b90c5624b84a5015d0c4e2538676861f1314216430987960cba117c4e709da10b200bc017045d040600b81008603005c8d9429f802e45f2149c01705250a7600b883483af005c3d9417f802e434a0acc01721ad04ee00b854c8213005c18b4031853a0be414f40178062005c2c4904a819340a419e4083844e03da032ca530c0900fe14d8aaa806b032452b4017802e00fc032808306120c046ba82970512211c01f8065010635d414481092009005e01f8065010600c400b803506120c046ba8297051204ec09a855d072605640e38cf9011e432c69041598062005c01a81350aba0e5c1c983d102b105160a28b8c82b3019401f808f1a42020c14480350df21bd40cf8765101a2e446d7864b0ede19320a2cb8f0cfa2e2209dc03f0062005c01a86f70dea0c4c18081d121da2e3c4878b8d0cfa15741c985d481f30fe42e540658106005c01f80350df61bdc1898309060204ec5c080650aba04cc0dd829711f2254c2c8895680cb020c09d8b81021200c4184830100ca19f407c81450b220e3414b884718310196041813b1702042401883130602075c03281d102b20e3483281a118310196041813b170200d437c86f502fe28bc032417f8df61bdc184830102fd019603285cf170d075e041806502762e0437d86f706120c042de817f852e30b20acc7950bad04ee041813b06120c0414b87f105122b940ac85cf1ae505660418031098e349209dc017006a1be437a813b0c9641240ac413b88ea04ec0acc0831b6643d4421410981062cc45c2408381062cc44258db681c71dec19040839b56042401f8db10fde1fd47ff87f9002e0c4c1878309060205640bf835103ae354404185cf0b02449c2cd408386260c3c184830103ae3544041803f1b62038c6da87f7021205643f987fb0e0a005c2138453176e340a0ebc159007e36c40718db50df61bdc189830f061204dc0d381bb1af608d4597417f802e0cba0acc109077a00c2084cdab1b1a020c6cc854f22021eb42a4854506aa0dcc19f845500620c7c19083a1086210a42638ba081c7020c2a7910114de47241b58d8c810736ac04180e31b6e195c09d8db4810700fc6d880310b9e3ffc3f78ce30fea15f41a88ceb19420fa486681c71a0500c6084803101060ca40ac83a10d610566018808302b2209463f4159865200c4041817f02b236ac00b857f06a2197c66e814506260c3c6a981950b72075c85d8749209e1fd42c187ed010600c419486270db1075e37d86f7062905fe018808306522a7c0bf81d7075e43cc6c6417f82fe0ebc041803106a23634041803106522a7c87943af8062020c19483af153e005c19783511b5605641ea81a1029e05b429f43d58062020c1948a9f02b21cd46d543af82b200c404183291b56005c5b386fb06260c3c0ca85b90b9e2bda0ebc0310106005c0eb8daa862b16542c98b148063056437d86f706260c3c0189013062a00840998135161e0f540c683af0082331c47788eb0b222352018c3290a9200d429b80308bb3142c16f90da875b16ec1d6417f86521be40bf8c388b7336ac66e81791aa514fe4ad87ee8a5f298454b80c71821033e51f8a7d019e29ea1eac6f70dea156c34f43af8dee1bd418483010ab61a840708294872b013c026865c8673156c34f80e70d410cae040801a862b00fc809813314510a1607b8751044f1c8c39b4159810600fc6d883291aea023c8238d20828b3034113413b802e4122074c17502b5020e19581090106))) (q (q (ReplayFast.packedGroup 6 0x26d44d584490d9d042e13e8d08819702dc03384ff00ce0b4401b8035025604b40778d1f195e14e409881210a960c4417f80cb0e8e178c4d88143075a17442e98a65136e1e4c4d186e9090e19244d640cb806a043403340b780ce0b4427f80350107135c03bc2a7053100de01a812b025a03bc033803700ee345c01283a1108d01de1d08d1f026204b418383110752343c02481a10376010c2b48021065e337c026819b0eca400c7f780771a12020c05b8d2680ef04c4097801902da01da041c5470a960dec23e8824806f04ac09680ef006a347c03381310a96150409780370342069c6828049008200840128cdf1a2e42a4026804f029e0e143dd87bd1fde020c0548d09016e092c69340b78bda3ffa041c16d055901de2ea82ac806f00d4095812d01de019c68f80371a2e0e5466f8021072a337c098812b00ee0e1c3e087050196066a03bc083072a13fc03b859a8107201c404903f0e0a0e1405b819a80ef1d4438e8747021500de1d7812b025a03bc01a8d1f00ce32bc098812106fe0e3c01b87331a1e020c661828509fe066466f804d00ee066c3b487632202200c191831f0b3a136c24484b083330dfc02586a31076344c30e879d20061fe40cc859d0b3617243a8876d0fb50a1601a812b025a03bc0418cc31a3e04c41c787331a1e0ebc01b80670a8e152c2cb8cdf1076344c41a83750c3a29743ce87f90b3a166c2718285054e30222cbc12d025e01340cd8769220228641914083825604b407780351a3e0c44183838f075e00dc0dd806705fe00142ea8d070d5e337c0e7804d225a1d8c401859d0b3607bc206807f0b2e29345c482a909c6020a2cbc12b025a03bc01a8d1f06220c1c1c781bb0baa341c1d780370d5e337c89687631006167400280670b2e170a357c12d02621ccc2a3854b025e20ec1b9832a8b87341c096831105fe337c0e7804d20fe292c3b184d7100616742cd82b503de103407b8227844e01fa1c7c3af025604b4077803500ce1abc2e188f90da2337c027838f16751b4647c8ffc8d5f1abc014890300051abe4818cdf009e0e3c5aa45c380ce13fc168837f025604b407780351a3e170c66f810f0e7a1f642e486a3210e066a351c029026204ac06545c989aa1a1425a45c3806a04ac09680ef00ce347c026819b0ec6200c2ce85978d0a165c2c48d2a8b2f04ac09680ef1a561aa435243af806a04ac09680ef00ce211c010802519be0e5468b42ad82b6341a0eac80d0b89050e1ee8bec80cf04ac09680ef006a347c05d8066820f041c342867f1559041e3e58a8a816f06f4098812b07a202da033c035025604b407783070a96150418880670d9a34ac2f18a8d154e1a145584067825604b407780351a3e041c03386d1028606f40ea86a90b921a9440988150b1240fc3828d1710460e1214dc2f70e7203da0a1c067020e00d4095812d01de14e4098854b0622178c54e81d50d521a942c4814307e9075668f81310da204b414d85c280cf041c01a812b025a03bc29c81310a960c4435386a30bc616243548a9d07ea019c0a1c02100d5019e68b8d1f026204b403381430742010a0a1c385210a1ee2083c035025604b4077854b06220bfc1e88143055a178c55985c11502041c0ea42ad8a960c442f183d1026204ac4de82ad150202de03880b6855b1b4468f81bd026204b42e2829b9016200c2cb859907420684024414387a200d4095812d01de1aa435285891a2e0f7466f81078042210a065c1bd00d502ee2e78d1a816f014466f4035816e035c01a40b7806a04ac09680b7019a290205bc0d3006b032c2a58311017604bc0658a2b006a30942498263151204b452a813113f20484183831103de103408380b7055a0ac45e78b3d21fe001c0a18ae0820f04bc515813113f204ac545810705b60b5c1b28b8917e6001400387b315c102de0f7881e806b2a24065812f145604b409889f902562a2c01a8547153202dc12f825504b62b845f98bcf14de2a3c6118a39081a142c1d7812f145604b452a812b151604842f886130c1e307414d84dd091a1aba544c0cb0a960c4437980bb8bc6308a05bc0cb157e2a64544812f145604b452a813113f204ac54580350a8e0c3409082f7219e28b43ae80b715c2001c05d8c1d155e19da05bc0cb157e2a645448035016d2afe0958a8b025a0b7c16b8a39151e2fca54cc12d019629540958a8b060e150415682b5179e2a6414d40b7825e28ac0968a5502562a2c2a3812105ee433c516875d075e2abc60e848d016d29f6516849114f92abe2f8860d0536138c35d4a89826227e40f78a6f184529e62a3812b04be096c53c8a850c260eba42ac547061a04ac43088550dba189433985f10c1a2a22554c53905fe2a7e31e86e89533183c3674a8f8a720bfc31f86e895131aec5554a7d801202e2065c0cb025604b4521c0d1148529ee3f08a778fa61172538c53905fe1b9a01ac6790a720bfc373803494d729ac0638aa89443031c2718aaa943b04ac096812f1442031c50e4a6f8a960c442f14035825604b401a8a3894db1c8c3c840358a820c1c33c86cd14be00d40958a8b025a031452a4a6584aa29868a7811094bf04ac096868b0cfe00fa01ac12b025a19f401a8a8e8e0328fc3804a5986aa451a52bc1c70b8d293e00f808c8baf0f740e485d6947f0d34208834e945f1614353433ba222) (ReplayFast.packedGroup 6 0x3f922cec1410b3a1d2e3fc874a875b1aa41d64811878e022c02244b3850e12ca405c2e102110f061dc83c090130db400d48078aa211843ca842a8fe302f405f80a502d205ac0f981948a930e7c51485488fb7023c71583d71c511f2e1eb8e888f73111c081809e8f6b092c0b447b3857201223cec2f10dcd1b2627486c88edb11d432841b9837206c4084475786ae371a399c41507ed1cc60e18d768e0f023c73046eb87ae1b468ac84550d9b211421746bf851a3fb21cec4e509da0e72357c08f1cbd1a8e24f866e8cfb0c8481883888c8b08f4565463988ca1876220842a8bb3119421545d19c4617260478e4a8a9b38840478e38872713141c9854d073d170e24f842a8b57139409d45a9827e17fc2c145a182e6087c09f45978742307a2a2c3550cb11506793879c8a6f0a24259452f8512067226bc17306aa038a26ac08f1c4512ce0d3905d201512c61ab817101c50f061e0813a88a717e41cf43e183ee073a1e7c12714c900fe093803e8787048c2ec4101804604021d7c1290fe10e5e1518396875b179481643ab8bca40da1d2c2b50d7d0e36159838c81f7183c07d40c5892603121cac4e3103906462b28706831f0644185818e872716242a240cb8ac6032a1c7c02910750dd62b8834e868b158c408434385e625aa189c57106990c3613b83128613126422942ad8ac20c22141c2e70dd5096e1aa81998a6e160a0b0c35d0641020e2f580828263338c3ab41218ade092c0b54107891e15d433340fb858609c4077c6cb0a7619da066c1f1039d032e0db814e818b098c33340678ada0dca01ac067006a035c01a8067019a019c01a812b025a034c520403f8926098c6494035825a00d452a80670256290a01ac067018a00fc01a82830195033e0b081d0806b04c40958067018a031c01a812d0de61bbc0cc8aab0b4a169c024403f826204ac03380c5018e26ec01a8539025a0bfc0f381ef019e06642d085a7007e1a94373403f826204ac03380c5018e26ec0f78199006a04b40f380cf0b522a5c2d38a21007e0a9c2c681070f6a214c39c80fa819704ac03380c5018e0a9c50e8121025a0c1c2a080ef0a46149c243848d09262a9455180cb155229e451c879710aa19e452f860d0d9503be0958067018a031c50e80350b1a04b4156825504c6096c54380cb150a2a3c51c830d007e288452f87b51092215c1a18503154a191407743438dba1894077430d806a0c1c2a0860f145e1b2a156c1310256019c06280c713760a9c50e8547024204b42a58791219e0bdc3e48a2d14fa2a4c1ba830d055a1e2c27084dd0a5e02e45518005214d0ab603380c5018e04ac5498521009604ac03380c5018e232c01a858d0a7204b42a582ff07c22a6c1fa83f706fe161c1a18345154a140c51c86e70d4a0ab41d88a96861b048406282a7219e0dd4098812b00ce031c18689ba86eb04c40958067018a031c4dd82a7006a16340968407081a14bc0cc85a5072600fa186c79104231c8c03d40c580ce04ac0628a8a833304ac0968a69018e2a9a077c547061a19d2065c0670196309201fc067025604b401f40cb825604b45354067806a04ac09680ef0196161410880671a2e0664217845508e20e946894311804a0e72156c5850b56157213ec5e10b65084629c82ff0dd200d451780ca833304ac09680ef006a032c50b8d230bd234220a2cfef0422057a085c475085d032e065812b025a03bc6958539060e150417f86e709f21b2c0858199055a0514345827c855b14e4098812b0a96071c66f80710d460fbc142c471085d0666095812d01de349c369819904fb05143428bc2833304ac09680ef0a7204c42a581c719be01c4351883307dd042e095812d01de152c1888d090512051461485bd0bc2308a065c4f9025604b40778d2b025604b40778d090512348c2f381bd200902ee3158c2e816f352c2e540838da618e203bc58700cf00941e1839c806f112421640358a9604b409880670342010401280210a7201dc1fa812d00ce0684098812b01de00d402080251a2e01241d083850f7641ac0108cdf006e27dc0cb805680ef04ac09680ef006a019c0d081310082008466f802507ba345a033c03700ce04ac09680ef006a347c09880830742211c0128d17075601dc4d789f9054e0b4405b80f714161cc4284908280ef00d4095812d01de020c1d08847004a345c1c08d1f075600dc0338131016e26a403b89f6816f020c1d08847004a008429c854b07e901de16884ff00ed020e01b812d0262020c4fa8a05016e269a041c307006e00d4095812d01de04c42a080830d9a34ac05d8a7101961a1433e89fc819727ec3458a1a817700d4095812d01de34ac01b813113f20a246844083810600dc098812b025a03bc01a8d1f14de02ec5084083806e04ac09680ef006a019c0418131025a269433c8d1f033a1d8c40180cb056a1672065c131025a269426b84ff01ee1cc43eb84b28107019c27f8037006a04b4098812f05a2032c041899e8197019c27f8679006e00d4095812d01de04c40658d170e66343c537810b09ae0a9c07b84b50fae1cc2085c2d109fe19e4098812d1362042c25a87db0e1e0432085cd1f026204b4183854109aa13444da859d13561b3c403860d220226cc8cd8d1a81970c1c01b8035025604b407781310a9615041bf83cf016e042c06584d509a2)) (q (ReplayFast.packedGroup 6 0x2c42fb842e976315c41ba8a3f175f143c09d402f817a00bc00c4ba7817a00cc04c4ba3822602aa33ec35707b219f258ec0ed05760a5a0eac5cf03aa1fba50ac0bd0155211670c8ded043e3812404c42b108a10ba399c4490069114628e805f082a047c17c82fb05fa0bac0468c7d142a10540468733198a02f440481030132026c2288234963324ec0014809817a119c001813b0ab20db458c8808806b00d4215415ba0de056a57cc1750ed500d601a8af8908f00d44234661806a1982277c03509dd2c6e01a8b1c8a9300d42a4480b806a2c6a403c03510150f3601a83cc802f00d400b43e7806a0f9a1c9c03507250f0601a83c0837300d40dc41af806a06ba400c035100117e601a85f88b2300d42c84301806a0c0214fc035053d0a4e01a8292853b00d414e41d7806a075a308c03521c504ee01a813a821300d408445ab806a15441a7850f147e10ac40385aa84eb154412581690ca209d4308849f0ced282637682d914112a3e2e68a8e974315841984aad8abe2ab25cec1a1236d2e6e21890328eb70d44071415f83922b0a080c75b02bd00d608080348f571eac4168aca952b01340288a9485ff0bfc83f4b9788aa27da5c8c44b07a92e3e24982630e1a1992571c58515c51ab622483d48a9717ac3564547838e2b0a29cc3dd038e2e421edc5ed14b10c5e32b8316860f44b417fcff120a504be2c28cca825b0f6c0cd412b83822c42080c12b025a04bc0558425013500d62a3853902560c1c2a582ff006a040414a465d83860f5c32e4b8d84ea064e0fc81929713127c88d4b8786aa444a5c2c02900e52e0e33a83f90b852e061ef85ca96ff126c250842a96fb42cc1b94b799ca20f5c7274b69851a0a2475144ef892a13bc09d4b6780462fba3efc2eb015d05de247800b0af605dc03e47d98702134c3ef87d90969036606c811e96cb05f43b0883c96c7222c001484785d2211a06fc0df00052d6e45f80028eff0aec14a4669970619a2388c5710ba910de23a9194844b05cc1aa8cd5067a437c3d287af09b2413c3f29071027e160c0ae82ab04ae122c2ff8207044a1dfc388843696b30b6c087480b84ca202a2cdc59b03352d5e3899101001e0c84059843101392d560b8907c8be707642f9851d1056180a5a8c46f085d2c761ce8b1c968b139c1c584cc967b20345c84b3b8da63ac2598c26f01512ca61518b28965f10842f04b2984b2442a591c5b30b5e0b1c27786ca963b12542a44b1b89ca1254286813a963310541a54af995f20cc2336c66b0cd92c5607e80428cdb19b425380af01562c4e175824c961f00c4584c29705ca03b2581c00101fa03b257fc5170d4d2be619985f908591986198832f092a198257bc0eb0a2603c2574c2891bc52b960e18c1495c308cc63349bb86ae30121e7c2d7079d005e2b3801687871bb41e1470b826a1c2a4d6c9bb13590e4e2c48392906f179441b43a58dde0e924d3c02b134d0e3e014838e959f03f40754abf84de08d2559c059095209ec08280f295630ae414a47a78d821a7a1c7c7a7071d0fa60b98b02871f00a41f4838e955f04d47fe4aad8d8242d2555d0cd1a220cf24d3c589134d2aa67cc8b931f4d171e0e1815b0af2171a294c35502e614a2553c4950ca12a9610085e295471b042d74a9d83fe023251dc5170dc516563608a170d42165417e8a3a8d5b1b4c3564a9b84ce093254cc2f30dd12a5e00f801b152707fc0c64a8f834216ca53cc6c114f2285a546c6c10c412a2e0b6815c951305b40654a878fa2117a4fdc1fb10651d2e3a5813c8e6b0a3483f470f8a2e1b9a1c7c34b071e0d3a29bc21f0a6d19ee4fd864a81071fcc41680828bab175433d44538e1e21821c7c38f07d2114c39a4a85846630040a881a102da34da4efc1c31fe919ee33d89df030a328c0b4815103e20ba440c810895030a247624a7d9cd6179c7334a798d3e29c617386e894df0f741c24a6b8c421864534c27107f129960d08ca294bf0d441a44a5d8b12157252ace690bd639aa526cf590bd63d5a525ced3148717ac76a40179946277c0f880168b17070c2c58fec94830bc428d4a398dce194a311c35122050d8e31183628b3742242cd43cd878e0f321f6c3ed10b128ae0d3819a9443352429f43ed875228821f3c3ed07ce04ea510d101207e443418f4a1d85fa06ea50dc1c11aed28661ee904294233ba42af8eea94170f745234a058d7629143af483982e6070c41c49fd85d2073a4fdc65105da146a4dec9bd0aca158478049f984d619da4fbc3d921e21f724fac4550fb926f676f855f1db91cbe39780c4936f3a8c2b18ece936326dc2b189b09377159c2b28ea4936f3a942b08eac936b0f4460949b39df6157c77c49b18ad23b724d7cf210ad23dfa4d6ceaf0ad23b7a41cc8391aed26a64d487ec9357427419e414b8326052a4d4d02f16d5269e265839e90b3069c42c49a5838e0f7c68e49a38e2e01624cfcee3050e3e124b5c0810031240e1aa8dec91f33c7c0ba8f0c8b5305e42d4485586ae0cf23a5c74b0b3504c62e381311aed211e0fa81088b030d54827902f0fca04f45b585930b010f361e6813a908b143c676484382e605c46e3483b81fa026a41ac1fd04060112419c2bf0375209611a82c10135208e3cc81608eaf0d543ab481f856e08d2348c6ab0d2120761eb9042902b040c04d47f98952) (q (ReplayFast.packedGroup 6 0x40fc19f8351065a0e84001838707223bca64cc3db026e16342b5808f181e17a410f8c95868e04dc2aa855102da05e40b98c9502d2090c225842b0fe22096412809c992f0b0411a4c959ba6112c00180bd013600b400c4c9382d205b41a34c9198ae3ae413a8eec991705cc644c23d18f131ee1ae8c7a94a7294c1d54c878cae31fa642c5ef0bd23f72368c3d90da1320e0728a14990317bc2f48fe098ff0d740bc813f141a160a626d101189931ee11e831698ef11d463b83d48edb15443b64c79a20a04fa63bc3a9086210bc254903298eb0d5c638c54f18df1eb488086c3067d29661aa854f14b24404361c4550d860c825cdc42b09522e6a3adc75b003531b6182830b046931ae13280a898d30f5c66a4c67875226a227ec3a909f931961eb83a919a92ad61eb8ab498c717a42a746b58d6a2152630c1c72009317e0bc8346987f131c61f842e8da3153c3d686d08dd7153c3d686ea8d231a441c4427588ea09d41ea4c5d8bde17a47e14691a30a1f72105c6ab0d22082c3044c5788e616aa37ec5e90df93116225919087b7303c1ed8b8b0aca1554047847308ea13e476b8ee1095217b4622911f1db131162aa87f9a0ce12ee8098e2687b7311425d8b8b08aa023c60783db0752314423984751dda13e42f687f887b70f6c2aa911e87b72e2c23a8473181e311422a808f1dca0f6c77a4c5388ea11cc7e54c5186aa43dc5b54c4f889a4642626d03f230d31162b2808f188a303c76d4c4589762e2c2aa808f181e13e423a84a91dfa17b47f2911f1de112ee2af808f0976303c77c44bb971611cc5c5855f08aa17c404784bb1dd226f423a83db1e0512ee5c5844d232210b46ae850d09762d9a621c54f06b645b2620c5ef14b130fe2a984c700562c6c2164b658936026a396c1bd033516ae2d5842e8e13140c3964227844e1c225a7c25302ae0902204c40b081227441018b4e8ccf15dc5b28666987709cc0c540f789c60ad407b4c398046008408f42558012095424880b88dcb0bc43724c3789120c6c85e43638aea0d8c0834c318c1a19da3d8c47308511cb631486dc8ce71834339448b809a078403e425d891609721d7c3af0f621cb2276c4ed082e04ea3d9c2bb0f6530b625382770ce530ae31e91408d77426c35d4c298272309e86790bf035911b6236842e82ff103c0bf474b8b9e1d2a612c3d7038641d25f9c26b04ee2f0c5f94c1389463036208813a97e72fcc07a826b04ee303409d8c1308ea02ba444c1331112224c4468579108924fe5fc893f10c5308e48a89790b7a25fa60ec6f5040a1cda496c55b00020e7c4bb892d0de911de23b834e983304d41858c1785f6074260ac019083e007a436c9410cb621b2609c5430cdd1f6614a82970d3a030c33c87d911d1304647588e30b7623c2606c27704d612640574c0b882a10444338c098012237a602c95d083e21d247cc8f902e205e47a8493f80162232496c93f125a08144a84c0382e637aa5f6c13317d92ffe6ff83551c012ef609a8bbc97fb05cc6fa83551bed240e6f489031bcd2fb65f68de497f3001c006887097e709c413b844d01392fc628b869e97db04d45f646638cc62fbe1ad835d1ef12fb66f98beb82e638125f4c8d7027223ca5efc8a111520cdc4524bc3815e14640544a9b826a2a6a229c10d08a61b72332c6f303da442a2ffc5050a16263212ec5ff04ba1992522ca450a3a14540588a450a1e14d407a85330c22147428a8bc3038604d4000855b0156232c134824d05c2243c07986a7050e0a247854bc3826a2f0c5e7c0b101560b848de4a45948a04742378a450002232c0394bc38002156c35380f317852c76000803105c62c72522c13503a629125e1cfaf0cd23b4a522cbc3148a2f0423c8e82978307045e04bc3948a15641a78e8303822c3c5e0c3dd122929165228b0f826a074a522c1c307ae24524fdc0c10275264607a8559069a119c1f3498f84d20bb41264985893a45e2465c135015646fc058471f88561434216446b8ab211ac1a7850f085d1af620384df00f61af43ae871e915731e40a048a7812610aa451c0010ab60ee41cd887b882a010a40ac8eb11da15d446f47df8fbe047a3e3c2bd052d1cde4ac85c1121d1c0e23a8342887704cc5b481331e4a0a1c75942b9800204cc15c843a8cd312bc14689508877010c0fd81ba81eb10ec07a45a7891e097438185fd0cd114c616381330b4e07f40dd422f826a07c40e840f581ea111c04f40f5845e03d227aca45072913ce00082b7161d13c610185e2899f000402340f581ea0004023843b978213ac216426f8386243a07ac26f01ea13c427a86c713f509be5e08133215609bc40a40f59782469c07a43a5924226542df897c81eb03d41d284f309ce22aa1d2cbc10aaa17c426780010666040c4fd80430136229c451858d0a6210ec45040f5978215542f884cf000203d404d83a51322261427390d112e227ec021858d0a62259421dc48906360ecc21d87cd0f8d14c629e853b00260df21d2c0f5057e14c40008133074a1d7c2c687370e7220cc391885313f60bf40fd81f103fa0e54273887b1236263c33c8751052e012c02680f1023e232a3f0d0950fc12f06272918a8fb313ec1fe87d893f70004099804313f6011a5dfc2e522fd2ef66fd8e1b047a3812333c2610aee199a5dcc44b006917de09a824b08ea) (ReplayFast.packedGroup 6 0x1344579460f84e2183c11a44f585be1b7207bc4f501ed2b2e20c813a954f1eec8049158951b0ed409d4a8b8abe2a32541c17318f1294e287851300e51e9e2c287a694a308cc6008ae1171a187a509c02907252846221813a937b1794529422783ce089a4ddc565177111de2b68476936b0bec18182969367104420f806c936315742b6837a935b153c1ef8c1a8d870d54361913091570f941cd482f88aa31f2260c4c108d9209e2ac80f5069a28fc18a813a80673004119844d0066027a40cc28720e904be2b7812e901f1434266480787be2aaa3ffc379011a1fe620d85b28fe3203c4da8bac8f3f316c2fa477d8a8642e23b6c51310551d6e2b684710e9b10bc2158749869e28fc28784e50f2a04ea1cbc2a3040a0e5c3c3828e83cb079415582f68cab0adc403445b8f261f4422d46458a1e103c09d4609804a0e4a303c49f154d16d62f2817a8b530d542b5c3d90679154e216842b096e118c09d40c9976e0f7c06443db8bca0f6a26bc265049a0be411a415d82e61fbc3f68fef209e1d6c0ae44b1838205d480c907e848b2fcc1228650888f02f405443db8cae29d21bec09d04ca20921afcac70eb21eb43fe429b838e083e2f7835e841717b41054187830e0d32105c23d15c9061e50a80ab01820df2016cc0f0416315c047802d05620a6c1ed8187041e111c6318ef2888f0a6c1058c0f07b6023c63b80e32339083e6378c4d1dc9061e0478c0f0416315c01682b106fe061c637820f1ab9061e2a78c0f07b6023c2f785e901c63c240a3c4750bf500b622385ed0c4a00b42aa800318ae0a6c1058319017a12c422a846f08ca1d240c28147030e062404e8099233a10942b580a91872155400185530416303c04782e505e6135a2b5c5550006154c1058c0f011e09340ac82ed09af1a9c012820f1de2310477b44b1885631f450a84d705d606140c4824c888f0a6c1058c0f0aaa023c2238efd08ea31dc2178c7d142a12c477844478416315c18c844702da14a63a485d909af11043a444478416023c607829b088e315c2aa8eed017a11d463b80af015610bc77284b18492144c67444478536082c1aa8c6f0ffe45a21c8c23715150a6e04783db181e154c2a8802d19963be478085e90416315c52c8ee8841f009477240e38bda17a4783402d87b6082c18c856b18ae082c6078555011e038c10d820f06a20ac400180bd013200b400d420f81c6083c62b820b181e023c14d8c711d4d0a6e071820f0b1a315c1058c0f011e087c6388a1081c716341c8827518ae082c60783db011e0a6c7578a1113663c1c1aa85ed01c6317c6ef429b872209d462b820b181e154404785e905363aac7538eb106aa195c63787ff104e20bc2c1860702da10c40b4842b046e2ed214dc5e918ae082c60783db0aaa023c14d83510562000c05e8c99003e006c2188441088e05b43be813f07421d343fd86090d5212c4237813b084216d48408ba6896302f42178a1500b6144c3ef42b185620d5485142b1a2463b9a14dcc57072205541058319181e0f6c04780e306ee0a6c6488ee7190e3762071c319017a3264218844101c605b464d429b8bd20e4413a820b181e0f6c2aa8551011e12c43f88c2d085610c4049809501c60c844558bd914a205b43d1879f03ca1bc41308125056205a43bc87fb046e028430482191506138c168829a8963000c258843107570eac21544b181c60c840b6879b02ce402419f8455085e02ac28980630fbd0e461058319181e023c62b839109ae3a84753835518de1d64413852908621104258815d20ee05b43a48dd08963023c60783db1d5e17a411b8207047a181c2588eb08a53082c0478c57181e3a9c1ed835518de20bc757842b07aa11543228eb089af0f6c1058391011e303c32a835518de1d3c3ff84d70856326422a833f0f4a40bc19085a902e614a43adc207027d16a676085a91ba5135e1058655011e0f6c607835518de1d643a78c57063210c422084d71d8217a410f8c5f027e374c0b68749817a326a26bc4d7040e31ca32ac08f07b6303c62b8eeb1d7217a410f8173191604fc77687490e9a0f547f787fb086205743038237096319543b6439198ae082c18c8c0f07b6023c77d8eab1d7a3b9c10f8391085e10ac2728431088212c46ee80bd142a326c28987df02da04ec043875a8723315c0478c0f1dce0f6c77d821f04160c6422a846508ea3bf411e89bb1bba02f464d816d18f1082e60783db0aa2023c10583910ad23bec755821f089610ac1ea8c991dfa37741d58ebd02e232221d5c7f1013a026c40c8c968723082c607808f1db5082e60783db011e0e444d889ad0b1a17a462b83ab0ad63b5c2a787ef0f5a20a4105845508ea0cfc770835106b62b2c6eb823d017a284c75b420b811e303c1c889ad0bd226c41d587f30ff63ffc8468c571dae1554217842b095210c41058ee30bf61fe476c420b8bd2082a1d5cc570bd2023c1ed8c0f0ad2112c753842b193211546218dd08723023c1ed8c0f072226f42f4821f137a32541d58c5f1bad0eae62b8137017a32642188441193605b409f87490e9a3fbc3fd83ab0c0e3b8432a82750eda451475b4c9b803e006420f8372993302f4216842b013a026c23782c109d608d41368800872304dc04783db181e15542c6856b193242442258c57095210ac1ea8eeb08aa3c1c2f6854f0f5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6c41494493915a22742df88a4891b0bf4558443983fa1782141c4e70a1a04ea120c4a306e5089e28680b080cf2ab42c2855f0d8216c420c8619044e157407a80670f4e090409d866b14f10906299824080cf157c2c282270aba03d409a806708aa2ab436085b10832186454582830d420adc21c829521420b9405844398986038409d84a701350a0e22a85850abe2ab436085b108321864288866d0275089e2c2855f0d82186411386a50d4218ec14142278abe1b0430c85850b622ab420c8a8b056e089c25380ef0c761e9c273813b0986136a113c067044e0b9417084550159089e54582b70abe1b0430c858504e210e411387a68873190414a42318212195417280ac844f18ec33a853314f1019e55685850abe1b042d884190c322a2c138823108fe019c3d382410cea04ec31d80f50ab9019e11885270a4611fc5458aad0b0a157c36085b108321864138858d0be219e4273813b0a22144c2868067191a2a8464786b71092215c33a862509e9019e20c847f09ce04ec28685130c8a14ac29382710be219e4244848d044e1adc427885110a61f34391873908720c643af8067012200ec5128a1f1462268402781e700f5019e4548a5b0aba019c69f422784e231245af898b146a34fc4d88091002600145338227141d08c654582310c162a2c1188aad0b0a157c36085b1083218642f886790c1e139c09d84a7093219ac249855d05061a8426d864181c2026a141c58505061652307c5850abe1b0430c85f10cf21e9c50b82e70dd218f431d84930ab9182e55685850abe1b042d884190c3214cc30582410f4d182e55685850abe1b042d884190986144435084db8bc20bf414a44939302262c48082b309b61aea062c0c509261c322d1c3df0a8d167e8b683588733162426283988a770f748cf85f489a329fc0e38b3d0ec912463f685cf2109117e0e38806804b009466244098466027a067c1f305d2033a203c0fd218d100e5638ff1176d0ece3608a72861b1a2c2e542d9838e2edc6a590cc85ab21743e9845e82d705ac0c6427780ba1b62129c1290fcd090636f8b070ce9088e161860e80e301c400085e10446177a11fc9351256170448542238b4a20d2038c53b00e21782103c3ff0dda141c1d940fb81f6240c1ae83571e6903ee6f38f2b02ea3c3a038c07101f60c2c1fc842a83cb1f7c055414d8912124451140fb8c1a1a8a077c4a704ee19d2038c5510c4a18ec320856f0ada190c2f085df03b607f40fb8203040216342d2830d01f603bc2f8866b0c1a1b1c5be8333027613dc038814d0446079455c8ad315d62bbc56c8aed1382094415584d90dda1204094859e83cb088c0a684f70806079455e8b0515ba2c2c56489c715ae120c376812904a20aac3c58af50b82143c57e41e58636081c11f81e48447088c560423f8dda355c6be8d8315a207241ad8cef1fe63332111c2d905aa2b42103c123025226e44df89c90b8214744e241e589b2100c27b8c36829b13dc5738af313862b545628afb15b62aec24481290816094415582d50dda1e2c57a85c10a1e2bc2038c4f70be215440a681db0482168c12981e5040e1bb416c8223167e2cb44e88b4b08122c84244812902ae2d0411f84d1169a144c2878071152a2d2419b8e4e847f1f9c3c58783043a08fa111c2d90dda13dc26c8223139e2d0c58f8129080e12043f38783169d088e26c8403063630dc0948d5502ae272a103cb6116562d1c5a989d50902055c201831b09b204a46ab90bc83cb13dc10381e5187a2e7c1118be083cb094c305831b0f0204e45b989eb05aa055c6ab81e48f030c6c2018d3d1a720eca305c4d904a6280c5ed8c4b173204a420382ab0272120416a81571a6a1e2a103c25309ee1bb416c82070c161e044ed89e502ae0aac09c8d31184d1e0626c82530912100c18d878113ae055c6aa83b28f030aac09c90c48c1727fc4f389dd044704e40ab8b40840f0b64376825309ee04a40f282070816002c1118b6f00fe1c743c08b4e844704a416c86ed04a60aac09c8a090f2e2d04857886102ae088c10786dc840f094c5e882ab0272282485782070445079609484d9080e0ecc0f2848117ae0aac61441e5880e04a43f187e70e461f240f2807b07622db4025805106fe07645e943b389b212241d945a38b46278c5e68bc717962f1409486ed09b2100c24083b38fc61f241d945a38b462cd45998b39139a136420186ed025230da2d1c259055604e430586ed0b462ddc5ba89d909b2100c18d848902521e2c36b8f308c1727cc5fa8bf70816002c1d987c500fd168e37682dd0b4627b44f7848909b2100c18d90c48b470b743768a00848309045fd8b3716f627c45e486ed055604e416e812904b2309a120c551029a094c30585a317ba2f945b889e908060b640ab800b00fe1c743c082408b47182c4f089d3001600742d149e1855604e45a0815717562c944f04b419e1e3c541aa8f10964b0b643768253140304a4613460b84a62d046238a0117aa0aac37682d9025230a22d1c90317fa37ec0ab8b2502722dc22cfc4070f150c362f08551040207f40a785df0d820c342f0830b0cee127c182860f013901962f4821f00c914ee2f083050616182c33b853b0b3e1b3a077c305061603ba2cfc59f0b461572305c60b0aba167c2ef4b078616178257acaf509a613645834af595ea) (ReplayFast.packedGroup 6 0x138c53d8501118a103c2098411082a076446188cd11822194025858f0aea196a283c125117e25544ab85050de212142718a7a894703bc09a86250162263c05541f583ea073a14ec29d0161122e1ab88de88a704d400081d103a607d403642a1826a04cc54b429da27203bc17680f5026a093405586df13f5022607780f5026a02c405582ed04d2093436f808902ef114c09d408981de02c40558269142a23241768135049a189431f898902ee246416d83fb0de2048c0008133011204240c582a111ce098414e87910f2e1c8c41e848b130e128c08385ff1366257a245cb2f0d6221e44af800b0915022648c850705aa239c04485ff838e15fe09a81330afe05d40bc8e3681130004044806a8aff04d40998e4102e2394a283c1350266063c48c8559147e23242aa8135000204cc47384a30bba15fc209841912be25d4039832f09b6014c6e344a391ce262409a89870aee0c960e18dfa82ef0fec11b8135000206f40e980cf03a207d40fb804b136601b447381db10f2261c4af83d104c205dc247800b185e199a151c1c705450b2e2aa813305822b7c11a429d826a077c0e8891881df03bc283428f924618a448f425392b218a44aa40ef851e0a7409a855b0266232c05880ab04d202b412686a105f20bf412986c1037603bc32082cb0c520c944ac42cb92aa065c48f4253826a0a7405880ab04d2093417e82cb015a232c251828f04a617fc0918133185a135c3168a15031619d4376862912aa247c47682870c8919d609189591246266c47882870de219160ef9083165118b649a86291261128e14e8253051e141c25180b1026a04cc5c580ab04d2093405688cb05fa18b42aa9195085610c450a8bb90126062c33a8f0d1d4619144ac80c7116519d609a86751eaa37cc7a58c9f06ae308233ac64512b222cc47880c702e23752322c6290386247a320c9090c52241a316c55b0d42129c339842a8a4f18a431689448a4b266c31889428947141c147829d026a156c09988cb016202ac13480ad049a1a8435382f905fa148478d84a3124618a448f8c2d0d823e2c0dd81a711e5128e09a81c31e9912062ac834d09461202283c98d053a156c46580b10156246413480ad0d42253c0cb89010a6216f44c34453818202aa151c1350386392a147c0b1053a141c09a8f5704a619e446580ab04d202b414780d104dd0a3e09a80ab04d2093416580ad0bfe00047698453021a03ac4ac873d01221e1c49a82a3051d14862ac85208a0f141c2154521869a129424045078162156c28386a104a60a7409a8679015609a4250824d0ce60b2c04785ff08a604344c6899b0e7e121453b4507853a097226ec09301d9120607a8559147e2ebc1a7425384a6231c46988c90a060a742ad8679119602c405588b904d2128416e80ad0d4219cc4678629090a1c2453b885c84a70a742ad848104a609743534481853a156c12e86a0815b04d4056425d826a2f3a129c8c911a6000433c869916b60b4c12988cf0c521c2442d885d2126430c12e88bb0156024444d82a709ba1ca2129c8d300021a645ad88c9053a04d40998bf304a618c445e824d119602ac17c82fd117230b436081bb032e22da129c67911a6232428180010d322d6c16986dd10be1204376829d119602ac45c84a704a6170446242538a1e03d4322813b11860fec20a84d904a6219215cc09301550a7614e85590c9610ac15c80aa89eb04d41f281d28987129c0554395863614aa192c19712450b5609a8133031d0ae62538bf318610a662938298853b156432586530c4a03d42ad86790d421a7c17080ab094e0ae4322834f0c820f0c14e839509860c944b2898b11a225f4241833705aa13d2261c89b11520e545ef88a109ea120c16a43c381c21dfa1cac52107290c96320855901ea156c34f864b0ca61a8417080ab094e0ae4322834f0c4a19e4271829d064a0e5629285030a0e0f0c4af43258ab2192c2ad86a10d3e194c1708bf30156129c15c80f50c8a0d3c14e84e3024a190437686250cf20c9427a885b0eba0e542f88676864b2324462838d11810a765f98555082e0a742618295056e19dc12083250c4119062ac80f50ab61a7c32586530d420b8405584a705721914312898d11a626744bf850502461bbc3208295057622cc271838d12ce105c14f438d89060cdc1ff838c8c831bbc07a864512fe130c070829d027622cc4b383fb09c6120c19b838d950e1e4a15cc5590ca6192c5f9855b0d420b8434f86250cf20ae433a8305052a030c07086a30c82114c48488b3071a2672351c8c312e6114e2ff82df08a519d62ac86530ab61a84170864b17e6056434f82b9099d19b661181bf837e17042df8996878725d4462897f09060f0a321c133103d190645b88d1071a226a15ccab101c206e415c44e189be1384458463ba0ae31ca307c87d0aea21fa305c6f30de2264a295c133026a03ec295817902e23d72295c1350266136c70742078aba238447188e511be081c47845238bc2150c33a44e785e20b8c35044db97fa240a246c51305ca039c08f42bf8a2e29c2138c123025226e2056c2e10499019e360855f1516186413883d50cea03bc534853300ce2a6437482ed015908c6179807280cf2a2c2af86c10c3209c4033858507aa29a435084db01de0afc246823089b71b042c286a11516019c2af861904e2)) (q (ReplayFast.packedGroup 6 0x16c424a8aca818b08f406241e3847a1cba0d8c135003604cc0c788db11be2214433881511d642b44108a2d04a9049e33580890146156c00080f50a32125c09d8417008601141628127074a1e3c04e84250d4d049e00080890a3203d424b813b082e011434e81b1083a156c2aa85af0b1a010c16284850cd6028c1fd81d7017219e417986970d2a042413c8127023e0144037412785e6028c093855b00020e6c28c81350186044c06686e908fa24b41c681e3053a0a9c1c083b083c7078c0f7886887630a7415384d309f612d41d8469d8002022428c80f5092e04ec20b804500860b140eb8133092606ec30780fd023d12d625a87d70f85121600080f50112075c28c84970276105c20e8133008601141628485092606ec307811f153e0e92242cbf301121214313467585e62a7a309c13304462fcc04483390c2630aa335c0890a3203d424b813b082e10740eb85550002156c099866b0cea12142d98c6d21560bec08f866700dd19d633580890a3203d424b813b082e075c0008133008a124c419860f023d185630a809a8cd7022428c80f5092e04ec20b80011629184e099861304460ad404d40f7912e03dc4414667826a0bbc0e840b9814e022605c80f50112191630e813a8c7f0a5415d82b7013118b63358824825324ec48685c11289049e094812710c5183e00081fb03e201ba0fec55b0a6207f414986a08af7266407b88ae8a4f127c04d4525818202ba073c13516250226044855b0a26147c073869f05ca0af408b82948a0f045c09d44e3927e219c604888481df127404e40e78ab6144c28f86a6817303bc05c80890826108407384e1883200042988044891b04cc55f40e78ab61a8417281350002156c350869f01ce12343c7806f060a0742249c13305f2287205cc0b917e6150c5c58676890b15542ad8aa2874b156c06e80db0d4d0e5e09a839583a619b2192c2c90131097e09a8394820f105c02240b9811203bc05c825f0cf2041c33682ef045e00044538040820f1564325832504be28fc09a840f0822041c1cac06903a5041e2aa8559065e07b43258135020e3dc47b08f6706aa259c4b0823b8b7a2442083c555065e07b42ac864b0266041c1ca8f2f1e6e0d540e18910820f15640f6864b1f42070c4918919123e247448689110a06095c11d8a37020d0e562ac8001026605cc40a827302d607e40224365a1fa04f2192c13505d646f20f6c1ed0a4a262205cc0ef011202e412fc4150cda049609a82ef22c502e62ac80ef0c96022405c8125015d07b6293898d0c5624f2092c2eb1535014609a82ef00a102e607780b9082230440778c150172104409285590c9604d409981ed132e261c43e88930c5207ac003825f1bde05cc6fe41ed81de305405c8411024a15641a8864b03da15dc192825f113216ec447425f800e097a192c8810b763012092c99b132616ec4bd40b9982a03bc09280b902df05bc4c9857912c505be2bb857b12c102e60778c15024a24fc2ac864b1c3602e444888990c52225205cc1331bda04d46fd816f0ab203bc3258e1b177a0fec044825f131221fc4a182eb049a02e460c81c1051d097e70d80ef04be2204314887884bf04d46fd8e1b177a0fec044825f127a0bac1268c1906ca070448c425f81de14d41fd80890a4e0bac1b2804b232a047a092c5590c9623c4476886711ce221440a88df0c52002470d40ef8ab228fc044800105e60e5c312862d024a18fc8ca86fb0142091412f8c1501de0f44042806f045e011420b83b9057223b44428815018b098c06242b9826a04cc49f82b907ae37dc70881731bd10ae609a81331c26300c6fc425f826a04cc0678a93026a0004099806f08220ae2077c3a500960fec0008c15010a097c03780ef11da219c4758c0b03de0d9212fc069072903be02583fb026a0004037841117f202e443888690c1e0c9205cc25f03d601f41b287211312315407780b8874b04d40998891112a224c447848508221054034801b10c6221c0c781ef110a24fc13081c30ccd00360068506872b25ec447897911c609842bb80c4824b049434a842e854f21d409482a6871b07644bc894112a624bc10286f486671554199887310e20e5443b436b86ae05c47b14125824a229c05742b58ab603741b541258ab20e5c3288bf30c5a189404482f30a86000433c83a509c608bc021841f082a124c33b81250be20ad44c5899512e225f44b286f309c20e32271c67901120e5c31685590ca20e9426742b589c60ad450243a597e6150c000840f083619dc2f8804105e60004117806f09261bec06180f707490e36280838c8c83103c43d42458ab20912316c08905e6128c0008421082601bc8ca86fa8bff000420c88348a0f04d4099857b01f6069c70b44a3826a07dc0e84397811214d454c42cd826a04cc166436b81b61a92166c2730573006c0c7429d927225b44a4829d12510a9e49d8979129624ac14ec6f3059a0e5a028c1f303a1013e02788b900a22192027c053009e21a214cc00100d610540394089811210ba077c4850906258a044c0ef0d3a1a54058813505da02ac134824d0c7e128c14e80890bf60f5414c82a70572226c4588505115e11743e8883106d6025444f42a7890a024c45742998ab228fc1fd8507054e17fc28280c705a2043439f87d3053211722ffc12507f6233c46886f1090a) (ReplayFast.packedGroup 6 0x43fa05ac1c31c6d01ee0e18e56809b017409a8133009a07e40c682670c09013606685310342022407a81350ab604cc026807b05f6124c2c686c10b5a19dc85581ab03ae00740b781bb05c60ba40e982f10d4e012c1f380b510da211421288f90666081432d89528377007417d867702de017409a8001026601ac06281f501ee1a5c17681c7024e23e44868205121501ee11780cd0a620684026807b0357017452481b880f70174000806b011203d40eb8515003a04ec207807b035615fc0e38869001624420d5c555065e00040358135026603dc0b78bf3186206ac466887d12da25844cb89830a16136c3768489066a0eba0d5c5790476259a07bcbed026a01e46fd8307042a416203dc0f50112145409d83fb03ae0174000806b0ab61a543748a9f0a9218940fa81d9038e0cd448e88691222247c0058261091e0d8a026c0cd058e14c40998867009a07c407b81ba809b23ac20681ef00ba22d446b804d00f61c743a3884d0d2e1a5446e88e909fe03545ac414d826a0fca07bc0cd0a6223ac433805d116a022407a81350002163436080f711ae08bc0e982fb009601b433b865b03ae205207bc8eb10ce03d4026865b0b7e238c0eb829d1029033602e80f5026a0004099867903c604ec0668419106a104c20e804300da0b140dd858d03a6053407b82fb059a0ce439381b904e223bc47088ed11be238c0d586ef091e1f620dcc135000201b40e98133009e15fc03c8dbb02e636f20d5c8b510ce235c47788e111ba078402682a90d7903de066800101ea078c09d841900860b140a6813500ba104c0368133106a06ec0e9858d083a156c33c81b90596063439381ab05ce1a9426480f7116a219c46b88ef11c223640f0804d055e1af207bc135000201b40e980f68357000441a813502660634393805d00da074c2ad80890d3e07f421281ab01ef013c2bf80f7011e36fa0d5c1330002010c16281bb0b1a01742aa855b0ab209c4103414d81ea078c09d81330002106441a81bb0ab602245f985230cee18f40d58066819b03d40f1813b00ba022409a80010662124c16d814d081e01b4066838d153e19b21c6c40f026a04cc15a81f9059a063216dc1e30662124c07a813b07f601740448001026619e402182c50376076c18581f903e20ce454f82cb05b50ce62ad869f07861a8216dc38d000201ac2aa861b074a0ec416d833912de24a42bb83cc85b7182c466899310fa24bc4ca812305b6098403d82af14d90ce62aa861b067224cc498858f0aee3a4219cc3cd0aee21fc19c8998879b04cc7318e41043e3a4a1d8c90b123a2484434833912250e9607a804f038e075c485891d1242244c48f891102de137c2c785a6871b22d443388d711de238447588d9009a0ce6157858f0d790cc62aa855b079a16ba188c0b901110536044849702990ad600e800100d6013c0fa827991ae09de47585bf11c507d60b7807883c702242ad850d17e1053604480f50ab6105c2fc8bf10275049e45f886f009a243a07bc1350266388c6dc81711c41013e02781c712290316000806b0266007433b884d02de01e40e3890b122221a4005884480f315fc6e3405d81ee01e4044851901ea049c09d842100ba031413b86fb0cd9031626480c4824f119404440f780f2114407a80890a3201e402e84150276031426580f6818b01e4044851901ea031420a813b092a126c04d80f50112146403c805d018a105409d855b00760c4407bc4670ef903160448519071a156c044851901ea1a9c062813b00f2017417280f7084219b207bc13503e9031606283a50112028c24a809a818b017404485190ab6047c37d82e50d4d0176044846500b902e624d84950139017603c805d00be022428c80f50276108433680890a320e3203cc089014601e205ac86b0cb624ba03cc0890a32156c09980f7018a025c03c861304462efc19c4079824e04d400d8133018a063c27180f70582086c05c80010ab201e417d82fd05e608d43268067092601148b580b511b620545de40b597da05bc1534079824e04d400d8133018a063c27180f7043602e4044851901ea156c2ac83b1074a19345df811f0d42012c0a6813b08fe01e45f6847d04f2177a03cc4e3110a237c43380b508161cec03c414d8aaa0cc409a801b0266063c27182b509c211f446f814d03c511f609a801b0266063c27181b102de163415343b1811214641ea86e8856b04d4099818f0ab22fb470288df102a3d6c5ff42a7826637b470b84b301fa37720f1c1350266063c44288db11da205413181e31bf509e600085310b4a01120d8c01b036224fc0b78bbd10d9031604e80f7056a0e9417982a70592049c05c80890a3203d427783b10d9e03145f98c2a818b163400d813304f206c449f816f108a03144984279826a04cc2ee82790211031600d8135026606c449f8bed111221146fd80c512490ec662782b58112146404e82b50ab61094353838d88ea2a62153c0f7054e027219cc6750d410ad6172863e854f022415a855b084a1a7c35282f30c7d03de04c80010082010c07a80f70b5a185461a40f7811214640998679054e030c3098339013612541e6883318da17c454c80f70af618945c742a78112156c5df86a10d4a1bec153880b01350a9e09983c7081e183c4194279831e09e214ecbf30c4d095604480f50aaa156c3608067155a))) (q (q (ReplayFast.packedGroup 6 0x169420b840f0569035608782fb01120044134877b01a9043e04480110ef60134184801300ba03d409a810f05fa0c14126847b014a11a409d81570d9e02020abc2fd0aaa04d42ad81330bba00e42d984170036103c0c784530569043e008855b021e042417086a7011204cc21280a5104904462858110821f00440268089014a0c9400882f90112029406ac04d01030ce404c404d811204d42ad813318da099426b8655046a192416186a0802303d404480110a2a004c000804d008a105409d849b00ba02a203dc135026607cc60b818a809b017404480110a2a03d4207804c8023004c02e808901ea155409a80010ab600440e9845300da0be417184e701721b3c026803988421fe2008c01300ba0044061803900f6020447988b9122a243443482d70a1210040f380c7818e043a040c07b00720044061800100ba01cc00980b503d2020414880a9091a24ac45d88f510d614240ee840116b2031e10887408103000403980b503d203ac06380810151031e493819711e90206160848c80f700e400889a7000201740398013011203d42ac808101e603ac05c84a903760d2c07b80c700f602d2063c0f5037604cc486890f040a242c63682c1046a09b40488bf31002235c59781f480f7156407a81bb069604d403d81e90bd2031c06a8b792086394206ac157068d031e47b8197126d020602e80110072030c1488081049e2fcc06381f90345031e13d800100ba01cc01c813301aa391471c80b5018d03560408bf30072000402e8073002607a447988b9122a243406a891f17d20aac28486f104e60f3c44341e98546087c03d41a380ba004c485892b1176249447a893102460b5c28481dd0de22d643a3910b056624cc34b85c11269020601c80110186000402e80730026190c14981ff040602040d1807b016a087c49785bf125502d609a8133016901ee09a807a834723cc45c8915121a242c46b891d02460b5c2848251055619943a3810e810304cc71c82a317d2242a01cc011134e000402e8073011203d42ac804f010200e415180f7122a0d2c0dd851703c602e423b82bd0d9e16340d18293040606fa0d1c00100ba01cc151808901ea013c0dd8517124624545f9891f07ba18ac554403980ba0044000803904f62b3a01cc011038e00e206ac01311e6076c0f48b2f123900e602e8915121e013c4d3808901ea15641ef83dd0072078c0dd834b1f92031e2f490048073017434c8b02802301740088039009e011e21082030bc100e60088047000201740398013011204cc2ac80391c720a8c71288f31172243c06a81a7123639945c980f7084a0d2c20e83008073011c000805d00e6004c01c80c711e622e448a890d0a120b5c09182a5026a04cc1438e231c42338408782390346453a063c135050e02360e18e228073243c0e1813509a9004602380110cda00e4000805d00e6004c2aa855b026638e41518e25011a23cc45c80d5034e246c73286950b6100e6023801100720174009808d018e23f40cb8914818f182c06388cd132624144a0891d0246142416b8257054a077453040c78b7e23cc45c891f121a0a940f481230a120b5c12b820505ee0f3c4858743110e043c04880c7113902364a9890f0b7e252a01cc08917e630ac336401181120a7402e80890026011c07a80b9009e06ec0f78039026a04cc008818e807302040b7808d007207e624680a883df156407a8089008e02e402e804f0376000403980130ab604cc182830303de0b0c16086a502d6133c20d82830936293a0f7c0f50112011c05c805d009e06ec040801300720a740f74011802202a20f7c303060a04cc2ac816b02de02320ddc497083e04ea05cc0890ab6143457f408d838e04cc4878be9040a3c7a023c0010026022404681bb017219b417382950576011a05cc001008e03d400082bb052a0bec0228643084202e409d41bb811a017400980890a2e19b40008073008a0de405e8bc2811b022407a808d0a2e078c33682bd0b4a1b3a046c05d011203d402681330ab2106c20b84190cda0b9c54f8295056a0c14181816a809b04ec01ec49b015100e6485892b00a622ea009c05d011203d4000855b009a07ec01c803d03ae125c20f813b0a1a145c0f186a701da0b1c14a90a105c601cc04680130151020645e893b00a6243201ec05d010200f400f81bb05410206026803d0116020404480f5093604ec28a851703c62c3c298866c81ef1bd41518914807b013401e8b0f010a00e4044855b026608bc17d849305c60bc427386c10d4e42ac405809e807b013401e8555065e07ec0d08135026615640fc8379011a07bc16a84150696071c488891d11ae03ec2bc852b06d603da0fcc04d0072017404480f500020a640398515027607c624a8b6483df00f42aa832f007207ec09a81330ab20de4046841511460d2c0358911122a2de416a88d700f205d426d406b8ab20d2c09a81b100d603341ab81eb83863932066c1350386393a035c9610b7e2572026c05d011201342a184990936125c00d806b019906ee13380a8836304d40e18dbc80d700040de806b026a04cc0c7843902de071c0a641ab8382371a066c089009a125c24d801b0a86126423f81350266063c09a8559019a07c411781d30bc2124c17482f10096163432681b082df05bc40a40cd89c621a4488891f110e235c0f5840b04c2) (ReplayFast.packedGroup 6 0xdbc09d42af855e110c1cc8c0d065d0abe1dd8a8c85571b4c7c242a985121342014c02911550a9e1e2836f0f6d0a86233813a853f15a45dc429d8ac22ee214ac44900cd0a4e09d829f16a10a4655391b883fb1f040fe428388e22e6c142427d8382414c17f90990eb20b4481f838904220e12087c5710856043c2174197897a065a13bc3bf076e04ea138c99f04c30a341448ec684af39740e08f4a830706040c1810884ab0e7424e813a84a317ac36981d4849f1eac898423b8862058211cc17302f307043aa40d982f20d6c2dc9128803f02f4883801f03fe016c0c682fb04da036404c423588aa2e2a110c3df208229fa108c4d30e55081e22a9120840700ac1c941fd8f46461a0fdc49b050507e624c81f588360a0a0f9c501066e120c22d41ef851239920f5ce991fa20f647ec41e98bd61fda0f1c023159d077e32b85e5080907761f5813a83b705d45d241bb8e32153a0d4c1a705b106961ee82d8834709ec30b419b82ea2b1a0ccc1c703d5065e25b813a820f087c083418b8a3a1f7a0abc1c9141505361ad81750fea0662038c41d00e1044612580b0821f13943ca8bb0820f05e409f41018bca20fa07bc1d901ed03ee1ee879e81ab2fbc5ff40c785be044205cc5ed190102d624f86728113127c61840838a1e2d1203cc49d09d901ae28f8a9880bb159c54240458b0a165201cc5eb0105005620f80151539004e0d3874f0ed204f40a0819d033609640ef821f04420b3c3c24011893204ea006c0890072119c00080390a8614cc006839307dd00360088089007212642aa80130a66095424b85430cc2126c07a8559069601ac03c80451002071c479891f110e244400688d6808b022402e80130072004429982550932155424a861f008a04d4099826d152501e6044803900ba004c008853304aa12642aa84950c3e1864362804500d6012c7f38847007901ae044805d002600e4008853304aa12642aa84950c3e18643548045092e150c24d821b0aaa198422a80f500d6200413682a080d715641a58135000204cc0c7806b00e606f455b860b02de01e470b8f6d16aa3d0a03cc1350266063c2ac834b00f2235447d88ff0a5603ec18d859c80f304cc2ac834b026a069c79a8ded1e2a3cac0d481a506ae23044ae888d020214241e7406b826a04cc0c7837900d605bc74881a71c81011624b8559069614cc2aa85430cc2126c09a8001026601b400d818f09c60114027806b1b92069c6dd4045826a04cc24b8499031e086c2a18ab702de381415381f08073004c0008045016a043c0088013016a2ab402281070072012c02e80f5027602e403c84f1009d01e609a8078816b0114008808901ea1064141813b0a2e1e9c2ef4045820e00e4025808901ea04d4022813b0a2e0e52022c1070a6a011201cc013011203d405a8038810f103c20a80d48073017404480010072011428b80b9072e01cc1718452808b011404380110026017404480f5026a000409d8255018e105c20d801d00da06e40e988d6818f0004063808500d9031e2ad8001073603d409a855903a623cc48a8913123a164c0c5834b0376035201cc01301ea00e409d84210832035201cc04500220174044853509ee143428b80b900721e9c55b85e31172245449182fd03b6080c16f829510d2030c20080c681172fcc1fc407985c60f82035c1350266235447d80790afe136a022c1bd020e022407a80450276143428b80b9007201ac33680890a2e004428687a7000220d42f1406b80221e9c0de80130cda45ac17e8203080e0a52022c00100ba06f40838073038e021c00980450832105c20d801d037209da022c55500020114045841f08420cbc03541078026022407a80b580021454083813a810f00440448087037a065c000839301ea04ec0098001016a041e20a840f008902d607a813b0026022400080b50376041a05ac0b500ba021c0de80f502760a64008801304aa15641a58157029a062c2c981a3037a013c029841b1185053604381c700ba004c008808701ea04ec12a80b502ae06f414c8135029a106c4b48593038639520a6c05d010e06f407a813b0532022405a895d059a05342ba897b08ea2e0a0abc5bf11f902d602e808701ea04ec008801304aa00040ab81dd016a043e2108044816b06f414c8001119a241405a8415008902d609a81330ab225e402980b5021e0d2c1b6818e83bb06f414c85590c6e106420b841b12f224141a5804f0347043c05a415780020e4a043c0010726021c008808902ae065e29a85150a1a145c3d38aa50cd9055e009808711e6004402e80f50ab204ec12a829902ae107c20d8421082a244c48e89150696164c0c5c18b07be0f747e3418b8266043c7214157853223cc099855901aa18dc20b8915009e0d2c0878e3f07ae38f2087c10f034e39fa087c1a70f9503560008044810f017407a81350002074c0f9807b03a20b8c05c813b1366021c88340818bda05ea026c0bd054100e60f182bd017100460448011009a1dec08782fb04d20204087830301ea1b3c01c830b026a0bec0e8801101121dec02680d50b4a19b428a831102750356087830b0072004c2aa855b04f900e6087830b026a0bec0e8801104d2099c181804d01120c24009805d01ea15542ad8133182a0a6406a86cf0072055c2d9841d0826138c02781b91b7623640f488d682af)) (q (ReplayFast.packedGroup 6 0x1e42ad8035073614341e0846500e100d600680310076022403880f50a1a10944a68555006a11544878079026a0f440418a4103ae13d44a48959128e04ec16f831b08c212647a58f791f0602ec4aa4071801a00c401d890f011201e407a807100ee143c27a85c3027501de0448071090201e4000855b073601dc20b83bd048102d62dd895280ef00ec00680311296000403c855b0736253c0448071090201dc4a383371d920e0c3b4910108560e84218849f06463de41da819680e30034018803b121e022403885110f3901c600680310076253c03b85590c96094c76983830eca3fbc09a8f5702663c8c6bb8fa0807702d41358071007509fe4c6833712cd01c6044800100f2156c1cd82d70a260cc201dc00d016a1564135834f058e00ec03b89151246074413f867f124201c40df426b816a00ec044807900ee003407a85550a1e020c215826b124619fc490827f093e183409d86c908260b6a13fc0b5123200ec03b85590c960a3c1468ed284d7022403c850f01ea13d432240b5811201e403b800d01ea15542868425006a098405a808303ae095427a81f988ca04ea05ac00d0ab2022400080790ab60e6c2fc834b058e0e8403b8555084a00d4130845518a209aa01dc08900f201dc00685550002156c28880b5084a00d41308307073600ec3728463078100ee03b8089001a155405a8425006a09842ac8307000201e42ad839b0bf20d2c163891106ae1c0c5c28917051a09fc712804f083607e401d81fb123e22743e78886860f03d40068425010629040eb82559226245c18d8910816b0224006851100f201dc2aa80010ab615642158749058e0b5c1cd8a4104aa0cbc488826106aa02d212ac0010ab6104412a42d780f218741e041d1922a246419b8910827304e4580408980f201ee000855b060101e603b800d006201e403d8089024620240e886691d9107462168495001a03d409a828507ce28ec15181d31246246c345890e8247003407a850f0999022603d800d01ea3e1c23584cd05ad01ee03c83d1001a03d42aa880908aa14540eb84cd085a10c424a813b081e1054197807b1ef60cec1ab91071c0501ee03c80f5001a20240eb85550a2a133421684950276103c1978413082a10c422a83d100ee00c419c83410f4a1ea481790030f7a32a47638389170e40440e8886f12a641fc32d4079866601dc00680310ab2022403d842d02460b5c19c83071296254425783811d922524235807906950ce603b800d006204d43348eb4860f10bc2168495086201dc00680f5026a04cc2ac82c704d611ac1a5817302760d441b68659031e1a3447442d79ff63e1a091c089066610bc22a842d0862048c0e8897707ae01dc1468eca83a301dc346854f196e1eb41a0838101ae3b2a091c089085a10c4199800d0062252c4a8812303a201dc7ff8cb720060e0435f8eca824700340188951085a10c4217845500ee00042f386870d0225644ab87030652145c2778b5b126e0fec16b911306a6048c27c8f968247048c27d83d9095612bc6858a6283a301dc09a8f4f095e3ad2044c30700ee003401880f50952133428885130a1a14d4299846b0e3e02247658f87051a252c4a7833706e6251a044c43109ee0ccc03b800d006202244c6894f12ea2324376868905a60b1c33f812307b20f4c4c581d10c1a262465b8659074e123c3a2426b80ee02d61468ecc811301dc21884f70a6a0ccc183800d006200042ac80b50c4a192c5f98089048209ac1a386ef06722d6c4a38123066e120c22c87d30f7e40ca1a3c00d0062255c4b28337058d0ce603b800d058e1a0c1a3426b929625fc33f897c83a3003407a813500021b2c17c830503a201cc07b40b5886201dc006803106720d8c4a5897f0cfe18c4314897d127625ec13580b486c701dc2f58333068e35ac6b6904d0cb20e8c0f9c3a703e50d1e19b8658867304d45228f5686670c1c03b800d006203d41308ec71ef6252c33484cd08d646ea184c00d087501ee03b800d006204cc75186691e3901de03b800d060e3e1407a807b061201dc006800108de04744048073066302c4188c2e908a50c260068e6b001a01dc7cd8ed500620c24235846f1f2210bc40483d90a26252c06888c48613003403b83071f0a03d403dc4cd085a10bc7fd843108aa3e445c38fa280ef00341848fa9060e3e1409a8f5900022e4c03b84bd00f639ac188832b032e20442088415034200740b6840286572dfc23281e4862300341848fa9026a3d641838f8500f639ac0e08077097a04cc79280f51c1605c418883258c7204ea188cb9309ea0b5446b407b826a00347ac81331e4a156c1c783111f2226145bf832b0386382c1ab8171122201ec46f4309801a0c1c7c2800d02663c940d381351eb20c247cd83251cd644b43b487632202413c09e814122b605b410d8e0b017a44fc311809c864b18e4188c0f50002156c0ee839b073e12f41e04309801a04cc79281a7026a3d640fe90610e0a04f48ad912d02da382c73580bd12d50c1e2aa8bb8860310b458d842e85ef0d6c80380e885e3192c4fc865285c728ac82d911685bf154c25e842c85b7161c59141dd87ca0772168c47317cd0b3e0e381c31ca10b2e210806e858f0b1c143828d1f210b1e76482891ddd0b1624a8a108587159453584e9006d0b060d38402857f46b415f91768567) (q (ReplayFast.packedGroup 6 0x12541a0808b2012029c381807d0b7a01dc4a2407d800e02ec1a087ad005230bc109854e80f700d407a81dd0bb200d407a844103b9017e0238007006a003407a855500be01f40ee807b130a020c4b0896d065e09c418d8441130501f6003800d00be01bc16383d1008e00d40148123101210b422a84950682022c80480a7128201de10987ee80df00d400680f50ab60e3c1f384611011017e0238035000201cc4bc803f001206fa023c05f000200d4023806e80bf03d401a807700fa04ec02f8465018d017e01a807700fa017c08f80f50276030400685590cf602bc073830b140d047e01a80f500ee01f40fc40bb800e00a414380ba818f03d40bb407d806a000401f860100e5017e01a805f023a017c5f9803500ee03d4099813b093e12642538079815e18b407340778002104c165405f806a003407a800100e6017c045811e80bf1264261403f823a00d2003c03500ee001c01f808d016100fe01f800d00be1b8c0038031129600d408d8959018e1cda02fc035023a01dc003805f016100fe0038077006a00042ac803f00be194c28f86e108a601ca02fc03500a70474046403f801a00c4003894b00ee00d42ac800912b2194c04682eb018e00340188035000e01e4004c00d00021b9c3ce8230800f003401880070012222c01a80f5007e03040ee403f80ee003440440198bde4012004c077016602ba003c00d006201dc4a78035005204d4000813300a601a402f82eb121e21bc28d80a103c225645b186ed05ba00241268a9b17e6099446e801912aa094c4938007007e08746f74009801a00c403b894f0002014c0508b63090e00d4034890f05d6146c4ac850300be21bc0f0851d009603d42ac86250cf6304c4a3840b001201f438e87d108b9014e0068077006a03d42ac8053016a19ec05584a7023f077440440b5826a44ea029c077006a0ba414c80ab00a610ba046c001062201ca03bc46f001a00c403b890f01ea1e744ac8465027602344a5811f084202d208fc00d006202344a58077121e1e744ac8035000201b408d80c7894602d2046c0f508ca04ec006803100ee243c3ce8959006a012c00084150826097c437895316b61d4438e8747018d01de01a804b001a00c400081bd00ee0ca4053895916b6022c23f849b09322d8c4aa8263018e206c39f4077837a00d4006803100ee222c24d80a3011703d400080730532145409d4077801a00d407a80b301522f0c08d870f08ca04ec006803112b206f439b85bd1296104c4a940718636253201ac071006a023403b803501ea145404583e30541022e03880350a2a03d408f880103ae11541e8813502d6105420984e308ea022c0b78dfb1c2206ac5de8c2e82d700d428a83f6823f00d428a807102d602a408f82fd05f603d40eb8133032a114400d416b806a03d40eb845500ee01c41e8816b0a86105420983e3003611d40c5826721920bf454d418b803608dc09a84e319e205bc6fd8e11035630ba0b5c0350a2a03d409d846707ed049e234824c811b062c0554077806a048c7fd81d880e300d4038851d0142028c41381d900e21bec01a851d0146156405086531056041403b808d024e014c03d412787a2003409a80010ab628a425481271d8a02ec76181c70a95049e014800d00620704487909900b2084c0dd4071961e01c403b80350052003407a8555011a049c05d828902d62dfc300807b0276020c20883e3065e2444163827106aa3bfa093c00d0062071c487408d80ee00a40068031026a38d4711828904dd01c603b800d006204d458781b5121e0234587800d006206d401a8127082a180403841b5806a003403b8b0f036a01c420780bb024600a4144828102d6246c45c8211122506d6300803482d70a240e08e34817700a40068135150101c607a855902760fc424d84a50699014e2878070806b05ac01a8053001a07d405d8029051210ec38f8095089a24ac10f8f08806b014c00681b5058e00d40148287051238d41ec8ef6836b07d42ac81b483eb00a404781f5001a00d402980290ab20a2471a8ef707b21d9c16341f581ea003401a84cd02d625dc0298029026a10b421781f51c6a3b140e081d3122907d600680010d161a144bf897d06521dbc58c8205125505ae02982870051022613f85c103a1014e05d80010ab6014c1cd8089077201c2044c00d0062252c02980010ab60e7c58785110e6d01c607a89fa80a72c3c044800d017601c42908001006207d45ad894b0052243c02987da8113003401881f5129602ec07a81330ab22544217849b0112145c194813b161e243c37186e70c7a0bec17e82410702252420c841b082e05ac15a4241826a0b3a044c13503a602220fac2410176028c21740bb801a00c40fa8b0f017601e2120c00d01ea144c26640bb806a02ea0fac00d0df6065e0558329015102ee014800d026a0a1c1448ef71d8a2f0471a4089801a00c403cc737129501de047802880e3003407a880e806b156c000839f073612f41e0855b00020e7c25e832a805300d4151802901ea01e4038861d03b901c6014808901ea00d40de807100f2156c000839b00de106c32240718002294a014c035037a022403c800100520e2c038806f08ca07d2038c2a3006900a603c808901ea143401a802903f100ee09a81330036063c0b784e31c0900a62ad8029054500d604480710002) (ReplayFast.packedGroup 6 0x21a40e889110016370a01fc01d0ab20d3c01ec1350332090406681b107ae0d5c4ae4035805202c4008801d0a6a003409a808d03a600d412486e70cd900d609a801d011a074c0088535001a1b6c336402980220074003800d026a044c0508115014600a42ff803506860e5201ac0110a6a00342ac8a38805315640518007022a02840088535001a28e40038115022604d40e7801d0ab2028c1a780a1002200341a18029006a396472d8e4f0da619b44bf841d011100d600381130142028c09a8115039e00341a18034805300a401ac01d0ab20d3c00880010ab619b409481c7083a10644918915123207441cd83dd0c623f2a014c01d0ab20d3c00880010ab619b4094841d08320e6c07b823d1d06070c0e8401180a6156402680110052001c07a8555000200f401a803f0276011c02180f30122144431082f0807f03040084035802203d44fd8035007a013402982450022011c058803f02b2027a01ec053002203d4250803d0275014e0268011000e03d402984a10276045c0588269015a024c0214053809a10aa028c00700021372026c0f50022126c09d850d0a322c0c0034035801a0182008c011006a03d4026813b0932127c055800701b6026a026c011006a2fcc01e80ad178500460038001002203cc07a8507002200d424c849f000e00040798bf3026601e2008c035000e03d400880dd0a260142008c0f5006a02ac2868010808f045c003403d8982001a01ac029000e15540998035007a03740238619013a31ac4124047800e00d401e80dd101602aa01ec007007a000407980f5022e0c9201ec007006a03fc00680db052e0b840544035800e003407a8099007a04ec021804709e6046401a4043800e000457b403d8136026409a813303e2113c01e84d70a4900f62ac8533001a192c30382ed0dcd00a60218029007a0034373403d8a3e14440264029805200f428c80f503f100a6014803d000e03d408b8525027500a601e80430052001c00680f500be0c0c02986cb022e10fc09d405f826a156412680a70c95014e00680f50aaa0c0c132861f0d9500f602180530052001c00680f50aaa04d400080eb05921b2c037813b00be13bc30f803d04ca049a01ec03d00bf156402f406f8086013401485590a1a017e32580b50161014e00687c6809b001c006800101da03cc16482968087001c07a800100860134029813b0156143407982e11785014e026804300a612540554053808620ec003404d822a001a021c007022a03d400682f90d9600a407a89fb05fa001c2aa8001007e187c04980eb01da143417080b0807f001c000809101d603b432a8226805300a430680f5007e129c38f813a807f00a430681330446027201dc08d015100d628680aa805304cc1118007001a03d400086cb05920af407580f10a262e2409d401d806a01340148043003a001c07a8559007e04ec24c834d007500fe01a803e80a3149c09d4029803a03d40eb80291825010e00e84a701ea000402885150276103c20a8043006b03f40034029805200d415d804c80a30144215404d800e00040264051803a129c00380f50002024c01f813b009b045c28780ec807f00043204035800e003408b802901620b8414b401d803a119400e85330a8600fc0038559069a00d401dcba307ed00d6060801d807e0f44003800d01ea15542ac8035020a045408981170276104c2078415065e00ec05180a1069a1b9c32881ed003a09cc2aa8559007e03d40038035022e04ec20983d1020a044c20a803b081e0cbc051834d0142194408a800d0dce07b4026801d826a04cc0b7801d1e8e3dc47dc8fcd1c3605c4245403b801a04d400d803b05aa05bc2718dfb1c3a371c0d58289152100d601f800701ea00040288009005203ac079813b02fe104c20a8035017e00740b78555065e001c00080f3001a02ac01d84e31c3a383c144894712921094038405180a2078c003404d807e013416a4051807e003407a81350266014428a813b0826103c20a80530152017c0c6806185fa0c1414b405f8aaa001c006805f057602440708093052e2c7430f82e70189017e000804280a7003417087b3052d01460068559016219ec056403f800e03d42ac81d7082200fc308813b0c96045c12e8028807f001c07a81d7094a02ac08a8315001a04d42ac803f04ca19ec1264047801a0adc14b403f894a03ba01ac415059900a600380010a1e14740794009801a26d2003c03f006a002403483d1037a02ec003800d01ea00a41a881d7016202ac11b84a51a1a0f9c1634029806a00fc004806107a201440de80bb000e00344c882c7005211540ad816d02e200740234029805200d401f800900d2003452080f50ab202c405588cb0c960ba4253813b045e021a014c007001a00d40048991058e00fc030806907a206f405d85150162033c00e804705ee00a2004c03500be014c004405f801200d408e846f0161014618480068053001c014800d050e0a2477f4047800e00a4006828715d1002601f8035000200240fb8667165e01b2004c03f008e114c17e82fb006a002400380bb0052003409a8133050e0a2421d818d1dfe05cc6084047806a0024003803f017600a4006805118220a1c144843b02e63bfa01fc0350002011c02f8073007e0024336405f87a2017c00380350052003403782c700f6048c404842d08aa))))) (q (q (q (ReplayFast.packedGroup 6 0xe04c800d0016048c168812701ba1fbc7f7800301e218ec3fb87791d9a3bec10f82890431000e0008237047a3b347688dd502e60f6c0398003088e0d4400f412781ba049c11e87ef1d9a0534764412781ba0222092c44718fa007e28c801e8247003401b800a81433b241eb9007174902660068eb300163aac751823d006e3abc59d81de806f11248b980370586203a006c00b001a028477e81231e0e3b4c071809900de3782091c1730aca004478185cf0386069c515859b0eca0e843fa87e9065d0286006800b00a6048c066808d0141048e4dd800a823f173c1eb81c3026104760b9811281331fdc8308171013204fa089c1c3174a3fc451540c58952115481c400d8016014c758800d018a03360008561214903160bd8eac801703340058053009e3b5c75b8ee1018a3b8a080c261201503360058053019a3c2c758810102263bb208cc15d1da5044e05b8ec281f317bc76940b783860f5c07c80b70d121a342e58a3d071102de1eb81c3184a067c34380b681f3070c80290430d1603e2080cf0b1d863bf407fced30bde1fdc8309055043e11cc5c58f06813b000404e40f784362d5a07ac455020103c66398efe81df1fd47668ec902e6096a066c00b0199033e00080ce81cf01b407340cd80a6033476280ef1d7200042d190131c4503be76285eb01cd030600080c081db11541a8859e81d71fbc40686d30386416454785c481cf153c81f876708e60f441a6838906a212a432c84310f6103868c6914281bb17942f58f0881b7070c7b740cd80a6013c066806d15c9033611e8ec91daa03160e183d71585028e09c821880db17b4521400b80163adc0368ea51db605cc77082370146033476f40a39d4a3b6c11b80111dba069c1f4400b80da014c0058eb11dfa3b0c0b9823701463c0c0088f071506026610f8ed2801701b4029800b018a0262063c02d1d69026600582370132031c75f85b51d81031e04680c6813308dc04c8ec11d7a17942a78101207e1154217842b095210c41c485450cb20f4452f8eb88133161411b809915ca179477d8eeb06aa31cc6378758819f404c71440cd8bca2c0204cc0010131031602980110102013c06240c78fde3fbc0bd8c731df1002e11b8ea11d560004063800b180e0302063c00100223ab41d485cf02ae03068098e20815b17b475a40a9805a3b3a036c053009e01b47768eb11d863b8477e81731da602a478183a918ce16045b587530f4631cc830820920a902a61aa80111e0e31bc10f874f20a901b6027805301523a8475c8eb71d7a0d5475a85ed18ce3afc0088ec10cae087c0368c7f02da14a46e940a9815a3b6c0548ea4815b014c05680c1018b02842f68ecd1d923b3c0b98355063903062c28011011a1fbc3fb87ed2012418481780b50002157436180bb805a3b3205acee71dd6168476440ad9d563a9c1aa80ad1d5a0ea451940ad80223abc751823d18f6093c4178dd081173b1c2f6808a8157069c32e40a99d8e17b4053c001047212ea040cebf01023ad2051c1a721b207f2050c17b1df20574767409f9d5a0204751409da026389204ccc570ab9024e0168ec6811b17b42f28ed0811705ec76e408982e22c02043c56f0f6902161ef81c902b5020e8838083227d01f6883913f00fa020e0ff8267031901f6000800318fa111c23c801e801f05b4007407b800215bc1ea824b04ea10bc329855d0a221a6c6764079830a14a203bc16d07b5018682b919280a73bc4030842b08623b2c0298ee51716112c7798ed90bd21512039c0bd18fa112c1be40718a262852037c44b1931018623a806080db457c506813e80c3115477a8ecb0bda0182026ca6b085a019c02640618002014c77289ad202638aa02fc5511771014e02982d11db1014e18c805300be15c423983130b561c44380849d0855017e0298ef11d7611cc030856d1dea2e2c7798ecb18f6017a030cef117163bcc1a6835100c23bd41ea8749050901867658625047a0c5c02fc0471bb5014e7788ea91d96013c2b8856d1d7611cc77a8b8b1de6087c645405182c23344074404f88e61d32026c4e90999011e62b84730e2231f450a82eb049a010e11486b8807f45641eb8ca4807b0724403403b805a3a8a01ac35509f900a6000911e804f0ea4141401d86e20aca00dc5ef1d4500460008ae2801b17b4751400b9d62179475740098002404a003c0030003000400e855b002200a420c839b000e1084013800b083a006c2ac834b026a074c00484e3001a245415c88d6801b071c0d84009803a001c00880290842009c000855b08320e6c2ac841d069604d40e980f7001a002c00d82012192099c1368009025208fc1028c1d129500a600e800d0cda00a4005801d026a074c092803a8053003400e8007026a009c1ca400d802214d400686e705e6002c0068196801702f4014800b006a11d40088419007e108420e80a500020074036800d026a074c51d804f000200742ad839b0ab20d2c09a81d301ee15541978129007a245412a8b79047a39da01ec559003a0d2c01e403f884a014201ac135006a074c005801d001a11d451d866c806b004400e8007010a009a005c0290016004420e841f000226cc16a801d026a074c0dc801d04f1002e01480b1006a00742ac834f0022155409a80010ab604cc2ff8421083230ec036839b065e27f4027803f11ae) (ReplayFast.packedGroup 6 0x12c06085ed0e663b8207cc05f0a9e1eb41eb9043095210bc22a87dd0012389a078cbb91d8d028619a817301e23b1c050811d06a20ab476740f18246155c2a885e917723b7c1eb81c31072047409881a11dba17341d940e197723b82060c5510e663b1a056c0530006027c01b8551015a014c001809f006e027406085510ae20312060c551018215b405640c181c2012c06085ed1dc20a5408e8f028183012c2f88ec7023a0302070c551015a3fec23984a9097210ac82183d1069212741498367014d02762a880f0806f03e401b806586aa00ee1eb8034806f03e42ab8551007615bc2b68eb9006e019441c80670d820684222843f0b6e0f1c149403b81f200ec070808d0ae20272070cfff19c6400c2ab81250ae2038406741259ffe338c80185570012388c070c3dd038e038450c403b8076041a04ecec90bda3bb201dc04b02e6155c0e18839023a068401d83dd026240ec2e6821707663b3a01dc09d0bda00ea083c239019e04067fd8473095210ac821843107a2297c32c40f99d9a03e477381011dfa15bc75e83d708ea10bc366821709523092080cee70bda153c3d683d7208612a4004842f13ea38b207ccecd0ada15c477e8ebd0bda08f460380ec81eb0d6c55a40f197723b6a073c3550a9e15143d68431085611548aa40e194fe031e2e584a90345027e00180531d563a8c0638ea7013e3ac42b78ea101c217a405d8eae81c30f5c7ff87ef156a338c7f785c6813f3a8c04f85ed0a9e1eb41eb9043095210bc216845508de44a48aa8dd106aa3a9415382c4819b2ee475240c79d4615b42b88eb104163a82062cbb91d6d030676882951d9d02ee27c80c5171502b65dc8ed6815708f413e40938bda08f4603408d815a3b0a03dc357006901362268066801b112c21580c52121000e00680031376112c1d5404b811a038c769400d801a00440014035a1be0cf421887a9085a1ef48a6401980323bfa00dc01b1d65004623a807a801b00440068ee11dfa00d402580f91e15012e0298eed06aa153c3d6856b00770024719403580a63ac400180ab00063c2c7588ed30bde033410f8f070abe113427c8b8b018e29aa013c7f70e0a1fbc40681c714fe28641ee830c801b004401d800d1d4a3b8c76e85eb01e21fda006c053002200ec01380bb00da153c3d6803500da00340708c6706aa15ac0048e2e806b3b9c0838ef8804f3aac7568eb3004e3a9c01a80c08077004400180530076012c77185eb1d8e1fdc382906104c2067c0de816702da04fc10f804d1dbd012e0298011007602ec029800300da1fdc830870501ce0404029806d0fee418438280e70a9e1eb400c804d0096024c77585a91c61024e10f89bd192610c411b80f50855012e2a7903f0096024c218842d085612a422a81250cae0712092cfe91dd50136226855f085611bc02640198a9e1eb477783550ad60062080c54f0f5a0402073cecd1dfe3dbc0de816702da04fc10d821f0f723bec00384f9171611bc5b340bb80a6004407340938a8a033a01dcea51d563acc0278ea706aa17ac55a40118006014c0088eb11dc23bf4769803b1e060ea40278eed16d6440442c403b8b0a00b401d408b8972462a008c0110006014c04f808b009e024c626885881273be47748ecf06aa0f5c2f686592356410a008c5850076024c029804f002202342c2803b0fde402405d802d02033b242d4809c81e31c1408040e19d923ba416385370752069c775918916b900366948d2d1e0a01b40068fe523123c22066c289019a08dc10c87730eea413c801813f10823dba066c1690c0605b40de813f20b63dba063c4e90f1902ae77083ed1e05009e2f580e080271a4c1c440038156004c00181251d6e3b140278eb900a60f5c75a85ef1599000e0098ea10006009c0668ebf034e1ab47608eb5043e17a46ac402780263a8409280031d6e014c0138ebf0b0a031c01d40278752009c75a8eb918ce2dac07887a2824b004c75e41238fde3fbc398411f879642ca009c01301572e440014019801238d2009c01301563b8c0e1827100323b1a083c3a90a9e319c81f910f01d902d608380b51e11041e2f385e91da903c60d390610e0a0504106819c816b17bc76840ab802602ac027805301be02d400e80dc816b3ffc801801d016903b60048e2c81bf3bfc05b8ee681bb3bbc2f78ec881b711341ea40b59dde036c76440ab80a63acc02780b71d4d000600080de8153000488e409980023ff2041c00114b9020600090e480e7000486a403b80021572009c00300a6004c027803b0126014c0018013009e00ec0398c77015101ce029803b0022014c05d817300ca0d541eb8c6f044a2ea2032ceeb1d921bf405a403b800215742c280371dba3b5c08f8eda806f00dc1d4803b02e6069c3a5403b81563b9a01bcef91dd200761eb81c3044a2c42009cea51d56004c75683a9004e31a475340138002161401d855c801b0ea40099101207e404418f853f070e10cc21a83ff09f6422a005ceeb0bd23b22001c0031d863af4750800b00a601cc76285eb05a23ae40068dd3006e3b0432b8eb5043e01944de86ab08623afc5d090b307420f24826801d095211bc214400d9d8602040068ec081033b0c75e8ec503d241840838eb480e73b0c0668080801b3b140c880ed22e5000e00680031e163ac476985ef02ba3bf200fc0830249)) (q (ReplayFast.packedGroup 6 0x3c47b540958ae217542b8809506e902360468044820317b4080410f8eb63a32080c5e51f2d03961468a7e818b023c7a740c1811e3aca022c0290072011405f8f1c808b03dc0228039017e3d3c7cd8e6103921d6c7cc85eb0eaa05cc7c940bf80e603aa022c0f70c1200e419a80730006023c7a780451e39025651f8134811b11cc08780948113113408340398eb6023401c81550112025623991951ff612fc0f2842b18ae0252044d08f011101f603e8a5481130b4405c8089011a040473c8e771cba39d4369823d03be39c2056c7590ed2277a04ac0c5017e02540a8819302a5029e7e085e71f8902260468bb3039217d42eb87bb020a3fbc81390688073023401c801d011238e401c837f011e02b2044c08d00720dfc2399195014e00da03ec5ed0bde3a7a01cd08f011a055409885510ada02e401c87ed0fca02247348e631cd638e4733865702e607142c1845506a210ac03e8bb9086236fc3b58e5c811304c401c856d0172023404480c11e46051479240c184720232044cfa1028a3e8a01cc1310ada02e4046812700721fdc0448e471c8a392411e84ac811341c4830808d02e604fc10f91931d3500e61bf8e951c823a5c11e8039011211546e3808f085e001c00180e5018104c61bf8130828b0f740af412b9f46179c7cf41138bde17a474e40b9817204aa07cc1c70bb50236046857106fe1d9c07c85f308e6044a07cc37f0ae21d9c16880f8811b02340a2875b1ead0516046847305a23fec21584a9086205342f28b8b1ea902363ad808f028a11cc7fd91950952388c0468a18828b1d6c0ac81451c950566016811708e63fec21584a908622ee40a6c7ed208640bc1e8834906a20c8450c8e4c828b2934093c1271ff504e62f685e91d3504d6380853307e904ce2b881318ece11cc51f83f50a3a044e1688112825704ac2f385e51f5d04ae7d585eb1f5904a67d485e71f4900be017814e824f12a450c41258bda17a47b941238bde17a47ba411d8bda293208cc289162d045e2f685ef1eed044e51f8186803b04dc00e41078ace294207fc4d11e5d03e62398a3f07ea14cc08b80c10e0103de239810e81e30a2463040ef87ba151a076c3551555013e047804e81d7023c001404f8102000a00ec009003901160758609008a3e1c3ad8f98808b18940b98839022646d40d085e5207609ec7c38f951f2e011402740eb8c123e4a070c2370fe1037e3f78145200903760d0840681b3022c14940d7993e1eb442a40cd8bd23f6a056d04700050076304801d013f01cc0014085a27e0e4463e403b8b0a2ab41d983a10b9a291a013c5cd14ad00763048085004e0074383801f011e3974731844b177210ac1ea856508aa39a4733865701b1007e1ab803a803b022c31c8293004e02140aa809f011e36fc731801f06de007472e409f8c1202143834027810a027c357875b18ae11cc5dc842b171610c4013808f1cce398c57c8e68813f02143048155013e37146e1818f1086371c0458cbd197e18e43ad8c571ff611cc1498dcd177212a42158b8b07f637042188dcb0cde179432b8cb714ea2c340f99042813f021406180c50d5d021604f8609015a033406b81710109035e304809f015a03340478f930382035c1718f7b053a3e5206bc35702e207045638b5501ee1d62066c08f1c0638140668dff019f112c848842b09522e5a056c08f013e18240678171015a3e1c7c9819b18ae11cc3ac8bb90856440411d8f7a819f033c0478beb0159033e0478e02815b07241ee8ac70eb21c6481f805901a617d2042cac7010a1d6422a903f085e12a42fa409f811e02b4050809e819b05cc1ec8355044a0d942b5409f8c1202b404f8f930eb204ac3d69101034e3e542c886c31ef502b605680c3018b3fec23980bd018212fc3ef40c188e62852056c6091f0e1bfc04e40a787ba0272050c3d90139007e00f8006813b070404e906b00b203440699074813b1d943dd809d20fd027e50d8f92813b035c1c4406d842e40ea030c455020a285202fc4c52121009e0478e5c803717ec187843d08de0aba00cc44d061d000e0018037003215bc013801b1d8a17bc75a401b806e009c05a8003003215b406e8053003602b400e89bb1dc617bc763402780a6000c00c856d0ade02b42a880271d72039c06240278006154402980ad0032009c2b6809d02ba0282013c053000600642b680ad0aa2033200cc0ad006e000c2a8805300be01b401380191dda039c070401980a6000c01b80ad00be0064013806d0aa215cc5dc87f3105a3b8c76b83d701ea1b4c6eb8529017a058c057904308aa12a441b84f91dbd0066013806d0031009e03685711d8a0024030401981ce006401380ce80c3009c711405f815a030401b80030aa2017c5dc806d023201b40b9809f00c23b1a04fc06d02ba027a02fc00300be029a036ca4b00da17bc78540a7806e030405680df00da02b40608053014e0cd408340df81fe3c2a060c0371d663ac42f58053015a000c2a880c1019b3a9c07380cc818300dc7598003167615c47508eb10bd6014c05685570aa2070c0ea8ead0bd6153c075903f07423392056c0371dfe000c02980ad0ade15b406f8ebc815b3bf42f58fff19c614e407640a1803a3b2204fced301de1fba04ec15d01e100de001855100a6027c01b809d015a0284060856f0189030601b855101f2) (q (ReplayFast.packedGroup 6 0x38f2032c1111fc901860ac838880b341c400c403b807200140098f1100b23ce43048f3300763cdc78d8061021500ee00980390075016601c81c1041e3c6a01dc0931e3500d62f286d0804f0d5401a40198f461ebc36140058076004c08c80050076043472e80291cc201947314005a2de04640028019007601640148003004e0cd437a80eb1f263e8c0e38148804f00ec19a86f501f23e4c0938027020a04767cf85e51f4103ae1aa90df086210ac2168455095227dc08280ea81f30d5486f843100ce326202cc119007604340828f8300523dec05d8f810bca1baa01fc717027d001601d8119000a00a47ca916f0006034401f845522e203e2002c10d023200ec00c800502aa04c408e81a707be071c0d48bb701921d943b18353201241ac406904f068201640b085cb028204f428285d30c5e096422e817d0ec21f52098c3df03523df2093c6d11f250466014808f22de000a07bc0f71cd10436037801881d7034c63840e19f2e179c7cd40d78bd21baa00cc073003200a4001401981d600ec06b80e1003202ec7304019807603ac0708dbf01ae04144dd801900fa31d472e40e181ae00ec11a80d081af03ac01d802901ae36fc7338e61002239a42f280f51cc5035e01480eb0076043408c812707b204c406b801101c1035e2f280d701ea3df2098c01f1f01049e7bd80111f32040463a41199c06381c0088e090bca0462086c03b0f4203460e383df04420d04068909c81d700a4075403b807202fc01d80291f0e397c7c886ff038e05240398ec8817f00a405f40c7894a0dea01dc10d007600e478d403b8072043472f8f8900523e1c01d8f8b0b0a1bfc0e380271f1a45bc0088f8f0bca403450c900519c6031a090c1a10b2d04760d383608233071c1ee87f7007e1c6a01dc1a70349009e2af858507ba071c01d81a1176e050c3b283a1101a009c55141119f624012086c609017d03fe04c8081002103ee7c885eb1f1d038600f8f8281bf113430f40d382623e6409885ef1fbd030e3cc86b281830aac7c140ab848e073417a409f9e8a0ea42a04085898e0c02027c16b021500fe06980d1162d004e0098009009e0f5c1bf811d013e021401f8e391c6e02ac0e18475021646542548819000500fe1eb837f007e000c061809d1e1902ae71c8e471c6e023c07080c0810b004c027837f010a10dc0084085823a013c0048013013e021405540c380c20a1c093842e810b047402780130012027c01f837f0006023c0328f1e807f071c33c83d70186465422a822120720a448ac803f05a60e9c04240ab87ae38e472385ed159a390204fc67907ae3c6471d81c700c210bc22a822120720a448ac803f05a60a1c26980858f521cac4d1406186fe12a42648b17050e000a009c04f0012047400983d701fe0f5c030810b09520e243dd9009067a0d443e08705101a3fbc83583d5086243a423a809f144202140b381c701f603e402b816101ca1b5c36a810d102e42b2042c0851e2d018604f83d70156059c030828901bd027e1eb809f021612a41c487bb201221546dd8df10232379204fc3d706fe02ac0b381c70292027a055ce491e4a3d2478b809d0155004e009804e81ff3c647988e3b051203fc0b48b1680270f5c1bf80730026000a079c5f7002103868cc8002802700440478f2500263c8a06fc0b71e1903060e18ff680271b4c2f584af002501860e383df00c1013e0608f1d0182013c71f81c707be0384047800301e63c4c0ab80de81e717dc79d8f3f0bda2b32027c0c11e3a013c060c0f3013202a4090816f02220302090c0bd08ea042c50a84bd0fbd04465b481710a99041623a812102161db408840f381c200a46f5835702ea38fc1ef81c71356215408287a90f5a400c671819f0b9609ec0688003004603cc2648f410d12153a0bac029009e3c72060c0c10c123c92060c609018105c61ef84d082df3c8c0478eb081c304740708f28824f115411040e1823a038478c85ed0bde3cbc0a38f3081c3047478c80e11e1e070c304820f1e6103862a787ef1ffe1fcc3d6808f105242343bb8ea50056131c2fb839309f23cbc7988f2d05121b4c2d1820f0d1e38ec0de80e1024d05ae254881c80c32a44030822082d312a408541679c6e02dc724411d823a00a40068f1c827f400c3de815a80270a34009406f937601ba08ec00d005204744dd8f3d0bd204fa08ec167023a38fc0478003188a17dc7a082a91e7d059e1ef8e3f023b020408e413f80523c4c039813f00a505861ef8a5682bf41fc7f88ac680ab041402a415da07e14ea0adc5f507ba071c5598a7e82b31c5402b4157842e085417f414d810239da0a2ca6f207e02b209fc2871ff104d62e781568073002401c41338bd63f0a093c5ed0c6a17f410c410f8bca381a07bc5e51ccd025604a8ac31f72212c7de40959f76212c7df4047a0e2011638289de807300e401280448073011c01c810f008e00e462b8e610bda01140938e8f051203dc728808d847a2c040b691c10a59011e168875b011a00e409980951fae3f7c01c8f990bde01140bc8175008e3852099c039011a0cd4629919500a61d6c0478f98819b03347cc41318bd617b47cd408d80720254046804501263e6c62b85eb1729049e01c808f208e014a04ac095007204cc3ad8f68823b023c0294095811a00e4312804508e6315c04a8f4f023a) (ReplayFast.packedGroup 6 0x2473040419ffe400c39a805300460102001c055003a002c03980030142002405b8e6a80bb011c02a801d0172038400f806d01d101560058012808303f47ff90030a9e1c640e0913320fe068413d804103c601d402a40478016018401d806f1cba01740328f7f0b0e002c01d801d00563df40b9804680cb0b040b98f7c8087029c021813280c3026402ec00b00ba00740378f1880bb01bc7bd8f79016e3e1202dce090bd6382a02cc3d90f5e1f043484051831208aa00dc5690035011e72e827102bd01162c38cca808717c42f280a6805f0f6403d4019805201b2005c00b000201bc00c802f007b31747c285e71f0100be00c803900de00bc7bc800b00de00e47da808f064e3b5c0408e6c805f0064037802f001239743688110805f00b4037802f003200f4005805100862e540228e5c807b01bc00c802f0132041a017c00b003200bc0288043172a00f4022c059000d00f6037800b1cf2023c144806d1c4e023408b402f813200640378b95011e02a471340198072002c01780190ace158c02281290256043c1aa8009007a0212022c0190ac600bc01c800b008a3e2c7ff90030012397c01c81c120fe0b1c61f80651f0d011600c8563005e002c3fb8705001200a402386d1008a3e6c39a8052808f39847328c671cc501163688f93226604844d44019805e00e4005800900ba00640148045010a038408781c107b2011c04e80b4808f011c2548061025a01d406e405980da05543f7900900b208dc1268b01023605b450a8207227d016663e844708aa016c19f8351220d00be016800b00ba01440048029000e01cc036802f017205b402c406d800e042c23a8c8300d9017600c823309f201741a286f880db042c1ea847500e233b202ec44d0466188202cc08f16022e5411e8e3280a3002402885670072002c037805d0106027c02c806d1f120b1c2588e0080db01b43fb8c750e0a375439a8e0a813f00e46df81271cbd020e7c28f810bce043202cc051187e002c2b185670072055404180470952070402c8f891c023e2c04f8f8680b30164368808998ea380a036c1c100b10176016805180a2002c037815500da3e1472e825700ba04047c0406d80de002c000805118ba0112000c001018d014603680510072002c04482c71c02397c2588f8881130554044806d0016044c6df8127810a31d2089c1550112002c0e08b9500b304ac02c80e880db0144005806d018f13e45c581270a1a13ac01484cc80db01440058045011e02d2028c1550112044c0058083008e131c01c80c700da02e404283d5038210c409a8e0100a23e2209ac3d900f643a47024113801605540418047098e022401c8113026a01b42f485ef1fa501b6005806c826b002c0aa8083008e131c0898089026a02142f485ef07b201ec70f413580160554041806d808e12a47f2800b008e131c2548039172a01b43fb9043034206dc38281eb03de0672089c1550112002c64287f7172a41c474381db1b89043e7c685e71f2104062f38b9481d3381c2f38e0a818f002c0708112815b02dc705400189f200040934083860a0c0c11681b3029501b60238c1f09522c9a023c0fd00462c244024019845a06cc0a9400b8c12011c00c800b0ac601b401c8f891f163e1c1d48009026a397a036c047003201bc01c8f7880b30164074404780e6011a025c10f1c11011e025800b0ac60064023806d06aa0cd409b80090dea289c19e83a90f5239944db871720061ef40e0853b14fd01b600c800b018e159c7cf85e51f42012c023856318ee3e72025c04b008e0064005856306aa00247ca803d1cc1012e00c8f92808f012c02380190016158c09b806f135e01b40398ec680db0f5c0e185cf219a00242c588131cba1c640ae404b803201bc7be4047803201bc7bd4019805a002e06381550072022c080800b098a0c3c2208019008e3e342f2810b1f1d011e00c85fb08aa284c10180830096011c2f280d11ccd011e0688e688033284c0a381570271002e0aa80c7020201b401c80191f0e002403986f51cbe0274005401980de01b409d80ad008e00647c9413b815a3dea036c15500da0406226810080db031c09d80cb02da01b209dc06f018e17a409d8039027a3f3c7e483a9028a0024740413d80de031c2f4813b027a053c0d080ad1faa0d5406480091d1504f62f4816d001202b47ea835f1d1504ee01c8fb3015a3eda098c039021615ca08cc58912b6145c15f40c78c12031a041c0830bf61154262858908da191c09d895b145e09dc13d839907a2104c1a08b9d0b65026e04d8f78818f04640228563007201bc0638f791f0e46747c54119826201142b1813d018e1b4408c89a907520024732413d8262031c52c8f9282631bac022806f005a3dea093c44d081104660048e62822f2e540a640ad815a1eb481f915082272e54730411180523dea086c15504ae37fc89b8f7c820f2e5472e41018466452408340c7805a011204dc08f1dad01be037801d177215a404bc0090075005604b8015009101be14f802900de14f429a8073099a4242037c06f0052112c063809b00e6040c215880f2121031e2258039018e2f9c19681fb2121038664280e081f301cc02940458fde1fdc7f780448157046c05540cd8202033201bc609006d03ae08b8a4c810b044c53e402b80560212049c009000900ee01d80390026)))) (q (q (ReplayFast.packedGroup 6 0x1fb43f287f3105a3e047c2809300723e0c06085a30cae20dc0ef800f08aa08dc0228bad02ca02c402e8663006209c4035806906ee2eec2be4045808a37fa025c0490026002c000404980c60a7409b80930036002c02580eb1e963d441aa83d508620c843cd90090091012e14e81370126006c7a88f4b0a9e04dc04987ad00930d54004805f0ad600de01480148043006c041400b853a00dc024805d006e002c02584c50952008400d80151ea2020c1eb83890f76002480487fd004d012e01b85850262332a024c6090092013401080370072006c038804b019a0222038cf8f1f123e3406a8a8907b5012e00f804b01ce3812024c0210b0a00dc2b180730e16002c0248a130bf6009c00d84551d6a034404140498016005400d8df3003e020a010c00700420122036c0d507b5012603680370b0a332c01c807106ee158c0398027004a06dc065834503b201d40b187ff0c7203641e384230092173404880af08aa269404d407180da017401b4045800e06142b1804480db00dc005804180e6463a01bc071003a024c020807300da00da038c041012600e4787801b0005018e00d802e8083025c049801d0082182400a404180e600dc020804d0012009c00e809300f2023c04180351ead0106049801b003a020c304800907aa042c00a8027008210c4254867d1be5018601780510bce01e2023c031147602aa022c14f0cbe05440308165008a018c038404583960734084402d8ade011200dc0730052023c02980bf0036002c047802d008e3b142f786ea808f00b400d80bf0016023c05d80d700f900b605f802d213e00445c180470466037a023c01b011e038c375401b817e002c016808f00723ae477380111dda17b400d805301163bbc16380011dd6083c29681bd03421bdc651815302da086c02380a107b5022e01c800b1d7200447768ee7198a0a7c04586391dae0a4c2a787f3220240fc3fd91871dd20d140db83c70066161410d85b7075a3baa00dc08f007202fc0058eb900223bb42f68ee7014a006c045830f098a17ec76b8431089a0464411805d1bb1029601c808f013238a414d8eee8023004404c8054810700e404140a38072397a050c2b11dad027e3688014813b000403c406f8da61a3a028cf5900e601ba00bc051002d0236067805e810f1c2c05c4083805e3d3203cc07901050216004805e81073b0403e8f550106020402f4083824603c47ba407d9d823d5401c82030992042c7b28015024a1baa03cc08f1ea9019e072805e802b031407c400f801e003401d8004801f001402e80270be202140078dc70fe620b46e78079066a01546e686d30cae077c319823708aa02c40578015068630b41bb8dc10eae3162007c00f002b0054002400f80f2009c2f88085000a019c2a787ad0e260cfc22a8065048e02c405782ef0166003c0b240798072015474185f1000a158c73e86571cbe427c338800500ca091c0138e85038a1b4c22a80b1022a1bec1728e29051630ca032c563213e06bc0324077807201dc002807900bd01de01d8077001901e6047800280ef009c03e80270be202140478e630d563ffc84687ed0fd6200c2a787ad0fee1c142e784910b32109c72e8355051a0e0c34785c10679019e1ab835b1ce100ee0138000801b00ec718800d01523a2a006c01900720034740403b811e399a00ac34501960ab41e581b7002a047a00cc01900723a0200cc03b066a39d400c800b1cae01543fb870500ce061474983550cb210c4215846519360294327816503421cb2033c0271d3a3a6c1ac87ad007633f467d8dcb06ae1ad488a865921e614041fe845709b21f8202ac5f7020900ee01380848033001472b803b004e3a7473a80551d36006463a8dca80bf17240398e22804f009c002829f0072017c01380051cda019c0c2807715c23a0203bc03900be01dc7418027000a39b403381850bca01e40658e7e80ef00e402f8027000a39b40338185010d019e02f8609004e00e4033807701e63a0a03bc03900be17b472f4067804e017c01c8dc3000a01e473f812f1cfa3a0c1ae88230862019c06580771d0101e601c860900be467473d405f80be1bac02f8609004e001401c829f1cde31d403c8dc480bf1824041808d0176017a046ce8d0bda3982041c60901e6009a02fc13901ed009e01c80831c9e009c726805f001a3942013c08d0106009c0a38e50804f020c729837f010600e47278027010600e45bc408d8072020c7278e591ca602740468e56813b26ec0418e531cb2393401c80831c9e0d5463885ed1c95023604185e514b239340418c450ba1020e005801d007501f60478e6a80cb01940a740618486018203ac181029d01962b1806480e30994598406f811e3b12036c08f1e9501960c181af2231018612381ae80bb06140654055805e1fdc11e82890e0a1de4051852e808f26f489a83da808302f400c807308ea042c25f81e4805f00e4001c02900063e1c001802f003a01042a787f70e3240fc38280091cbe41fc163802302b50106001802f003a3e442f58f8f0bce036c7c6402f8006002c78d4003805201540018fff20060074004802f0da23e6c39a80f8805f1bac730400380520024001804700aa0074039844d171613e428684cd020641e4226801d00820f54069802f00f9010600e80ad1c05000e0148055003a01740018f9b0082) (ReplayFast.packedGroup 4 0xf7c008400f8016003c0098c65012600dc00e81730b021fb42f480608023071c076400f801600241aa8073004a3194029845f00ed002e001800f00160d5409b80030036002473280c9038e1ff41ef87a9159a1c5c8018ce300ae29fc0b08b8103ce0a942068689035a3ea43b886090e4a3e5403d807e8017000c04980630015003e00d8f9c8017006c7a9400380060084049801b000600e4005805d1c01002e015800f0036000c01c801f001603ec0088f91053a3de40118f870b0e2f8c1d080c31f1100ae0408010804703bc7c74011801600e4001801b0022007c07d4011800600e400582c70022008c630800e8007006c001402380ca091c0408047023602c200fc0ff00a9000e01c8003003e021400580390006007c02880230b463d5a011c0230072000c00f800b00a21fdc382804f002a161c015809900ce3ad2011c0490072000c00f8f0d001601442f3809c803f024c02e80930016007c011805b005a03ca011c00b003e382c7ff80311c060f5c6568dd50012008c01f800e8063002c00f8e0b012600b470485a3155e003a00fc03106ae31c401880930ac6002c00f8001010e161c070403180960a747c0800b007a024c01c8f7d008a3e0c018816d030a01b2022c29d0126158c2b7802d0baa3dec07a8dfe80630a747be800b007a)) (q (ReplayFast.packedGroup 3 0x11542fd8f7a8023001c7c0400d800e3e0a000c00b001200140038003053e000400a80431ffe004c8468e5d001a39cc73c80111ced005600d856f000a000c01c8e5d1efe3df40e383df08be212c06a80170079004e0e383df0129003e14f80928017006c0058063000e0a7c7a5400b80c6001c00580090026017c0e3800f0bce0144304805f0006005402c8705145602347af400f8052027a005c00700c601e44dd8040800f006c007802f1ea2024c007800b0012398c00f8025000e3e4c1b4803302390046355828900dd003e007800b00220064008801b005e021200cc093001200ea007c00b0632003c00480190023) (q (ReplayFast.packedGroup 2 0x3e2401c80031f16173c00480a3038e001c3048f870dea1e22003c0090146071c00180391f163e44128801f1f1d001600d80830003002c0048001053e0012000c0090002009c0058005000e007c006856700360f7c00180391efe3df416c845f14ca0352006c0090002009c003801b001a00442f28035135a) (ReplayFast.packedGroup 0 0x4010800f000200e400d80051ef2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33164 : (runProg 6 (evenMask 217) (s33164,get4 s33164 0) p33164).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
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
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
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
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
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
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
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
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h55 h66 h67 h70 h74 h75 h85 h89 h105 h116 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u6 := (R u70 Z247 70)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s33164 := ⟨⟨⟨⟨⟨⟨(R u65 Z29 65),Z3800,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1245 96),Z4861,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2039 48),Z5706,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2965,(R Z6830 u89 89),Z2965,Z2965⟩⟩,⟨⟨(R u70 Z380 70),Z4046,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u21 Z1477 21),Z5231,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2243 48),Z5819,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3111,Z7142,Z3111,Z3111⟩⟩,⟨⟨(R u70 Z706 70),Z4346,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u96 Z1647 96),Z5394,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2406 48),Z6164,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3322,Z7480,Z3322,Z3322⟩⟩,⟨⟨Z1016,Z4650,Z1016,Z1016⟩,⟨Z1873,Z5529,Z1873,Z1873⟩,⟨(R (R Z2651 u50 50) u51 51),Z6540,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3572,(R Z7694 u89 89),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3831,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1325,Z4932,Z1325,Z1325⟩,⟨(R u112 Z2076 112),Z5739,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2997 u121 121),Z7068,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R u75 Z544 75),Z4150,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1519,Z5292,Z1519,Z1519⟩,⟨(R u112 Z2281 112),Z5866,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3153 u121 121),Z7398,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z777,Z4414,Z777,Z777⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5422,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2456 48),Z6332,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3394,(R Z7517 u89 89),Z3394,Z3394⟩⟩,⟨⟨Z1095,Z4745,Z1095,Z1095⟩,⟨Z1924,Z5561,Z1924,Z1924⟩,⟨Z2764,Z6624,Z2764,Z2764⟩,⟨Z3639,(R (R Z7721 u89 89) u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z3868,(R u70 (R Z294 u66 66) 70),(R u70 (R Z294 u66 66) 70)⟩,⟨(R Z1385 u11 11),Z5062,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u105 (R u74 Z2166 74) 105),Z5765,(R u105 (R u74 Z2166 74) 105),(R u105 (R u74 Z2166 74) 105)⟩,⟨Z3033,(R Z7089 u116 116),Z3033,Z3033⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4214,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1557 96),Z5328,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u105 Z2334 105),Z5960,(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3189,Z7420,Z3189,Z3189⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4498,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5466,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2480 112),Z6368,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3464,Z7545,Z3464,Z3464⟩⟩,⟨⟨(R u21 Z1160 21),Z4789,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u70 Z1959 70),Z5585,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u55 Z2807 55),Z6738,(R u55 Z2807 55),(R u55 Z2807 55)⟩,⟨Z3670,Z7766,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z336,Z3886,Z336,Z336⟩,⟨(R u32 Z1431 32),Z5160,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u105 Z2217 105),Z5794,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3066,(R Z7120 u89 89),Z3066,Z3066⟩⟩,⟨⟨Z654,Z4278,Z654,Z654⟩,⟨(R u96 Z1599 96),Z5368,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2363 48),Z6111,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3256,Z7451,Z3256,Z3256⟩⟩,⟨⟨Z967,Z4574,Z967,Z967⟩,⟨Z1840,Z5498,Z1840,Z1840⟩,⟨(R u113 Z2554 113),Z6432,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3515,Z7595,Z3515,Z3515⟩⟩,⟨⟨(R u32 Z1209 32),Z4819,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u55 Z1997 55),Z5624,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R (R Z2891 u116 116) u119 119),Z6791,(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩,⟨Z3759,Z7852,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3817,Z159,Z159⟩,⟨Z1258,Z4875,Z1258,Z1258⟩,⟨(R u48 Z2047 48),Z5712,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2971 u50 50),(R Z6837 u89 89),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z389,Z4070,Z389,Z389⟩,⟨(R u21 Z1484 21),Z5257,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2253 48),Z5836,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3118,Z7147,Z3118,Z3118⟩⟩,⟨⟨Z739,Z4366,Z739,Z739⟩,⟨(R u96 Z1651 96),Z5399,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2410 48),(R Z6306 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3333,Z7487,Z3333,Z3333⟩⟩,⟨⟨Z1029,Z4682,Z1029,Z1029⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5537,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2724 113),Z6560,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3613,(R (R Z7699 u89 89) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3852,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u74 Z1347 74),Z5001,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u105 (R (R Z2131 u73 73) u97 97) 105),Z5746,(R u105 (R (R Z2131 u73 73) u97 97) 105),(R u105 (R (R Z2131 u73 73) u97 97) 105)⟩,⟨Z3005,Z7073,Z3005,Z3005⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4166,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1523 32),Z5304,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2295,Z5870,Z2295,Z2295⟩,⟨Z3158,Z7403,Z3158,Z3158⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4434,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1752,Z5429,Z1752,Z1752⟩,⟨(R u48 Z2462 48),Z6345,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3433,Z7523,Z3433,Z3433⟩⟩,⟨⟨(R u21 Z1104 21),Z4760,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1930,Z5565,Z1930,Z1930⟩,⟨Z2776,(R Z6668 u116 116),Z2776,Z2776⟩,⟨Z3645,(R Z7726 u89 89),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u70 (R Z299 u66 66) 70),Z3873,(R u70 (R Z299 u66 66) 70),(R u70 (R Z299 u66 66) 70)⟩,⟨(R u75 Z1405 75),Z5101,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u105 Z2170 105),Z5777,(R u105 Z2170 105),(R u105 Z2170 105)⟩,⟨Z3044,Z7094,Z3044,Z3044⟩⟩,⟨⟨Z622,Z4230,Z622,Z622⟩,⟨(R u96 Z1561 96),Z5333,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u105 Z2340 105),Z5978,(R u105 Z2340 105),(R u105 Z2340 105)⟩,⟨Z3205,(R Z7435 u89 89),Z3205,Z3205⟩⟩,⟨⟨Z927,Z4518,Z927,Z927⟩,⟨(R (R Z1813 u67 67) u97 97),Z5473,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2484 112),Z6389,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3489,Z7566,Z3489,Z3489⟩⟩,⟨⟨(R u55 Z1167 55),Z4798,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z1967,Z5591,Z1967,Z1967⟩,⟨(R u55 (R Z2811 u53 53) 55),Z6743,(R u55 (R Z2811 u53 53) 55),(R u55 (R Z2811 u53 53) 55)⟩,⟨Z3675,Z7773,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z346,Z3994,Z346,Z346⟩,⟨(R u96 Z1445 96),Z5183,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u75 Z2225 75),Z5803,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3078,(R Z7126 u89 89),Z3078,Z3078⟩⟩,⟨⟨Z664,Z4294,Z664,Z664⟩,⟨(R u96 Z1603 96),Z5374,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2377 112),Z6118,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3262 u119 119),Z7456,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R Z986 u67 67),Z4590,(R Z986 u67 67),(R Z986 u67 67)⟩,⟨Z1846,Z5507,Z1846,Z1846⟩,⟨(R u113 Z2558 113),(R Z6496 u89 89),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3524,Z7610,Z3524,Z3524⟩⟩,⟨⟨(R u32 Z1216 32),Z4831,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2016,Z5647,Z2016,Z2016⟩,⟨(R u49 Z2902 49),Z6797,(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨Z184,Z3823,Z184,Z184⟩,⟨(R u9 Z1266 9),Z4894,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R u112 Z2061 112),Z5720,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2986,(R Z6850 u116 116),Z2986,Z2986⟩⟩,⟨⟨(R u74 Z497 74),Z4098,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1502,Z5267,Z1502,Z1502⟩,⟨(R u48 Z2260 48),Z5848,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3130 u53 53),(R Z7158 u116 116),(R Z3130 u53 53),(R Z3130 u53 53)⟩⟩,⟨⟨(R Z749 u11 11),Z4382,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1655 96),Z5411,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2430 112),Z6312,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3341,Z7492,Z3341,Z3341⟩⟩,⟨⟨(R Z1039 u116 116),Z4702,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1906,Z5543,Z1906,Z1906⟩,⟨Z2749,(R Z6580 u116 116),Z2749,Z2749⟩,⟨Z3617,(R Z7704 u89 89),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3858,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u74 Z1352 74),Z5030,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2136,Z5750,Z2136,Z2136⟩,⟨Z3018,Z7079,Z3018,Z3018⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4182,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1533 32),Z5308,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2317 u41 41),Z5914,(R Z2317 u41 41),(R Z2317 u41 41)⟩,⟨Z3166,Z7409,Z3166,Z3166⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4458,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1762 u66 66) u97 97),Z5441,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2472 112),Z6349,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3451,Z7530,Z3451,Z3451⟩⟩,⟨⟨(R u70 Z1137 70),Z4764,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R Z1948 u6 6),Z5576,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2782,Z6688,Z2782,Z2782⟩,⟨Z3654,(R Z7735 u116 116),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z310,Z3877,Z310,Z310⟩,⟨(R u32 Z1414 32),Z5117,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u74 Z2181 74),Z5783,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R Z3049 u121 121),Z7099,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R u9 Z630 9),Z4246,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u32 Z1575 32),Z5339,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2349 48),Z5996,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3211,(R Z7441 u89 89),Z3211,Z3211⟩⟩,⟨⟨(R Z933 u66 66),Z4534,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1818,Z5478,Z1818,Z1818⟩,⟨(R u113 Z2506 113),Z6398,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3496,(R (R Z7582 u89 89) u116 116),Z3496,Z3496⟩⟩,⟨⟨(R (R Z1196 u85 85) u119 119),Z4804,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1977,Z5608,Z1977,Z1977⟩,⟨(R u55 Z2843 55),Z6779,(R u55 Z2843 55),(R u55 Z2843 55)⟩,⟨Z3716,Z7790,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4010,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1452 96),Z5187,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u105 Z2229 105),Z5809,(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨(R Z3100 u116 116),(R Z7131 u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z669 u73 73),Z4310,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1607 96),Z5382,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2388 112),Z6132,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7462 u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z992,Z4614,Z992,Z992⟩,⟨Z1859,Z5514,Z1859,Z1859⟩,⟨(R u113 Z2617 113),(R Z6504 u89 89),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3533,(R Z7621 u116 116),Z3533,Z3533⟩⟩,⟨⟨(R u96 Z1229 96),Z4842,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2025,Z5652,Z2025,Z2025⟩,⟨Z2946,Z6805,Z2946,Z2946⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3827,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R Z1276 u17 17),Z4902,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨(R u112 Z2070 112),Z5728,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2993 u121 121),(R Z6871 u116 116),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4118,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R Z1515 u89 89),Z5284,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2274 112),Z5862,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3141,Z7166,Z3141,Z3141⟩⟩,⟨⟨Z766,Z4398,Z766,Z766⟩,⟨Z1712,Z5415,Z1712,Z1712⟩,⟨(R u112 Z2434 112),Z6320,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3388,(R Z7512 u89 89),Z3388,Z3388⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4722,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R Z1918 u97 97),Z5550,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R (R Z2756 u50 50) u53 53),Z6600,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3632,(R Z7710 u89 89),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3862,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1362,Z5053,Z1362,Z1362⟩,⟨(R (R Z2161 u10 10) u41 41),Z5758,(R (R Z2161 u10 10) u41 41),(R (R Z2161 u10 10) u41 41)⟩,⟨(R Z3025 u51 51),(R Z7084 u89 89),(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨(R Z590 u11 11),Z4198,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1547 96),Z5317,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u105 Z2327 105),Z5942,(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨Z3180,Z7414,Z3180,Z3180⟩⟩,⟨⟨Z894,Z4478,Z894,Z894⟩,⟨(R (R Z1786 u33 33) u51 51),Z5453,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2476 112),Z6361,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3456,Z7538,Z3456,Z3456⟩⟩,⟨⟨(R u70 Z1141 70),Z4768,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u70 Z1954 70),Z5581,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨Z2786,Z6733,Z2786,Z2786⟩,⟨Z3661,(R Z7757 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3881,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1424 32),Z5147,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2210 u41 41),Z5787,(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨Z3055,Z7105,Z3055,Z3055⟩⟩,⟨⟨Z646,Z4262,Z646,Z646⟩,⟨(R u32 Z1579 32),Z5353,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2359 48),Z6020,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u55 Z3228 55),Z7445,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4550,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1824,Z5486,Z1824,Z1824⟩,⟨(R u113 Z2514 113),Z6416,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3505,(R Z7587 u89 89),Z3505,Z3505⟩⟩,⟨⟨(R (R Z1200 u85 85) u119 119),Z4814,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z1990,Z5614,Z1990,Z1990⟩,⟨Z2853,Z6784,Z2853,Z2853⟩,⟨Z3735,Z7811,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z375 u6 6),Z4026,(R Z375 u6 6),(R Z375 u6 6)⟩,⟨Z1463,Z5203,Z1463,Z1463⟩,⟨(R u75 Z2233 75),Z5813,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3105,Z7136,Z3105,Z3105⟩⟩,⟨⟨(R Z695 u6 6),Z4326,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u96 Z1643 96),Z5388,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2402 48),Z6152,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7474 u116 116),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1005,Z4634,Z1005,Z1005⟩,⟨(R Z1868 u116 116),Z5524,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2647,(R Z6528 u89 89),Z2647,Z2647⟩,⟨Z3561,(R Z7688 u89 89),Z3561,Z3561⟩⟩,⟨⟨(R u96 Z1238 96),Z4854,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2029 u119 119),Z5686,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2953,Z6810,Z2953,Z2953⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),Z3810,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97)⟩,⟨(R u96 Z1247 96),Z4867,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2041 48),Z5707,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2967 u50 50),(R Z6831 u89 89),(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨(R u70 Z382 70),Z4050,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u21 Z1480 21),Z5237,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2247 48),Z5832,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3112,Z7143,Z3112,Z3112⟩⟩,⟨⟨(R u74 (R u70 Z715 70) 74),Z4350,(R u74 (R u70 Z715 70) 74),(R u74 (R u70 Z715 70) 74)⟩,⟨(R u96 Z1648 96),Z5396,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2407 48),Z6168,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3326,Z7481,Z3326,Z3326⟩⟩,⟨⟨Z1017,Z4658,Z1017,Z1017⟩,⟨(R (R Z1892 u33 33) u53 53),Z5531,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6547 u116 116),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3578,(R Z7695 u89 89),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3842,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1329,Z4945,Z1329,Z1329⟩,⟨Z2079,Z5743,Z2079,Z2079⟩,⟨Z2998,Z7069,Z2998,Z2998⟩⟩,⟨⟨(R u75 Z545 75),Z4154,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1520 32),Z5293,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2285 112),Z5867,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3154 u121 121),(R Z7400 u89 89),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4418,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5423,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2457 48),Z6338,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3395,(R Z7520 u89 89),Z3395,Z3395⟩⟩,⟨⟨(R u21 Z1096 21),Z4756,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1925,Z5562,Z1925,Z1925⟩,⟨Z2771,Z6628,Z2771,Z2771⟩,⟨Z3641,(R (R Z7722 u89 89) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z3869,(R u70 (R Z295 u66 66) 70),(R u70 (R Z295 u66 66) 70)⟩,⟨(R u75 Z1394 75),Z5068,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u105 Z2167 105),Z5766,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z3034,Z7090,Z3034,Z3034⟩⟩,⟨⟨Z618,Z4218,Z618,Z618⟩,⟨(R u96 Z1558 96),Z5330,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2337,Z5970,Z2337,Z2337⟩,⟨Z3190,Z7421,Z3190,Z3190⟩⟩,⟨⟨Z920,Z4502,Z920,Z920⟩,⟨Z1796,Z5467,Z1796,Z1796⟩,⟨(R u112 Z2481 112),Z6372,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3465,(R Z7552 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u55 (R u21 Z1161 21) 55),Z4790,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R u70 Z1960 70),Z5586,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),Z6739,(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩,⟨Z3671,Z7767,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z340,Z3974,Z340,Z340⟩,⟨(R u32 Z1432 32),Z5164,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u105 Z2218 105),Z5795,(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨Z3067,(R (R Z7122 u89 89) u116 116),Z3067,Z3067⟩⟩,⟨⟨Z658,Z4282,Z658,Z658⟩,⟨(R u96 Z1600 96),Z5371,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2364 48),Z6112,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R Z3258 u119 119),Z7452,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z971,Z4578,Z971,Z971⟩,⟨Z1843,Z5503,Z1843,Z1843⟩,⟨(R u113 Z2555 113),Z6440,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3517,(R Z7599 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u32 Z1210 32),Z4826,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2004,Z5628,Z2004,Z2004⟩,⟨(R Z2892 u116 116),Z6792,(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨Z160,Z3818,Z160,Z160⟩,⟨(R u9 Z1260 9),Z4878,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u48 Z2048 48),Z5713,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2983,(R Z6838 u89 89),Z2983,Z2983⟩⟩,⟨⟨(R u70 Z392 70),Z4078,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1485,Z5263,Z1485,Z1485⟩,⟨(R u48 Z2254 48),Z5837,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3121,Z7149,Z3121,Z3121⟩⟩,⟨⟨(R Z746 u11 11),Z4370,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1652 96),Z5402,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2411 48),(R Z6307 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3335,Z7488,Z3335,Z3335⟩⟩,⟨⟨Z1036,Z4686,Z1036,Z1036⟩,⟨Z1899,Z5538,Z1899,Z1899⟩,⟨(R (R Z2731 u85 85) u119 119),Z6564,(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,⟨Z3614,(R Z7700 u89 89),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3854,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1348,Z5007,Z1348,Z1348⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),Z5747,(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩,⟨Z3006,Z7074,Z3006,Z3006⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4170,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1530 32),Z5305,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2303,Z5871,Z2303,Z2303⟩,⟨Z3163,(R Z7405 u116 116),Z3163,Z3163⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4438,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1755,Z5430,Z1755,Z1755⟩,⟨(R u48 Z2465 48),Z6346,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3434,(R Z7525 u116 116),Z3434,Z3434⟩⟩,⟨⟨Z1113,Z4761,Z1113,Z1113⟩,⟨Z1932,Z5571,Z1932,Z1932⟩,⟨Z2777,(R Z6672 u116 116),Z2777,Z2777⟩,⟨Z3647,(R Z7730 u89 89),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z300,Z3874,Z300,Z300⟩,⟨(R u75 Z1406 75),Z5104,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u105 (R u74 Z2171 74) 105),Z5778,(R u105 (R u74 Z2171 74) 105),(R u105 (R u74 Z2171 74) 105)⟩,⟨(R Z3046 u121 121),(R Z7096 u89 89),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R u9 Z624 9),Z4234,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨Z1572,Z5334,Z1572,Z1572⟩,⟨Z2341,Z5980,Z2341,Z2341⟩,⟨Z3207,(R Z7436 u89 89),Z3207,Z3207⟩⟩,⟨⟨(R Z930 u66 66),Z4522,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R (R Z1814 u67 67) u97 97),Z5475,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2485 112),Z6391,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3491,(R Z7578 u89 89),Z3491,Z3491⟩⟩,⟨⟨Z1180,Z4799,Z1180,Z1180⟩,⟨(R u70 Z1969 70),Z5592,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),Z6745,(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩,⟨Z3708,Z7774,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z3998,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1446 96),Z5184,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u105 Z2226 105),Z5805,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨Z3081,(R Z7127 u89 89),Z3081,Z3081⟩⟩,⟨⟨(R Z665 u73 73),Z4298,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1604 96),Z5375,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2378 112),Z6120,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3264,Z7458,Z3264,Z3264⟩⟩,⟨⟨(R Z988 u67 67),Z4602,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨Z1848,Z5508,Z1848,Z1848⟩,⟨(R Z2574 u116 116),(R Z6497 u89 89),(R Z2574 u116 116),(R Z2574 u116 116)⟩,⟨Z3525,Z7611,Z3525,Z3525⟩⟩,⟨⟨(R u32 Z1218 32),Z4837,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2018,Z5648,Z2018,Z2018⟩,⟨(R u49 Z2904 49),Z6798,(R u49 Z2904 49),(R u49 Z2904 49)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨Z185,Z3824,Z185,Z185⟩,⟨Z1267,Z4899,Z1267,Z1267⟩,⟨(R u112 Z2064 112),Z5723,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2988,(R Z6857 u116 116),Z2988,Z2988⟩⟩,⟨⟨(R u74 Z498 74),Z4106,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1508,Z5272,Z1508,Z1508⟩,⟨(R u48 Z2261 48),Z5849,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3131 u53 53),(R Z7160 u116 116),(R Z3131 u53 53),(R Z3131 u53 53)⟩⟩,⟨⟨(R u75 Z761 75),Z4386,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1656 96),Z5412,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2431 112),Z6314,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3357,Z7493,Z3357,Z3357⟩⟩,⟨⟨(R Z1040 u116 116),Z4710,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1911,Z5547,Z1911,Z1911⟩,⟨Z2750,Z6584,Z2750,Z2750⟩,⟨Z3618,(R (R Z7706 u89 89) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u70 Z281 70),Z3859,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R u74 Z1353 74),Z5035,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2150,Z5751,Z2150,Z2150⟩,⟨(R Z3020 u51 51),Z7080,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨Z565,Z4186,Z565,Z565⟩,⟨(R u32 Z1534 32),Z5309,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2318 u41 41),Z5922,(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨Z3167,Z7410,Z3167,Z3167⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4462,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5444,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2473 112),Z6350,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3452,Z7531,Z3452,Z3452⟩⟩,⟨⟨(R u70 Z1138 70),Z4765,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R Z1950 u6 6),Z5577,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z2783,Z6704,Z2783,Z2783⟩,⟨Z3656,Z7738,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z320,Z3878,Z320,Z320⟩,⟨(R u32 Z1418 32),Z5137,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u74 Z2182 74),Z5784,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R Z3051 u121 121),(R Z7101 u116 116),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R u9 Z631 9),Z4250,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1576 32),Z5342,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2350 48),Z6000,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u55 Z3222 55),(R Z7442 u89 89),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R Z934 u66 66),Z4538,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1820,Z5480,Z1820,Z1820⟩,⟨(R u113 Z2507 113),Z6400,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3498,(R Z7583 u89 89),Z3498,Z3498⟩⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z4806,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z1978,Z5609,Z1978,Z1978⟩,⟨(R u55 Z2844 55),Z6780,(R u55 Z2844 55),(R u55 Z2844 55)⟩,⟨Z3719,Z7795,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z352 u67 67),Z4014,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1456 96),Z5189,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u105 (R u75 Z2230 75) 105),Z5810,(R u105 (R u75 Z2230 75) 105),(R u105 (R u75 Z2230 75) 105)⟩,⟨Z3101,Z7132,Z3101,Z3101⟩⟩,⟨⟨(R Z670 u73 73),Z4314,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1608 96),Z5383,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2389 112),Z6136,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7465,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z993,Z4618,Z993,Z993⟩,⟨(R Z1865 u116 116),Z5520,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R Z2626 u116 116) u119 119),(R (R Z6512 u89 89) u116 116),(R (R Z2626 u116 116) u119 119),(R (R Z2626 u116 116) u119 119)⟩,⟨Z3553,Z7630,Z3553,Z3553⟩⟩,⟨⟨(R u96 Z1232 96),Z4848,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2026 u119 119),Z5658,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2947,(R Z6807 u89 89),Z2947,Z2947⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3828,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1307,Z4903,Z1307,Z1307⟩,⟨(R u112 Z2071 112),Z5731,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2994 u121 121),(R Z6872 u116 116),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4122,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R Z1516 u85 85),Z5287,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2275 112),Z5863,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3145,Z7170,Z3145,Z3145⟩⟩,⟨⟨(R u75 Z767 75),Z4402,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1723,Z5416,Z1723,Z1723⟩,⟨(R u112 Z2435 112),(R Z6326 u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3390,(R Z7513 u89 89),Z3390,Z3390⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4726,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1920 u97 97),Z5555,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6608 u116 116),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3633,(R Z7711 u89 89),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u70 Z288 70),Z3863,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1371,Z5055,Z1371,Z1371⟩,⟨(R Z2162 u10 10),Z5759,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3030,Z7085,Z3030,Z3030⟩⟩,⟨⟨(R Z591 u10 10),Z4202,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1548 96),Z5318,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u105 Z2328 105),Z5946,(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨Z3181,Z7415,Z3181,Z3181⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4482,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5456,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2477 112),Z6362,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3460,(R Z7540 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R Z1143 u85 85),Z4779,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1955,Z5582,Z1955,Z1955⟩,⟨(R u55 Z2795 55),Z6734,(R u55 Z2795 55),(R u55 Z2795 55)⟩,⟨Z3663,(R Z7758 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z328,Z3882,Z328,Z328⟩,⟨(R u32 Z1425 32),Z5151,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R Z2211 u11 11) u41 41),Z5788,(R (R Z2211 u11 11) u41 41),(R (R Z2211 u11 11) u41 41)⟩,⟨Z3056,Z7106,Z3056,Z3056⟩⟩,⟨⟨Z647,Z4266,Z647,Z647⟩,⟨(R u32 Z1580 32),Z5354,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2360 48),Z6024,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u55 Z3229 55),(R Z7447 u116 116),(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4554,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1828,Z5487,Z1828,Z1828⟩,⟨(R u113 Z2517 113),Z6420,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3506,Z7588,Z3506,Z3506⟩⟩,⟨⟨Z1201,Z4816,Z1201,Z1201⟩,⟨(R u55 Z1991 55),Z5616,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨Z2866,Z6785,Z2866,Z2866⟩,⟨Z3741,Z7815,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z377 u6 6),Z4030,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1466,Z5211,Z1466,Z1466⟩,⟨(R u75 Z2234 75),Z5814,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3106,Z7137,Z3106,Z3106⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z4330,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨(R u96 Z1644 96),Z5389,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2403 48),Z6157,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7476 u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1009,Z4638,Z1009,Z1009⟩,⟨(R Z1869 u116 116),Z5525,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2648,(R Z6532 u89 89),Z2648,Z2648⟩,⟨Z3564,(R Z7689 u89 89),Z3564,Z3564⟩⟩,⟨⟨(R u96 Z1241 96),Z4857,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2030,Z5692,Z2030,Z2030⟩,⟨Z2958,(R Z6812 u116 116),Z2958,Z2958⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3813,Z141,Z141⟩,⟨Z1255,Z4871,Z1255,Z1255⟩,⟨(R u48 Z2044 48),Z5708,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2968 u50 50),(R (R Z6833 u89 89) u116 116),(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R u70 Z383 70),Z4058,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u21 Z1481 21),Z5242,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u48 Z2248 48),Z5833,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3115,Z7144,Z3115,Z3115⟩⟩,⟨⟨Z724,Z4354,Z724,Z724⟩,⟨(R u96 Z1649 96),Z5397,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2408 48),Z6294,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3328,Z7482,Z3328,Z3328⟩⟩,⟨⟨Z1018,Z4666,Z1018,Z1018⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5533,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2712 113),(R Z6548 u116 116),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3589,(R Z7696 u89 89),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3847,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1330 u10 10),Z4960,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u105 Z2110 105),Z5744,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨Z2999,(R Z7071 u89 89),Z2999,Z2999⟩⟩,⟨⟨(R u75 Z548 75),Z4158,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1521 32),Z5298,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2286 112),Z5868,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3156 u121 121),Z7401,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4422,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1749,Z5424,Z1749,Z1749⟩,⟨(R u48 Z2458 48),Z6340,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3397,(R Z7521 u89 89),Z3397,Z3397⟩⟩,⟨⟨(R u21 Z1099 21),Z4757,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1927,Z5563,Z1927,Z1927⟩,⟨Z2774,(R Z6656 u116 116),Z2774,Z2774⟩,⟨Z3642,(R Z7724 u89 89),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z3871,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,⟨(R u75 Z1396 75),Z5072,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u105 Z2168 105),Z5767,(R u105 Z2168 105),(R u105 Z2168 105)⟩,⟨Z3035,Z7092,Z3035,Z3035⟩⟩,⟨⟨(R u9 Z619 9),Z4222,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1559 96),Z5331,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u105 Z2338 105),Z5972,(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨Z3191,Z7422,Z3191,Z3191⟩⟩,⟨⟨Z922,Z4510,Z922,Z922⟩,⟨Z1797,Z5469,Z1797,Z1797⟩,⟨(R u112 Z2482 112),(R Z6380 u116 116),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3467,(R Z7554 u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u55 (R u21 Z1163 21) 55),Z4791,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨Z1962,Z5588,Z1962,Z1962⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),Z6740,(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩,⟨Z3672,Z7768,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z341,Z3982,Z341,Z341⟩,⟨(R u96 Z1440 96),Z5179,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u105 (R u75 Z2219 75) 105),Z5798,(R u105 (R u75 Z2219 75) 105),(R u105 (R u75 Z2219 75) 105)⟩,⟨Z3075,(R Z7123 u89 89),Z3075,Z3075⟩⟩,⟨⟨Z659,Z4286,Z659,Z659⟩,⟨(R u96 Z1601 96),Z5372,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2375 112),Z6114,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3260,Z7453,Z3260,Z3260⟩⟩,⟨⟨(R Z983 u67 67),Z4582,(R Z983 u67 67),(R Z983 u67 67)⟩,⟨Z1844,Z5504,Z1844,Z1844⟩,⟨(R u113 Z2556 113),Z6444,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3519,Z7602,Z3519,Z3519⟩⟩,⟨⟨(R u32 Z1212 32),Z4828,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2007,Z5637,Z2007,Z2007⟩,⟨(R u49 Z2895 49),(R Z6795 u89 89),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨Z161,Z3820,Z161,Z161⟩,⟨Z1261,Z4882,Z1261,Z1261⟩,⟨(R u48 Z2050 48),Z5715,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2984,Z6839,Z2984,Z2984⟩⟩,⟨⟨Z404,Z4082,Z404,Z404⟩,⟨(R u21 Z1486 21),Z5264,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2255 48),Z5841,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3124,Z7150,Z3124,Z3124⟩⟩,⟨⟨(R Z747 u11 11),Z4374,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1653 96),Z5405,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2428 112),(R Z6308 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3337,(R Z7490 u89 89),Z3337,Z3337⟩⟩,⟨⟨(R Z1037 u116 116),Z4690,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1900,Z5540,Z1900,Z1900⟩,⟨Z2734,Z6568,Z2734,Z2734⟩,⟨Z3615,(R Z7702 u89 89),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3855,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u74 Z1350 74),Z5020,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),Z5748,(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩,⟨Z3009,(R Z7076 u116 116),Z3009,Z3009⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4174,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1531 32),Z5306,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2309,Z5872,Z2309,Z2309⟩,⟨Z3164,Z7406,Z3164,Z3164⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4450,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5434,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2469 48),Z6347,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3436,Z7528,Z3436,Z3436⟩⟩,⟨⟨(R Z1121 u6 6),Z4762,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1936,Z5573,Z1936,Z1936⟩,⟨Z2780,Z6680,Z2780,Z2780⟩,⟨Z3649,(R Z7731 u89 89),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z308,Z3875,Z308,Z308⟩,⟨(R Z1408 u89 89),Z5110,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u105 (R u74 Z2172 74) 105),Z5781,(R u105 (R u74 Z2172 74) 105),(R u105 (R u74 Z2172 74) 105)⟩,⟨(R Z3047 u121 121),Z7097,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R u9 Z625 9),Z4238,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1573 32),Z5336,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2345,Z5991,Z2345,Z2345⟩,⟨Z3208,(R (R Z7438 u89 89) u116 116),Z3208,Z3208⟩⟩,⟨⟨Z931,Z4526,Z931,Z931⟩,⟨(R (R Z1815 u67 67) u97 97),Z5476,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2487 112),Z6392,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3493,(R Z7579 u89 89),Z3493,Z3493⟩⟩,⟨⟨Z1191,Z4801,Z1191,Z1191⟩,⟨(R u70 Z1970 70),Z5597,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨Z2840,Z6746,Z2840,Z2840⟩,⟨Z3710,(R Z7785 u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4002,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1450 96),Z5185,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u105 Z2227 105),Z5807,(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨Z3094,Z7128,Z3094,Z3094⟩⟩,⟨⟨(R Z666 u73 73),Z4302,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1605 96),Z5376,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2385 112),Z6130,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7459,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z989,Z4606,Z989,Z989⟩,⟨Z1851,Z5511,Z1851,Z1851⟩,⟨(R u113 Z2615 113),(R Z6499 u89 89),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3528,(R Z7618 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u32 Z1219 32),Z4839,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2021,Z5649,Z2021,Z2021⟩,⟨(R u49 Z2908 49),(R Z6800 u116 116),(R u49 Z2908 49),(R u49 Z2908 49)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨Z186,Z3825,Z186,Z186⟩,⟨(R u9 Z1270 9),Z4900,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨(R u112 Z2065 112),Z5724,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2991,Z6861,Z2991,Z2991⟩⟩,⟨⟨(R u74 Z501 74),Z4110,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5277,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2269 112),Z5850,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3134,(R Z7161 u116 116),Z3134,Z3134⟩⟩,⟨⟨(R u75 Z762 75),Z4390,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1657 96),Z5413,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2432 112),Z6316,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3384,(R Z7495 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R Z1041 u116 116),Z4714,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1912,Z5548,Z1912,Z1912⟩,⟨Z2754,Z6592,Z2754,Z2754⟩,⟨Z3619,(R Z7707 u89 89),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u70 Z282 70),Z3860,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨(R Z1355 u89 89),Z5045,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2153,Z5752,Z2153,Z2153⟩,⟨(R Z3021 u51 51),Z7081,(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨(R (R Z587 u10 10) u11 11),Z4190,(R (R Z587 u10 10) u11 11),(R (R Z587 u10 10) u11 11)⟩,⟨(R u32 Z1535 32),Z5311,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2319,(R Z5930 u116 116),Z2319,Z2319⟩,⟨Z3176,(R Z7412 u89 89),Z3176,Z3176⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4466,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1765,Z5445,Z1765,Z1765⟩,⟨(R u112 Z2474 112),Z6351,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3454,(R Z7533 u116 116),Z3454,Z3454⟩⟩,⟨⟨Z1139,Z4766,Z1139,Z1139⟩,⟨Z1951,Z5579,Z1951,Z1951⟩,⟨Z2784,Z6708,Z2784,Z2784⟩,⟨Z3658,Z7740,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3879,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1419 32),Z5143,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2189,Z5785,Z2189,Z2189⟩,⟨Z3052,Z7102,Z3052,Z3052⟩⟩,⟨⟨Z634,Z4254,Z634,Z634⟩,⟨(R u32 Z1577 32),Z5343,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2351 48),(R Z6008 u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u55 Z3225 55),(R Z7443 u89 89),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨Z936,Z4542,Z936,Z936⟩,⟨Z1821,Z5483,Z1821,Z1821⟩,⟨(R u113 Z2510 113),Z6409,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3500,(R Z7585 u89 89),Z3500,Z3500⟩⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z4812,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u55 Z1980 55),Z5610,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨(R u55 Z2846 55),(R Z6782 u89 89),(R u55 Z2846 55),(R u55 Z2846 55)⟩,⟨Z3724,(R Z7805 u116 116),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z353,Z4018,Z353,Z353⟩,⟨(R u96 Z1457 96),Z5191,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u105 (R u75 Z2231 75) 105),Z5811,(R u105 (R u75 Z2231 75) 105),(R u105 (R u75 Z2231 75) 105)⟩,⟨(R Z3103 u116 116),Z7134,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z671,Z4318,Z671,Z671⟩,⟨Z1624,Z5385,Z1624,Z1624⟩,⟨(R u112 Z2390 112),Z6140,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7466,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z999,Z4626,Z999,Z999⟩,⟨Z1866,Z5522,Z1866,Z1866⟩,⟨Z2645,(R Z6516 u89 89),Z2645,Z2645⟩,⟨Z3557,Z7631,Z3557,Z3557⟩⟩,⟨⟨(R u96 Z1235 96),Z4850,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2027 u119 119),Z5671,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2950,Z6808,Z2950,Z2950⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3829,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1312,Z4916,Z1312,Z1312⟩,⟨(R u112 Z2073 112),Z5733,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2995 u121 121),(R Z6873 u116 116),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4134,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5288,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2279 112),Z5864,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3147,Z7171,Z3147,Z3147⟩⟩,⟨⟨(R u75 Z768 75),Z4406,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5417,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2436 112),(R Z6328 u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3392,(R Z7514 u89 89),Z3392,Z3392⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4730,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1922 u97 97),Z5557,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R (R Z2759 u50 50) u53 53),Z6612,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3635,(R (R Z7718 u89 89) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3864,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1375,Z5056,Z1375,Z1375⟩,⟨(R u105 Z2164 105),Z5760,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z3031,Z7086,Z3031,Z3031⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z4206,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u96 Z1549 96),Z5320,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u105 Z2332 105),Z5957,(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3182,(R Z7417 u116 116),Z3182,Z3182⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4490,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5459,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2478 112),Z6363,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3462,Z7543,Z3462,Z3462⟩⟩,⟨⟨Z1148,Z4780,Z1148,Z1148⟩,⟨(R u70 Z1957 70),Z5583,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u55 Z2796 55),Z6735,(R u55 Z2796 55),(R u55 Z2796 55)⟩,⟨Z3665,Z7761,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z334,Z3883,Z334,Z334⟩,⟨(R u32 Z1426 32),Z5152,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2212 u11 11) u41 41),Z5792,(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,⟨Z3060,(R Z7118 u89 89),Z3060,Z3060⟩⟩,⟨⟨Z648,Z4270,Z648,Z648⟩,⟨(R u32 Z1581 32),Z5356,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2361 48),Z6028,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3234,Z7448,Z3234,Z3234⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4558,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1834,Z5493,Z1834,Z1834⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u121 121),(R Z6426 u116 116),(R (R u113 (R Z2521 u97 97) 113) u121 121),(R (R u113 (R Z2521 u97 97) 113) u121 121)⟩,⟨Z3510,(R Z7591 u116 116),Z3510,Z3510⟩⟩,⟨⟨(R u32 Z1203 32),Z4817,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u55 Z1993 55),Z5618,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2882,(R Z6787 u116 116),Z2882,Z2882⟩,⟨Z3756,Z7816,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z378,Z4034,Z378,Z378⟩,⟨(R u21 Z1471 21),Z5217,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u75 Z2235 75),Z5815,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3108,(R Z7139 u116 116),Z3108,Z3108⟩⟩,⟨⟨(R u74 (R u70 Z702 70) 74),Z4338,(R u74 (R u70 Z702 70) 74),(R u74 (R u70 Z702 70) 74)⟩,⟨(R u96 Z1645 96),Z5390,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2404 48),Z6159,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3318,(R Z7477 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z1014,Z4642,Z1014,Z1014⟩,⟨(R Z1870 u116 116),Z5526,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6535,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3566,(R (R Z7691 u89 89) u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u96 Z1242 96),Z4858,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2032 48),Z5697,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2959,Z6816,Z2959,Z2959⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z3816,Z158,Z158⟩,⟨(R u9 Z1257 9),Z4874,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u48 Z2045 48),Z5709,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2970 u50 50),(R Z6836 u89 89),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z386,Z4066,Z386,Z386⟩,⟨(R u21 Z1483 21),Z5253,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2249 48),Z5835,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3117,(R Z7146 u116 116),Z3117,Z3117⟩⟩,⟨⟨Z738,Z4358,Z738,Z738⟩,⟨(R u96 Z1650 96),Z5398,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2409 48),Z6298,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3331,Z7486,Z3331,Z3331⟩⟩,⟨⟨Z1027,Z4678,Z1027,Z1027⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5534,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2713 113),Z6552,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3591,(R Z7697 u89 89),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3848,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1333 u10 10),Z4971,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z5745,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨Z3000,Z7072,Z3000,Z3000⟩⟩,⟨⟨(R u75 Z557 75),Z4162,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1522 32),Z5303,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2287 112),Z5869,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3157 u121 121),Z7402,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4426,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1750,Z5427,Z1750,Z1750⟩,⟨(R u48 Z2461 48),Z6342,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3399,Z7522,Z3399,Z3399⟩⟩,⟨⟨(R u21 Z1102 21),Z4759,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1929,Z5564,Z1929,Z1929⟩,⟨Z2775,(R Z6664 u116 116),Z2775,Z2775⟩,⟨Z3644,(R Z7725 u89 89),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u70 (R Z298 u66 66) 70),Z3872,(R u70 (R Z298 u66 66) 70),(R u70 (R Z298 u66 66) 70)⟩,⟨(R u75 Z1403 75),Z5087,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u105 (R u74 Z2169 74) 105),Z5773,(R u105 (R u74 Z2169 74) 105),(R u105 (R u74 Z2169 74) 105)⟩,⟨Z3042,Z7093,Z3042,Z3042⟩⟩,⟨⟨Z621,Z4226,Z621,Z621⟩,⟨(R u96 Z1560 96),Z5332,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u105 Z2339 105),Z5976,(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3201,(R Z7434 u89 89),Z3201,Z3201⟩⟩,⟨⟨Z924,Z4514,Z924,Z924⟩,⟨Z1799,Z5472,Z1799,Z1799⟩,⟨(R u112 Z2483 112),Z6384,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3488,(R Z7555 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u55 (R u21 Z1164 21) 55),Z4792,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R u70 Z1966 70),Z5589,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),(R Z6742 u116 116),(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩,⟨Z3674,Z7771,Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z342,Z3986,Z342,Z342⟩,⟨(R u96 Z1444 96),Z5181,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u75 Z2224 75),Z5801,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3077,(R Z7125 u89 89),Z3077,Z3077⟩⟩,⟨⟨Z660,Z4290,Z660,Z660⟩,⟨(R u96 Z1602 96),Z5373,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2376 112),Z6116,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3261 u119 119),(R Z7455 u116 116),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R Z985 u67 67),Z4586,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨Z1845,Z5505,Z1845,Z1845⟩,⟨(R u113 Z2557 113),Z6448,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3521,Z7603,Z3521,Z3521⟩⟩,⟨⟨(R u32 Z1215 32),Z4829,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2010,Z5643,Z2010,Z2010⟩,⟨(R u49 Z2898 49),Z6796,(R u49 Z2898 49),(R u49 Z2898 49)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3821,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u9 Z1264 9),Z4892,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨(R u112 Z2058 112),Z5716,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2985,(R Z6842 u116 116),Z2985,Z2985⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4090,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨Z1489,Z5266,Z1489,Z1489⟩,⟨(R u48 Z2259 48),Z5842,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3127 u53 53),Z7151,(R Z3127 u53 53),(R Z3127 u53 53)⟩⟩,⟨⟨Z748,Z4378,Z748,Z748⟩,⟨(R u96 Z1654 96),Z5410,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2429 112),Z6310,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3339,Z7491,Z3339,Z3339⟩⟩,⟨⟨(R Z1038 u116 116),Z4694,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1901,Z5541,Z1901,Z1901⟩,⟨Z2748,Z6572,Z2748,Z2748⟩,⟨Z3616,(R Z7703 u89 89),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3856,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1351,Z5028,Z1351,Z1351⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),Z5749,(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩,⟨Z3011,Z7077,Z3011,Z3011⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4178,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1532 32),Z5307,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2315,Z5895,Z2315,Z2315⟩,⟨Z3165,Z7408,Z3165,Z3165⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4454,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5439,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u48 Z2471 48),Z6348,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3437,Z7529,Z3437,Z3437⟩⟩,⟨⟨Z1134,Z4763,Z1134,Z1134⟩,⟨Z1941,Z5574,Z1941,Z1941⟩,⟨Z2781,Z6684,Z2781,Z2781⟩,⟨Z3651,(R Z7732 u89 89),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z309,Z3876,Z309,Z309⟩,⟨Z1413,Z5114,Z1413,Z1413⟩,⟨(R u74 Z2178 74),Z5782,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R Z3048 u121 121),Z7098,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z628,Z4242,Z628,Z628⟩,⟨(R u32 Z1574 32),Z5337,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2348,Z5992,Z2348,Z2348⟩,⟨Z3210,(R Z7439 u89 89),Z3210,Z3210⟩⟩,⟨⟨(R Z932 u66 66),Z4530,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R (R Z1817 u67 67) u97 97),Z5477,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z6396,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,⟨Z3495,(R Z7580 u89 89),Z3495,Z3495⟩⟩,⟨⟨(R Z1195 u85 85),Z4803,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1971,Z5603,Z1971,Z1971⟩,⟨(R u55 Z2841 55),Z6747,(R u55 Z2841 55),(R u55 Z2841 55)⟩,⟨Z3713,Z7788,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4006,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1451 96),Z5186,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u105 (R u75 Z2228 75) 105),Z5808,(R u105 (R u75 Z2228 75) 105),(R u105 (R u75 Z2228 75) 105)⟩,⟨(R Z3099 u116 116),Z7129,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R Z667 u73 73),Z4306,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1606 96),Z5381,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2386 112),Z6131,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7460,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z990,Z4610,Z990,Z990⟩,⟨Z1857,Z5512,Z1857,Z1857⟩,⟨(R u113 Z2616 113),(R Z6500 u89 89),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3531,(R Z7620 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u32 Z1221 32),Z4840,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2024 u119 119),Z5651,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u49 Z2911 49),Z6804,(R u49 Z2911 49),(R u49 Z2911 49)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨Z187,Z3826,Z187,Z187⟩,⟨(R u9 Z1273 9),Z4901,(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨(R u112 Z2067 112),Z5727,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2992,(R Z6869 u116 116),Z2992,Z2992⟩⟩,⟨⟨(R u74 Z504 74),Z4114,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5280,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2273 112),Z5859,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3135,(R Z7162 u116 116),Z3135,Z3135⟩⟩,⟨⟨(R u75 Z763 75),Z4394,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1658 96),Z5414,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2433 112),Z6318,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3385,Z7500,Z3385,Z3385⟩⟩,⟨⟨(R u21 Z1044 21),Z4718,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1913,Z5549,Z1913,Z1913⟩,⟨(R (R Z2755 u50 50) u53 53),Z6596,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3620,(R Z7709 u89 89),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u70 Z283 70),Z3861,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1360,Z5047,Z1360,Z1360⟩,⟨(R (R Z2159 u10 10) u41 41),Z5757,(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,⟨(R Z3023 u51 51),Z7082,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4194,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1546 96),Z5312,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u105 Z2326 105),Z5934,(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3179,Z7413,Z3179,Z3179⟩⟩,⟨⟨Z883,Z4470,Z883,Z883⟩,⟨Z1770,Z5447,Z1770,Z1770⟩,⟨(R u112 Z2475 112),Z6352,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3455,Z7537,Z3455,Z3455⟩⟩,⟨⟨(R u70 Z1140 70),Z4767,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1953,Z5580,Z1953,Z1953⟩,⟨Z2785,Z6712,Z2785,Z2785⟩,⟨Z3660,Z7745,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3880,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1420 32),Z5146,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2197,Z5786,Z2197,Z2197⟩,⟨Z3054,Z7104,Z3054,Z3054⟩⟩,⟨⟨(R u9 Z637 9),Z4258,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1578 32),Z5345,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2352 48),Z6012,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u55 Z3226 55),Z7444,(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨Z941,Z4546,Z941,Z941⟩,⟨Z1822,Z5484,Z1822,Z1822⟩,⟨(R u113 Z2511 113),Z6411,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3501,(R Z7586 u89 89),Z3501,Z3501⟩⟩,⟨⟨(R Z1199 u119 119),Z4813,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u55 Z1989 55),Z5611,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u55 Z2847 55),Z6783,(R u55 Z2847 55),(R u55 Z2847 55)⟩,⟨Z3733,(R Z7806 u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z360,Z4022,Z360,Z360⟩,⟨(R u96 Z1458 96),Z5192,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2232,Z5812,Z2232,Z2232⟩,⟨(R Z3104 u116 116),Z7135,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R Z694 u10 10),Z4322,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1642 32),Z5386,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2401,(R Z6148 u116 116),Z2401,Z2401⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7467,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1002,Z4630,Z1002,Z1002⟩,⟨(R Z1867 u116 116),Z5523,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2646,(R Z6524 u89 89),Z2646,Z2646⟩,⟨Z3559,Z7632,Z3559,Z3559⟩⟩,⟨⟨(R u96 Z1236 96),Z4851,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2028 u119 119),Z5679,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2952,Z6809,Z2952,Z2952⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3830,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1316,Z4931,Z1316,Z1316⟩,⟨(R u112 Z2074 112),Z5734,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2996 u121 121),Z6882,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4138,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5291,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2280 112),Z5865,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3152 u121 121),Z7172,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z774,Z4410,Z774,Z774⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5421,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2437 112),Z6330,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3393,(R (R Z7516 u89 89) u116 116),Z3393,Z3393⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4733,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1923 u97 97),Z5558,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2762,Z6620,Z2762,Z2762⟩,⟨Z3637,(R (R Z7720 u89 89) u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3866,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨Z1382,Z5058,Z1382,Z1382⟩,⟨(R u105 Z2165 105),Z5764,(R u105 Z2165 105),(R u105 Z2165 105)⟩,⟨Z3032,Z7087,Z3032,Z3032⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4210,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1556 96),Z5323,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u105 Z2333 105),Z5959,(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨Z3184,Z7418,Z3184,Z3184⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4494,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5464,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2479 112),Z6364,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3463,Z7544,Z3463,Z3463⟩⟩,⟨⟨(R u55 (R u21 Z1152 21) 55),Z4785,(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨Z1958,Z5584,Z1958,Z1958⟩,⟨(R u55 Z2797 55),(R Z6737 u89 89),(R u55 Z2797 55),(R u55 Z2797 55)⟩,⟨Z3668,Z7762,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z335,Z3885,Z335,Z335⟩,⟨(R u32 Z1430 32),Z5156,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2214 u11 11),Z5793,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3061,(R Z7119 u89 89),Z3061,Z3061⟩⟩,⟨⟨Z653,Z4274,Z653,Z653⟩,⟨(R u32 Z1582 32),Z5362,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2362 48),Z6110,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3249,Z7450,Z3249,Z3249⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4566,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1839,Z5497,Z1839,Z1839⟩,⟨(R u113 Z2553 113),(R Z6428 u116 116),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3512,Z7592,Z3512,Z3512⟩⟩,⟨⟨(R u32 Z1206 32),Z4818,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u55 Z1996 55),Z5621,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R (R Z2887 u116 116) u119 119),Z6790,(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩,⟨Z3758,Z7817,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z379 u6 6),Z4038,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u21 Z1475 21),Z5227,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2242,Z5816,Z2242,Z2242⟩,⟨Z3109,Z7140,Z3109,Z3109⟩⟩,⟨⟨(R u74 Z703 74),Z4342,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1646 96),Z5393,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2405 48),Z6160,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3320,(R Z7478 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z1015,Z4646,Z1015,Z1015⟩,⟨Z1871,Z5528,Z1871,Z1871⟩,⟨(R (R Z2650 u50 50) u51 51),Z6536,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3569,(R Z7692 u89 89),Z3569,Z3569⟩⟩,⟨⟨(R u96 Z1244 96),Z4859,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2035 48),Z5704,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2962,(R Z6829 u89 89),Z2962,Z2962⟩,Z3799⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33164 ok33164)
