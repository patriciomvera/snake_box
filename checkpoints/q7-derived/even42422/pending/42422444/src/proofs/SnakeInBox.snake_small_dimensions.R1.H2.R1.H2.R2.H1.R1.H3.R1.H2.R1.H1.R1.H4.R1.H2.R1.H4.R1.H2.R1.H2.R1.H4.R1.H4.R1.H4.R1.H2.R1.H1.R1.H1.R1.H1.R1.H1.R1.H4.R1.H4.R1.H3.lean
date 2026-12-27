import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s32908 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3490139) (lf 1071972167417741332) (lf 1106053)) (node (lf 103915460010125) (lf 7600815249972386922526) (lf 103915460010125) (lf 103915460010125)) (node (lf 8560262142083443769540) (lf 141303216980001) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16913399980) (lf 7748308125674411048968) (lf 16913399980) (lf 16913399980))) (node (node (lf 918828892453732493) (lf 3473791) (lf 9002758795676143108132) (lf 918828892453732493)) (node (lf 64325524299813) (lf 7600959370658021179432) (lf 64325524299813) (lf 64325524299813)) (node (lf 1728595) (lf 141299190710322) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 108861046964244) (lf 2039929) (lf 2039929))) (node (node (lf 7895918115861830975622) (lf 7822239221555506102288) (lf 9224480013630762303526) (lf 7895918115861830975622)) (node (lf 12416622761) (lf 6863008546213539004462) (lf 12416622761) (lf 12416622761)) (node (lf 8120901705) (lf 882795695575695396) (lf 8120901705) (lf 8120901705)) (node (lf 2105597) (lf 1108013061078171752) (lf 2105597) (lf 2105597))) (node (node (lf 160532187676709) (lf 7600869289869380583448) (lf 9076870068527682142312) (lf 160532187676709)) (node (lf 401441) (lf 9372026952319524274228) (lf 401441) (lf 401441)) (node (lf 17114587351) (lf 1157559257941311558) (lf 17114587351) (lf 17114587351)) (node (lf 3522857) (lf 1098993767329726546) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11208351879) (lf 3178857) (lf 7231862349700968775702) (lf 11208351879)) (node (lf 1071961176731410598) (lf 6862999530218191224862) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027432133) (lf 882780302412906504) (lf 14027432133) (lf 14027432133)) (node (lf 16175194287) (lf 8781397851398063046664) (lf 16175194287) (lf 16175194287))) (node (node (lf 1225005489071464456) (lf 9371630615761105649680) (lf 9076680879959936892964) (lf 1225005489071464456)) (node (lf 1098981675520925860) (lf 9150548923247225389096) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 51132995625029) (lf 141304022548602) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056315) (lf 1125982379610947606) (lf 2056315) (lf 2056315))) (node (node (lf 972878685320454280) (lf 6862891440528599253016) (lf 9076743938051301589042) (lf 972878685320454280)) (node (lf 1126004373065261234) (lf 7527172397661583638574) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1558297154291458130) (lf 882796797234806822) (lf 1558297154291458130) (lf 1558297154291458130)) (node (lf 3211529) (lf 135249460641812) (lf 3211529) (lf 3211529))) (node (node (lf 100617059377319) (lf 7600977376260437671960) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105505) (lf 8043744286519220420662) (lf 2105505) (lf 2105505)) (node (lf 1827037) (lf 1157560359734657128) (lf 1827037) (lf 1827037)) (node (lf 3391797) (lf 891795194289242132) (lf 3391797) (lf 3391797)))) (node (node (node (lf 92919001325703) (lf 3178869) (lf 7305712376390724501526) (lf 92919001325703)) (node (lf 11879702697) (lf 7527046293573482151976) (lf 11879702697) (lf 11879702697)) (node (lf 12322920488879407095878) (lf 90170759151652) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 66528305913909) (lf 8781541966586139164680) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1237139) (lf 8043492064049366286352) (lf 9003083054849314373668) (lf 1237139)) (node (lf 101717107859607) (lf 7822230229749414133804) (lf 101717107859607) (lf 101717107859607)) (node (lf 990910679573217476) (lf 127554154201108) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 138555311210682) (lf 1071947980175425574) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 1279072873855819796) (lf 7822131139562495524888) (lf 9003056050843736145988) (lf 1279072873855819796)) (node (lf 16980091061) (lf 9371909855430677545006) (lf 16980091061) (lf 16980091061)) (node (lf 6241869901) (lf 882803392157089842) (lf 6241869901) (lf 6241869901)) (node (lf 3326231) (lf 1044925283033743396) (lf 3326231) (lf 3326231))) (node (node (lf 89464347826477860678565896) (lf 7526983236581629083676) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 47834058006599) (lf 9298239979323086733370) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958121) (lf 945832896689225736) (lf 1958121) (lf 1958121)) (node (lf 3260741) (lf 1125990074983677972) (lf 3260741) (lf 3260741)))) (node (node (node (lf 7379454317793297612932) (lf 3187075) (lf 9224263832052555104278) (lf 7379454317793297612932)) (node (lf 100617462112403) (lf 7379508369780556333096) (lf 100617462112403) (lf 100617462112403)) (node (lf 5436448841) (lf 127554154496104) (lf 5436448841) (lf 5436448841)) (node (lf 69827109511223) (lf 90169484083236) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 47832447000599) (lf 7822194185559232315408) (lf 7748524314949199642662) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 7822338316140471222316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 1157540563022135318) (lf 118211661586583) (lf 118211661586583)) (node (lf 115457138711704186634616894) (lf 1098986070614114372) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 14966579343) (lf 9371702677753190219800) (lf 9076843028238220197958) (lf 14966579343)) (node (lf 17114325179) (lf 7600959377255090946100) (lf 17114325179) (lf 17114325179)) (node (lf 1826911) (lf 1044942874347372612) (lf 1826911) (lf 1826911)) (node (lf 3178789) (lf 1125997772907954226) (lf 3178789) (lf 3178789))) (node (node (lf 8560118009301034107016) (lf 7527082315773431414812) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729796874309) (lf 9371900864724097204300) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621361844068098120) (lf 1125977981296001032) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3490125) (lf 1107983372787269652) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 9463472261) (lf 3408225) (lf 1071984262045827092) (lf 9463472261)) (node (lf 846773498580074636) (lf 9297915704756752678942) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8560262142083443769480) (lf 141296774742024) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1957999) (lf 7231862342004387381256) (lf 1957999) (lf 1957999))) (node (node (lf 96216999387271) (lf 6198790635077291409424) (lf 7305712384087305895972) (lf 96216999387271)) (node (lf 101716973740197) (lf 7600977385056530694184) (lf 101716973740197) (lf 101716973740197)) (node (lf 185823505580115) (lf 141300398669892) (lf 185823505580115) (lf 185823505580115)) (node (lf 113643749955258445950812216) (lf 134149814779924) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1253401) (lf 7527172381168909221904) (lf 8781532982476628590642) (lf 1253401)) (node (lf 16711622825) (lf 7896026214343152943150) (lf 16711622825) (lf 16711622825)) (node (lf 14564384969) (lf 945846092506480676) (lf 14564384969) (lf 14564384969)) (node (lf 3219847) (lf 1108019658147938420) (lf 3219847) (lf 3219847))) (node (node (lf 99517413499013) (lf 7527091320773662916632) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564849) (lf 7896044233139708969014) (lf 1564849) (lf 1564849)) (node (lf 17114587295) (lf 1044950569250865185) (lf 17114587295) (lf 17114587295)) (node (lf 3375405) (lf 1099005861957632104) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13356032135) (lf 3211631) (lf 8781388851895389683734) (lf 13356032135)) (node (lf 1071961176664227982) (lf 7822230222052832739358) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1679557) (lf 945844441561317384) (lf 1679557) (lf 1679557)) (node (lf 1144046262788145326) (lf 7305712368694143107080) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 10035389090458612408328) (lf 7822122127965194256400) (lf 8781541981979301953572) (lf 10035389090458612408328)) (node (lf 65424633258023) (lf 9372026945722454507560) (lf 65424633258023) (lf 65424633258023)) (node (lf 48933972254741) (lf 90170758299668) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727732002907) (lf 891802895568650276) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 12550643859) (lf 7895909108658213191704) (lf 9224443991430813040690) (lf 12550643859)) (node (lf 4094074925) (lf 9150485876150976970798) (lf 4094074925) (lf 4094074925)) (node (lf 16846135515) (lf 1157533967026012198) (lf 16846135515) (lf 16846135515)) (node (lf 3408145) (lf 891795199121473558) (lf 3408145) (lf 3408145))) (node (node (lf 100617059360903) (lf 7896134288639582126104) (lf 100617059360903) (lf 100617059360903)) (node (lf 178125984563269) (lf 9371909859828724056118) (lf 178125984563269) (lf 178125984563269)) (node (lf 1826977) (lf 1157560360137310318) (lf 1826977) (lf 1826977)) (node (lf 3359035) (lf 1098960780235292692) (lf 3359035) (lf 3359035)))) (node (node (node (lf 92918464454789) (lf 3211639) (lf 9076599807470062682134) (lf 92918464454789)) (node (lf 11879686289) (lf 6715398561528040243240) (lf 11879686289) (lf 11879686289)) (node (lf 14027448463) (lf 91268861403174) (lf 14027448463) (lf 14027448463)) (node (lf 1675407238955171892) (lf 8781596009781667708936) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1728659) (lf 6641584550441164013584) (lf 7231925408891845099558) (lf 1728659)) (node (lf 135802505322675) (lf 7822239236948668891180) (lf 135802505322675) (lf 135802505322675)) (node (lf 1098999269854716100) (lf 141303619682324) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 14020102025499227422780) (lf 882803392895287346) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12684861581) (lf 9150296712871999160344) (lf 9076870048736472842308) (lf 12684861581)) (node (lf 4228341815) (lf 9298239972726016966702) (lf 4228341815) (lf 4228341815)) (node (lf 6241755165) (lf 1157552659529269298) (lf 6241755165) (lf 6241755165)) (node (lf 3473689) (lf 882796795959738406) (lf 3473689) (lf 3473689))) (node (node (lf 128104447402149) (lf 8043492070646436053020) (lf 128104447402149) (lf 128104447402149)) (node (lf 179226167328839) (lf 7822338331533634011208) (lf 179226167328839) (lf 179226167328839)) (node (lf 2023663) (lf 1107962483274858504) (lf 2023663) (lf 2023663)) (node (lf 3211591) (lf 945847186716147732) (lf 3211591) (lf 3211591)))) (node (node (node (lf 95117487743109) (lf 3277179) (lf 9076743922658138800150) (lf 95117487743109)) (node (lf 102266662445202) (lf 7896017203845363302440) (lf 102266662445202) (lf 102266662445202)) (node (lf 5436416017) (lf 141303619879028) (lf 5436416017) (lf 5436416017)) (node (lf 1684415537923153974) (lf 108861181755462) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1252047979033067543) (lf 6715398548333900709904) (lf 9224263840848648126502) (lf 1252047979033067543)) (node (lf 3825655833) (lf 9371864818334892130348) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571222) (lf 1157555956185153558) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204578824383) (lf 1044943974597197894) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 270365) (lf 7527046284777389129752) (lf 9076897071433748742214) (lf 270365)) (node (lf 12819226783) (lf 7600977391653600460852) (lf 12819226783) (lf 12819226783)) (node (lf 6376087583) (lf 1098986069003108385) (lf 6376087583) (lf 6376087583)) (node (lf 3326245) (lf 1071964472984059972) (lf 3326245) (lf 3326245))) (node (node (lf 7181131821) (lf 7896026204447548293148) (lf 7181131821) (lf 7181131821)) (node (lf 99135754527527676485861384) (lf 9372081009808703979598) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638012073) (lf 801715503818244104) (lf 15638012073) (lf 15638012073)) (node (lf 3490127) (lf 1044942872669356052) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 13221601413) (lf 3514795) (lf 1099009158747635732) (lf 13221601413)) (node (lf 4228243495) (lf 7822194193255813709854) (lf 4228243495) (lf 4228243495)) (node (lf 14631420108) (lf 1157507576733286408) (lf 14631420108) (lf 14631420108)) (node (lf 62129856700463) (lf 8781388844198808289288) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 113811198713999) (lf 6862873421732043227152) (lf 9002812838871671652388) (lf 113811198713999)) (node (lf 134702322573477) (lf 9371864816135868874792) (lf 134702322573477) (lf 134702322573477)) (node (lf 120410819158163) (lf 115459526606930) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905775554777) (lf 747680010911137814) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 84628054252200188107210760) (lf 7896161305839299887120) (lf 8560181060790966075442) (lf 84628054252200188107210760)) (node (lf 8254873651) (lf 7600896323561772761134) (lf 8254873651) (lf 8254873651)) (node (lf 16711885013) (lf 1098968476816801825) (lf 16711885013) (lf 16711885013)) (node (lf 3350935) (lf 91268994875412) (lf 3350935) (lf 3350935))) (node (node (lf 98967322140804) (lf 9371765728147973521432) (lf 98967322140804) (lf 98967322140804)) (node (lf 1548465) (lf 7896107283534492270646) (lf 1548465) (lf 1548465)) (node (lf 761937) (lf 1098993765584617505) (lf 761937) (lf 761937)) (node (lf 3359023) (lf 1126030758256787566) (lf 3359023) (lf 3359023)))) (node (node (node (lf 40133852274697) (lf 3342703) (lf 6567788570245471715350) (lf 40133852274697)) (node (lf 3288719377) (lf 7379535385880762466334) (lf 3288719377) (lf 3288719377)) (node (lf 1679501) (lf 1157555955245629448) (lf 1679501) (lf 1679501)) (node (lf 16175194345) (lf 7305793433487435923464) (lf 16175194345) (lf 16175194345))) (node (node (lf 114908697059465) (lf 6346391609265000529936) (lf 8560235096289913225252) (lf 114908697059465)) (node (lf 65425170161687) (lf 6641611587432091074604) (lf 65425170161687) (lf 65425170161687)) (node (lf 102762974726248130400518164) (lf 141299189956628) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13946306041455445884986) (lf 1098968478428069924) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 14698143891) (lf 6198817661073102192664) (lf 9002902928456405270596) (lf 14698143891)) (node (lf 8389107757) (lf 7822347324439237607470) (lf 8389107757) (lf 8389107757)) (node (lf 16846151899) (lf 1157552658723962918) (lf 16846151899) (lf 16846151899)) (node (lf 3522833) (lf 1098960781980893206) (lf 3522833) (lf 3522833))) (node (node (lf 26940786663461) (lf 9371909843336049639448) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111478853765) (lf 9372080996614564446262) (lf 117111478853765) (lf 117111478853765)) (node (lf 1810593) (lf 78074721927176) (lf 1810593) (lf 1810593)) (node (lf 3408193) (lf 801730896981164052) (lf 3408193) (lf 3408193)))) (node (node (node (lf 110512261111941) (lf 3342711) (lf 8560172038198548529174) (lf 110512261111941)) (node (lf 16174686353) (lf 7600842277067709333544) (lf 16174686353) (lf 16174686353)) (node (lf 14966972559) (lf 107761535819844) (lf 14966972559) (lf 14966972559)) (node (lf 139104664330421) (lf 8781695088973470040072) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 46732801155093) (lf 7822176171160722800656) (lf 9076599816266155704358) (lf 46732801155093)) (node (lf 105015642742935) (lf 7527109346167288709164) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641470535) (lf 747686058896179222) (lf 52232641470535) (lf 52232641470535)) (node (lf 16980598973) (lf 1071954577245192242) (lf 16980598973) (lf 16980598973))) (node (node (lf 1302559) (lf 6420223625954293252120) (lf 9224480030123436720196) (lf 1302559)) (node (lf 4228309039) (lf 7379517383576880857140) (lf 4228309039) (lf 4228309039)) (node (lf 16980353243) (lf 1157562555134066738) (lf 16980353243) (lf 16980353243)) (node (lf 3391773) (lf 1071947980309643302) (lf 3391773) (lf 3391773))) (node (node (lf 97318121808009) (lf 9371657643955939688476) (lf 97318121808009) (lf 97318121808009)) (node (lf 963883583378350214) (lf 9371900862525073948744) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 2023591) (lf 801718808124735496) (lf 2023591) (lf 2023591)) (node (lf 3342663) (lf 1107976775717404692) (lf 3342663) (lf 3342663)))) (node (node (node (lf 112711552868493) (lf 3416479) (lf 9076870023447705403414) (lf 112711552868493)) (node (lf 33538661834789) (lf 7527091329569755938856) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948559) (lf 88520753528854) (lf 16174948559) (lf 16174948559)) (node (lf 140204444672183) (lf 134149949194356) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 100615985504407) (lf 6715425569931664982032) (lf 9076743931454231822374) (lf 100615985504407)) (node (lf 8120639541) (lf 9371900847131911159852) (lf 8120639541) (lf 8120639541)) (node (lf 1777753) (lf 1125982378402258966) (lf 1777753) (lf 1777753)) (node (lf 9445881521099197104318) (lf 1126008767890014278) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1319069) (lf 9371720692151699734552) (lf 9003056058540317540434) (lf 1319069)) (node (lf 516153) (lf 9371864822732938641460) (lf 516153) (lf 516153)) (node (lf 8523604047) (lf 1126007667169984545) (lf 8523604047) (lf 8523604047)) (node (lf 3260711) (lf 945864782929084486) (lf 3260711) (lf 3260711))) (node (node (lf 876603) (lf 9371846795140289593372) (lf 876603) (lf 876603)) (node (lf 110514274869385) (lf 9372026971011221946454) (lf 110514274869385) (lf 110514274869385)) (node (lf 8255299691) (lf 1044909887320129544) (lf 8255299691) (lf 8255299691)) (node (lf 3227987) (lf 1126007667169984532) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 10134560903) (lf 3228003) (lf 1126034055449444372) (lf 10134560903)) (node (lf 131403519221903) (lf 6641611579735509680158) (lf 131403519221903) (lf 131403519221903)) (node (lf 1679437) (lf 747672307484598280) (lf 1679437) (lf 1679437)) (node (lf 13503521126143666798638) (lf 7231871349203642138632) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 927828394321764486) (lf 7822104113566684741648) (lf 7748515306650433257508) (lf 927828394321764486)) (node (lf 9002857885867424759972) (lf 7896161319033439420456) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119860996235410) (lf 130851414065185) (lf 119860996235410) (lf 119860996235410)) (node (lf 9445854497302812360888) (lf 945838394515800086) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 119309428007049) (lf 5829873772398985314328) (lf 9224263847445717893170) (lf 119309428007049)) (node (lf 12819325107) (lf 8855274920576303972398) (lf 12819325107) (lf 12819325107)) (node (lf 16711884953) (lf 1125990077601628196) (lf 16711884953) (lf 16711884953)) (node (lf 3514795) (lf 115458251046932) (lf 3514795) (lf 3514795))) (node (node (lf 1324087980348211239) (lf 7822320290746845429784) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1515681) (lf 9371864823832450269238) (lf 1515681) (lf 1515681)) (node (lf 1056857) (lf 1157562557281550418) (lf 1056857) (lf 1056857)) (node (lf 3277107) (lf 738672804676943892) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1188989886728962057) (lf 3457393) (lf 8781397859094644441110) (lf 1188989886728962057)) (node (lf 3288670225) (lf 7896107270340352737310) (lf 3288670225) (lf 3288670225)) (node (lf 13758931085) (lf 10805674004) (lf 13758931085) (lf 13758931085)) (node (lf 9445818464106941382832) (lf 9076680864566774104072) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 7674566190327676371080) (lf 7379409277394614468624) (lf 9224317882944665042980) (lf 7674566190327676371080)) (node (lf 93696104730989123407757334) (lf 7822203208151649861676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470319301) (lf 108862456250388) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204578660539) (lf 882796795825520678) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 119859250954386) (lf 6862900447727854010392) (lf 8781596042767016542276) (lf 119859250954386)) (node (lf 12685107357) (lf 9371900848231422787630) (lf 12685107357) (lf 12685107357)) (node (lf 1794259) (lf 1125991174495322145) (lf 1794259) (lf 1794259)) (node (lf 3326229) (lf 801730903155294244) (lf 3326229) (lf 3326229))) (node (node (lf 57727112241161) (lf 6198817663272125448220) (lf 57727112241161) (lf 57727112241161)) (node (lf 112163609419908) (lf 9371900854828492554298) (lf 112163609419908) (lf 112163609419908)) (node (lf 2105553) (lf 747674513084563464) (lf 2105553) (lf 2105553)) (node (lf 3522881) (lf 1044925280483049492) (lf 3522881) (lf 3522881)))) (node (node (node (lf 110512261243017) (lf 3449251) (lf 9224254824853300346902) (lf 110512261243017)) (node (lf 168228903354419) (lf 8855220874082240544808) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436465229) (lf 115458116829217) (lf 5436465229) (lf 5436465229)) (node (lf 138554908508340) (lf 9003083039456151584776) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 1243039680132513813) (lf 6641602564839673528336) (lf 8781532975879558823974) (lf 1243039680132513813)) (node (lf 9076653869361651925158) (lf 7822320301741961707564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003799) (lf 882787994900373526) (lf 65426781003799) (lf 65426781003799)) (node (lf 2089087) (lf 891820487754694724) (lf 2089087) (lf 2089087))) (node (node (lf 10551960982613844549654) (lf 7527028270378879615000) (lf 9076743949046417866822) (lf 10551960982613844549654)) (node (lf 8523341871) (lf 9371765743541136310324) (lf 8523341871) (lf 8523341871)) (node (lf 14832803997) (lf 1157533969039278148) (lf 14832803997) (lf 14832803997)) (node (lf 3408159) (lf 891810592284262450) (lf 3408159) (lf 3408159))) (node (node (lf 8560118009301034123428) (lf 7527046286976412385308) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 40136939708425) (lf 9371909869724328706120) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 1044913188003184648) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490121) (lf 945853783786012692) (lf 3490121) (lf 3490121)))) (node (node (node (lf 112711552966797) (lf 3359103) (lf 7305658340891777351716) (lf 112711552966797)) (node (lf 64324987412501) (lf 9371765736944066543656) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027432081) (lf 141298251186212) (lf 14027432081) (lf 14027432081)) (node (lf 17114783927) (lf 90169349013524) (lf 17114783927) (lf 17114783927))) (node (node (lf 118208171532435) (lf 7896017190651223769104) (lf 9076843010646034153510) (lf 118208171532435)) (node (lf 12416639157) (lf 7527082325669036064814) (lf 12416639157) (lf 12416639157)) (node (lf 5973401625) (lf 1157516374705487908) (lf 5973401625) (lf 5973401625)) (node (lf 1056893) (lf 1108000966450266194) (lf 1056893) (lf 1056893))) (node (node (lf 29140078370853) (lf 7822203197156533583896) (lf 9076870056433054236754) (lf 29140078370853)) (node (lf 499761) (lf 7896161325630509187124) (lf 499761) (lf 499761)) (node (lf 14967070927) (lf 1044943972181000225) (lf 14967070927) (lf 14967070927)) (node (lf 3408169) (lf 1107994369514717254) (lf 3408169) (lf 3408169))) (node (node (lf 1351112876781576228) (lf 6420223629252828135454) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 128107668906181) (lf 9372081016405773746266) (lf 128107668906181) (lf 128107668906181)) (node (lf 16980517037) (lf 6051207670890045292552) (lf 16980517037) (lf 16980517037)) (node (lf 3391829) (lf 1098987168514752532) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 1204357) (lf 3539291) (lf 1098993765584617492) (lf 1204357)) (node (lf 12684992677) (lf 7822176178857304195102) (lf 12684992677) (lf 12684992677)) (node (lf 7969930299079227113608) (lf 88520082391048) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16107798700) (lf 9224047651573859532808) (lf 16107798700) (lf 16107798700))) (node (node (lf 918828892453707908) (lf 3539327) (lf 9076545771971115532324) (lf 918828892453707908)) (node (lf 64324987297813) (lf 7822320299542938452008) (lf 64324987297813) (lf 64324987297813)) (node (lf 50033618231379) (lf 107761669537825) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528440393833) (lf 115458116829204) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7896026205551489900690) (lf 9371765723749927010320) (lf 7305793456577180106802) (lf 7896026205551489900690)) (node (lf 12416622745) (lf 7379517380278345973806) (lf 12416622745) (lf 12416622745)) (node (lf 5973286937) (lf 891802890870751265) (lf 5973286937) (lf 5973286937)) (node (lf 2105593) (lf 1126027459587686504) (lf 2105593) (lf 2105593))) (node (node (lf 99517413531813) (lf 7822230218754297856024) (lf 9224444021117626990696) (lf 99517413531813)) (node (lf 96718788214909369626001440) (lf 9372080995515052818484) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038111) (lf 1107994370789785670) (lf 14967038111) (lf 14967038111)) (node (lf 3195179) (lf 1108000966584483922) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 7305649325995941199894) (lf 13355835527)) (node (lf 1071953480082833550) (lf 7379508364282998194206) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1712333) (lf 1157532865501102088) (lf 1712333) (lf 1712333)) (node (lf 132507191861423) (lf 9076545756577952743432) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1225023081257508872) (lf 5829873768000938803216) (lf 9224254832549881741348) (lf 1225023081257508872)) (node (lf 1499191) (lf 9298122875837170237480) (lf 1499191) (lf 1499191)) (node (lf 64327135158341) (lf 88520752545812) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827377979499) (lf 747687707492532260) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 10671595667) (lf 7379400274593406222360) (lf 9224317890641246437426) (lf 10671595667)) (node (lf 4094124085) (lf 7600959373956556062766) (lf 4094124085) (lf 4094124085)) (node (lf 12765696389844770185298) (lf 882796795087323174) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3293449) (lf 137448483930132) (lf 3293449) (lf 3293449))) (node (node (lf 96218610196615) (lf 7896125281440327368728) (lf 96218610196615) (lf 96218610196615)) (node (lf 9445588753034933305504) (lf 8855401025763917086774) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827033) (lf 1126027460996972648) (lf 1827033) (lf 1827033)) (node (lf 3359031) (lf 945838390622994452) (lf 3359031) (lf 3359031)))) (node (node (node (lf 110511187370119) (lf 3277173) (lf 7748434234160559046678) (lf 110511187370119)) (node (lf 11879702673) (lf 7600833269868454576168) (lf 11879702673) (lf 11879702673)) (node (lf 1504262754990161999) (lf 141298251169828) (lf 1504262754990161999) (lf 1504262754990161999)) (node (lf 68727329169461) (lf 9076689871766028861448) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013723795) (lf 9150296708473952649232) (lf 9076870031144286797860) (lf 12013723795)) (node (lf 135802102669479) (lf 9371756731943835041836) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269854716114) (lf 141302814277652) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139654822838458) (lf 1098969577939697702) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 10478164998020239958036) (lf 7895918115857467949080) (lf 9076843027138708570180) (lf 10478164998020239958036)) (node (lf 12684992669) (lf 9298140893534214635566) (lf 12684992669) (lf 12684992669)) (node (lf 8389369947) (lf 1157533967831318578) (lf 8389369947) (lf 8389369947)) (node (lf 3375385) (lf 1071946880798015524) (lf 3375385) (lf 3375385))) (node (node (lf 97318121824421) (lf 7600770212876601507868) (lf 97318121824421) (lf 97318121824421)) (node (lf 1468220762757857351) (lf 9372026955618059157562) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2023657) (lf 1044912088491556872) (lf 2023657) (lf 2023657)) (node (lf 3293509) (lf 801731996492808212) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7379454317793767399558) (lf 3195259) (lf 8560235088593331830806) (lf 7379454317793767399558)) (node (lf 837769598330101906) (lf 7527082322370501181480) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 7583965261) (lf 141302814572648) (lf 7583965261) (lf 7583965261)) (node (lf 66528440148023) (lf 91268995711014) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 47832447049751) (lf 7895981161854204739600) (lf 8560181054193896308774) (lf 47832447049751)) (node (lf 1515577) (lf 7896125292435443646508) (lf 1515577) (lf 1515577)) (node (lf 135804116164759) (lf 1044917583901630486) (lf 135804116164759) (lf 135804116164759)) (node (lf 115457138711704186097745982) (lf 1107993269868871748) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 8191210140627843072142) (lf 6420241640352802766872) (lf 9224416980828165046342) (lf 8191210140627843072142)) (node (lf 12819292335) (lf 7822320306140008218676) (lf 12819292335) (lf 12819292335)) (node (lf 6376087639) (lf 1157552660737228868) (lf 6376087639) (lf 6376087639)) (node (lf 3195173) (lf 891820487888912452) (lf 3195173) (lf 3195173))) (node (node (lf 3959808045) (lf 7822230220953321111580) (lf 3959808045) (lf 3959808045)) (node (lf 57730333745221) (lf 9372081008709192351820) (lf 57730333745221) (lf 57730333745221)) (node (lf 1621357445551554600) (lf 675614712372822024) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3359055) (lf 1125997771565187092) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 11074084997) (lf 3440993) (lf 1099005860212703252) (lf 11074084997)) (node (lf 1433647) (lf 6862963501421172195358) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443753096) (lf 88519813005320) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129856929871) (lf 7305649318299359805448) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 113809185431687) (lf 6346364587667236257808) (lf 7748434241857140441124) (lf 113809185431687)) (node (lf 134702591025331) (lf 7822338313941447966760) (lf 134702591025331) (lf 134702591025331)) (node (lf 185823505596499) (lf 108861181181985) (lf 185823505596499) (lf 185823505596499)) (node (lf 113643749955258445145505848) (lf 135249326424084) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 13745439023113) (lf 7822320286348798918672) (lf 9002893911361545863218) (lf 13745439023113)) (node (lf 16711622809) (lf 8855256906177794457646) (lf 16711622809) (lf 16711622809)) (node (lf 16711885015) (lf 1044925280483049505) (lf 16711885015) (lf 16711885015)) (node (lf 3252619) (lf 1126034056657453172) (lf 3252619) (lf 3252619))) (node (node (lf 810742502202318980) (lf 7600878297068635340824) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1564833) (lf 8855274924974350483510) (lf 1564833) (lf 1564833)) (node (lf 778329) (lf 1044950573076250706) (lf 778329) (lf 778329)) (node (lf 3391789) (lf 1108013061212389480) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7305658333200028598407) (lf 3244399) (lf 9002749780780306956310) (lf 7305658333200028598407)) (node (lf 1450033) (lf 7896017198347805163550) (lf 1450033) (lf 1450033)) (node (lf 13758931085) (lf 1157540562082611208) (lf 13758931085) (lf 13758931085)) (node (lf 1974385) (lf 7748434226463977652232) (lf 1974385) (lf 1974385))) (node (node (lf 79724190736521) (lf 7895909104260166680592) (lf 9002902910864219226148) (lf 79724190736521)) (node (lf 65424633258007) (lf 9298275998224501112872) (lf 65424633258007) (lf 65424633258007)) (node (lf 51132995510293) (lf 141298250317844) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727731871803) (lf 945846091097194532) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 14698127507) (lf 8043483061248158040088) (lf 7748524331441874059332) (lf 14698127507)) (node (lf 4094074909) (lf 9371846805035894243374) (lf 4094074909) (lf 4094074909)) (node (lf 1810651) (lf 1157540564095877158) (lf 1810651) (lf 1810651)) (node (lf 3440913) (lf 945838394650017814) (lf 3440913) (lf 3440913))) (node (node (lf 12282355879) (lf 9371873814539030609944) (lf 12282355879) (lf 12282355879)) (node (lf 178126521434181) (lf 9150666024534118629430) (lf 178126521434181) (lf 178126521434181)) (node (lf 1810649) (lf 1157562559160598638) (lf 1810649) (lf 1810649)) (node (lf 3522875) (lf 1107967979624251412) (lf 3522875) (lf 3522875)))) (node (node (node (lf 110510650499205) (lf 3252619) (lf 9224173760060007530518) (lf 110510650499205)) (node (lf 16174686381) (lf 6862972514117985091624) (lf 16174686381) (lf 16174686381)) (node (lf 14966972615) (lf 97867340546098) (lf 14966972615) (lf 14966972615)) (node (lf 139104933028053) (lf 9002956938666584981512) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14161436819) (lf 7379454313390888255504) (lf 7305712385186817523750) (lf 14161436819)) (node (lf 100617327796375) (lf 7896026213243641315372) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761367) (lf 141303753916436) (lf 1761367) (lf 1761367)) (node (lf 14020102025498824769596) (lf 891810592150044722) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 14832345229) (lf 9297870665461944008728) (lf 9224444001326417690692) (lf 14832345229)) (node (lf 4228341807) (lf 9372026949020989390894) (lf 4228341807) (lf 4228341807)) (node (lf 8389369885) (lf 1157555958064201778) (lf 8389369885) (lf 8389369885)) (node (lf 3490073) (lf 891803995214495782) (lf 3490073) (lf 3490073))) (node (node (lf 97318121824393) (lf 8855148809891132719132) (lf 97318121824393) (lf 97318121824393)) (node (lf 118211393167559) (lf 9371864833728054919240) (lf 118211393167559) (lf 118211393167559)) (node (lf 1958087) (lf 1125976881784373256) (lf 1958087) (lf 1958087)) (node (lf 3227975) (lf 1044926379994693652) (lf 3227975) (lf 3227975)))) (node (node (node (lf 112709673787525) (lf 3342715) (lf 9224317875248083648534) (lf 112709673787525)) (node (lf 102266796662930) (lf 9371756729744811786280) (lf 102266796662930) (lf 102266796662930)) (node (lf 7583965201) (lf 135250735890550) (lf 7583965201) (lf 7583965201)) (node (lf 1684412239320891446) (lf 115458251522130) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1252047979033116695) (lf 7379481334988652527632) (lf 8560235097389424853030) (lf 1252047979033116695)) (node (lf 8120639543) (lf 7822347323339725979692) (lf 8120639543) (lf 8120639543)) (node (lf 9076770979996205891734) (lf 1157559254720086038) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204578693311) (lf 1071965572361470022) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 270361) (lf 7600833261072361553944) (lf 9224471024023693590598) (lf 270361)) (node (lf 17114325167) (lf 7822338320538517733428) (lf 17114325167) (lf 17114325167)) (node (lf 6376054863) (lf 1157559257807093828) (lf 6376054863) (lf 6376054863)) (node (lf 3162407) (lf 1098986070748332100) (lf 3162407) (lf 3162407))) (node (node (lf 876589) (lf 9371765730346996776988) (lf 876589) (lf 876589)) (node (lf 114912455614661) (lf 9372026969911710318676) (lf 114912455614661) (lf 114912455614661)) (node (lf 136905372803273) (lf 882780298318872584) (lf 136905372803273) (lf 136905372803273)) (node (lf 3539279) (lf 1071964470836232212) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 13221798021) (lf 3539297) (lf 1108016358136594452) (lf 13221798021)) (node (lf 7449468967) (lf 7895981169550786134046) (lf 7449468967) (lf 7449468967)) (node (lf 1687756) (lf 738665108095639560) (lf 1687756) (lf 1687756)) (node (lf 69826438094895) (lf 9076536749378697986056) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 113810124955783) (lf 7379382255796850196496) (lf 9076599815166644076580) (lf 113810124955783)) (node (lf 134702591025317) (lf 7822347321140702724136) (lf 134702591025317) (lf 134702591025317)) (node (lf 119861130461395) (lf 141301338194002) (lf 119861130461395) (lf 119861130461395)) (node (lf 136905641238745) (lf 801723206439682070) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 84628054252200188107194376) (lf 9371900831738748370960) (lf 8781541989675883348018) (lf 84628054252200188107194376)) (node (lf 11585104751533025091634) (lf 7822257252446690033710) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14564368537) (lf 1157559255659610148) (lf 14564368537) (lf 14564368537)) (node (lf 3416479) (lf 97866064740372) (lf 3416479) (lf 3416479))) (node (node (lf 98967590576260) (lf 7822257240352062128152) (lf 98967590576260) (lf 98967590576260)) (node (lf 1548449) (lf 8855337975369133785142) (lf 1548449) (lf 1548449)) (node (lf 1056861) (lf 1157559258746617938) (lf 1056861) (lf 1056861)) (node (lf 3162419) (lf 1108019658282156148) (lf 3162419) (lf 3162419)))) (node (node (node (lf 40134926016521) (lf 3375473) (lf 7231871356900223533078) (lf 40134926016521)) (node (lf 7583703087) (lf 7527109338470707314718) (lf 7583703087) (lf 7583703087)) (node (lf 14027432133) (lf 1157559253780561928) (lf 14027432133) (lf 14027432133)) (node (lf 16175194289) (lf 7748515291257270468616) (lf 16175194289) (lf 16175194289))) (node (node (lf 114910844559503) (lf 6420178585559972954128) (lf 8781596025174830497828) (lf 114910844559503)) (node (lf 65424633159703) (lf 7379481350381815316524) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307530437) (lf 107756703195156) (lf 119311307530437) (lf 119311307530437)) (node (lf 13946297033705294348346) (lf 1107975677682827300) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 14698373279) (lf 6346391613663047041048) (lf 9076689904751377694788) (lf 14698373279)) (node (lf 8389107741) (lf 9298086850338686091310) (lf 8389107741) (lf 8389107741)) (node (lf 1827035) (lf 1157555957258895398) (lf 1827035) (lf 1827035)) (node (lf 3178773) (lf 1107967981235650582) (lf 3178773) (lf 3178773))) (node (node (lf 31338833174565) (lf 9372026936926361485336) (lf 31338833174565) (lf 31338833174565)) (node (lf 117111747289221) (lf 9371846811632964010042) (lf 117111747289221) (lf 117111747289221)) (node (lf 1777873) (lf 76974940913672) (lf 1777873) (lf 1777873)) (node (lf 3440961) (lf 882795691481792532) (lf 3440961) (lf 3440961)))) (node (node (node (lf 92919001391241) (lf 3375481) (lf 8781532967083465801750) (lf 92919001391241)) (node (lf 1466419) (lf 7822203205952626606120) (lf 1466419) (lf 1466419)) (node (lf 16040714383) (lf 141300398653508) (lf 16040714383) (lf 16040714383)) (node (lf 138555110105300) (lf 9003056017858387312648) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 46732801187861) (lf 7895963147455695224848) (lf 7305793449980110340134) (lf 46732801187861)) (node (lf 135802505322647) (lf 7822257251347178405932) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232641470487) (lf 1157516373765963798) (lf 52232641470487) (lf 52232641470487)) (node (lf 16980549853) (lf 1098976175009464370) (lf 16980549853) (lf 16980549853))) (node (node (lf 1288063580436160534) (lf 6641584554839210524696) (lf 8560235114981610897478) (lf 1288063580436160534)) (node (lf 4228309023) (lf 7527091336166825705524) (lf 4228309023) (lf 4228309023)) (node (lf 14832853149) (lf 891820483057057825) (lf 14832853149) (lf 14832853149)) (node (lf 3440925) (lf 1098969578073915430) (lf 3440925) (lf 3440925))) (node (node (lf 101716168319113) (lf 7379454319987958022172) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646665) (lf 8855401035659521736776) (lf 1646665) (lf 1646665)) (node (lf 1630375) (lf 882783601417551880) (lf 1630375) (lf 1630375)) (node (lf 3375433) (lf 1125991174495322132) (lf 3375433) (lf 3375433)))) (node (node (node (lf 95118293049477) (lf 3441021) (lf 9224443976037650251798) (lf 95118293049477)) (node (lf 33538661834773) (lf 7822239234749645635624) (lf 33538661834773) (lf 33538661834773)) (node (lf 14027448465) (lf 141297311662102) (lf 14027448465) (lf 14027448465)) (node (lf 16712130775) (lf 135249460822134) (lf 16712130775) (lf 16712130775))) (node (node (lf 118208171548823) (lf 7379508356586416799760) (lf 9224317884044176670758) (lf 118208171548823)) (node (lf 3825541145) (lf 9371909854331165917228) (lf 3825541145) (lf 3825541145)) (node (lf 5973401685) (lf 1157562553255018518) (lf 5973401685) (lf 5973401685)) (node (lf 9445881518900173848766) (lf 1044950571666964562) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1319065) (lf 7379481339386699038744) (lf 9076843034835289964626) (lf 1319065)) (node (lf 516129) (lf 7822347327737772490804) (lf 516129) (lf 516129)) (node (lf 6375989279) (lf 1126007667640188996) (lf 6375989279) (lf 6375989279)) (node (lf 3309863) (lf 1044943974731415622) (lf 3309863) (lf 3309863))) (node (node (lf 1342130966965370924) (lf 9371909845535072895004) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 128106595147913) (lf 9372062999808240975958) (lf 128106595147913) (lf 128106595147913)) (node (lf 909419) (lf 1071931485487005704) (lf 909419) (lf 909419)) (node (lf 3277139) (lf 945864778902454292) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 11208302727) (lf 3260771) (lf 1126035154961088532) (lf 11208302727)) (node (lf 105015105872015) (lf 7379481342685233922078) (lf 105015105872015) (lf 105015105872015)) (node (lf 1495245659191222340) (lf 801729253485199368) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 13503584176538449985582) (lf 7305658325498614562824) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 927837190414786694) (lf 7895891089861657165840) (lf 8560172045895129923620) (lf 927837190414786694)) (node (lf 1098981675520925874) (lf 8043735271623384268840) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 119861130453138) (lf 141303217242222) (lf 119861130453138) (lf 119861130453138)) (node (lf 9445854497302812229816) (lf 1044917586318131222) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 828750302635278472) (lf 6198808653873847435288) (lf 8560235103986494619698) (lf 828750302635278472)) (node (lf 138001528610995) (lf 9150422825756193669166) (lf 138001528610995) (lf 138001528610995)) (node (lf 9150562459341049888920) (lf 1157562554194542628) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3547567) (lf 127552879132692) (lf 3547567) (lf 3547567))) (node (node (lf 161631296618535) (lf 7896107267041817853976) (lf 161631296618535) (lf 161631296618535)) (node (lf 2105529) (lf 9150512902146787754038) (lf 2105529) (lf 2105529)) (node (lf 729121) (lf 1071984262045827105) (lf 729121) (lf 729121)) (node (lf 3309875) (lf 747680004065902612) (lf 3309875) (lf 3309875)))) (node (node (node (lf 84122371432583) (lf 3482023) (lf 9076545764274534137878) (lf 84122371432583)) (node (lf 7583703081) (lf 9372026940224896368670) (lf 7583703081) (lf 7583703081)) (node (lf 1695823) (lf 17248124948) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 9224254817156718952456) (lf 2007157) (lf 2007157))) (node (node (lf 7674638256168252850316) (lf 7526983229984559317008) (lf 8781695104366632828964) (lf 7674638256168252850316)) (node (lf 101717107957927) (lf 9371729710346070769708) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704738771141) (lf 141300532297748) (lf 134704738771141) (lf 134704738771141)) (node (lf 139654890217690) (lf 891803995080278054) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 119859250970770) (lf 7379409281792660979736) (lf 9076743947946906239044) (lf 119859250970770)) (node (lf 16980091067) (lf 8855401021365870575662) (lf 16980091067) (lf 16980091067)) (node (lf 16846119123) (lf 1157562554328760358) (lf 16846119123) (lf 16846119123)) (node (lf 3211543) (lf 882795696448110628) (lf 3211543) (lf 3211543))) (node (node (lf 57727112224777) (lf 6420178592157042720796) (lf 57727112224777) (lf 57727112224777)) (node (lf 116561655931012) (lf 8855401027962940342330) (lf 116561655931012) (lf 116561655931012)) (node (lf 1712289) (lf 801717708613107720) (lf 1712289) (lf 1712289)) (node (lf 3547567) (lf 1071946878649925652) (lf 3547567) (lf 3547567)))) (node (node (node (lf 6198790635083801870468) (lf 3473785) (lf 7748524306153106620438) (lf 6198790635083801870468)) (node (lf 168229171789875) (lf 9150368779262130241576) (lf 168229171789875) (lf 168229171789875)) (node (lf 5436465225) (lf 115459526590546) (lf 5436465225) (lf 5436465225)) (node (lf 1135043461982617780) (lf 9224443968341068857352) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1237015) (lf 6715389541134645952528) (lf 9002893904764476096550) (lf 1237015)) (node (lf 9076653869361651925142) (lf 7896107278036934131756) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65427317907479) (lf 882794047717539862) (lf 65427317907479) (lf 65427317907479)) (node (lf 69827243729007) (lf 945863683283238980) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 10671546511) (lf 7600815246673852039192) (lf 9224317901636362715206) (lf 10671546511)) (node (lf 8523341855) (lf 7527109350565335220276) (lf 8523341855) (lf 8523341855)) (node (lf 16980353229) (lf 945863679390810145) (lf 16980353229) (lf 16980353229)) (node (lf 3440927) (lf 945853787812806706) (lf 3440927) (lf 3440927))) (node (node (lf 8560081976655523119240) (lf 7822194192156302082076) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729796874311) (lf 9372026963314640552008) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642281) (lf 1071934785767456776) (lf 66528037642281) (lf 66528037642281)) (node (lf 3539273) (lf 1044932977064558612) (lf 3539273) (lf 3539273)))) (node (node (node (lf 774704907479523460) (lf 3383707) (lf 7748380198661611896868) (lf 774704907479523460)) (node (lf 31339638464533) (lf 7896044225443127574568) (lf 31339638464533) (lf 31339638464533)) (node (lf 16174948553) (lf 91270270795814) (lf 16174948553) (lf 16174948553)) (node (lf 140204310192311) (lf 91268860657684) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100615985488007) (lf 9371756716550672252944) (lf 9224416963235979001894) (lf 100615985488007)) (node (lf 12416639145) (lf 7600869301964008489006) (lf 12416639145) (lf 12416639145)) (node (lf 5973385289) (lf 801730896981164065) (lf 5973385289) (lf 5973385289)) (node (lf 1056889) (lf 1126015364959780946) (lf 1056889) (lf 1056889))) (node (node (lf 1315079681447624741) (lf 9371729699350954491928) (lf 9224444009022999085138) (lf 1315079681447624741)) (node (lf 499745) (lf 8043735278220454035508) (lf 499745) (lf 499745)) (node (lf 17114587355) (lf 1044943976006484038) (lf 17114587355) (lf 17114587355)) (node (lf 3424553) (lf 1126008768024232006) (lf 3424553) (lf 3424553))) (node (node (lf 97318390243469) (lf 6862945487022662680606) (lf 97318390243469) (lf 97318390243469)) (node (lf 119310502109321) (lf 9372063014101892137072) (lf 119310502109321) (lf 119310502109321)) (node (lf 16174915757) (lf 6124994647185017716744) (lf 16174915757) (lf 16174915757)) (node (lf 3424597) (lf 1107994367903711252) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 1204359) (lf 3318163) (lf 1108000964973576212) (lf 1204359)) (node (lf 11611185293) (lf 7895963155152276619294) (lf 11611185293) (lf 11611185293)) (node (lf 8560226109437932765320) (lf 141296640524296) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16913105068) (lf 6125057697579801018376) (lf 16913105068) (lf 16913105068))) (node (node (lf 7527046286980976582788) (lf 5756068777307456864272) (lf 9224119724561060380708) (lf 7527046286980976582788)) (node (lf 93089501971846011145191444) (lf 7896107275837910876200) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1522266157846528083) (lf 107762945212484) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 66528440295481) (lf 127552744914964) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 7896026205551489900678) (lf 7379535378184181071888) (lf 7748515314347014651954) (lf 7896026205551489900678)) (node (lf 16711622837) (lf 7527091332868290822190) (lf 16711622837) (lf 16711622837)) (node (lf 8120901657) (lf 891802896977936420) (lf 8120901657) (lf 8120901657)) (node (lf 2105585) (lf 1108016359613055086) (lf 2105585) (lf 2105585))) (node (node (lf 95119098552453) (lf 9371756720948718764056) (lf 9076897090125446414440) (lf 95119098552453)) (node (lf 1564861) (lf 7379535399074901999670) (lf 1564861) (lf 1564861)) (node (lf 17114587343) (lf 1157560357452955718) (lf 17114587343) (lf 17114587343)) (node (lf 3244331) (lf 1126015365093998674) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208417415) (lf 3309929) (lf 7748371183765775745046) (lf 11208417415)) (node (lf 1071961176731410574) (lf 7527082316872943042590) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027432077) (lf 891801246032773128) (lf 14027432077) (lf 14027432077)) (node (lf 17114718415) (lf 9224119709167897591816) (lf 17114718415) (lf 17114718415))) (node (node (lf 1225023082331373585) (lf 6198808649475800924176) (lf 7748524313849688014884) (lf 1225023082331373585)) (node (lf 31339772698647) (lf 9371909852132142661672) (lf 31339772698647) (lf 31339772698647)) (node (lf 46734814781461) (lf 141297310679060) (lf 46734814781461) (lf 46734814781461)) (node (lf 69827377979483) (lf 801730903021076516) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 12550660253) (lf 7600761203478323494936) (lf 8781695112063214223410) (lf 12550660253)) (node (lf 4094124077) (lf 7822320302841473335342) (lf 4094124077) (lf 4094124077)) (node (lf 1558312547588472923) (lf 1157532867514368038) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 3326217) (lf 738672811790598166) (lf 3326217) (lf 3326217))) (node (node (lf 11745435815) (lf 9371864807339775852568) (lf 11745435815) (lf 11745435815)) (node (lf 1613893) (lf 9150548930943806783542) (lf 1613893) (lf 1613893)) (node (lf 1827025) (lf 1157562558757945448) (lf 1827025) (lf 1827025)) (node (lf 3506487) (lf 1044917583901540372) (lf 3506487) (lf 3506487)))) (node (node (node (lf 110512261111943) (lf 3309941) (lf 8560090973405255712790) (lf 110512261111943)) (node (lf 16174686383) (lf 7822194198753371848744) (lf 16174686383) (lf 16174686383)) (node (lf 12322920488879407095878) (lf 91268860657697) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 1675407239156768852) (lf 9224263824355973709832) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 14161207443) (lf 9297870661063897497616) (lf 9224443983734231646244) (lf 14161207443)) (node (lf 105015642841255) (lf 7379517379178834346028) (lf 105015642841255) (lf 105015642841255)) (node (lf 1098997070630109380) (lf 141303216979988) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2072701) (lf 1107976777194455078) (lf 2072701) (lf 2072701))) (node (node (lf 1279072875734892573) (lf 8043492068447412797464) (lf 9224416979728653418564) (lf 1279072875734892573)) (node (lf 16980091053) (lf 9371927869829187059758) (lf 16980091053) (lf 16980091053)) (node (lf 6241820749) (lf 945853789087875122) (lf 6241820749) (lf 6241820749)) (node (lf 3408153) (lf 1107975677817045028) (lf 3408153) (lf 3408153))) (node (node (lf 101716168335525) (lf 7822131141761518780444) (lf 101716168335525) (lf 101716168335525)) (node (lf 179225630408775) (lf 9372062984415078187066) (lf 179225630408775) (lf 179225630408775)) (node (lf 1908935) (lf 1071933686255829000) (lf 1908935) (lf 1908935)) (node (lf 3342661) (lf 882796790993436692) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7379454317793767399556) (lf 3219847) (lf 8781596017478249103382) (lf 7379454317793767399556)) (node (lf 102266796671155) (lf 7600869298665473605672) (lf 102266796671155) (lf 102266796671155)) (node (lf 5436448785) (lf 130851279847457) (lf 5436448785) (lf 5436448785)) (node (lf 69826975031351) (lf 97866065477682) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1252030385236410391) (lf 9371720687753653223440) (lf 9002902911963730853926) (lf 1252030385236410391)) (node (lf 3825655861) (lf 8043699245025388494892) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061571270) (lf 1044923634303172630) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 115457138711701987074490430) (lf 1126007668378386500) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1318945) (lf 6641602569237720039448) (lf 9076870049835984470086) (lf 1318945)) (node (lf 12819292319) (lf 7896107282434980642868) (lf 12819292319) (lf 12819292319)) (node (lf 6376087631) (lf 1071964470836232225) (lf 6376087631) (lf 6376087631)) (node (lf 3260709) (lf 945863683417456708) (lf 3260709) (lf 3260709))) (node (node (lf 385069) (lf 9371756723147742019612) (lf 385069) (lf 385069)) (node (lf 57729259970569) (lf 9371909873022863589454) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621361843598065704) (lf 738665108095533064) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3440975) (lf 891820483057057812) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 13221568645) (lf 3473761) (lf 1108013059601661972) (lf 13221568645)) (node (lf 3288719399) (lf 7379472335485979164702) (lf 3288719399) (lf 3288719399)) (node (lf 14698537165) (lf 141296371138568) (lf 14698537165) (lf 14698537165)) (node (lf 69826572574799) (lf 7748371176069194350600) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 96217938927759) (lf 6420151563962208682000) (lf 8560090981101837107236) (lf 96217938927759)) (node (lf 103915996995749) (lf 7896125290236420390952) (lf 103915996995749) (lf 103915996995749)) (node (lf 120410953392339) (lf 108862456840262) (lf 120410953392339) (lf 120410953392339)) (node (lf 113643749955257345633878072) (lf 137448349712404) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 31337759301653) (lf 7896107262643771342864) (lf 9076680887656518287410) (lf 31337759301653)) (node (lf 1531963) (lf 9150404811357684154414) (lf 1531963) (lf 1531963)) (node (lf 14564384921) (lf 1157552658589745188) (lf 14564384921) (lf 14564384921)) (node (lf 3285391) (lf 82472901722132) (lf 3285391) (lf 3285391))) (node (node (lf 98967590600869) (lf 7822239225953552613400) (lf 98967590600869) (lf 98967590600869)) (node (lf 2105535) (lf 9150422830154240180278) (lf 2105535) (lf 2105535)) (node (lf 778321) (lf 1157552661676752978) (lf 778321) (lf 778321)) (node (lf 3457325) (lf 1126027459721904232) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122313) (lf 3260783) (lf 9076536757075279380502) (lf 1122313)) (node (lf 3288719405) (lf 7379517371482252951582) (lf 3288719405) (lf 3288719405)) (node (lf 1810637) (lf 1044909887320236040) (lf 1810637) (lf 1810637)) (node (lf 111225898279995991730552880) (lf 8560090965708674318344) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 97316511015053) (lf 9150287701274697891856) (lf 9076689887159191650340) (lf 97316511015053)) (node (lf 34638307581975) (lf 9372062974519473537064) (lf 34638307581975) (lf 34638307581975)) (node (lf 64327135043605) (lf 91270269943828) (lf 64327135043605) (lf 64327135043605)) (node (lf 69827243499579) (lf 1044925282899525668) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 14698373277) (lf 8855139800492854706200) (lf 8560181070686570725444) (lf 14698373277)) (node (lf 8389107765) (lf 7822338317239982850094) (lf 8389107765) (lf 8389107765)) (node (lf 16846135515) (lf 1044926379994693665) (lf 16846135515) (lf 16846135515)) (node (lf 3457297) (lf 1044917586452348950) (lf 3457297) (lf 3457297))) (node (node (lf 819750800968704134) (lf 7896161310237346398232) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 178126521466949) (lf 9372026953419035902006) (lf 178126521466949) (lf 178126521466949)) (node (lf 1810641) (lf 1157560360539963508) (lf 1810641) (lf 1810641)) (node (lf 3350935) (lf 1125982378402168852) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92919001325701) (lf 3277175) (lf 7305793441184017317910) (lf 92919001325701)) (node (lf 11879653521) (lf 7379481348182792060968) (lf 11879653521) (lf 11879653521)) (node (lf 16040714439) (lf 107761535320097) (lf 16040714439) (lf 16040714439)) (node (lf 139104933028021) (lf 9076743914961557405704) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 29139004497941) (lf 7527028265980833103888) (lf 7748434242956652068902) (lf 29139004497941)) (node (lf 135801968418983) (lf 9371765739143089799212) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106587207) (lf 137447141023764) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599029) (lf 945853787678588978) (lf 16980599029) (lf 16980599029))) (node (node (lf 14832607389) (lf 9371657641756916432920) (lf 9076897070334237114436) (lf 14832607389)) (node (lf 4228341791) (lf 9372062977818008420398) (lf 4228341791) (lf 4228341791)) (node (lf 14832853205) (lf 1157559256599134258) (lf 14832853205) (lf 14832853205)) (node (lf 3522841) (lf 945847190743040038) (lf 3522841) (lf 3522841))) (node (node (lf 101716168335497) (lf 9150296715071022415900) (lf 101716168335497) (lf 101716168335497)) (node (lf 113812943986823) (lf 9371873840927309676616) (lf 113812943986823) (lf 113812943986823)) (node (lf 1958055) (lf 78074452541448) (lf 1958055) (lf 1958055)) (node (lf 3260743) (lf 1071947978161569812) (lf 3260743) (lf 3260743)))) (node (node (node (lf 95118293082253) (lf 3375485) (lf 9076843001849941131286) (lf 95118293082253)) (node (lf 1482805) (lf 6863008542915004121128) (lf 1482805) (lf 1482805)) (node (lf 14027448525) (lf 10805690388) (lf 14027448525) (lf 14027448525)) (node (lf 1684415537855774774) (lf 127552879427688) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 100615582834835) (lf 7527055287578597376016) (lf 8781596026274342125606) (lf 100615582834835)) (node (lf 3825639465) (lf 7896161321232462676012) (lf 3825639465) (lf 3825639465)) (node (lf 9076798002144061472918) (lf 1107974029086474262) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445881521099734106334) (lf 1098987170125742150) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 270353) (lf 7822194189957278826520) (lf 9224480031222948347974) (lf 270353)) (node (lf 17114325151) (lf 7896125296833490157620) (lf 17114325151) (lf 17114325151)) (node (lf 8523604055) (lf 1107993268392067105) (lf 8523604055) (lf 8523604055)) (node (lf 3211559) (lf 1107993270003089476) (lf 3211559) (lf 3211559))) (node (node (lf 483375) (lf 7822320292945868685340) (lf 483375) (lf 483375)) (node (lf 119310502125765) (lf 9372081013107238862932) (lf 119310502125765) (lf 119310502125765)) (node (lf 132506789159081) (lf 891787497707831304) (lf 132506789159081) (lf 132506789159081)) (node (lf 3162451) (lf 1098986069003108372) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 882795696314450053) (lf 3162467) (lf 1126030756914511892) (lf 882795696314450053)) (node (lf 11142328850567662002214) (lf 8043555122140730982430) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1786060) (lf 738678858701897736) (lf 1786060) (lf 1786060)) (node (lf 13503584177088541573198) (lf 9224110701968642834440) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 113811198828687) (lf 7526956208386795044880) (lf 9224173767756588924964) (lf 113811198828687)) (node (lf 134702859460773) (lf 7896134297435675148328) (lf 134702859460773) (lf 134702859460773)) (node (lf 981902380739747986) (lf 127552879132705) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 136905641107641) (lf 882787999732498454) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 119307280507017) (lf 9372026932528314974224) (lf 9002902918560800620594) (lf 119307280507017)) (node (lf 12685107379) (lf 7896044228741662457902) (lf 12685107379) (lf 12685107379)) (node (lf 16711885001) (lf 1157560355171254308) (lf 16711885001) (lf 16711885001)) (node (lf 3449251) (lf 107761669537812) (lf 3449251) (lf 3449251))) (node (node (lf 1368103) (lf 7527172385566955733016) (lf 1368103) (lf 1368103)) (node (lf 2105533) (lf 9150485880549023481910) (lf 2105533) (lf 2105533)) (node (lf 761889) (lf 1157560358258262098) (lf 761889) (lf 761889)) (node (lf 3195187) (lf 1126034056791670900) (lf 3195187) (lf 3195187)))) (node (node (node (lf 40134926082057) (lf 3408241) (lf 7305658333195195957270) (lf 40134926082057)) (node (lf 3288703017) (lf 7822257243650597011486) (lf 3288703017) (lf 3288703017)) (node (lf 14027432077) (lf 9530605601) (lf 14027432077) (lf 14027432077)) (node (lf 16175145169) (lf 8560172030501967134728) (lf 16175145169) (lf 16175145169))) (node (node (lf 97316510998665) (lf 6641539514444890226704) (lf 9002956954059747770404) (lf 97316510998665)) (node (lf 93694038668630720082395158) (lf 7527055302971760164908) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704738771155) (lf 107762944606228) (lf 134704738771155) (lf 134704738771155)) (node (lf 13946306040904549089338) (lf 1125990076192342052) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 102265185861778) (lf 6420178589958019465240) (lf 9224263857341322543172) (lf 102265185861778)) (node (lf 12685107381) (lf 9371873826633658515502) (lf 12685107381) (lf 12685107381)) (node (lf 16846151899) (lf 1157559255793827878) (lf 16846151899) (lf 16846151899)) (node (lf 3277077) (lf 1125982379745165334) (lf 3277077) (lf 3277077))) (node (node (lf 22542605918217) (lf 9372062965723380514840) (lf 22542605918217) (lf 22542605918217)) (node (lf 116561924391109) (lf 8855364999165921312826) (lf 116561924391109) (lf 116561924391109)) (node (lf 2105561) (lf 675616919046504456) (lf 2105561) (lf 2105561)) (node (lf 3473729) (lf 891802890870751252) (lf 3473729) (lf 3473729)))) (node (node (node (lf 110511187435657) (lf 3408249) (lf 9002893895968383074326) (lf 110511187435657)) (node (lf 32439284441139) (lf 7895990182247599030312) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405532684431) (lf 108861046964257) (lf 131405532684431) (lf 131405532684431)) (node (lf 138555110105268) (lf 9076842994153359736840) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 1243039678521868309) (lf 9371702673355143708688) (lf 7748515307749944885286) (lf 1243039678521868309)) (node (lf 135801968320663) (lf 7527172396562072010796) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426781003847) (lf 801729254424723478) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980549821) (lf 1107983374264221746) (lf 16980549821) (lf 16980549821))) (node (node (lf 10551960982613844549654) (lf 6715371531134182948888) (lf 8781596043866528170054) (lf 10551960982613844549654)) (node (lf 8523341879) (lf 7822239241346715402292) (lf 8523341879) (lf 8523341879)) (node (lf 14832804045) (lf 891820489163980868) (lf 14832804045) (lf 14832804045)) (node (lf 3473693) (lf 1125991175838187558) (lf 3473693) (lf 3473693))) (node (node (lf 128104447385737) (lf 7527028272577902870556) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933166964805) (lf 9150548940839411433544) (lf 48933166964805) (lf 48933166964805)) (node (lf 1108016365787725990) (lf 891790800672309256) (lf 1108016365787725990) (lf 1108016365787725990)) (node (lf 3424585) (lf 882803388063301652) (lf 3424585) (lf 3424585)))) (node (node (node (lf 112710479093893) (lf 3506557) (lf 6567788577942053109796) (lf 112710479093893)) (node (lf 29140480991253) (lf 8855256902879259574312) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432137) (lf 90169483231265) (lf 14027432137) (lf 14027432137)) (node (lf 16712130743) (lf 137448484077690) (lf 16712130743) (lf 16712130743))) (node (node (lf 118209782161559) (lf 7527082309176361648144) (lf 8781695105466144456742) (lf 118209782161559)) (node (lf 8120639529) (lf 9372026947921477763116) (lf 8120639529) (lf 8120639529)) (node (lf 5973401673) (lf 747687700647411745) (lf 5973401673) (lf 5973401673)) (node (lf 2105473) (lf 1071972169431236690) (lf 2105473) (lf 2105473))) (node (node (lf 1319057) (lf 7527055291976643887128) (lf 9224416987425234813010) (lf 1319057)) (node (lf 1056831) (lf 7896134304032744914996) (lf 1056831) (lf 1056831)) (node (lf 8523603999) (lf 1157562556342026308) (lf 8523603999) (lf 8523603999)) (node (lf 3326247) (lf 1071965572495687750) (lf 3326247) (lf 3326247))) (node (node (lf 1417261) (lf 9372026939125384740892) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 9372081014206750490710) (lf 128107132035269) (lf 128107132035269)) (node (lf 1007723) (lf 1107960283042840584) (lf 1007723) (lf 1007723)) (node (lf 3293523) (lf 1044943972181000212) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 13355786375) (lf 3309923) (lf 6125057705276382412822) (lf 13355786375)) (node (lf 131404458745999) (lf 7527055295275178770462) (lf 131404458745999) (lf 131404458745999)) (node (lf 182525104881741) (lf 882780298318979080) (lf 182525104881741) (lf 182525104881741)) (node (lf 17114734831) (lf 7748380183268449107976) (lf 17114734831) (lf 17114734831))) (node (node (lf 927837191354318991) (lf 8043465042451602014224) (lf 8781532974780047196196) (lf 927837191354318991)) (node (lf 1098979476296319140) (lf 9371900844932887904296) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1744981) (lf 141303619895412) (lf 1744981) (lf 1744981)) (node (lf 9445854497302006923448) (lf 1071939184082403350) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 972878685320454294) (lf 6346382606463792283672) (lf 8781596032871411892274) (lf 972878685320454294)) (node (lf 16845889723) (lf 9297996778346138517550) (lf 16845889723) (lf 16845889723)) (node (lf 1794139) (lf 1157522971909570598) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 130851414065172) (lf 3383707) (lf 3383707))) (node (node (lf 161631833489447) (lf 8855337958876459368472) (lf 161631833489447) (lf 161631833489447)) (node (lf 1450145) (lf 9371873831031705026614) (lf 1450145) (lf 1450145)) (node (lf 663585) (lf 1157555961688080488) (lf 663585) (lf 663585)) (node (lf 3326259) (lf 801723200399654932) (lf 3326259) (lf 3326259)))) (node (node (node (lf 92918464454791) (lf 3506545) (lf 9224119716864478986262) (lf 92918464454791)) (node (lf 7583703057) (lf 9372080983420424912926) (lf 7583703057) (lf 7583703057)) (node (lf 61028331806791) (lf 88520753512470) (lf 61028331806791) (lf 61028331806791)) (node (lf 68727597867093) (lf 7748524298456525225992) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7674638256168252850312) (lf 7822131135164449013776) (lf 9076843009546522525732) (lf 7674638256168252850312)) (node (lf 101717107957911) (lf 7527082324569524437036) (lf 101717107957911) (lf 101717107957911)) (node (lf 134705007206597) (lf 115454224113684) (lf 134705007206597) (lf 134705007206597)) (node (lf 139654890217658) (lf 945847190608822310) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 1286173) (lf 7526983234382605828120) (lf 9224317900536851087428) (lf 1286173)) (node (lf 12685058221) (lf 9150548926545760272430) (lf 12685058221) (lf 12685058221)) (node (lf 2056411) (lf 882803388063301665) (lf 2056411) (lf 2056411)) (node (lf 3277079) (lf 891802895702868004) (lf 3277079) (lf 3277079))) (node (node (lf 89462576903014139050622984) (lf 6862900449926877265948) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 116561924366468) (lf 9150548933142830039098) (lf 116561924366468) (lf 116561924366468)) (node (lf 9445732885817342951584) (lf 882782501905924104) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3178821) (lf 1098968476816801812) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7379382255801213173892) (lf 3506553) (lf 8781541974282720559126) (lf 7379382255801213173892)) (node (lf 168229171806259) (lf 9297942731852075089960) (lf 168229171806259) (lf 168229171806259)) (node (lf 7583965263) (lf 115458117214290) (lf 7583965263) (lf 7583965263)) (node (lf 2023543) (lf 9530605588) (lf 2023543) (lf 2023543))) (node (node (lf 30238650343447) (lf 7379472327789397770256) (lf 9076680881059448520742) (lf 30238650343447)) (node (lf 9076626847213796245654) (lf 9371846803936382615596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426780905495) (lf 891801246972297238) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827243728991) (lf 1044942875085570116) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 14966579351) (lf 7822176175558769311768) (lf 8781695123058330501190) (lf 14966579351)) (node (lf 12819325111) (lf 7822257255745224917044) (lf 12819325111) (lf 12819325111)) (node (lf 14832738461) (lf 945863684692525124) (lf 14832738461) (lf 14832738461)) (node (lf 3490079) (lf 1071954577379409970) (lf 3490079) (lf 3490079))) (node (node (lf 8560118005452542083208) (lf 7822203199355556839452) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57730333745223) (lf 9372062992111659581512) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129453998121) (lf 1098956383531728904) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391821) (lf 1071954575231434772) (lf 3391821) (lf 3391821)))) (node (node (node (lf 918820095555379332) (lf 3408255) (lf 8560036937906308562980) (lf 918820095555379332)) (node (lf 64325255864357) (lf 9371783751342576058408) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027399313) (lf 141298385403942) (lf 14027399313) (lf 14027399313)) (node (lf 16577650871) (lf 97865930522644) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782210711) (lf 7379517363785671557136) (lf 9224443984833743274022) (lf 118209782210711)) (node (lf 12416639129) (lf 7822230230848925761582) (lf 12416639129) (lf 12416639129)) (node (lf 8120901717) (lf 882795691481792545) (lf 8120901717) (lf 8120901717)) (node (lf 1056881) (lf 1071984264059142248) (lf 1056881) (lf 1056881))) (node (node (lf 160531650773029) (lf 7379508360984463310872) (lf 9076897078030818508882) (lf 160531650773029)) (node (lf 466993) (lf 9371900851529957670964) (lf 466993) (lf 466993)) (node (lf 14967070879) (lf 1157552660871446598) (lf 14967070879) (lf 14967070879)) (node (lf 3457321) (lf 1044950571801182290) (lf 3457321) (lf 3457321))) (node (node (lf 11879686309) (lf 7379454321087469649950) (lf 11879686309) (lf 11879686309)) (node (lf 128106595131529) (lf 9372081028500401651824) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980222125) (lf 6567716504954852261896) (lf 16980222125) (lf 16980222125)) (node (lf 3359067) (lf 1126008766681628692) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 9798992004) (lf 3375457) (lf 1126015363751493652) (lf 9798992004)) (node (lf 12684992653) (lf 8043537107742221467678) (lf 12684992653) (lf 12684992653)) (node (lf 8560262138234951729288) (lf 88520216608776) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 138554572898476) (lf 6567779555349635563528) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 87420906365063) (lf 5829855753602429288464) (lf 7231925407792333471780) (lf 87420906365063)) (node (lf 93091568025198314593222676) (lf 9371846801737359360040) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 185823237144659) (lf 107761670037572) (lf 185823237144659) (lf 185823237144659)) (node (lf 113643749955258445950943288) (lf 130851279847444) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7896026205551422750854) (lf 7822257235954015617040) (lf 8560172053591711318066) (lf 7896026205551422750854)) (node (lf 12416524441) (lf 7822239238048180518958) (lf 12416524441) (lf 12416524441)) (node (lf 14564384981) (lf 945846087204503585) (lf 14564384981) (lf 14564384981)) (node (lf 3187075) (lf 1126030758122569838) (lf 3187075) (lf 3187075))) (node (node (lf 99517145063557) (lf 7379517368183718068248) (lf 9224480049914646020200) (lf 99517145063557)) (node (lf 1564857) (lf 7600896327959819272246) (lf 1564857) (lf 1564857)) (node (lf 14966972575) (lf 1157562556476244038) (lf 14966972575) (lf 14966972575)) (node (lf 3326251) (lf 1071984264193359976) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355901063) (lf 3342697) (lf 8560027923010472411158) (lf 13355901063)) (node (lf 8781505959783715618958) (lf 7600869293167915466782) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832738501) (lf 1157533965012746248) (lf 14832738501) (lf 14832738501)) (node (lf 16040714415) (lf 7231925392399170682888) (lf 16040714415) (lf 16040714415))) (node (node (lf 10035389090458612408328) (lf 7379400270195359711248) (lf 8560181053094384680996) (lf 10035389090458612408328)) (node (lf 30239992635415) (lf 9150666016837537234984) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135158293) (lf 90162369667092) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827377979451) (lf 882795696313892900) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 14698143901) (lf 7822122132363240767512) (lf 9076870038840868192306) (lf 14698143901)) (node (lf 8389107771) (lf 8855337970971087274030) (lf 8389107771) (lf 8389107771)) (node (lf 14832853203) (lf 891803996489564198) (lf 14832853203) (lf 14832853203)) (node (lf 3375377) (lf 882787999866716182) (lf 3375377) (lf 3375377))) (node (node (lf 12282306727) (lf 7822347312344609701912) (lf 12282306727) (lf 12282306727)) (node (lf 46734412161093) (lf 9298122883533751631926) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105567) (lf 1157559260625666158) (lf 2105567) (lf 2105567)) (node (lf 3522871) (lf 1071939182068416532) (lf 3522871) (lf 3522871)))) (node (node (node (lf 84122371432581) (lf 3342709) (lf 8781451902290172985366) (lf 84122371432581)) (node (lf 11879686313) (lf 7895981175048344272936) (lf 11879686313) (lf 11879686313)) (node (lf 14027448519) (lf 91270270779430) (lf 14027448519) (lf 14027448519)) (node (lf 1675405039931916340) (lf 8560235080896750436360) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1466515) (lf 6420223621556246741008) (lf 9224480012531250675748) (lf 1466515)) (node (lf 105015642841239) (lf 7527091331768779194412) (lf 105015642841239) (lf 105015642841239)) (node (lf 1098999269653364932) (lf 134148203487252) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 114852675792889672658288700) (lf 1125991175703969830) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10478164998020239958036) (lf 8855148807692109463576) (lf 9003083072441500418116) (lf 10478164998020239958036)) (node (lf 16980091037) (lf 9150666020136072118318) (lf 16980091037) (lf 16980091037)) (node (lf 6241820701) (lf 1157540564901183538) (lf 6241820701) (lf 6241820701)) (node (lf 3424537) (lf 1125990076326559780) (lf 3424537) (lf 3424537))) (node (node (lf 92919941079177) (lf 7895918118056491204636) (lf 92919941079177) (lf 92919941079177)) (node (lf 179226167279687) (lf 9372080998813587701818) (lf 179226167279687) (lf 179226167279687)) (node (lf 1908903) (lf 1098955284020101128) (lf 1908903) (lf 1908903)) (node (lf 3162439) (lf 891803990382395412) (lf 3162439) (lf 3162439)))) (node (node (node (lf 86321394720901) (lf 3244411) (lf 9002956946363166375958) (lf 86321394720901)) (node (lf 100067639189650) (lf 7822230227550390878248) (lf 100067639189650) (lf 100067639189650)) (node (lf 7583965257) (lf 134151224262772) (lf 7583965257) (lf 7583965257)) (node (lf 1684415537923154006) (lf 107761670127684) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1252047977422454807) (lf 6641611572038928285712) (lf 9076689888258703278118) (lf 1252047977422454807)) (node (lf 3825655849) (lf 8855355984270085161004) (lf 3825655849) (lf 3825655849)) (node (lf 8191327264458147414166) (lf 1157552657650221078) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204578889919) (lf 945864782794866758) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 270367) (lf 7379472332187444281368) (lf 9224444002425929318470) (lf 270367)) (node (lf 17114325175) (lf 9371846808334429126708) (lf 17114325175) (lf 17114325175)) (node (lf 8523604059) (lf 1157555959272161348) (lf 8523604059) (lf 8523604059)) (node (lf 3309861) (lf 1044942875219787844) (lf 3309861) (lf 3309861))) (node (node (lf 483373) (lf 7379517370382741323804) (lf 483373) (lf 483373)) (node (lf 99135754527527676485877768) (lf 9372026966613175435342) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16175145161) (lf 747672307484491784) (lf 16175145161) (lf 16175145161)) (node (lf 3457359) (lf 945863679390810132) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 11074117765) (lf 3490145) (lf 1126027458379579412) (lf 11074117765)) (node (lf 61026184060967) (lf 7527046288075924013086) (lf 61026184060967) (lf 61026184060967)) (node (lf 14631420108) (lf 725162012505718792) (lf 14631420108) (lf 14631420108)) (node (lf 69826572574767) (lf 8560027915313891016712) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 113810124972175) (lf 6641512492847125954576) (lf 8781451909986754379812) (lf 113810124972175)) (node (lf 134702859460787) (lf 8043699242826365239336) (lf 134702859460787) (lf 134702859460787)) (node (lf 118211795902611) (lf 141300532887622) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905775554793) (lf 738672811656380438) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 84628054252200188107210772) (lf 9371846788543219826704) (lf 7748524321546269409330) (lf 84628054252200188107210772)) (node (lf 4094124083) (lf 9371765740242601426990) (lf 4094124083) (lf 4094124083)) (node (lf 14564368585) (lf 1157555957124677668) (lf 14564368585) (lf 14564368585)) (node (lf 3318163) (lf 90169483231252) (lf 3318163) (lf 3318163))) (node (node (lf 94569275629700) (lf 7896026202248525037592) (lf 94569275629700) (lf 94569275629700)) (node (lf 1548473) (lf 7822320307239519846454) (lf 1548473) (lf 1548473)) (node (lf 778273) (lf 1157555960211685458) (lf 778273) (lf 778273)) (node (lf 3506477) (lf 1108016359747272814) (lf 3506477) (lf 3506477)))) (node (node (node (lf 22541666230281) (lf 3285391) (lf 9224110709665224228886) (lf 22541666230281)) (node (lf 3288719401) (lf 7896026205547059920926) (lf 3288719401) (lf 3288719401)) (node (lf 14832738445) (lf 1157552656710696968) (lf 14832738445) (lf 14832738445)) (node (lf 13577380161131920359472) (lf 9224173752363426136072) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 97316511015049) (lf 6198817656675055681552) (lf 9224263839749136498724) (lf 97316511015049)) (node (lf 65425170161703) (lf 9372080988917983051816) (lf 65425170161703) (lf 65425170161703)) (node (lf 102762974726248130400632852) (lf 141298384551956) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13946306041455445885018) (lf 1071946880663797796) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 12550660243) (lf 9371648634557661675544) (lf 8781541999571487998020) (lf 12550660243)) (node (lf 4094009373) (lf 9371864819434403758126) (lf 4094009373) (lf 4094009373)) (node (lf 14967070931) (lf 1044926383820439590) (lf 14967070931) (lf 14967070931)) (node (lf 3490065) (lf 1071939184216621078) (lf 3490065) (lf 3490065))) (node (node (lf 1384489) (lf 9371900836136794882072) (lf 1384489) (lf 1384489)) (node (lf 117111747322053) (lf 9372062982216054931510) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105565) (lf 1157562559697469558) (lf 2105565) (lf 2105565)) (node (lf 3375425) (lf 747687700647411732) (lf 3375425) (lf 3375425)))) (node (node (node (lf 110511187370117) (lf 3309943) (lf 7748515298953851863062) (lf 110511187370117)) (node (lf 16174686377) (lf 7527055300772736909352) (lf 16174686377) (lf 16174686377)) (node (lf 13893165199) (lf 107762945196100) (lf 13893165199) (lf 13893165199)) (node (lf 136905641074869) (lf 9224317867551502254088) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 46731190542357) (lf 7600815242275805528080) (lf 8560090982201348735014) (lf 46731190542357)) (node (lf 135801968418967) (lf 7379535393577343860780) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106587159) (lf 738678859641421846) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980599005) (lf 1044932979480920114) (lf 16980599005) (lf 16980599005))) (node (node (lf 990895282853224588) (lf 6346436649659320827928) (lf 9224471022924181962820) (lf 990895282853224588)) (node (lf 8523341883) (lf 9372080992216517935150) (lf 8523341883) (lf 8523341883)) (node (lf 14832853197) (lf 1157560356110778418) (lf 14832853197) (lf 14832853197)) (node (lf 3375389) (lf 1044926382545371174) (lf 3375389) (lf 3375389))) (node (node (lf 128104447402121) (lf 9297870667660967264284) (lf 128104447402121) (lf 128104447402121)) (node (lf 14430052551) (lf 7896161336625625464904) (lf 14430052551) (lf 14430052551)) (node (lf 2023623) (lf 738668413341433864) (lf 2023623) (lf 2023623)) (node (lf 3293511) (lf 1098969576328445972) (lf 3293511) (lf 3293511)))) (node (node (node (lf 112710479126669) (lf 3391869) (lf 9224416954439885979670) (lf 112710479126669)) (node (lf 31339638579237) (lf 7379517376979811090472) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027448521) (lf 17248141332) (lf 14027448521) (lf 14027448521)) (node (lf 17114800375) (lf 130851414311022) (lf 17114800375) (lf 17114800375))) (node (node (lf 118207768879251) (lf 7822203192758487072784) (lf 9002956955159259398182) (lf 118207768879251)) (node (lf 3825639449) (lf 8043735273822407524396) (lf 3825639449) (lf 3825639449)) (node (lf 9076798001593970114710) (lf 1157560354231730198) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099733975230) (lf 1107994369380499526) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1319071) (lf 7895981166252251250712) (lf 8781695129655400267858) (lf 1319071)) (node (lf 516157) (lf 8043699249423435006004) (lf 516157) (lf 516157)) (node (lf 6376054815) (lf 1157560357318737988) (lf 6376054815) (lf 6376054815)) (node (lf 3227943) (lf 1126007668512604228) (lf 3227943) (lf 3227943))) (node (node (lf 876591) (lf 7896107269240841109532) (lf 876591) (lf 876591)) (node (lf 128106595147973) (lf 9150666042126304673878) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117024664621220008) (lf 945830694041583624) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3195219) (lf 1107993268392067092) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 9597689991) (lf 3195235) (lf 1108019656671526932) (lf 9597689991)) (node (lf 97318524477583) (lf 9297933719155262193694) (lf 97318524477583) (lf 97318524477583)) (node (lf 1786062) (lf 738665114336788488) (lf 1786062) (lf 1786062)) (node (lf 13503584177088541573166) (lf 6567788562548890320904) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 783713206245908614) (lf 7600743184681767469072) (lf 7305793448880598712356) (lf 783713206245908614)) (node (lf 846777897163571364) (lf 9371873823335123632168) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 117661972979858) (lf 141302814589032) (lf 117661972979858) (lf 117661972979858)) (node (lf 9445854497302812360920) (lf 891795198987255830) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 119309428007063) (lf 9372080975723843518480) (lf 9076689894855773044786) (lf 119309428007063)) (node (lf 16845873339) (lf 8043618181331607306286) (lf 16845873339) (lf 16845873339)) (node (lf 14564270233) (lf 1125990074983677985) (lf 14564270233) (lf 14564270233)) (node (lf 3482023) (lf 108861181181972) (lf 3482023) (lf 3482023))) (node (node (lf 30239724216359) (lf 7600959361861928157208) (lf 30239724216359) (lf 30239724216359)) (node (lf 1515697) (lf 9371846809433940754486) (lf 1515697) (lf 1515697)) (node (lf 729169) (lf 1126015363751493665) (lf 729169) (lf 729169)) (node (lf 3227955) (lf 1126035156303298678) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1188989886728896521) (lf 3441009) (lf 7748380190965030502422) (lf 1188989886728896521)) (node (lf 3288702993) (lf 9297996769550045495326) (lf 3288702993) (lf 3288702993)) (node (lf 121509793800333) (lf 10805690508) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175145137) (lf 8781532959386884407304) (lf 16175145137) (lf 16175145137))) (node (node (lf 114908697043081) (lf 6862900443329807499280) (lf 9076743930354720194596) (lf 114908697043081)) (node (lf 93696104730989123407855654) (lf 7600842279266732589100) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510330785989) (lf 141300398063636) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204713140411) (lf 801732002532704294) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 119857371906194) (lf 6641539518842936737816) (lf 8560235113882099269700) (lf 119857371906194)) (node (lf 12685107373) (lf 8043735274921919152174) (lf 12685107373) (lf 12685107373)) (node (lf 16846119123) (lf 1157560355305472038) (lf 16846119123) (lf 16846119123)) (node (lf 3293461) (lf 747687707626749988) (lf 3293461) (lf 3293461))) (node (node (lf 57727112241189) (lf 9372080980121890029592) (lf 57727112241189) (lf 57727112241189)) (node (lf 954875284611965060) (lf 9371873833230728282170) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1777825) (lf 738667313829806088) (lf 1777825) (lf 1777825)) (node (lf 3506497) (lf 945846087204503572) (lf 3506497) (lf 3506497)))) (node (node (node (lf 110512261177481) (lf 3424633) (lf 9076680872263355498518) (lf 110512261177481)) (node (lf 1378133375436881971) (lf 8043564134837543878696) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 8781650092566125265038) (lf 108862456823878) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 136355885252788) (lf 9224416946743304585224) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 1243039680132481045) (lf 6420241635954756255760) (lf 8560172046994641551398) (lf 1243039680132481045)) (node (lf 7010591510958326464662) (lf 7600959372857044434988) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 47834326425623) (lf 1157522970835828758) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445872513900345000124) (lf 1125997772773736498) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1288081174635479071) (lf 7379454317788934766616) (lf 9002956972751445442630) (lf 1288081174635479071)) (node (lf 4228243487) (lf 7896026217641687826484) (lf 4228243487) (lf 4228243487)) (node (lf 16980353237) (lf 891820487016497220) (lf 16980353237) (lf 16980353237)) (node (lf 3359007) (lf 882803393029505074) (lf 3359007) (lf 3359007))) (node (node (lf 6789194545579406164104) (lf 7822176177757792567324) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729259987013) (lf 9298122893429356281928) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 945833996200853512) (lf 1908841) (lf 1908841)) (node (lf 3457353) (lf 891810587452260372) (lf 3457353) (lf 3457353)))) (node (node (node (lf 112711552835717) (lf 3539325) (lf 7231871364596804927524) (lf 112711552835717)) (node (lf 64324987412517) (lf 9150404808059149271080) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948557) (lf 90170759168036) (lf 16174948557) (lf 16174948557)) (node (lf 136905775308983) (lf 82472767504404) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 100615985488019) (lf 7822230214356251344912) (lf 9003056034351061729318) (lf 100615985488019)) (node (lf 8120639513) (lf 9372080991117006307372) (lf 8120639513) (lf 8120639513)) (node (lf 8120901719) (lf 747687706754334756) (lf 8120901719) (lf 8120901719)) (node (lf 1056895) (lf 1098993767195508818) (lf 1056895) (lf 1056895))) (node (node (lf 1351717) (lf 7600842268271616311320) (lf 9003083080138081812562) (lf 1351717)) (node (lf 499769) (lf 9371873829932193398836) (lf 499769) (lf 499769)) (node (lf 14967070935) (lf 945864784204152902) (lf 14967070935) (lf 14967070935)) (node (lf 3375401) (lf 1098987170259959878) (lf 3375401) (lf 3375401))) (node (node (lf 4094009381) (lf 9372080982320913285148) (lf 4094009381) (lf 4094009381)) (node (lf 114912455598217) (lf 9372026973210245202010) (lf 114912455598217) (lf 114912455598217)) (node (lf 16980517069) (lf 1125974681820758024) (lf 16980517069) (lf 16980517069)) (node (lf 3342675) (lf 1071965570347876372) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 10134610055) (lf 3342691) (lf 6567779563046216957974) (lf 10134610055)) (node (lf 855780697969049742) (lf 7822203200455068467230) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1495245659191222340) (lf 882794046778015752) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 16175194319) (lf 8560036922513145774088) (lf 16175194319) (lf 16175194319))) (node (node (lf 927837191354310790) (lf 9297843639466133225488) (lf 9002893903664964468772) (lf 927837191354310790)) (node (lf 1098981675319574692) (lf 8855401018067335692328) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 48933972369477) (lf 141303754113142) (lf 48933972369477) (lf 48933972369477)) (node (lf 9445854496202495295672) (lf 1107967981101432854) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 7969822190145161576584) (lf 6420169582758764707864) (lf 9002956961756329164850) (lf 7969822190145161576584)) (node (lf 16845856947) (lf 9371783754641110941742) (lf 16845856947) (lf 16845856947)) (node (lf 67626206978131) (lf 882796790993436705) (lf 67626206978131) (lf 67626206978131)) (node (lf 3178761) (lf 134149948997652) (lf 3178761) (lf 3178761))) (node (node (lf 161631833538599) (lf 9371846792941266337816) (lf 161631833538599) (lf 161631833538599)) (node (lf 2105521) (lf 9371900852629469298742) (lf 2105521) (lf 2105521)) (node (lf 106390194915959185433296928) (lf 1157559260223012968) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3375413) (lf 882787994900283412) (lf 3375413) (lf 3375413)))) (node (node (node (lf 110510650499207) (lf 3539313) (lf 7231925400095752077334) (lf 110510650499207)) (node (lf 11879702701) (lf 7379472340983537303592) (lf 11879702701) (lf 11879702701)) (node (lf 61029271330887) (lf 90169349013537) (lf 61029271330887) (lf 61029271330887)) (node (lf 68727597867061) (lf 8560181037701221892104) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7674638256168252833928) (lf 7895918111459421437968) (lf 9224416962136467374116) (lf 7674638256168252833928)) (node (lf 135802102669491) (lf 7600869300864496861228) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406084) (lf 141301337702420) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144052860663316666) (lf 1044926382411153446) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1279055281669775380) (lf 7600770210677578252312) (lf 8781695121958818873412) (lf 1279055281669775380)) (node (lf 12685058205) (lf 9298122879135705120814) (lf 12685058205) (lf 12685058205)) (node (lf 6241869909) (lf 882803394304573490) (lf 6241869909) (lf 6241869909)) (node (lf 3293463) (lf 945846091231412260) (lf 3293463) (lf 3293463))) (node (node (lf 89464347826477860678582280) (lf 7379409283991684235292) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1630279) (lf 8855419042361449857082) (lf 1630279) (lf 1630279)) (node (lf 2900074) (lf 891789701160681480) (lf 2900074) (lf 2900074)) (node (lf 3195205) (lf 1107975676205760532) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7379454313395251101828) (lf 3539321) (lf 9076689879462610255894) (lf 7379454313395251101828)) (node (lf 102816619602099) (lf 9371729708147047514152) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436465169) (lf 141301338177618) (lf 5436465169) (lf 5436465169)) (node (lf 69827109511255) (lf 82472902688790) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 47830836387863) (lf 7527046280379342618640) (lf 9224254833649393369126) (lf 47830836387863)) (node (lf 9076653869361651826838) (lf 7600977387255553949740) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415255) (lf 1157533965952270358) (lf 135804250415255) (lf 135804250415255)) (node (lf 69827243663423) (lf 1071964472849842244) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 12819095695) (lf 7895963151853741735960) (lf 9003056051943247773766) (lf 12819095695)) (node (lf 12819325103) (lf 7527172400960118521908) (lf 12819325103) (lf 12819325103)) (node (lf 16980353181) (lf 1044942872669356065) (lf 16980353181) (lf 16980353181)) (node (lf 3522847) (lf 1098976175143682098) (lf 3522847) (lf 3522847))) (node (node (lf 8560118009301034123400) (lf 7379508363183486566428) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729259986953) (lf 9372081006510169096264) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 1107963582786486280) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457357) (lf 1098976173398310932) (lf 3457357) (lf 3457357)))) (node (node (node (lf 918828891648401540) (lf 3441023) (lf 8781397866791225835556) (lf 918828891648401540)) (node (lf 33538661720085) (lf 7527172394363048755240) (lf 33538661720085) (lf 33538661720085)) (node (lf 16174948497) (lf 97867340562482) (lf 16174948497) (lf 16174948497)) (node (lf 1144050661371592886) (lf 107761535320084) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 6715326495144419672198) (lf 7527091316375616405520) (lf 9076897053841562697766) (lf 6715326495144419672198)) (node (lf 16711622839) (lf 9371756733043346669614) (lf 16711622839) (lf 16711622839)) (node (lf 5973385241) (lf 882795697723179044) (lf 5973385241) (lf 5973385241)) (node (lf 2105599) (lf 1099005861823414376) (lf 2105599) (lf 2105599))) (node (node (lf 160532187643941) (lf 7527082313574408159256) (lf 9224471030620763357266) (lf 160532187643941)) (node (lf 466977) (lf 9371909858729212428340) (lf 466977) (lf 466977)) (node (lf 14967038159) (lf 1157555959406379078) (lf 14967038159) (lf 14967038159)) (node (lf 3506473) (lf 1071972169565454418) (lf 3506473) (lf 3506473))) (node (node (lf 11879686285) (lf 7527028273677414498334) (lf 11879686285) (lf 11879686285)) (node (lf 128107668906121) (lf 9372081032898448162936) (lf 128107668906121) (lf 128107668906121)) (node (lf 16913400012) (lf 7231799291609604079624) (lf 16913400012) (lf 16913400012)) (node (lf 3391835) (lf 1044950569250865172) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p32908 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x83e37f8703175e2e5c2808705175a119c38084bf17621bd41cf838d0c7e0bc46cf868d0b8e170442b8d351b4e1c5441b862f041e0884587523f8bd21bfc38287010c0217fc95184bf0e062ebc5d8839b1b3e18fc5ac923f01964a82951c7030e0216e42da8653075e17a495244bf8dfe1c0c5d78705175a1c042dc85b50bae176c2ec8a79172e12fc30085ff0ca64a8c953c3af080112fe37f8705175a1c0c5d785d9172e176c53c85d70b7216d41cf839b097e077c8eac5d3081112fe95386ff0e062ebc3808bb10e0a2eb42ed8a790736180491f8b590c7e12fc2ec8b97008a4752945cd4d2516344a953c4bf0dfe1c145d68703175e17645cb85db14f2175c065826725431c14380839f073618040c181e1008a014400344bf8dfe1c145d68703175e17645cb8701254218042ff84bf08720ebc38086ff17621c0c5d78b9f0c7a31a225fc6ff0e0a2eb43818baf0bb629e41cd8395097e364e0c182a08e9b1c6c3a644bf8dfe1c0c5d7870117622d6431f8d930b6a16bc25f8d6b173e129466452a18dfe1c145d68703175e17645cb85db14f2175c38085b90b6a180495092a588024a8e3818701073e0e6c32a85d303060762950c7050e0217fc37f8bad0e062ebc2ec8b97253f0ebc329529d83060a5a94dcccb0d06330a94cc3a9252f16fc3de929590c22052949c7050e021802948c5b507420e6c08e801902414a3e2d783a1072a053a946c14f13d5475693986ff0b6a16bc1d0839b072a4a3400591d5001e0484664814f173e264406789eaa51b353437f839b072a344c14c8b59251709d46645289863e031c135528786224792942c7050e0217fa941c15b026d4a062dc85b500220024205527f8ed61c7e430871ea4fb47a40cf527b800616bc1d08395026e49e6033814ea4ef1c0437f853b0d7548663ba9219078d49d61cf838d004a007c10f52738192001a938c283030149be37f85850b7949b6123818303ad49ae37d84f70ac6167a931c47524c549a60948006901f167c40784b0a4cf167c3728879100d49960b8833906ba0e8a931c3af080549863e483c6a4bf143c261525d88de15e465585bd081a496e28783bc98a7313c62983a2995715342a783bc995332ac65483a2a4b31ec41c1525783ae171c0f0525583060782929c2a71fa1494638d8812a3bf068416b473ba3be1cea927c71510ad292653c835914914936438878a850b0d24142524b8346087a407c8090ff321c43fc47198e32203c2cf47e190221f82924c2e50cca0e0c37287af10f321ec43c524390ca1cea142c32305ca09541c1924305091e8643887a0a48f077c0148408a48b0a1c1c192438f4221c43d852418a2a1a72621c247067a060c620cc4318820e8a68dc247067a060c1044d199a32346c1d1523d82e648f42da83a2a47f060c19e8298823705cc08d4cad995a32bc1d1523d82e6047a900c5d10b9e00ae015800689a748043b644cf89a6133c2cf47a990f61ea291dc5c521751b9637b86e4a47321c43a852378fe248d642588668fc720cc43d87e2a46747a40cd52318e1248be40b85bea45b1dc439ec82f0e7948ae2dc83a1073e01c405d5211a4220f12914c8050f9d489e0cd87118eea122c38887f6a44b005c04c5223a37e1daa910c1f50c01482e382870324151e1e3888786a43f1c443e2521d8e221dd290dc7750792486638887d0a42f1c243e483c8a42b002c0c75213a3b2067a8e9c2a923a64712908c7cf100a1dca907c00d07714836006800697571c1438185dd0bbe2eaa905c5dd0bbe2fba904c4d5240f0f24902c48b24071f24900c8650fdd47be2618b9ea32f128c8f94dad8e221da25ced19703e52e6e008842b07792a9e1048600903746a43f6479990c21cca305c2530e061c041cd839523de122c24484cb093a194c900825d0f2a1e64384870d0eda206c64e860b0b86367c0ce81af154e06e4619800b05360642305c1950e0a1bfc1cd838d05b236b426a8d81089e2e6c32f8bad173a182c2df52018e061bfc15182a90cfe36b28f7c7030e021bfc2da85af0fde1fd4384870f0f921e6c12e825b05460aa413686551b5a173c2e1867f1b02367c26583c707a60f5c1ef8d6b23de30ca8ffc2a923fb13548f251fb8032001a8fcc63f0c7a47de12d91e3091147d640287f4a3e347c42df51f38b7e12248f8c81b0fe720bc3f951ef801a47b626183baa3d710342ff4b9b8e0a1c0c37f8baf175618345cd51e98b7e1db44328816a3cf10a42ff51e5891609748f1c7f5100a1e6a8f0c2a92391477e4328794a3bb0aa48dbc5bf236e09728edc011000d47663b687090f2a09728ebc0d1199147562da85af002613228e9c19f23a346443ca51cf84b247363ca91cb8e121db40ce51c9854e33ba8e3c4b90ca54716154825ca387206c2df51c18f2646fe4308760a37b46ec8db85bea37709dc12d51b98b7e096c8dbc81b236b20bc3cc51b3807e02f28d8c665169946be3818701052219528d6c023000d2a9e68981b71b3d296e38287030dfe2ab4553860f14b546ae151819ea35321843de51a78186469600f8006a347005c00351a18b7e0f248cfc817233b21943e4478590961e12385c70b233720642df51998e121db40cf51978b7e1e148cac84b1031464e3c1919190ca1db28c7c21319d146361098d9ca317363c1098d2aa313119c11d85dd0c59) (ReplayFast.packedGroup 6 0x46bc16b865302f603845f8848f09ce173c2744d358e0a1c0c38086ff1702195438086ff0e0a2ff43818bfb0c7e34d297bc6ff0e0a021c60880070e022ff43818bfb23ae2e0431f92f71a6b031c69a52f7810e304400391d7247d4bbe0708bf0a3af0e6c1ca80c7052d463e06e817a98234bb42dc85b5073e0e6c00780090022075c387d2c3250215ce2e2840288bf1324150845597d6475c5c040a18142334c38286ff18e6117c5a5918f08aa18a222fc39f071a172c11040a1814231ca051c0cb053502866698cdf25da02841058573010e1bfc381870517f64bb44d982f70a0a05ac01680090156044448a805b00ba1d1c0d783d30e2a066c395877301461c3c22f87cf078915ce1c6839f0442170497840a199a61bfc38292ed1696028497885c1231d028637f87030e0a2fec97689b305ee14140b5802d0156044448a874704620282043c6ff0e0a304497b801f004202240458b4b0c52021c8c78cd2810f1bfc3828c1125da26cc97b80871476022c5f3857301122d2c1ab8023002e008497885d7003e1c0c5fd82f70a0a05ac37a92ef0cba1a2c429871d0eae055a97bc6ff0e061c145fd85b907420e7c05e803f007a4b3c2f78c9698231bfc3828c11002e0e3400c801b003a4bb44d9839f043e2d2c63e8c7304264bbc2e48c9a98234bdc37f8705122a4bb44d992fb25fa2f6c0188c09000a007c0108da71822170c97752fda5ea4bda925c39f071a492a97dc39f073600a42e281dea5ef1bfc382891525da26cc0b58aa9005e08e497b92c325f6028638a872b01414bee11c802f0dfe1c0c3828bfb05ee14140b586f50b7216d43a3877b10ae044406d92f90812175c0df868b032a197497752f98046302297bc6ff0e0a2454554823925da26cc017800500021c0c5fd82f70a0a05ac3808bfd0dea16d42d383a107360e3400b8019003a006c032816314764bdc054872b0e2a1d1c42b811125de037c06e865d17e205ec34484e705ae18f431f8beb1702123412f813aa5ef1bfc38285b90b6a169c22f928517ce115c21585c108014bd62f49246a5e705ac08980a90e8e216439552f18b7216d41cf839b03be102496152ef8e0a1bfc2da85a707360e3427682df17e203840bd52eda5224b9c06092ec8f4f217c15c871b0f4d4bb69748006a5d721ec3d152e98b6a0e841cd800902414b9e1d0839b0b6a0472972c4d717e14b8e408874aa5a3349496283d7231b463469852c59a52084c6bf4d259ace084c6924d6b98660f646b54b3596562cd41e08b409ab300840034d4d8666051a386c63f0e19308e9628c231ab20f7c6b14d359a9a34d41cd838d19d60b5c95b52cf8e0a1bfc96785d925a14b3e38286ff259e2f6a92ac39f07364952958c5db25611c5e38b872ca5c321ec3ab52df82261d440a352dd8cda1e5496dc86510914b660e38190a5af478c12c52d5855605ea969c39b071a173c16c52c598460f9496252d18bbe2aa2967c5db150d4b364da866313614b2e38086ff0e062ffc3828bfd0b7216d42058bdf0bb200c461752c98e061c0437f8bff0cc62fd2963c39f07360e541c6801b004a48f2962c3d91af94b0e38287030bde1bfc5fd89b315522f6c2ef8035185d47266a791c91a6d4b061cf839b0b8e075a95fc66319dd475e31f91d6a57b0ff41dc52bb875a4ae6431817ea56f0a9c0bd52b58e361cc2959c01905ad4ac60178c2ea55f467c2df52ad803e02f23d0c2870f421d12923c5b90b6a0e7c1cd8045248d4aae154817aa5534a5c1d64815902a16fa952c4f70d194a8e06484c28ea31d444388744a54318ec15047098a0a1c22689c7050e06367c68981d50bdd4a3610492929847309c61183d7185d49de34683e910b61f5e41d87d6a47f1c0c3808654a43f003c00351ef807a001a6d3c39f073607640ef8d938016468a68cc7050e06060c2f74cf98e361e025d7c5b507420e6c08e9291175b030c0034ba98e061c043294b0f8182001a53cc3af099127ae8d487c6906b16d41d0839b024112fe11e846b015105ee37f8703175e1c1438085b50b5e17fc0bd84bf09fa14045cf8b97075e13023e1c23d08d618ba386c32d0d9512fe0bd87050e0217fc30086ff0b5e0e841ca870d097e27ac03c814e897f12fc37f8703175e1c145d6870117621bd42da83a10736152c19986cb0e1221bc1be82f505ee1c4c53c8991106a0484317805908ce2e5a386c6ff0e062ebc3808bb10b6a16bc31d863d23dd1c26199854b0d1a1b2c42a870790e221ba0bdc7050e0217fc30084bf0dfe1c0c5d78bad17621bd42d783a1072a05ec53c82f504761c1c384868d10aa215c389871510de20dc317859108d61b2c481833300e24a32384c6ff0e062ebc2da83a1073613dc27e85010a0a2ea45cf8b971322123c0909291009e001a383c7050e0217fc37f8703175e2ec42da85af0c7618f45cf84290991083e3e28dad030105ee38287010bfe106430081f5097e1c0c1cd8395035e083c3298655093a12e41368183052e032c135830d0e1a171c2e185c102f60e7c1cd8395071a33e468a8d0f24ee1c2468c417b82f61d843b387070e1e1dac3e183ad033a3492386cd0d1ac61c340bd48638ece1da640287c2841f1bfc91f87050e0218041cd8395041e364c5ac470d8ed2487c1d64709833a17c43b687710e121c34431884d0d6a19b428e84cb0935)) (q (ReplayFast.packedGroup 6 0x2d2c27384ed0462032432e800709321744196923d0b864bc2196c08701b605a437f87030e0a2fec37a85b50b5e0e841cd802d001a029c08e84c90e5626cc31d871505ee215c34442f18a3a04f438086ff0e0a2ff41788bc302721aac063832c85e3147404380db00d21c1437f87010b6a16bc1d0839f07360e54178863f023a12344d980cf17d6105421484c9235e2a9a31fc395071a0c82246c069187511561cd838d06630b5c2e882da865b1c0437f870517fa0ccc2a5870317f61bd41cd83950a4a1ff438e886d0d8e18ec31f829b17010bc628e87010dfe1aea07cc11d136503ce24684c081431c143808606810f1c0437f870517fa0ccc2a5870317f61bd41cd8395010e1c4c43780a10e1a1b2c9508b8081434a1438286ff0e022ff43818bfb0666021c389886f0a961bd4365863d17d618ec05085b50b5e29e2050c0870e2621bc38086ff0e0a2ff42a5870317f61bd407c80f3014103e603487050dfe1c0c5fd92cf066103ce0c1929281df1bfc382886f0e022ff4199854b0e062fec37a863d0d9502863868b80810f1bfc382816900d21c0c5fd86f50b7216d42d783a1073e1d1442a80871366141417b8111021e00b406780bf17d624540188bdb01de102c05084c881df0ebc94240a18c76175c34640878b6a0e841cd811d00d21bfc381870517f616e41d0839f010e245405f80f900a6015419840878dfe1c0c3828bfb010e2e0419680a105ea0bc455440a18dfe1c140438b8101e62fc437f87050dea21543818bfb09ee16d41d0839b072a0484077800b01420a8431d868c81df4a441cd86ff0e061c145fd84f70dea0e540038baf01de0a6c31d868885e30e841cd85b5024200b437f87050e5205a402c8bdb08d2029a079c6ff0e0a1ec43808bfd066605a43818bfb0dea03cc07a8a3b02f60bac1a983830dfe1c140438b8100d21c0c5fd85b507420e6c09082f1065a245402980f9066317bc631432d80d21c1437f8239046e2aa468d8af485e31c1437f805500b2245411c8aa8810f1d643a286ff0e0a05a43818bfb010e26cc178858b09ee2fc497380f301ea28ec0bd835302b10bc637f87050e062fec3a2808713660bc43808bfd0c7e215437a85b507420e6c344868d02424a4408e80a101de001a07cc05300aa4b3a077c6ff0e061c145fd80ef01da2fc4331817a8143013c02692ce810f0bc40b48505019a043a034c7010dfe1c145fe870317f64bb44d9816b0a0a0bdc1988b810142353405080690dfe1c1407c8a3b010e4bb44d9816b24d20cb40038bc310da04ac1a6871d17ee1d5c2b48154865b1c0437f870517fa1c0c5fd8331170218fc1968069010e1bd49348007178604ac5fb85430d561b1a050c7010dfe1c14381833100d2021c97689b30142001c064865508a9028638286ff25da26cc07c8a3b01be2fc406d80690142021c2da85a70ba21ecc274433180d2021c1988d15235e475c0034d15866201a437f870501f228ec04392ed1366345400380c304c2463c6754d15866201a437f8705010e1c045fe870317f616d42d7863d17d6130c3d9c0cb000d1d1e94d8cc8866302842e380a1066216e43a385b50f6647523bec83b0ef91ece1988069010e4bb41cd839500b602ac14b833100d2063c91592848f1705ac96f474780d2021c976806125850cc637f870501420e6c1ca82970536171c0e381830c762bd43a383310f151e8e3818701238d1e2e37f870501f228ec97689b302f6037405080870e062fec38085b50b4e174c2e88653097213945f88105257d0cc638086ff0e0a2ff4198806901f228ec05080870e062fec97689b305ee14140b586f507360e340d08b4b06ae08b41c187b30e2a215c344865d161e0b6a3a3c6ff0e0a02842dc85b508162f6c2e98c228e1f0e0c3d8845f8e261e2c0fc434b870604443d9832790b21d1a034c6ff0e0a4bb44d9839b072a003c0088327247e0a5c37f87030e0a2fec97689b3001e0044193863b05ee141437a839f00120e6c38781e10bae1a3442b87150f66214c38e87a3247e03e451d80a1032a094c034817b01ba0d4c15a43278e021bfc3828bfd0e062fec2da85af07360e5422f40f9810e1bfc38280f9018e001c008800f25da26cc3808bfd0e062fec2da85af07360e5422f80f9235e0e7c1cd80090e1e4b040f0406981421bfc381870517f64bb44d982f702d61c045fe86f504be06845e18b4b064e0d2c1c18231045a24540348af48e1f004400492ed0b7216d438740f9810e1c1437f870117fa1c0c5fd839b072a0e3407c8d1505b603dc003800f052e2e0431f923f251534562e880a0982335ac6c040f98142174407c44558e021bfc3828bfd0e062fec2da85af07360e5414d84c308a903e60bd80a1010e1bfc381870517f603e40038c110cc62fc469a8d149a9b27d42a580cd1a9a1d440874d3582b634d463752ef8f660e0a69ac7050dfe021c07c8007072a0e6c007829717024bb44d98701019a27d403980750c0d34562da85a71997174c27640f98dfe1c0c3828bfb0b6a169c665866317e203e406484e899971bfc38292ed136616d42d380c1019233bc27492ee9823353c38286ff07360e5400782971a2a332c13a8b808143021c6088b0f1822021c37f870525da26cc1cd83950142001c97b8d3525fa4bfe063829aa5fb1c1438187010dfe16d42d3839b071a) (ReplayFast.packedGroup 6 0x7438086ff0e062ffc03485b90b6a169c20080450f462abc27385db0e11106e37f8701252226dc3818bff00d20e842dc85b5073e106c5ef924708122abc01192b1017a245a0a1c7010dfe1c0c5ff8069074216e41cf8143252226dc267841b0d0e2f7c05f9247122e4ac455744cf8e021bfc3818bff028627dc034801d002e133c38dcbdf0bb2325a267c5b90b6a133c20046878dfe1c040a19291136e00041d085b90b6a0e7c1be841b17be10243438023017a01f220dc6ff0e024a444db837d074a1c0c5ff82f70c7601a437a83a10b720e7c2ec871d198600c40858917255a339a1bec7010dfe0e842dc85b5073e102c9658bdf122e308c01180bc82871bfc380871b17061c0c5ff8069074216e42da839f07360df40a18121081626dc5ef85d91986106c617803502162abc67381e1018a061c003414386fa1bfc380871b170627dc3818bff00d216e42da85af005a1d4c17b850510de17642ed8bdf155e100402880570286245c11e846b25e6033c5f684c1000e0e6c1ca80cb253a01ea437c37d0836318c42ac00924e51d7e00480068ea700b41be87010dfe27dc0b4863b0e062ffc03486f5074216e42da839b136e04743a9840100aa016448b8aaf047a11ac2ed82f50152106c39784e110222fd442e92a48ea70e841cd85b50dfe1c044db811d06fa18ec3818bff00d21bd45ef84670bb2140420d80c50ea62abc11d82f50d1a215c42c88370c5d1d4e37f8701136e1c36026800688371c0437f85b50b5e13043868bec86fb1bfc380871b170627dc0b4863b0e062ffc03486f5074a106c5ef84670bb214043a9802d0e3a0fa41be82f505ee1f5455789b710b2014c39580a9122d1d4e03487010dfe1c0c5ff85d9074216e42da839f0736048461789b7006a00c4557891703c2495405f81870856020a20dc3a50dfe1c0438d8b8313ee18ec3818bff00d21bd41d085b90b6a0e6c2678121081226dc0a182f70a0a00443438be30106118c2a49255155e176c346885510e21f7420d46878e061c0494f44cf8e021bfc3818bff099e136e17a82f7155e01644db44cf87e200b43d1863b0e021bfc3818bff00d21bd42da85a70d0e26dc28284cf0bb62abc02b8917047a11ac3af86890cba13945fa84db17c60ebc5f680cf197e1d4c65d44db82d2152405487310e5a1eec41d88130e92167c26d81108ebf01a4235823d02d21d7a267c7010dfe1c0c5ff8687136e14141f8802d0f4605a431d80690dea16d42d38cc31b1a1a34067885710ba2fb442c8811075e202c3a58be30222118c2a480db099e1ec62738bf48d0f0fc401687a302d218ec38086ff0e062ffc03486f500aa016448b8aaf047a11ac2ed8d8d1afa1d4c343875f90ae216439580a88ea71c0437f85b50b4e197426a84e517e91c7623385d90a0249da38dc26d247d1c4e16d854a8e1b330c6b184a51b191c266be8d8d19ce135c5fa463f8cfe06222a5c189176113de38086ff0e062ffc2da85a707360e3427482db17ea05ec33180e319dd0cce00683f10771050e0a1929283131c0437f92c90c7e2fd20a1c63b0e061c0437f86f50b6a16bc2d383a1073e0e6c1ca8209029e062400380c10192050c08e8709125e26d44db854b06661b2c437871310aa1c6c0bd85cf05d613a44d8870d09ee1a2238dc395073e08240c4800701821c720a1c395073e08240c48007018246bc0a18395073e08248d78cd70b9e47842e98cd28e130e541cf8209235e062400380c101921c6c2d783a1029e18ec03487030e021bfc37a85b50b4e1d4c0bd85cf01c213a45fa8bf313e61c2406685db16fe346c5524753872a0e7c104871da35e115238dcca50ba632c496992b7195d1c2617b87088e2b0fc4030470d8e061bfc9664189831248fa31fc0e119dd123602580be865b0e7c94642f1889e105a142c71b0ebd03e603487030dfe2f142ed8a7c81df01a437f86f5121e27c44cf8bb316ce05b411e80cd0509021e6988da105523522034c7050dfe16bc1d0839500d2021c0a789f4810f021c06d87010dfe1c145fe83330a961c0c5fd85b507420e6c077802d05e22fac07c84fd02d20bdc06792de85e303bc38286ff05e22fdc29c80870b6a16bc19684c101b61c1437f85b50b4e0e841cd838d001a001c00b801d02c6139c51d8bf101be03e2196c0db0e0a1bfc2da83a10736031c098811d14760cb44d940ef8e0a1bfc1788bf7010e036c1cf839b072a0e3491e89b301de031c0988a3b065b03740a1c45502f503be38286ff01de0cb45f540ef8dfe1c0c3828bfb073e0e341ca839b010e036c91e89b305ee14142dc83a100d202fc48a870117fa0ccc2a581690dea16d431e80cf01de050c38987530e8a215438a81130d1a1fec01885d709622f6c1d2840a865b1bfc382839f071a0e541cd808701b648f44d985b9074201a405f891505e22fdc29c832d000e123431f802f25ea2aa231fc5b525f2162e9319284891b1bfc382839f071a0e541cd80db247a26cc2dc83a100d202fc48a85b50b4e2f6c961803125f630ac27392e5184d0cb637f8705073e0e341ca839b010e036c91e89b30b720e8403480bf122a0bc45fb8539065a2f6c0188c04865b16d42d783b109810bc604380db0dfe1c142da85a707420e7c1cd8395071a1474178858b0b1a15942b4856317ce28ec5f88163011e0254049844f122a))) (q (q (ReplayFast.packedGroup 6 0x1bfc267800700ea01cc17a8af6899f1c0437f84cf17be16e41cf83a1030602f448b80290006022438086ff074216d42d785a7073604844db8b0f019204ac01884c309ce2fe46158bed09062fd2267c029030616d42dc84030022068c20486ff0e020e7c1d080bd122e0e6c0908c0d136e00bc2f48aae8347022438086ff074216d42d7839b072a04844db80070192031c92f829b17da03445c1418380521c0437f870317fe01a41d085b50b4e0e3401681a30bb2176c5ef8aaf079a016402b8051136e245c0b582f70a0a11ac054872d10761d2408880db02c628f406f8bf524e6139a042c0890e021bfc1cd839513ee033c0668bed17060ebc15081830109073e04487010dfe1c0c5ff85d10e8d068e38086ff0e062ffc0e784db039e0f3464b83fd03461bfc380802d09ee20fc3dd8781107220ec42d870317fe1bd42678aaf00b207544db850503521a3227bc0690dea18ba267c1bf032a050a17ac7010e0a07d430341a3805a022438086ff0e062ffc03483a10b7216d42d7839f0b2e16442358463122e2f8c05d805700aa01c40378aaf136e2bdc4fb82f5065e1e2c06781a2897f330c150828317050f3603487010dfe08ec11e8aaf00ae245a0e7c1cf192d0cb604487010dfe16d42d783a5095a068a0e7c7030e0a17bc0e781438b8216e42d3839f071a050a0d4c0890e021bfc3818bff0b6a16bc1cd8395054213245c1864117d9062629c84e480531c0437f870317fe01a40148bdf0bb2062464b41a389922fb20c4c7010dfe169c1c683a1031200640b18a3d02ce006c00e802d00d21c0c5ff802917be176423387050dea16e41cf84bf0bde245c020823d136e068c31686090287115c113814283471c0437f870317fe0bdc28080690bb2119c37a85b50b4e20e441e883b1022216c3a487d90d1604441f3865d09ba133a0c4c7010dfe00a45ef83a10b7216d41cf839b017a245c0c48027023e26dc0188c08831301a438086ff0e062ffc0148bdf0bb2325c2dc839f00521c1438185a7071a17bc2e084570286068c11341438e021bfc5f48069169e18440d440298b7216d401483cd0a96050c2e08408828700a42a58609079a01a437f87010286245c235823d02da1c0c5ff86f5074216d42d3838d005a0064022804302c62abc4db8a3d0bb60bd4282862d107220ec42d87490d16044432e84f680531bfc3808be90052062493a81a98dfe1c143148c9a83131c0437f8be9031200a40a189170e0a0e842da839b023e26dc6048c9b005e18a49258aae831300a4034845d0dfe1c040a18917047a05b43818bff0dea00b40228aaf0bb618b4053883d02ab20443974143874216e41cf91b28053001400087010dfe01a42da85a7073e0e343048611169e089c96381a9004a006c01489b7176248040aa40898e021bfc3818bff00d21bd431d81430bae062494889b702d60bdc282868d10ae21643958837011212fc48b823d08d618b40548609006200bc5ef8aaf0a962fa4925832c8a9716e42d383cd08ad12fe3828703074216e41cf80bd007e00f42f740898e021bfc3818bff0c76062494889b705ee050c2eb86f50a0a1a3442b8859106e1cac0b580690816245c044808b169e2fa4119845d0c2218b2205c23d08d60292196c611169d06260a185d70c761c0437f870317fe1bd41d085b50b5e169c1cd8395071a062401685c7065a0fcc25f814f13ee05a420589b705ee1414346885d10221d2c08880db0b8613b416f854a88171c042d783a10286062419683fd08161c0c2da839b0ae512fe0a18189065a0ff420587010dfe1c0c1d085b50b5e0e6c25f89b70ae7047432984c1018a001a25fc189005a050c2eb863b0e021bfc3818bff00d21bd40b582f70a0a1a3442b88590e5615cc25f89168ae71c0437f870317fe141417b8189005a05ac31d81430bae1bd4346885d10221d2c08880db065a0fcc1d085b50b4e0e340558163147a170c27bc0df099f13b45fa432d8816050c0c485c70bae18ec38086ff0e062ffc03487050dea16e42d3839f07360e541c68bdf0bde119c28081d50b8a170432a8297065a2ebc4db805d05ee02ac3468457044e215c5f48b4f10b2184411988370c590cb61ca814303121c1438185ef03aa0cb2205c1890286175c31d87010dfe1c0c5ff80690e0a1bd42678bdf0bde14040268049136e245c17b840a899f1c0437f81430bae18ec3818bff00d21bd4027804b136e245c17b850508171a3442b8859106e1f0a0c4c1430b7216d420585730312102c58783b1175106260a185c508161c0437f83a1073616d409089b7028616e42d3838d08061e8c27385c303122ec42e382de88371c0437f839b071a1c4a205c7010e060e6c0a187050bde171c32a926d25250556276818882871c0437f870317fe01a41d085b50b5e0e6c1ca8143029e106c0aa8121136e102c5ef85d9198630bc018810b122e339c0338b0e88171c0437f83a10b6a055420d83950b5e050c0a785b90816102494087a3000e048c06080c7147a173c27b415588360e542d783a10286053c31d87010dfe1c0c5ff80690dea16d42d3839b005a002400392690192048c09580c1018e2f1c51e8bf9023a13dc1a681670ad226dc32e82f70a0a1a243298853098221ec1d287570e3a05545ef80df07e21ec220dc7010dfe1c0c5ff80690836005c38d841b0032) (ReplayFast.packedGroup 6 0x11fc12880bc879b10142d9840686f3055c3ab887b0e4e1d3c052837902890df637e862c865b11f405d42f78ca2155c36b42f582e2053a14cc0cb093508f69708742839f003495e41a981ea0bf404241438a1215fc23785bc81470e9c230841e8143007c04b408989f2037c08740858a1a0472028c019175900a604280a300521c0437f806900a200b400b80ab000e245c050816d047a11ac05389f70e4e49a4091812b10f62f1c51e8bf90eae0d342b4815680a31c0437f80890b6a01442d784c917da028c01483a10b720e6c09089b7028627dc05080cf000e32dc6068023080632ec1ec8bde828702241cd83950dfe1c042da80510b5e13245f6870317fe06a43208b8305360e8409089b70532028c01485b9018e001c011837d08062f7c68c814315ee245c03782f483531bfc38083a1073616d409089b70112028c0148c331992042c67581a3803e2c3a051c0510012003c14c408580a2022404280a3001606a463440a38052021400b87010dfe001c94789f70143014404487010dfe16d42d7839b072a13245f680a101a6033c5c189b7175e0a6a050c7010dfe02242da80510b5e13245f6870317fe0e6c1ca8cc9196e19042518b83014632fa042c5b9073e0e8405f8029071a0214011844f0136172c2e98220810b01a437f87010b720e7c1d080bf122e11ac11e816d00a21c0c5ff86f50b6a0e342018bdf0bb2308c3e185c70b8220f41108811169e1cbc69292c507b2029a028c05101121c0437f870317fe0e842dc85b50b5e0e7c1cd8395001a0044009814f017e0a8409089f7122e2e0c4db80cd19923034320803117da0ec45ef4051810a001c1cd8029003e0084028838d0142060e2e182de815348640ce40a18dfe1c041d0839b0052007c2da8017023e26dc02885c50e062ec431f85b50b4e170c27640858152014404487010dfe1c0c5ff83a10b6a0e6c1ca808519920ff409089b701422fb4320818281530014028808507fa068a050c0890b6a16bc26180cb091e03142e1841a810b014404487010dfe0e842da85af07360eec26185c30196123c062841b023a26da028c0890e021bfc3818bff00d216e42da839b072a02140508bed09fa02a42ec85db17be2abc204804500ae014402c802d079a001c48b89b702da11ac05382f70e5a20ec3a4811301a2060e97f8b828153330c37f870101422fb43818bff0112367c3208b83010a00a42dc85b507360e5425380a90536363400983bb0196001c00b8408814300a438086ff0142060c0548cc30026001c00b801f252230bc673810b136d060e66180891b3e1c0437f85b50b5e0e6c1ca84c30196073a050c08501121c0437f870317fe01a42dc85b50b5e17642ed8bdf155e10241d783b1008a015c01683cd17c6001c48b846302da029c39887bb1026130c247849117ea2fe42a0926a810b00a40118085000e02140c180a1011216d42d780cb23d9021600680130109060e03487010dfe1c0c5ff80a117be17640148023011216d42d7818300260eec9518006814300a401183f10e021bfc1cf839b01422abc2e981de839f0a6c6a4827917050286042801301121c0437f870317fe01a41d085b90b5e0e7c1cd8395035e06440c78835136e4ac448b80bf00e2476c1de80a324bd021638086ff0e062ffc034839f0736078455785db015100a601480850142073c1f983ef0533022438086ff074216d42d7839b072a0a8409081a909922e0c4db82991991073e0508029010a022438086ff0e062ffc03485b50b5e0e7c1cd8395054202a45c185db155e07840ec83f100b2073c26489b7053303445f641838112367c68687010dfe0e6c1ca82991a9209dc5c140a180521c0437f870317fe01a45ef85d9014202a60448d9f1a1a1c0437f839b072a12fa050c5c5010900a60bb80850052022438086ff0e062ffc03483a10b7216d42d7839f07360e540508917017a02ec00580a917be1764689832d0b8a060a196c3bb0772130c03880070146064a054c0890e021bfc3818bff00d20fc41f9805703062abc2ed8d9e81430284016806908d608f40b68085077e1c0437f870317fe02a439887bb0fb60cb45ef85d90a020f9a196c08501120fc41f98c9d03071c0437f870317fe022426d832d1ac61a0c2e78d6e8143021401480890e021bfc3818bff0b6a16bc1cd83950142003c0a18bdf0306332427b83ef099232dc5f684a30c8232fc5c187b3053513de04487010dfe1c0c5ff84db8b9e1d1a0c1c7010dfe050c5ef80290345050e37f870107420e6c2da8121136e02243818bff00d200c42828c33065a3032050c6ff0e020e841cd85b5024226dc0bb80890b5e0e540a78c3b13ee033c0668bed170613241d287010dfe1c0c5ff806907360e346028505005e2f7c55783af18860282042c7010dfe0e842da85af07360e540c180850242053c4db89f71876033c5f6858b0dfe1c043818bff00d22f7c2ec8c970b8e050a267c42b00f9021638086ff099e27dc2dc839f0742060c05e89170e062ffc03485b5073604844db84db09ee0e942828bdf0a9600bc557808518dd152e0c18c088a0b1414235823d02da176401880a907d21cc43dd87da89ef1bfc38083a1073616d409089b7011216e42d7840309922f7c5f68031019e303226dc0890e021bfc2dc85b50022003c20181a918222f7a267c0290e02)) (q (ReplayFast.packedGroup 6 0x1d1c010871309ca18b2106c5d107360e346508dab1aa208340d587db05b508366c385d11b5e1c4c6cc84d50b6a169c27280210b8e3694106841b034a182c316885b08a918b6060815b020d182e38186ff00d22fcc2ed8aa4841b36bc105820d0c1e1d4c22acdaf1b0e1c142da85a709da33cc26e82ab17450836382870102f60aac67985ff0182056c397840d027501961ca838d0642011438286ff0b72169c1cf82210f6218fc03284550fb631f422b8c8104260c4458f8b190c1a2c42032c045072a0e34190839f04421ec431f80650b86083438287030e021bfc2dc85b50b4e19fc3058029163e2c7458d8b190d4a176c3068b1714962c4429c845709ce03046d340298e0a1c04014862f0d4e2d245a1860d23d62cca305c6ff0e06019433f8045072a0e34190839f04421ec431f85c3041a1c1438085b50b4e084c63e8d1d0622197c3078bc10d4a2efc29c87db09cd083638187010dfe3524698918d06222c7c58e8b1b0d4a2c5c29c8d8d23f2182a032c045072a0e34190839f044218fc3d8839b0baa0b642eb806509fa353c188862d041913f62da85a70db6106c0c484fc80cb0e341cd82d9073e0114110839506421cb410986db18fa3474942817b06220aac0328cd3081a214e060815b027518fe3d883a10b5e0e546508d3b0f16361c6a888530b86215c31f85c31b4a1c1438186ff0cfe132c42d8b0b054e1f6c679485b8e0a1c0430683c90f8e17fc2148861083235d43de84f690af3694317c7050e061c0437f85b90b6a01a45a685d90c5e2caa429c5b50b4e0e6c1c682d91b5e106c27287138a721c4a3d8cc9b0f6236aa31fc455018218fa3d8c5f50fb61ec23a3cda90b6a169c27687468fc72cf452a85db167518be31785fe8cbf175c38186ff0b7216d40348bc5250a17645d9862f88521002246c4db0e0a1bfc5da860f176d01ae00383d100d61232316c7050e021bfc58f8b1d0d4a47ac58b4065871a0e6c16c86ff041a1cb40328d330db6136c5db420d8e0a1c0c37f8b11163e2c6c58c8b010cc218346d44065871a0e6c16c87050dea1cb4109820d1a960aa40bd8b8b170e1b7422e862d0fc6110a022c5cd0b9617242e087050dfe01942298629082e082c28e8045018e14e4317830d0266197c69d8d371a5234ac2fa883989aa1d5e8f8848a8d134ba402380be8cbf16d42d384e50b2e105c28e86890eae361c6c285f510720a8c159865f19bd1d5e20b851d0eae17d441c82a30cbe1c1438188530566338426a87110336482c5e985db17a9214e6778d9509ae1c44245819b0fde482c424c86524c120e63828701033e1db43c1c8650f0648840f948358e0a1c0c42b8bab1726176c5ca47579b5e366426a8711033e0a8c159865f19e51a262da85a709ca36846be8d8d09aa1c440cf82a30566339c32fc01f020d021e40287f50915011622984170a3a17342e585c90b820e541c683210a72021c3ab804519a634ec69b8d291a3a0aac41a40458b8217342e485cb0a3a021c1c6839b05b2197c02286891b0e0c446a146898b8217342e485cb0a3a021c38286ff0c52082c34488358b92172c2da85a709ca17341c6839b05b21c040bd804506221a9c6a78d4709aa2e9a344cdaf1aa2366415484d50e22067a043cda51b4235f40438d491b1a0c448fe40458b9a17043828703073e0e6c5c58b8d0bb617645368b851b4e077c022813100ae026232fd1c905520acc66b40658b9a172c2e485c107360e346508c9718fa323c03285f50876197c06388350b96323c2e48c9f0b9a31f42e08c970e061c04133826b061a20e440f884910a61f0c42b866115561a9434448578e0a1c0c53a8a770bb229ba429c5cb0b8216e42da84010812003402848498b9a17041cf839b03b2077c0c380509073323c64f87050e0616d42d38c7309da0acc26e8ba51746176c2ec80a88cbf31f464f8ca10e0a1c0c1cd8395071a0c8464082d905520c445c58b8d02f6176c2ec865f015120d615182df103e20a68f4819c903f06dc0dc8c791812002c0284757803e1d5a40bc007074216d41cd80ff008e04823edc01f0ea7056c3a980a08f871c0c37f92cf15591ece1d085b5073606dc0dc8d0f1862005c005811d00c11ec66998ce91a960c443d1c2a7236d1e2e6d582131a751e0636d861a8eaf056c04c8753818216bc1ca8007026a019c17a441b8e061bfc20d474b8e022a8c9058bd68e8f35fc6748d4b09ba0c441558b888e6336746738d490db64b5220dc41b0e62198432f8b088e631bfc381841b02f6198c5a0472f803e056c04f472d9b52084c69b471da436067a38dc09f026618ba389c5b50b4e032424d813b02b613b2317c3a10b5e0e6c1ca838d04d60b7c00f815b000e18bc04c4709903e16fa344c5bf102e2064432884b0f921db443383c9033a1a1e33286b48cd3002c003463f803e056c05080070c5f49e409a45978b7216d420084090b17005c906457389aa351a014c6ad0d5600a22a5c0fd09d9141600883b889fb1bfc0148b450d562c7a27bc3d70751136e309861100d112fe2df919f0789019638286ff073e0e3431485cd043d018e032800100c512460b480cf05e6044a247c34305e908ee37e823b0bba18ba235c5b70b560cfc0a74463849202ea20fc57b0de5106e58691b11679101e3b688291092066430b85db0cd110168c981f287e7) (ReplayFast.packedGroup 6 0x106e0068408880f009408340698be21b6c03443cfa33a1e521d9c4dd07910e8600d920c873f1a0c335439b8a72105a1cac3c90cd61f341c6c82f109908464178868834b00348fd4189837229320bdc5bf252a1d820a7c3c90c32047e07787ca81f348440cf40ef909620aa043d1910f7d01ae36d86b480d31ad4385886680cb007c31640458be21b6c425882b0c3500a637f8701005214f435d4029808a16d42d38029018e01ac2e385d30ba2019415181ab0596069c2768189010e165c07785f501f201a41c683950d4a1b6c1cd874a80d3169c2da84ed0dfe35f46d08ce70db613740348b410cda18444279229079103e62d385b509da35fc6ce8da91b1e0e5426a811e81df169c2da84ed0e0a36ac6c38da51b5e33cc1ca84dd10b62a7c9058bd2810f169c2da84ed1942326c64b8c9f191e31cc36d84dd0c15019603585d10ba6171c01480c7008a09ac18680870042165c0038065034a03bc0c4862d01f217d40bd814f0a3a08441c6c38d072a1b6c1cdcd9519de135c6c243958e061bfc03492cf0f8617745ee438d8e0a182c36d8d851b2a122c3f788650f920f241e3860d24162a7a108cd7d1b42339c6c686db09ba08320a7c3a10b5e0e5420b8415012a04dc03a814e841b1ad491b848a82f71c0c6bf8d9d1b52363c41a84d50c161984550920b17a903e62e885d30b8e1c143818dab1b0e36946d788351b321354305885b0cc22fba077c3a10b6a16bc2d3839509ca13b429c815b01fe04dc974814e80cb031c010800704ce17442e987030e0216d42d785a7073e0e6c1ca8065035a13b40c3818924ae003426086530541021e03585d10ba6011437f85b90b6a169c1cf838d1942326c1128c9f08ae323c36d84170a72324c27284d50836136c5f2406b805201141cf838d044201ac2e285cf01de328464d8c9718fa327c2fa808704261b6c1519231080d03be2e780c7089e008c38d8416810f173c2e287030dfe326c64b8c7d193e084c36d841b00d22d341e785d9165501ae1cf838d008a088401480c700d6170c0438da70b2e03bc15182cf0cfa062410880f90bea05ec10683b324fa34a21d9c3b30e0a1bfc246845508760f0459a860d164d123666984d71a5511560cf87730eea20143d687cf10620f1430c85d90bba296a1d9c7050e061f8a106c5f50e0a1c0437f8d7d19ce363426b8b4116762cfc30686a7041905ee2e18d7f1b3a05ec6c740f99b0e33cc07c84d71b3108462e185971b4e4634962878b231617d40bd821309b6334c26b83c90c161d2c3e486a510ca1fbc245417b8b86165c6d38ce909ae182c08fc74b0d4a1d5a077c0c70b86165c6d3839f071a088438287030dfe16d42d3867f04d6099c03284cb061a139c29c8417082a126421d80f90bea047c0bd820d042203bc5a342118bb61774594420d8e0a1c046be83c90f061f220bdc7010dfe297c52e86a514ad047e24e843b04da031c1cf839b072a0e348c692c5023e084c1e487c710c21ccc3de817b000e024c09b813d01b232b20bdc419076605ec692411fa58a10ec06385971b4e0e842da839b1a6633a43d983c90f8e21843de820d000e005c08f8c3107be33140858956841b10641d98d6702f74b441d440f98e0a1c0c6d5878b1b0e369442b885b168e2964077c5df164d021e2dc85a7193631f422b8c8f0426105c28e8539192603bc15182cf033e31cc3b984d7010d03be64985c3192e1c0c37f85b50b4e19fc26584e70e22207c0cd406b873e0e3402282210052031c1d085b90b6a169c1cd806b05be03bc0ad801f0142001c07c84e50d12040207cc53924f503be37f85b90b6a169c6508c9b18fa327c22b8c8f04261b6c20b85391926139426a8b4080d70e7c1c68045044200a406387050e021bfc2da85a704d601ac077806509da03e40bd841b1b0a33bc0c48d9509ae2d0459d8b3f0c1a1a9490341898a72126a0bdc5f50e5a4b1426d821319a613748d040f98b4e16d427687050e021bd46008d7f1a6636a4674841b09ba0acc108817b17462e9c36e86a5174214e40998d8f145e122c0ab87ef0eba219440887c90eda20f41e3918903390196063806481df16e42da85a7193631f464f84570426106c0c4841680d7031c2da85a719421e2c6d7841b09da01960ad801f102e0282014c045074216e42da85a7073e0e6c1c680290ba6173c11082d900ca03bc2278023082e104c397809f013614e409884e900d503be1c6839b05b2326c63e8c9f19021b6c95540658b9e174c2da85a719421e2c6d7844f0836105c397853909d100a61ca838d0642011437f839b00ca1744106802903560b6c3ed8c9b193e320424686db06222c7a014c045072a0e341908065041a17442e385b50b4e115407784fd00421c4c272862d0c5e00a40d2863f0db603e430583110ae6350a31fc5b50b4e139438287031b0a353c6ca8cef0622135c5de8a7b0bb62eea014c5b50b4e139420d80291b0a365467784d7162913f61cf838d044a13f464f40ef808a0e541c6832100ca083422a85d10e0a16d42d3820b091a008438981ad09ca18b407786db0c1e36146a78d9519de0c4426b8bba81df171c3828701074216e42da85af073e0e6c1ca817b0bfe180421484310802082468d8177038e047417a80bf184603ba317c7311b4112362dc85a708ae3204188848c88ab17442da85a71936)))) (q (q (q (ReplayFast.packedGroup 6 0x11de23b863897d703ac1e48be98e5a1f425f3c019161d2f962838be38afe0e8a5a4c5f516912f7e8c8919d078e198c0ce4bdd8a1619825edc0c509c6125a5ebc0f102392f56214841297a7146408e475180120bd2082c751021d040e081800502092f1e29b84148a0b10e42824bc58a9e155424c4bc3810601f412480bc949718c430140298052292a3eec0290fb9050e0148142978300a492e45bd805249921d1c0290b790a7e01483a2853b0a7c1c7829c976313541e1486b8d662ec44354bbf8a3a10ec20b4bbd88322eee21d8412900b20140f948458ed221125dbc64909122ed68fa884497671edc2444bb18f0e07ca5d7c73104b52eb695c83aa975710ac0e74ba9835e06425d3c57506b616d25d2c27917152e8e38b8754974306e40cd4b9589ba0acc0544b9387a60f125c6c2cb01fd15ce0048572845308a42744b1589460eaa333cb150ccd2e2e8e191b504b12e263b483aa85c30b841d54b8789b21d5a5c2c01724e52e0e00d8006970314e420a4b4fa3520eb25a6c42b08252d2e01892f296930c448db47ab85561eaa5a3c01b0016071c0304b3f80162cfa333c6db0ccd2d1636e881496870aa438e4b41836e066a59fc1c7031d2cf6141817e96770a8c59ac26d04cd26d60d789b496671f9c1e44b2989aa122a593c3d7097d2c7e3418666963b113c5844b1ba52e0eaa58cc21303352c5e109819e962b0e348e14b11a3961d8a586d22f0dde1792585c7230fa12c26218841296030f5c4204af793d60f12420c3c510821f1a57ac3d725312abe37e8728955b0bfc3304aab80260ee2554cc85191216f2553c53b1547032424c4aa1813e026454fc243017d29f60058192879f0f3c12c4a7b99ce33941d14a7982be086c04f4a778a1a048253ac2a9033929b6159819c94bb14ec064849a900b07d44024a5b88760f2252cc391072e0a6a52bc2ab04b9292e19e823f074528f674184ad1ded28ee62f8c5b074528be34185e493ef0aa40cc49f5855209624f9c18f035e066a4f8c4a31f9d26de289811c936b09b40c849b3855220f60ce81af1079245e1c68770907b20f40c8491581fe1434272487b9eae0f646e8487185460672415c4d9105521be26a83c690d30a441334867894a3f1a432c2930321218e26583c890c3032c135441f8d821af41b3841e90b70ea4170c86302f90b76170838705b92166362864490af0aac8db484d837206723ebc3e90fae1a9a421c843093120868df8820909712e424b884380060ef2420d1a9075120f6136825890770f4c1da4835894e121a417c2ab102520ae15980ea904700341f883ba904306d40be481f8566067a40ec73307051b661c686d88f031e044274819a55e0f1a40bc51d0915204e13b825890230f4c24e83ba901b06d4919480b8cd6177c0ce480987ae0f1a403c3df078d20160d7818e9003071c0c547ff8d06191a3fec7810b7d1fee96d91f50f211fd61dc83bd07a612743f4c3c70fcf480c24347dd862e1f723f1c293038a06423efc25901a2121a3eec31d07451f6e2af834705e91f661b281628fab09b432b47cf87b20f1a3e4c4d509b2408a3e1c4a3094e3eca3ded09f094a3ef23ddccfd0b691ee60dd817c8f6f47d43b347b184ea1ec23dad2d7090d1ece25287748f6309643d7d1c103011eb6165826a8f5748bc96d866a8f3b128c2434791861a1b623c6c01307791e2e34184a70c8d1d8601387608f070c7c06382688f0347d4243477b8026064a3bac4870edb206c1d6473b84b21cec0744761801e2c3a3aec0c304d51d4e0138b0e8db319b424586d90a3a1b0a3a5c25503010de60b483788e8f0d54924449189fe124238ac00d0e2902260b5808881471514051474185f6477a346c6fb0d191a2e37d868a828b05a40a2413f82d204fa0a0c1690281051e0b481468dc31bdc37046e38dee1b8a052c16d0149044e0b58112821f05ac087411182d60442363c6f90d8d1b2e37c86ca8d931be4364473f8f761eaa39cc81110011cde40887e88e6b20443ec473390221d72398c7ad0f391cb63d687408e4b1eb439c47238f5a1c92390c8050e7d1c6e40287368e272014391471190761f9a385c83b0fbd1c1641d878c8e0721643fd470190b21f5237fc8710ffd1bf643887dc8deb21ec3fe46f3905e210a378c82f0e691bbe43288228ddb219439046dd90c2210236bc861104116fe40e85be8b3f204c2cf46a7901a167a352c80b0b3d1a7e404859e8d3b201c2cf43838f6e0e0a247c7b50705055e0b3815682a7059c0a940a782da029a0acc16702b108ee233823a80e701cc247441f8dfe107a17bc70105ed1a6e381924088c705d4231432d82ea0cb2267c011099d02160b980848d33004c1dd440b82da102a34bc00b25b102fe0ba80be817305d405c40bd82ea02f205dc1750175058e0b781628c731c1431c46898dfa4622090c173024104760b9811c8d0f1c0c34f467d8dfe1bca330c7030d39197e381869a8c7f1c0c34c462f8e061a5a316c6ff0de1186637f86ee8c171bfc37645db8e021b5a1f9c17507e506a60b981a88b7321643bd45b58706167c92887b88b5f1ebc1c145a787061eec3dc459782b602622b9c0ab00fd13f62df91b7103a2064402884b0fea219c343848a845316fc8ca882a8447088c1c4822889d317c43c044db90f61e42246d19d0ec5115620b8133013d) (ReplayFast.packedGroup 6 0x61e0b9816f01fe0e640b88393052e097c09a4183800605bc0b88c7d1872346c6798c4f02ea05c40c188a7120a061c06780cd11fa23cc12f8c4b04ae2e243cd41839872346c6798c4f07320e4c1ce838b17b634745fd8c470306344c68a82a318060664005876b1a4231025fdcd1b1a3a30e46798c4f073205d41c9839d071605cc5fe8c0317f6018c6208cff1a1e06846894bfd98722ff468d8003000205bc0b9810b187a04042658c6697fb346c0ba817102e61f348da8d25035e347403188a71806060c0c38cd3032a30e400180010216095c5fe8c4a9a4b1f348da87c71a3633cc627800300020e641c9839d071630e46908c410016300c68a810b030e334c61e825718962e340c14d21a35246fc1d580d102fd095e06682569a3b05d40b981af005e018c6014d1b82e205cc4918183030e2f6c4c381ab12e5346621d809899a7000c0b7817118fb0c3409a4c5b86b6267a0c3c183000600042db85a902ea05bc0b982a301fe30f40c381af00c6300c2e885d318d613b462b84dd19a600bc4cd41878002000c0b9816f054603fc61e8c5b030633cc6278d19038e061c6018c39021600e44be86ed01a631f268cc001000605cc0b782a301fe30f46798c4f07320e4c1ce838b188230e467f893b1a56038c4cd80f31332034c0bf8763233a319e6338c3699ff033c0668bac98cf00040ba816f013210ec1e1844f18ad316e0b7817313fa03744ab4183830630e25edc00102ea05bc67f418382ea05cc68c80631806311c67983990716005468d8d1d1a4a255c0dc8c61030634946958d1902ea05cc0318c03188e33cc00a8d1b1a3a313c0018001073205bc1c5810101e6266425684a501a6319c62d897d17b63482079c5b70b6203ca695c16f000634a60b881369a4b34640ba817300c6300c6238cf3002a346c68e8003000216dc0b785b1019e03340858c3d0202132c692802f150602a426084e118ad34962db839902ea16c41c5890b11e6130426484e31a430a4416c4d1d82ea05cc5378987005e23f268dccf3189e000c00085b702de16c40b982a301fe30f4153810b1896099c14884c918ce12b44cc4d19988e000c000839902de0e740b98c391a320a8c07f8c3d054e0acc6258c6b04ce061c2e181d89a3306bc000817502de346468d8cff841633fa68dccf3189e0e641c9839d0716346c601800b188206643b9876b0ed246fc1d580d302fd346e01c927f033134660d78cf3189e000c00085b7073205bc1c985b1073a0e2c0b980cf019a2eb4620800b030e300c5b1810b098230f408084cb09c202a462b4d15805a33cc627839902ea05c41ce8173114e248c01789d31a1e082c68982a30342075c6238187033230e44ef877301a22e22689c17302e2248c0b789bf0006000407f89e701ba30f2687c16f02ea000467fc097186d33ce0018001073205d40b78171073a05cc009800d002230e46018cf3114e248c085802f187a274c68980fe99e700340088c0307160e741cc83930026310467f81af036a33cc6234cff801a00446018c390026000c000839902ea05bc1c9839d02e633fc08580cd187a03fc687829714c2344e0eb81a1014230da687c0010006004461e800d074a2e346294cff801a00440098003000216dc2d4839902ea05bc0b8839d02e6255c49d8cff03ae2e3461e8c370132025c09b81a1130e038c4cd8d0d8a72103465784e699e700441c5839d07320e4c0098c41032a000c0008cf30376171c6304cff98720e2c1ce8399072631040b98297189609d44be4cf398720e641c9817312ae042c0668bfd052e2982629c00300020e640b7817107260e741c5817318a6004c0088c4103ae30e46018c47036a274c4ab810b019a30f4530813501fe33be12f829698a7000c00085b7073205bc0b883930b620e741c5817318a6348460f800f19fe075c65a81b513a6255c08580cf19b62a0c09b80f3020133ae1f283d71849324e2398c9299d30f9434183ab19621792673c00f040a064a672c15b10a60304670c13519bf154c17a4cd780b6018423e846299a722fc06e889a89df0be40c844eb89de168c2754cc988ca15143524cc585f609040d081de8b1316240b14cc38032041a100c20303fa0a7a0fdc1fb04020a7a65fc4a31977121c65bc81b075532c63b48824995f113c20947798e0e1de2652c4530825328626b8486993f11cc64ec57908ad326e0078431040a01fa64bc01b0016325c1818190992f016c1968b4690830f644204c938486024405d4c8f89462fda644c57b0d721862642c013077a1054555850f0af2153423783a29903157417a4c7d8f7e0eaa63cc1930602063a639c48918df2ed43ff4c698016074c0c84c6387ca0ea25f6cbed0825317e23d863898870d045f74c3b8016071c6184c339c5a44441ec91069863063c19e81909003002c4004c2f8b0a18b2615c7230f89309e1ec83a8839b006c0e681ac9847042c01c4c1187ae0eaa606c4a51f61302617d8c00980b0d9407e858302c530061238337053d2ffe25683aa97f705d40b9801b17f52ff66238b8d18792fee0058bfa971b05bc0b98b8c97f7071c02d4bf797ee0eb25fcc41907592fde40d848897eb135c9034bf3864204d2410c1b5033620843b542f780260d042fb82f70779156e30086030682156c2ed4bf187ae178c1e2922910492fbe3028bed8c02)) (q (ReplayFast.packedGroup 6 0x89c0ac81830b8e35ea113c0cf0ba63232067c07b081a08e465780cf18f5075e13a84a523ed033e03d840d195e11340a38c37073a0e2c11384810b6e0e640ba81710b62133c03e8001001e00240eb84c118da31dc0ba8257019e23440da8c06819f120406742578902033c0b88173180e06d44eb895d14a60ad467f8256856b05cc4ae8a5300620ad211cc07b081a051c62b8d27090216dc1cc817502e216ec2d8839d02e6133c03e8d55001e00240eb8d05197213046128403036a129403b88d1006225720c1c5d70b6e05d40b885bb18ae133c03e84011aaa0024675807680f701ec2db814706de05640ba816f0132007c1ce818304720e6401081df0b76102458485b7090216a42738c3d18ae135c1bc83df18050de60ba8173121a266c68e8a8486ef0a440c8407b82ea05bc1b78099000a0274105823902e2318429e813500f6368c18681f50bea2e721b8c30d04b50dbe5848c368473170c584823885c313643d94239828e05d40b7851d186e05640c1809d0132082c010801f18ae066424085b70b52139411c848b0fde46748c88c6b02ea05cc1e382e1181e00cc01a889a85c3207c62342398472360c66e8d2709b2489a11cc19909161fbc8c8819b188d066626a84d719d9061e2db85a90b7616c4554418382ea05bc912415982ea05bc011844f0131051e0a3815907320e4c1ce838b0a7228ea0acc5b702ea05c42dd84cf086201f46578009080601dc0ac85391ab9056629c8d7707b230a203dc17502de05c403d80810002103404c41478a7232420a0c7af04b504fe1ec8076820b09d412d40f38d1e1952067c5b70b5216ec2d88aa9094a324203bc17502de05c40b98001000633cc0c1800f001201dc4538893020a033c485813f01e604da09fc17502de22e40b9889302e2229c1cc8393073a0e2c080890d01be333c6078cdb13be33fa082c17502de01dc45c8173112605c44538cf3000600041c5813f033203cc0a0890b1946151c27f80ff020a051c0ac8575026a061c48741478eb21d6c91c8327028e0ddc08741878cf63222082c36f06e204140a3414180020e640c1839307160e740078ca90012302c03b8141036a32b40dd85c7198105162ba835b02ad05060ba816f117205cc44980dd11fa0e641ce88cb03ae06840c3413f82ea05bc45c81731126040448680df194501de0c18009001e33cc001800107320e4c1ce838b00ee302c65a8ca9028a00bc11c81410b22151c5d682e1065608dc0528ba3027d050600080030306003c0048077028a08e40b78171028204da11ccc0b005e0e640b78171073a05cc4df89d303ae08e40d080ff13ce037465141418306002403b8c0b028a00bc0078cf30002050211cc17502de061e04b8c6c828332d41c98399073a0e2c654817502de05c4636814101321d54385818710b607d42068080830f119420e414582e2000c0b781370a7201dc0b98171124633cc2db85b1098226642a3814102de05c40018077026e14f409a8173127600042d48175071631b404c809708a626743168c5a80ef060c0078cf3000600042db85a902ea05bc2dd85b102e6061c03b8199120a2aa4270809919b614e42278d5d1aaa139c26b899a80ef05cc0b7818702e233cc0c1800f000601dc09b81451332129429c8d08828b05bc0b881370b6e16c411c407782e605bc0c3817119e6060c00480030b6e16c403b8137028a266411cc539098105162528539185101de0b9816f030e24ec0b889230306003c0018399072604dc09a82390a8e034c4be829704be261c1a98077065e08dc0a2874f0eaa4b8438b81570b1a029203bc17302de061c49d897d03060e641c9800f052e097c4c383530002000c67984e102e2248c1c58967030201dc3b189950dda119401c8379037606d42b785751336267c3998c890b8634ba11cc3ab0f7e1f1437687250072035c11c832b02f2259c03b89950a9211940a28ba3014926760b9816f12760e2c3a7875525c21c5c0ab840b0aea26744cf86230d7230ba4f6c25f01fd277e0dd81b514f6171c66847338b6e16a42e88cca89c305cc0b88923073205bc1c9810101fe03cc4cc80d319de25f212bc5b70b5205d40b785bb0b62082c12b419982de34a20c3c001000605cc0b7819919e6060c0048c1f0216336c07f802f001e061c2db85a9073205d41c985bb0b62314c5c68d3f052e09d453081a104af025c5544199830605d40b880010006003c00481870332033406783ab0f8a36b40c081f50102095c017817502de05c46038099081a04da15ac17502de082c04b8c06833300040018183001e002412b802f030e33cc0cc8733056a16dc0b781710b6205cc08084cb120a097c4ef80d113da0eac26087bf09c246741e38c24920b05bc0b8813483330e640b883930332306a399c17102de26fc2db85a902ea303c06f89ef180e02646868136856b05c40b789bf02e603fc4f380dd181d095e0c3839902de05c41c9839d02e633fc4df89d303ae065412b81a101fe279c06e82e906a6241414b8253056a1e943998152920b05c44ef827504ce335212bc17102de061c1cc81750726025c603810b18e22e3463f8199852e09d44ef4187873205d40b78171073a05cc60a810b005e333c07f81870332274a0c3c17302de30540858ccf01fe00bc1cc8175073a03340c38a610333075c0d0809718ed) (ReplayFast.packedGroup 6 0x10646a84da38d0217926d0c1b702fd31f621d8c7c9b0b06dc6c24d9f89ae367691491f518ee34aa6ccc0ab00b53656251900a9b1f03047ce4d8d81823e626c3c1af1b0b0a9c0ce4d8381823ea26c0c0e701d60ba40894d7f8fa21fdc63d4d7d8182409a6bdc4d7240a34526bac0c11f4935be0608fa69ad703048234c2789464aa257bcaf7184d359e1eb8e0e9ac703048144d5d87be374a6aac2ab25b9354620b843b1601353e3db8b3c9a9b0f645ff4d4b9b5a2cf26a4c4a50755351e9578d1493d70f6425189ea9a870f6425289ea9a770f641e24d37a55e34aa5e2cbc500bd34d6687805a9a670f6472340f984260f6407c4d31836e06ec70e4d2f84860a7a696c1bb184534ae26b83c89a53128c2528ff898fb135c63e418789ae061c6504d278876319a692c51d1711348625387fc9a3b129468dc3d713d70eac4f58d1589ae0f1a689d207079214743e384152352106427b4d0f8236047428b805e9a1b06dc0da8dd8908b21143234bad87ca06ec5d64cc987ae3322264c5070991342631585ee996f32841ec8cb6974f059c5d34d058bea205267fc3d7163533ce8f1848699df0f645d6420f841e0eb2676c12b010533ae2f9870899ab4abc3e7442f86ba0a7a212c425085d2f8e20b83b117c5334e12c8cd181c2035a667cf790d063dca665c2fd023928a64c180df145132e61b4816290bf32e478f82751ebd081e0a2828510bd07fe10381ff053d33261ec8dd899831bcc3234cb984ee0a0c7894cb5a37e46a436e817f0756177c3234cad84262d02654c5f30bea3e42651c3d90755325e26a87fc97f314745fc4c918a9a155420a4c89836e3222646c5110c5d3226159819d122e0e7a616cc2d182a3e02616c4a3185932167bb84ad1e2d31fe0f7881e98fb14749034c7b879231de21d8817082d31b61eb83ab13d621ba635c3d718cf2bdc1d54c6187b20eac4f583c698b70f5c5fd4c578a6e2f1c629c183082d312e625923289a706dc26981ef18971c246d681e502f9134e0db8b4124661dac8df81eb02f9131e2698486898b131c2d584c4988f488c0bf4c41810e0eaa61cc4d70b6130de0db83d7175930be28e876917f32fe420a442f885e0e8a5dacbb50c8d30b62568f1897ef104c20b84190a3a2fda612c5370f85307e8f98c1ba552306628e84190829305625184a51e3d302e25184870fde1fb48ce91a9075a2ef41e44ba78dee2e9a333c5f10ccd1d1e37b87468d730b9c35c4c09838e325a603c16d1991277e6428412846708cc4ef44ef85f613ba03dc42900f50d060048be683bb19341a041db83ba0e5c0ed4bd785fa2f5a38ac01d0e291d061b187409553030c554457b86c215ea2c6c3430b1916261b685889807032c24b4bd386162f4a039c55900e52f7e5ef85e497fb10642094bfb89461f9e43784d50fcd2f961f283aa97b7001c02e80c1178b0c1c08e4ba388e602ea199c42906652e7600183ba97270e241cb82d6971b030c1334b89894e47ca5a1c4dd078d2aa616782668a0314042ec868a86830d0418286878bb616ac3434a7b8aa2176a51dc303053527be0b582ef24b1279e0078205031d277e308837c834309041b181a1043d1d0e1cb839119dd1ae61ac84f901c219940cb811105724bac3a1457b8d7215ec31649d3822612c43fcc7f90e8926fe0d08220933b1a7c37e841c921b13543fa48778e7e21da482c453082d189e313822490b71b6c33647c3886210523dec4d516651d8e26a8b428eb7036c0ca82de8eb31c5c2474755885600445a6841517820ee23a7c4d510691cce3e187bc862b031c18a82688ddb05a40b68167114601544df467b82d6059c26b80e68b630f5c40c45918b2230b40db8c188b2306d40dd8d2c8b1b01e46404575849202fa25ec4bb097a0e8a2b7c4290829138619e8296890b118c239847f0c5111361a2823f04110ec620a846d082d0e7636686c086f300341db436f8dde1d8a17bc61f056b11c431c42578c060bdc302423980064a0a113c5f30b7d06661ae8193181206420c1c46d178a126c5f28498828f129424441038012468a067c489246e1aca03dcbd50af2105203bc147090216dc2d8851d00f610ec20680cf0206127403b84890fde46742608b93077101de28e814700f6033c081849d08760e641c9839d071600040018183044e0ec400680770472135c0cc8c0f0b860f7c53d4227828e16c42db84810982040a0c3d2170fdd040e03d840d02060ef4081817502e2133c61b8003000205d40b88103099e033c1df807b0876051c24085b70b5205bc0b980970416061c08080ff0996139415182d50e3a311a0c3c17502e2040c26780cf00f610ec0a3851d17ea30f20c1c16f02e6089c0804103830e14740a3807b081a033c0818182830f033c1df807b081a16dc0ba81710b7630dc03e8009080601dc0c383d9180d060e21d839902ea05bc0b88393073a0e2c0b992070996135c12b807d1882313c61e801f0202030c6258297187212940c14257877e16dc0b785bb02e600040018101187a336c0048403027e303a11cc3c924061212081c0cf00f6103421d81470a3a08e461b8453240e05d40b7839d071605cc26584d709aa30f463580a102060b54110423982ea05c4007807c844f132c903418389121fb48d491bf02ea05cc13a83ab130623dc0bf83d31a39033e067807b081a))) (q (q (ReplayFast.packedGroup 6 0x10646578f5c90571f0c218820519d91e7e23980bd849a02f2225c5f30bea41ca143c5cb021a363c3cf8d6a84e70a44673410d88960a1c139810d0b9e172c2e2882b0ed645cc6c1916e9057172c2258287021a173c41590b71b0642ca415c287089604340ca85cf25421ed4936481da3d21ed60f881ef24251ec636687b488970a1c139810d0b9e172c2e287b12326471c22547b18b9617cc91b444b80061c24951921d23aa48dc154821317522e2a143c273021a173c1d282870ba64a8487885cb21da17cc42b8b4917162e9418690f304da43bc1ce86cd0a5a4ada143c10d0ba64a7a139c5d30b9609cc08685cf252646cc6c1929484e7462c086c9f7094a112c14385cf0b96171413982a7021a1ec413a876b171617cc8c047b1a18617cc60f42738b8a1294002800304e609d440e82a913ea1ec43cd879303ea1c6c3b491bf01b2035c1d683ab1b5204f4084841907a606bc0da81b7010601846e1481d903a06dc965481d894a36a41a6d2010ecd09ce2e5927b055212946b185f3174a47cc8ee8b4920561474186839d24f1043615384d9090e1fbc3fb924323224b6c398882b01d2207c0ce866d13ea295c0b3834d021a08bc37b814504e620724fbc44b0b9e40e42e285cb13ed0db61b6867c93ef4a2c4fb928f09a617cc80449f79ade35d42f98213036e1c2490e89f6a073112c14385cf0b9636347df8fbb1b0717cc93547b58cb2195464892b080d717c403546858daa196a225c6850b96174c2254781855613643da46858d0a173c2e585d30b8a3f347e88fcb0be61e047e792030556136494846858d0a172c2e98d829f5b46d42f991c2936b030480e46858ba64702187c0c11f590a1e2e785cb050e174c187844b0006129496786851e5e3e3a225c79f1e5e3d42143c30f0b8a174c2e585cf050e112c342c5f324d9112e18785cf0b96174c2e28287054e17142e5800324ee402426c89b50f02122c5a490110a3a405420b844b1ebd0a1e0bb8fcd1f963f442f98286861f172c34292ab1e5e0c3a7afc6cd24ca0e723b6c4a50eda104a797c4a5089e32bc3b6c417083214743b64d83a0721e7e2f992aa8d0b030494685cf0b96174c8e0844f082e14749418d6f055217cc5a48b8b232e47cc7d6826d1b0612742b3c6cd0cb10c3e2f98f2e850f136415592032416215c2df91c317162d243d584a1061e47d41c68685091619b414385671ebe1e7a3b6c76d028d4b3e26c8487136b0a9c4da52cd821603a25d4c26d175227da965c0c120d94b260e4818ea2f717d42f9917aa58f14ac20a4da384da368c32b51f9854e0c448fc52c58be21b92961cdad0e6206040f3825aa58317cc95fc5f520294af6398831104b54ae63b48be4a56f196432a92b18a221302956c1af1b514aae2528c1ea54b129490152a3818241a2950c2a7055643c25e1c68f178619542ab84c09b3300140018d98a53f030481b5039818240e294ec0c71f853f6e0638fdaa5370324803529581924002949c0c920094a465c587ab093a1f52947d1dd0e1248740f6881ea51b0304786528b89a640323a5c213233648bc40a8785232246fc0f9874b033d131e40f84d9098d26d63f787f723221cc40ce89b513e9412606080c7209135ae0638d6aa50b14f426c841508321eca941c0c11f5549de2e79276a503031c7ee527f818e3f823eac6810fa949ee060902c8f03128c3c05275894a49d293cc0c1205d49de2e59012a09703048254f2f81823cba5e1c68f0cad052e0a58bc2a097031c8254c2b818e3f8a611c3e503722f946158c22a4eb09e4669526d800647a2935d22f0566464458b5257855248bc5c5919124ad49765d4819ca3d347a492e52658d76498e1b0867ca4c30a540c9525d854e2e2c92bc9b5033949561888a56a4971b14925525185562d22925c26d0cb1492620c8caea48f032485b52418182032482d523f84f242aa91ec79324731b743ff4d8f818e363a815c0c1205548de06080c920c948c608580d6a4570f946114d2d87ca34b2254c1bb1b510f8e1f184a90755489e29e87c2a44b10649114bdb97b6017a911c53d082908a62f88228a44302ac03e5219818e3f5a669c7b3075a1f14392873119a51e0626c82ab0f020e7a90bd1f5109d48361b1821ea4171a0c26c87aaa40713643fe52018ed247d48fec3ad183212228fcc213242547c6155885aa3db3f540618f9ea3d70f7c08581b90071463e8c780c50196407a8f1c4a70911478605392b50b3d477e064911aa3af031c060903ea31b03248c65045818241128eac0c9018240928e8c0c92161472e0609020a3930324060904ea38f06dc6d7cdaf0e1147060608f9aa36703247e451b187ae46be2528b1aa34303247ff519f894a1ff28cac4a30ff9464e06480c120c5462e064918aa31f422c0619024996b12b465a518d8182031c821518b81823e8a431c43b10c51dae6c281b70ed646fc6d451898192031c766509f894632826cacd1524063282196c05b065a018243ac4a51b291ce639c8874a08f12942518e889f4b470412d4f9d84ea3a22689cefd08a639b267cc4a7194120fe67c883e9823128c6084bbf89ae0f5c6898bbf1af53d7e37a852497f32fe40a34f1f818e3f62716d1d104b12c465888da89b5f36b46d44dab8a7a105a6d4c27502fd369e15381b51b4b2c440bf4bbb88322eec1e24d518a6e) (ReplayFast.packedGroup 6 0x6425f1c0cb093120b66488be28d6b0a440c642118d6a08444164fdb8576030c0128d9f171927c64f890d521b6129c7e249f19fb627c47e44fdb895a12948774e0388762f526cfc2bd060603fa6c7c0c7026a0d9413545af864616ba6c6c0210359361e23f86388b5f0bb42d74d8584a202ea6c0c00500020a441338199833209a26bac2590f2a46745a14d6f86c6091414f4d278c0617fc2edc3450aaf155c2ed4c5398a610525f1c50717c515362a685070aee0e8a689c42b0771334e3b6900899a312947dd4caf889e36aa049c093027531fe2298bf698d701d464047fb854e1ed43fd47478ada1d1a604c00f236511761cb8c0884671174119405f801202ac00b805e9863084c2f9927c984712947e54bbf8d9a1aea426c84d010e2f9240ecfb5001637b23dec4a51fa11e5e2528c228e97106421d840e850f07540058190840f1d2c10387bd20920a1c3cb84d51b1e129440e47bd8e96081c14387971b1e170c5d487bc936b135440ec8030ed91ef606390448f2f031c92e474b936a1d2c3b6843b094a1ef43a58207094a48041138bbf0eda1e5c40e8453105639ca5dfc9b50e961294900876d0f2e170c1138ba91056344a4dac74b094a48043b68207050e089c932845324d5207606090708f2f1d2c25282070f2e17445df8c3124f631b42e38d7c8f2f1e5c3a584a5040e20744da47978e9612941038bbf175230c46be85c324f60aa426a8797090e07b48cc87ee98631d2c615c4a510392efe3a584a5040e0a1c40e92768e97081c5df8287040e461c3a58d8d000630ac94182a90f6a495a615c5c90b8635bc6ba85f3044e0f5c57a8bbba4522eea3a5c2070e962efe8e082070ba24a0c14391870b8e17346ba8d6f0be619ea3a5c20709a635d42e1928305521ed42e091dd1ade079c3a5482b800620aa5d4c4a507ae296e693876c936743dc63690fe900b14740a3467b87ae19ec2df480388762cca3bac7cd0fa246d434ed21d13650c3e26a830e82fb46fc1518caf02f919ee57a9229177a2ec224fc6c5093d12863fb87c5094647f224fc1f50c090dd62528ba8840f1dd4668820706ea1dd46cf8bbf0ee63f6c2e1927f18fe171c94e43758eea334424f84a106ea1dd45df8d9f0f3619ec0f88a568cf740342e38fd089431dd466885d10b861dd424f8bbf1f95127e8f483758eea135c8cf82078eea135c10386a10ffa470c2df84a1093e1cf43f992290cf6122c6958d150aca116c1ec852510061bd43a682850d3a36041ba81568ff70a9c3d9d22f236e46443c8c1ed033d1dd61438791243212949008775018e0a1c90c8207250a445a3bac5c9018e1dd23c8c207050e12041d287910ff6201425292010a7a105420c927519a61ecc13684d914b61ec48b44a5b8ee6000c1d285d10f6242ac8728d870321201614385f31fee17247fd82ab0b9a1ed47e347fb8f224aac1438fb5100a3fec26c82ab040e0a1c7fd85bf245e1fec8e348058ba249b47e34791850e20143c885f31fee17342e08fc709a63fd23c8c805040e0a1c38485bf245e487439891f525b6296c7fd84d905561e4452b4a5b8b8617447fa8d851f8d201610384a504ea48946694775844e444a27ec6cd0c090c3e3cb84870fde1fdc8c88731100a27d2103c28709fa081c3ba830f094a1db421d8c6b050e13f4103877514b649e418784a5018e10ec63383d307b20304002800320de380c0ea80610322063c6188bd3060626dc2f7829b0bf2194a52dc4fd040e0c3c252904b103b09d49558d6b1b5a20723bac0c120c1081e27e82071856129406382870eea4462103ca5b040e33462528774903b07ac0c0468d8f42044a103c4fd14b6081c7e98bbf09fa171c807420789fa081c7e08003054e2072103c4fd25023f4c52d8cd10946127c2e88bbf20360aac26b82070be640540f891e51e4609be28e8904840f0aac26b922f17161eac92192db04de1a3407582070cd905169708144a503296c26b84fd054e4a0480785c30b82406c80a85f3251d4a061eb81b7015133463ba8a5b89fa0a1c52d90af1ffa12940018cd1250247a615387b499a31ff48f484d921d217448b64a5b850e13f47fe84a504ea334452d9281a1d217345d24cd1902a1ff45c5879919a120f6153883ca4bb03048204cf38426101206ac16901a92016136825524b903560b580d48f2f135467991c4880b1014136825b0f2a1e5c8c88785100a066a202c191032606bc0fa8405033549de0609022a4d703047945265818241728d9c191032607140fd40e582ce05ac0724ba989ae1ff227ecba909f936761538b4894b70a9c252827504b248043cd44fd8bea46cc6ce85bf2452363c18892652506135452d84fca4cb17d42df92290b8635d41eb8bbb15e936768d984d70bea36742df4a5b8a3a296c20b524b87a634528e3d1872432215c7fd51b3850e486418885f5230e46cc8c387a3243146ce7e385d124a23fea8c3c0c11f4146062e385d1230d41ce26a8486a0730b6c1b2809ea0571f0c63e8b088eeb135c3ba8bbd030d35ae3e287f723f933b6229876c8d1f1a3c32946b3a36a0844359825a995f06bc0d646b3a4961aca5d4c5f525552e962fa85f322cd0a1e240828693ef1b342ff46af8db61aba143c0c70b9e174c2e58287021a27dc2f98ba51b064aac93f4ba5a53a4a9486849f7a502449c25284d90eea)) (q (ReplayFast.packedGroup 6 0x24ec01f812b24e604ec4a280c70d5a0bd4640829b0ab21e341ce89411ae2365c2528ccc81cb05ac0b3804100b2002c277816d110e01e4499824902ca0d0c14f8367129a16f449c8043126a06bc01e8057038e0754095893b128a1ab407280c103460b4c0808d85174612145ee8947127e252430885d91b35039615186c31a720394678407980b2002c0b6816702d601044438079007a49a449c847f223101e60fa921500b305b40b3816b0082221c094823b1266070416c8339068e0cfc49c894b126e078c49a847f126205e41db8ca7127600fc095807900b2345c13c839d1a2111fe01e81a10256068c09d80c70e810ede0d7817902990b66020816702d604a411d8933038205b4443816505b216f4217926905f624dc01f893102f2053449d42d98082059c0b58129047624cc0e0816d110e059449c81e3126a010c17c82fb126e24c40bc814d127600fc09592730276341c10382f5190231342ac83bc829b059c0b5893102da221c01683d3029a01844a380171b0908ee1a182088383059c0b5816d110e0124498804b12760034001800102ca00b462681c106720cfc49c813b126e078c0bc8935194e05346498947127e11fc11d89410a9a250c1e883c11a0508ee25285391a0d07060b5816702da221c025893b0ea232040e0412982da059c0b58041110e0e241c883970492090c1268251126624d4498894703c624e4094800d00961d446268c81127607062ac893d074e2502094c12902da059c0b58041110e00b49348b83003200fc16b893b04be05340bc8936829b0e041bf85dd047620fc0e0404386c634ba020c0410fb6010c029804700760b641db819102990ede17e85132365062e05d8d8508f2181a0a6c2d90316010c02a8047007601041dd81a902ce053417a83430672284c50b8a11141604ac2498a151966120c35587b11b2d05360d482fd0b5615742a9814d023a03b424a83b70c87092410443b782ce284c5068a0f142a35a450842d98086014c023804105fa059419f90ab08d632042d6811d05b20a5c163829f04920de6128860685b305940c7918704020d74672418b80860154029804700820bf40fa818b067e42ac2358c810ab204741bc818f02ca059c14b8c4d058e097c14f824305b1062e021805500a6011c01d804103520bf40b3802d0c860ce40c58a23145628840f18a191926289c1e883b68c87010c01d804105fa0bd42d58cbc85b3286c50e83a71469062e0fa818b02ce0ce416c8a09146e04ac0bc8ca700b209e41888d11073a345a16cc33903ea062c0b382d913f605e461f42d986720e140fa818b0b2a0e041bf837b06e6078c03c86c910da21cc3d485b90626094c3218179194e345c0de8279032a344416c86550ce21af2321c16713fa27e45028c9307a228041dbc3c118a901e60fa818b02ce0c44355805902f204ac5034059862a33ea021c04103520bf40b68167005a22fc0218059116601e41c8814d06860ce41a3833f116222dc46288b5076e144c08e80ed04d2190c006800b009a13044578a5d02f2345c1888cfa8c87059c0b688b511620d8c2ca838106fe0dec09581a31182068410f86ab115e06540bc8497837a1de436443b782ce05b445a88c50b2a0dec45e8643076e04ac46086ab047e1ce4363412b8256001a1dbc16702da22d446288bd0c86002c02688af02f21964688423f8b2a163c35584830a4501e61b1816505ea32046b7829f0abe08fc3034059808601040d482fd02da059c24b82f50b56047407683b71172013c02c8078876f0bd42ac8c8107a60de41db449786860ce445881e3116d0ede0b3816d117e0bd466f8559117a12546bc407985fa331a021c16702da06a402082fd000200640218bd3023a16ac289846b05ea22f424b83470776196c659404183520bf40b2816d02ce052403c88bb076e006c00e80190086010401d8bd3023a22e445788bf1186144c2ef849719c617bc6b788b303c6170c45b835d05bd0ede17e81a900f222ec004816d02ce0edc0038b0f24d2031c68788b70e82078c45943b785fa06a403c88bb029205940558055016a01bc2de829f06c6059c50d8a1d00120bf41db8a350a260d0408e43b7893a0e9c1db8c82917700240b681671162284c01d805500de0d049398007141a283c09589b7142a28441db8d6880f300240d482fd02da059c03c806d117622fc1a0811d0a2e144c45c83b7092e22f41d38cd91ab6136426b8d6d0b9e354a65ec11d008e32f2518c047000d286e51881e3143528d651a81e3143d28ce1348330943b28740f18a32a36732f408e51998abe181a63ac931031605e463a518780da118a313c16b02ce189c88cc1e31269189e0b6816702d6221c12183630c4d220e370873f8e7e220a6c8c65b092a32cc44c4d898abe0bd26c2c47f1b0935e60b681670aba154c45d88c11ad30e9c2418d5a998f343c65ec0ed000d125e0648496996732cc6ad8cbd095a3642659ccc71966129c6b44cc7894612946634ce39af2338c26b8d8883330a440cc40f781ee001a123c343053e091c88c51698492063a88cc24900b50396072873d0ee20672855c33f05e941be0b5816902da059c48c804711450d5e1ab8156885f0be421749f3800227ca2adc6330ab5202e96d9191233a1354154880b10dd084627486db0421412e2e38638a093009407f50458026) (q (ReplayFast.packedGroup 6 0x5b4451805313721bb417e859d0b360dfc1b9858f005a184c025865d0dca220438884450782271c02486770d162732025c04b07ce175c2ef89cd0a322ab2025c2fd0782271c07a8084808305a40b389bb0b3a0e041bf83730b1e177402081bf04260df4419883710f2493c0038213032a0bf4076804b13a21b9432e82df06ba07b44de404b86ce0b7c32e86710a022732020c5dd0b7220dc11986891386182430789d106ce161433c867c807730d401f804100760d94078858702c500ee020803f007a05a40b6816711461bb402980b7016a26e401d85d70bba272c021c61f0c7100ee0b4803d02ce00fc0b688a300a602d405b803b0dda0104004802d0086065490689bb042632542e08c98808705a40b389b90b3a166c2ca838106fe163c0df87770efe16e426d86f50e6a20dc1f483e7077e010c22b8579000e27241038520808705a40b389b907020dcc30486891396188c10a89ba808301040b48167007a00fc02181a9138d01262eb85df139a19dc5ee40418996010401f803d02d2059c02486ed00da270a024c03f00870d94078805902c5010601f82fd007a00741e885d307a6173c376836501e20b7a01fc03d02d605a40b68167123222141b280410092058c2c485a50afa161c025803f123a01c4208403f82d600f40b48167123201041b28049180a24a4021858902c616942c3804b02da221405a89250afa24ac49785a30b2a0e041bf83730b1e07d4041803f123e087c11281950036174c5c18609025e248435686e310fa21fc37f85b90a46120c49381a1005a246c03081bf0bae4a9a01fc04302d605a40b6888502ce24640f18921025e001c00e803f124601b61e08c8a809705a40b58925125e05b44428d85017624b4121860d0c523192024c03d008205a40b581671232010c00c80f68087002461a404182d205ac01e81671232056c0b4816b007a010448e816d110a059c48c808d03ca247a020c16902d605b401e8885015601041c780e4808300f40b4816b02ce24640b68885015e0d940b2829f066e0cf402080c7146501060b4816b007a059c48c8365066100f601e8123008200f41b2816500860be419f829f009202bc0258007003201b2025c03d06ca010c19f816505f20a7c0248251049201043a88c812331012601e812506ca0cfc0b282f9053e01e40b5816d0092012c037824700b6090407e406f80364aca025c04900f200f4020833f024e05ac0b6889d024a0d940b282f9053e0dec1b9858f04a6012c120805b0032005c036404b912203f444682470032005c0b185890b0e228444b86ad0c261b8c39f8312809301e401e833f024e05ac0b6889d06ca059417c829f0b2a0dec1b9800b0ea21d0c15082970abe224431d8253113e1aac36388770625010e024804306720e3c01e836502b628ca024c043068e0ce41c8807300960654094807902d605b403781a101fa0124003406f807a01e4020859507020dfc1bd816b02da00b4093818b111e222c448889d1112227c0bc86ab092d010e025812900f2010401e836500de30140a480070ea2010c2d085ab02c60b542e38aac82930d941cb82fb05820522037c04100f200f4092812700e6012c400812906ca05ac0b6816102b628cc17d82c30b9a0db4037808d111e222c448889d00b62224450875102f21ab42af86bf1a2d01be092812702d605b40f380fc809700f41b2814d009604940ad806e809701cc03c804102d605b4025839106720d1c906818b01f9012e01e8c05029a04a4039807900820d940b28127024a0a7c003800d0ea232042ac855f092a0de40b5816d113a224444d8899113e120c65986ab073a365a021c03d008201e4092812700e605ac0b2816d001a1d4464085590abe125432d8cb3113225b44c98043009607020a6c12900e601e4020803d02d605b41cb838f05fe0bec093814d180a0cb400687510b5a15642af80bb1b2105360928127029a079e0478c81082107060b58c4d03c625d44b983a712f105360b5816d1116079c448414982c616842d287510176016a094c07300f2010401e836502d605b400d8019002e058c2d2812500de0e5c90680bb01fb223444581e3112101ce03c8041007a0d940b2834301ca04a4039824700320494037407382ca00f41b2804100f20d0c0728129024e05ac0b6829f049222742ca837b00e61d4444c855f024a227c03788910d561b2407e886d11361bd411f412986860a7c125801b048e1d442c6855f0bfd03961cb8209001613ba03cc041007a0394091812500f103962358bd680f30d9417e80f1146501be13482d680db058c2d090aa80b303c42d18cca808300f402080090246001a020c03d06ca0dec1b9858f02d605b400d8019002e058c2c485a30afa04946658041072e02d45c982df113a224445082530cba1ab44418312808300f400c8365002e058c2d18ccb024a161c2be8589003616541b9858f02d605b49068041113a225c44888a1111a1ab430986e310fa1bfc292404180de104201ec16b02ca05b40b38041110e0164004814900da02ac05a893300f2006c906893503c624e4217803d02ce05ac49b8c75126501e60b5804102ce05b4443805900de01b449980ab001204ac93489390c4e104202cc16d02ce05ac020888702ca01640bb800b09de01e4499834304920a7c2de8367127225340728191029a) (ReplayFast.packedGroup 6 0xf22026c2bb0099166e2f885be8b1f08d419483828b1305d41008c430325058e6c681ad004a058a12ac33504a915d62bc846d0351157e1ae819303220bec119455d87fa01822acc279247a27d21d7c23d075e14c420a4217842e06b20b4c49d02d1155600181c08aa704ec09b83391901098629c82608aa31a0c586454d885232922a1cb0b00710fae05083eb013d14a642283ac8a4b48a43b483c5177a0ea227cc3d709f1148e852827722ad148621d8daa8a0313dc1d484f987ca38f2273cb450c8d12f62158414853f0a6414f8be285730b9c0cb82b8896f11a4118406d88b601b2233c46908ce237c1288ae68797174c22b437f86fe0f2c7cd4497896e210a226c5ff089a180a24ac2a91621106e1de841b0769124e234850300620bbc06692f28013002443444858ae2116c38c448389f60e9c407447f8bd61a6a239c693035108c611880a685d303741748110888b08e40d1407188f201c2036c56b00d901061b0804086cf0bbc1b3442f81a210ba06fc0df022110be23482ef169510960bc870e8807150c36541c197aa15bc0e080ec87df4abc43743ed8566137407443eb88e601221adcd5514ad0d2e37b84f902d60d6c06f834a87cf145423781a887970aac92943b782b603fa1d1cfaf03723ee21ccce2707ae38a21c9c1b71bcd0e2e7058d671c110e061ef83e522050dfe15382a91f550df681a903b09aa40da1bdca990a8a2a321bcc51d02710dce1418e7c86db14a420a436781a2044a198cfe304ee4062196cfad04b50c4e0dc8c1285fb0c0c08d4101803e056c08040b1803e02c216cc7950fde1f7a16bcb9b169a127440142d38a0e13920ccc1b919d100260048198858700246c0429f801220b2021c009008509860048c5284ab0024217424980123022123c00918ad08fe004842483ff00240ff423d801212f211dc0090ea907ee00481fa8403002410041838012060a119c0091801087e00489de8053002401441e780121f720a1c009028507060048bc0837f002493741a980120e8a0bac009053d05ce210841282e3002401183d10a9a105a0b7c00908520ed41f783ed07d601ec2e5856f074615442ff8605025f092c62f40f7889e2f52038c0710ae902de009818f208a2aac1dd85fb0bde170c288864f060a197a05ac161154102c60ad8065015f040417e812080ef0ca42d34009801201dc2b74079893a3652004c16f02e2002406380b0801303dc0d48009016a16dc2d483990b760e2c03c8003000a081c097817309ce05d42e180af05b6100c61483d9016d05d603b80f7035205d420c816f02e204dc20b8207025e10ec0b98b011b1504be07b81a9021a04ba0d4cc4f086205d603b841482e703dc6bb412f825e34fa0acc6b3238503f624483c5093a20ea004c0b5001230f207bc0c901ed002605a817102ea133c07e800919ba0564638407982de05c403c813681ef05bc0b88172801302d461e8cdb001203dc60741a18a6e15ba0c5c5390add05ce29c813682d30f4c34c4165818e001a0a9c23d02a502be0ba80ae829b135c6bf4149894a32ea09fc1b502fd04be1038d4482531f341c6839e816b01dc0b78171016901e629e807881ef16dc2dd83bf01ed03f60ba8171086201f207bc403027d03d60d580a081e321243ca40ed88520ee2072c4a319dd02de0b78173016e261c49d80e3133502de05b8b9101be28b205bc0e101ba28e205ac0c1026d02c603b8136815f05cc02e85e900b502ae16a84e4811b09540cf4085806a226203cc16f02e20e4c1c58bf280e71e9c345406f8aaa130a02cca77209101360e28289009a064202ac01303a245a403140538f3248c2027cbe9078d0136001826680971004204800d0779012612680be808711bc0a183cb080210240068caa80831adc30c403f803203fa01ed2c50dc100ee01f82fd0076005c020836501e2010c16b80c70e1a00f401f82fd007601041b280f100860b5c063804905be05a40b688a50096013c0d48bd717a6229c45585130b9e22b460185df0b86338a025c04106ca00fc17e80f10076010c16b80c70092005c6874049802e28c2021c043007e0104078836505fa0cc2021c16d02d200f401f803b008203c400b80c7000e0134027804703522f5c5e988a5114e22ac2e98513115a300c2ef85c719c5010601d8017007e00f40b4816d02ce228c83780af0082001c0d580ed06c60bf411085c905bd01060b4803d02ce00fc0b688a300a626e401d80b1015e0154376906f002e0bf42ce858f005a01044e5804b0fca010c02c865d00de001c07689b705ba27141dd804880df1734825404981da0bf44db807280870bf42eb8049008618e44e389c30c1201b61e0844480b3012c439816702d200f4016803f0076005c83786ed02da228c02989b90082272c17e859d0b3616541bf837b000e03b44db89c500b20fa41d389c117a627342fb89cf0c7a1b2a02cc0ed0e6a2174036404b82ce05a401e802d007e00ec00b906f0dda05b445180b100a626e402089cb015e16742cd837f249e1c0403789c300b2012c4e8865d0ce227342ef868a80df1c042dc816902ce0bf42ce859b07020dfc00380ed136e271402181bf07d201bc0ca83a50cba0b74039c26101962f4c32b8cb28087175c021406fa49e05a40b3859b06fe01b63458bd313990166380924f007a05a40b389bb007e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xca42d387eb088102260ef82e504e20c2415c81dd14c6293c4ac8a8914822a4454682ef01a208b422d83290dee0d64052874725de151c538832713aa0bfc044834713fe09ee1b2817483bb11842a2827b056e2a945238a5514d22a5437b83590ae2077215bc54508c20adc17183c114862a5c5288a65065208b417780a485c70e9c6ab827c856f15ac2b68a9684fb1184118427b8a8a0e9c230895312b6253c4b0895112be15c411683290dee0d641e086a50b6a425c381827b04fa12c2138c16b12b625744ac895f074e0f046a9416783be0b9418482b90cc218bc55682e30c761b4c0d482b708c20b9c138816702d61654498895512ba25842c183a70c52257a173c6f70b262a745358961074e03442fd8d5707be3582138c4610ac20c24118856104e22a745298a67148a0ca411682e70b690c2627d850312b90b9e2a2863d14e615dc3a3837a856f15841388a8b14c6293c4ac8a89148229c454884fb02d6116c11683290e8e1bdc2da8a8d0aee18f2127c03d05ca145423f83970c7217dc2e5804a83b300f415c824f0c7217e42e681d882b305642fb8a7e82b300f40ef895705ca2a0c27f816b057215140ac863905ee17e430e8621056d0b963258c8c85730c14326863e83bf1464185866083b30c240ef8a7d03b10ade51f8a81150e293453089570ae2116437b835903bb08b4177868682b30e24115839704960914128824f17ba198423f8a4d147e2a142d184f10a322984465895705de0ca40b68465014a2a1c071c61d0cf9029637b83590ada16d201ec65d0cde19cc2e485d10b9e19d431c822b04960914128824f0bee19dc0ee864f0d22192c369804b083606a42b0803d014a09c40718a3f14c22a0c5438a6f150a232c17283290a8a1bdc279816d0d15038e13880a50ac211840718a45153229cc54e8a5311a2299c27a86f702da0b9419485b50e8e18f430985791525038e1d38159056e038a138c27114910ade6ab8d6107be321c610857318a109c61aa835114bd05660b3816d1aca22bc46388d50c26161c46740e388c2158411840a58ac229fc54588cd14c6293c5488a71151a290427d816d08d20b9419483510dee16d43a3863d0c2615e4544403d8ac218ec0c6822b007a056417380a5084a1bdc1aa80e315aa2af446f8ae308ce2ad427d816d032e1afc138853f15ca15f42bc809d15be0f047a542718e3216d43d28271056d038e1aa86f70ac2151425b88dd15b62acc0b6846509e6499c38c86130f4a2b5c15c858701c6283225bc461074e08c40b68d1f032e235a13fc46109f6151413f8482884b0b9c5798abb15ba2ba44728ac309e60d440cb8461074e15140b686bf1a46203c13fc27f0b6902962b08425014a2f2c59784b716e10296173869b074e1aac0bc8aff11f60d440cb8d2301491aae1d384611a0233f4118469b8a8a0b9c4878b6717b22cac0b68465065205e42798351032e33dc2da442585ce158437b8355084a1a6c35588eb11e6065c194817919ea1c3a355c54505ce13ec23083a70d56239c0cb8d1f04611aae19481790f751a6e48488f511da12de0bc81970d7d10961aa86f705ce1584052842500661a6c57c81970d7e07dc0b6838302aa12da34dc03308d205b41aa86f705ce163c0aa80a6884b079459040a582da15142328231014a13cc5b2832908490296232816d0d4e1c5c05242318a8a13ec118415982b223c45ac8b5316ae2d440b686f70a8a118427982318d4e1c2c051415982b22b2c5638ac5159a236c279854508c200cc37b816d23c10566176832902f208c437b8159160a2c0c474854508c20e9c27d816d0b6a427436f90a28463240c5cb8b9908d200cc0518aaf014d056637b835902b223f447f84fb0a8a11841d387ba82b30d6437b86aa807b00f45cf8ac9160e24045aa86f7065205e41ac816d05da1c3a01ec561031a0b9c34d823115822de45b58b7d15fa23dc27a84610dee0d540cb816d0066029c39381550e2e21e497583830d4e00f437082b7064a15040ac42318d360b9c35b8aed15e22b8455c88e109ea0d54230819702da00cc35f86c704e20adc3d2815504611b1e1aa86f70ac216d43a385410c262bbc2bc8aea8d6f0ca40bc86bf032e2ce435b88ee8d7f41dc83e83d720f11ade1aa86f705ce1aae0b6870e8d370b9c56c8bd112162d8c19486f706aa05b4212468b88ca16d2344c4ff02d6232446688d5119603442a28461074e1bdc4074687865216d2042c687010a242a343c033005e266233cca9d032e2e7a33bc5f7244519c652c818c8ccb3f647ef84a31fa9197e7db900304ee3f6232dceb11f3a3b4a327c391072e1a1a31ec63d0a82151454d463d951e14fc54546298ada1bdc1aa86651ada499a313c33f18d5188e06380088c3f0a0c3ff81b71a96211a210c421035111be1eb8bfe82930f5c0a443af969a344c5cd846f075d186636a865282e7111c0b9461180f608f42248bd48c1f2d143ff4607894e0a0c5db4435840a10d427e44e189c219621b8c0d9027a0dc409c45fb89fe274a2f7c46f08fa02622efc449082517762c3809519711766222885306720bd21e7c01f23b50e5626a839507922ccc32083ce8b7b0aac6ba45bb87ae21ba1f9cb090862081464d845307e6180a2dbc06501fe137c09045a98e5e218c03242df85be070c0ba459d87120b140ef411f823e) (ReplayFast.packedGroup 6 0x493424292590a820d3c59b812d16250206194817901010556194817902ce020622f874480db140c0b5806c80ef00d4281816b046a08bc036cab9156a2adc5588abb02ce11842a2874d01c500ee0ef803b046a08bc4b1403b85ca077c01d897912f625d403b897680770b9415c81df007605542c8806d02f225a4040896c80db260c036897e82ab05641c583e507b2429a036c461074e0564036808102f226144c080a58dee02262b882308103151423084fb12ca25c44b582ed0dee0d642b8827f050216d201dc2e503be00ec4b4896d12e201dc4b5403b85ca0ae40ef803b130626144bf898100ef0e9c37b84610ae208c4036ccfd1a3e06dc6af403b83be0bb419481790d7e065c0408077135e26344d386f706b20bfc01d85a717ba1fac03689ac8103065c0ef89a51342262437b82ff00760adc5ee873700da268a03bc4fb03be11841d3854519fa425c6808077132226ac17f83c117ba26c203bc359174e02942da85610ae226a44c5893f0a16152a020c1d9007a0ae401785f9031a093c17285f70c721734310861d0c120bdc01881df008200b404482ed010201dc4b989671332267c4cb8995065205e42a2857108b205b467a803b02a905b61ac86f703be07742da85b909e206f45568155832e261a040c235045e2aca03bc16b03be0ae4172802d01120bb403b8bc915aa2f2c590816706520c9c0ee407782d6077c15c82e5005a0224176808102ce0c9c03b8b23179a2b5c19481dc80ef059c3a6854509fe05ac22c807701c62caa03bc1670e921df427f816b05da01dc0718add02f205540de863b032e18fc17f8b9681c71bdc2b8859e8103020456c407782d61d34071816717a22b641ac807682cf13fc1b340e38dee16641b38bd080830104044cb6312fa2d9c5b08b5f09fe05ac044404181c601020acce09213606e483b40e381c608d404040e382d62b6456e8ad715aa13fc044c6f708b215c42a2899c810b4abc5a1408185da0ca40bc81f90f1e1c143f0808117a22f345e584590a8a1072040c16b0dee123c1ac8b2516422c8c27f854508b215c438c404185da25cc4b3899f045e0d6419481790dee07e43c4924d09b6496410a83131a1500be018824f03b200f417282b903be0e241158397049609141288bdd0cc218fc0c680630b4613c431d808901c6010401782ed010225cc4b389991336224c4cf8359065215b437b85a70bee265423285450b3d02060ac8081010905660b3815502b223720b3c2ed17a22c9456c8bcf0dee0d6435c832902f2163c5c781dd25c616e4088875b037905661b3832702aa2b6c56e856d0dee301c2fb8ad482ab0bb4194817902d900be071808916c625f45b288f316ce15b401786f70bee2d7c232854523c10206176802f01a2243c47588dd0dee0d6419481792489010601e83970cc2168c31f863b09e2093c0ec81df04a2018c15c824b031a2f7401882e5008200cc04085f7076a09c2053cdf107263792040c5f7010200c401e81df05720b94127839717ba0764125818d04a2018c33085a309e218fc31d8041006611a41c480e3011208ac1da815502ce029c39492b5249a05644b7896d12e2151437b856d0b3d059e176803308d20634053822d085e1ca4395924d064e044403f80db0006056457680df01c228440b38ac882b30ca40bc81f882ab0bb40198469072e19842788245049608ac0ef8159014e055415b842f15c22cb413e8be0856f0bb44d2896912ea09f61ac858e82b31bdc60b817915d10206018803d03be0ae4172824f072e2f740ec824b031a094403186610b56168c278863f0c76010401984690712038c044822b02b209f404085f716d625fc5b68b7105e61bdc2b680a70e561c5c19386a701be14fc512812716dd09f62fb83b4810300cc128824b045a17dc04041598066092c128818d00c610641da815904e30204116cdb71b8636f40db83d71b72174c6df415987220bd4019846904a2092c1cb822b0712029c394872b0dfa0c9c20c807f0006028c5bc898305e6044406d8a2901c204945198b5480830e24071824b04a20224122822b02b200d4116804111f623dc47c86f70ada17dc13e88f4845b238446c88e311ca034437b856d045a17dc46f422d88c2151424141dd8dee0d64977404185e60ca40bc816d11de1a3406688a903c6241c0208125122622f41a5891082db03443d0836682b30944122824b04560e2444d888f1132222c44682ed065218cc33e85f71142225437b856d06b211842a285b4811305b40b5888f1116224c0bc8d0b18260f7c0dc8d030ba633d2018c24f03b200f417282b903be0564044839704a22f74330863f0b4600c40b6816b111100c631d825104960e5c1c8822b07120c2401881dd0832118411686330cfa0adc1388a6b0dee15b411842b791121a242b688d484e31514230842f0146258437e86f70ada1a7a0eec38904560e441cb824b04a20774018422d92be29a421788d283bb094411583090bee298c4ac842f119900c6184895d153200c42fb8a8a80632344018846914ce0bbc20c8493014e275c3958d89064e01fc08880df0006036c0708a0314e6059e0928a32811300f40ef82e503b2093c0ac82b90c720bdc2fb85f90c12187431085cb076a06340b3850b04e202245458a9d12ba294c5338a93148a2a6423086f706b215b411682ef0782)) (q (ReplayFast.packedGroup 6 0x128c5da879c86e715fc04c412985661374094880886d717cc7604367850212344034351833e10ec1a8435984263b7a1aac79d242e0e7a1a8c20b0e5d0d3e001831f0f06488c29e862702710d2e2658064842f072c10b43498fb604e21a3c0c9048d0cf626a8d7e81d7135c07542eb87b22c52039c64706920bac039432f8df21bec322432b86060482194c43119490c9e3688600864b0ec4192841486172e6c2828b4d1922143c16cc45103510ab615680c9064d0ab6194830b055a426c8538d7d09ae0b5c75642ad818e0304194830b000a000c2e185c7055a42b484190a1205a3efc84984d7054e35fc396921d01d24b340ce810905b2384a156c5c7018e0304194830b000a000c3e482ad210e422480f8fb120ea0acc6bf872d243a0fb4966819d0212381c16cc1af0ab90ab6060830b0f92171c2e0832b215241e47da90230552084c0cf82ad23220b62195c0c106161f242e38329065641dc16b8ea28657030418587c9055235fc90e819f0e6207b48e24327861647548e890a50b82170c2e380c72166491c83d908b09ba0acc19343298616081c8ea91d10b82170c2e3924701924294859907b09ba0acc063908b064f47e410990b90a421c72185c30b0b8a4742192c42d03510c8e390831385b203a2185c2070b8a155484d430983722c62182c42b19490bde59e87b7106907c6384814183e207ac0a042e785520b9a179c0c120ad0bbe13a8fa51b510bb66a791e285cf47344094215842a3d22172c52703510b8e13b828085bf195432c851115590b5600e875e85730f7c0dc86ef17bd0ade23d85eb005d0ab6074922d033d0a9616a8406851f09a42af8266850306ec0bf427f803e0faa108c63b042100ee27f803a84fb0bec16f427b87020e62058c0c1016105c62278170816b169405a425784ae1dea138c5f10d5d047e006811e84c30e1c2ce425181920982127c0c31b3d091618c8d8e842f008410b41018182040205ec54f0ae9015e23e8057017909061ef81b90a86201a11bc3d30a0908d604c823188f22a7a117c5c71cd908b61038fea84570da41b180fe825f1b3409741dd84f2077210ac2131ed1084633284a7095a44120fcc4a5192d078e1288d8683bb09d486041d988a636aa071c0e30cb60dcc75241d586fa075487384d721e1075626c84dd21c106fe83482a9208506f6243816d893a029a0a2c14504ea09dc7fc4145a47e3ed2097c36b06be1af2053c12f014e159c19e86cd0ca60c140a2416b8b02498a0aacbbf0b023d7a053c6cd0ca6029c34785ff0d2605540b6816a82ab17040aa416d88da15d40df8bbe80530d7c014416b814e1b3432986930bfe108c21681a90a62105a053cdab0d9a17fc053840d0d81029e0b586cd0ca6159c18280a70cc2168c1b086250cf905ae29e8bbe814f1b342b3812f067a194c182816b02ea1b9c18e86bc8083029c02083a282d71b34329816b0cde1af20b5c12f03fa1b343298567067a0c1418f829682cf092c31c41558b42153c7af41458d9a092c0f381750d821af437486eb0dce14b40a285b30c6a19820a2c4730c7104be2b386cd0ca6180429e8305177e0e741b0833502ea18dc319866f0cc2168c7af412782b238d40db8e18824b1ebc8dd411f87f61a64289805c82270a2c1478174822310a492d80ec821f17c410840e384a6196c13c82771cf10386303849f176649c206fc3d715ea2eec2df40d1801e279c41591ef193503363e28dad0f7e46440ce80b7967605fa054c24106c626fa052c3070235028e0ea83fd016d022608f84e8806f06e41ef84d71a2a02a43e382ad054a1c7c8df86d7006e1ee40bf85e3046e102c194875881031b341dc84fd025e17fa03bc6cd0c0101b66a88bc6808306d40dd8fca80633e840188faa807b00f47d49055094a419a01ec03d1f4612b4827403d894e128c7cf403b81a20bbc25787f9021d00c626a8fa2805f00f415c82e503b2093c018802f0c720bdc2fb85f90c12187431085cb0b9a0ed40c68041007605ac036808100ee2af45618ac101122afa03bc2b905ca01dc01a850305e605ac05186f706b202945708aeb08c215c44ce83590dee15042a48aef13b604b456981270b5e051450840a58dee140c0b5816725c61d341c1832b0646029456f89d915a2116c071812d0a7e2b92052c0d1074e15142fd82811f65028e5748af1074e03447f48fc5036e3eca040c06d05720b9403b8035010205e435f815501460b9433c82ff0c7e1b540ba835d03c62ee2051c3290dee0d6422f89ee810300d428182f302d60b9415c81df01022dac5be8b7308c21bdc1ac85710146038c2da874d065e0c9408889e316ba036c052812514522de2051c5410a922dec4f1812d03c62d72040c50305e605ac15c80810e8a0c9c3a686fd019a028c5b840cd83ba0cbc19280a316d227845ad845b01c604b429f8b6e810300d428182f302d60b9415c84910222036c0408b7716d21bdc2308231014a15b45ba40818a06044406d816b05ca0ae40408347014a03340448b6d01c2037c5a98a2505fe09ea066c45b16e22dfc1d3856b0782355c11840a58a1613b427585771545020622d89e1014a2792036c2b905ca01dc01a816b00da020457f8afd15f22bec044c6f708c20222040c0350a060bcc0b582e502f20ca40aa8b2d16722cc437b8081022603344ee81f90f1e) (ReplayFast.packedGroup 6 0x9344db87148d0f09e4840467d9f5e09dc7e7467985522d2233bc31123b919d695c85be8967127442c426183920982172c4b305c90cc6129833083df0e940f745098852349a220c4290881109e1418cb4853b0a748ea40438a12010a212c4290c090fce213842481f703441f94093812603ea339c17701c519be2f98cf281c3129c070466584ea3f12198c2750661198e84980c320590c4e3e6919d0e7a0c4a330c5cb1c2119760818dec8cb7316462e92588cab3b240818e268b3b167473f464b8c963a12323c6471d95193e72a81031e01193613a84a51759192e0818df08c8f040c7144535820638fa108cff3021a3f9a0f7c6650422129488f41eb836a312c0f781eb1041058629a8161026d18f613a81f1a58607c231bce3d02063b9a0b5c6bb02d61b02092c277024918d626b90568c671b3436882a08c5f170c79046298b863e0a313c4dd19110ffe2e18f7c858f0b1c0ba43f9836e21c21b6c5c51cd908fe1fc85048307170c85b40e3a44e14f46d592230306189411f80e307fe03041b643ff8aa6056c1b6c7fb1d3108fe31280e31b56488c29e80930306189c29e8dab2446060c049844f221e106421d8841160238ac88d8ecd047e18841ff904300be170c0d7836d2241189691386248c4f10a4882462581c6488c29e8dab1cd6060e064818281c7489c0714621834601d4222456b87520eb41e9849d0a350e561ec8606828309d40db8140869f09d4961870881c7488c21480e3072a0d3c91181d90a7a024c6d5843b0ad610647538eaf1602084c75687630b863aca2b5c419210e423c58085f3211a15ac61390908b03132c0804395869e038c6d5844f1d510d3e0718e60853b081c8e540e38b0a038a107c2a90729038e3108093069e36ac21d853d03b2488c071820f01823b7c7648e95042604ea107c43b0aa605440ad8ec91d2a0a9c26b8bea8127031c04940e3869e488c20c8dab087614f431082071602024c2a9815b012a16042b5904701c60a7410745819d9e1fec74d429d8902411c071829d098a079457e434fa44610643108dab089e07647758ed90be6160495440938a7a36ac1a7831f01260592310d223085203ec7328e671856397230ece9502770a9c26b871c81f714f46d580c701f604ea0d2c0c10349161621492228277031c18f813b0b0a1b0a09dd289063e1f6409d40fb8a7a0d3c944831f000e03ec09d46138be64422303c4a514b517ee367925e8bf3170c85045f78b963d0a2f5c5bf0b7347d491484d518f516d61ec85248b5f000c1c545a7887634da298c5c9214112160dc858286db0acc26e8484847f0db420984170a6208fa1b6c45105b208fc1b645a5903e3e0a2cec1031bd5163e2c78edc81fb10a42b78bd50a3a10ec07e45998ade2f5428e843b2411165e2e18ef28b2b170c76a4593894a26d22c8d073102221ba2c7c5c31dc50c2e21585df0615160e10985f32465160624e84a3014e3bb22bbc611014d15d600681c08ae717cc109880c8ae33dc40818e3c8adb18945df456b882e170c2b3c5c108fd158600c875e8abb0af4133454b8fe61b62296c2ab0a5915269578d3a8a8f0aac5c545458042476a2a1c4a70c1d14be8ce8d3a85c70c44359417b82f60b8a296c2751715146613a8258819b06dc0664511842613de0db9232808b01143b740cd819a13da285c1b71051140e0da882889ff135463044f587be0fba279c013067d13c63f9907289d313641fd436f809a0dba029c0530fd90b5e26b82d6867f135419f43fb87f6216a26dc3d9163512e62df9229096f13543e7430f893a325a0a0c1411b5d090626b824082d3004c3ba8013061e05a443742f7894e0a0c59e82f71b4a1d943318cc08963136415992cd245a29b2257cb15196228ba01cc1af00710dbe10086b485bf0f645fd413f836a48bc40a9191237e067459d813e84fb4a5c6a6417f945e0dbc0bf4029838e006c59f8029035909060858240810f2f940438ba084c30a4443482df04c20b2c13e833b04d1127e155810b0e75125e2538c96892b06741eb8c4080bb144c287805c87cb0f7c1f28ed8892747640ce4491978a0172247c51d062247fa19ac335064104762d9811c86a718c422b42e999c204ea0a9d1f91ca103761a980dd02a60ba2246c5850c15121690d819c89070f7c9088ba088ff2efc2c28f5e88fb0d7c110447ba43a46aa23ac2a91c5a067a239c00d071511a670e8e47036e3832233cd2708cb11c45ea41438972212c0a183b488bf00440414441a3ce15bc220860285b3112416c44598c0617fc220c34514f50ad615a8bd488671744899442f8b42168c26144258a4e125a1dcc00307710b961728414815f02bc083442187222fba20ec01f0b2d102e0068b8487a3008c1e8440788ea10021fec01900c10fee427872125990e8e10983a2875f00441d743f7884e10821f6c1b709290fae2bb857f081d0e6621983f7241d0cfe3fe881107dd098e061815b10a604d4131833f19bd05662958416824f049c0ac83990376435a1e0ceb91b7a06e476e43bb84d60cd413342e58a5e0b921d3c42d084606a21d1c2b3103e245c3364399836a056214ac1c3038a05d2124c1c3038a092414a817487270f5c292438b885204442b783bd19561844261406f877601bc1dc43839a2a2044650438188a61cba1bec5cf1dc5032e065824686f7))) (q (q (ReplayFast.packedGroup 6 0x56c0328fdb00b1062e26b8d20829f171c85841218ba242da087c18b0476043c2e88eab0476166475940ab82b6009409080af0156114427240ab804a056c05880b5015641220a5c4d510b5043e0a5810f20fe423c071818901c6431418887a320523d0c7578d63079d043e087823b1d45043e0ee80e3021e053c2e1812d218e166485c414f821e084c0ee814b0b8604b411d814f0622484c1548eb2829f424c2cc908a821f0efc06580e3021e08fc85f410f877e032c8fc831103ba08ec214821301c617cc0a58bd50ade01ec21d851d021e09c43158465056a059c0a7823d08ae0e241c8842509960ed4190862d19ca0adc8168b930cfd09c621491e70c061b140fa886a847f038c2c18c3103720a9c75a8e15068240ba0eec14b047e41fc0ee908e847f052c11f9075099210a41389223210909c6214831104b61e543cd919d23ea03f45c0907a847f038c357814b047e0fd4188842904262e045ea856f0aaa10ec28e810f0b8609c21fac23b1d4907767dd81dd01c60624862828ba57a1c2211fc23b1d46038c106c56f049611020d4c2a71a2a135c189407987a601e20a5c14b012606242e3820c82970efc12980cb0b86024c06383bf04a6032c14f827105162eac11f850517360f4c1fa849d0352052c3f390b283531f9c85c414b82960f3c0d4907b1b2a40720d4c3f30fce40920a5c14b035214cc25e428b9d5e0a7c063809304e2062475a809305160e821f9c4dd07450e867518eab1d1e135434f428b85163ebc7db821309aa380c044428b8db606947518eab1cc213541458d211d610a2e14582a30cda213c4289229243a0d441e4428b803e056c0638b8d00ca03fc1458a7684e342dc759850517360f4c24e8d95205a0f3c7a2420d84a2031c04983a10ba20fcc10690bf217213d470a420d818e094410690b11d5a476c2828b9b004a0f4c24e8d95204d083606383a104a215bc5ea851d087608341ef83c50f9603bc91a82710b3242ca138c6db0c2a09c431586c523cd08367088e0d0db613545fa820d1bf20c343d6424b856a092c1c88a7b08490fce11d8eb2828746743f980fc825b10a41f98142819704b406590790b6f038c2fa90ae819704b433186d920ea1b7c35f86df20ee032c83d85f5210a1b8c84085c9014e420c24e9073103616da371c20720fa172484184d506aa1a0c1518b3506f51b7e065907b0b92166484140cb8bea032c84246d9825a038c36c85f521291b66071829f0bea42fc85c86d921460f5c3038fc08db3038c35745918fee1642369c3d70d9712943f346c998da3efa357c23b1d690b96214800d07320b941de46638a9a17cc83f454d81c606262fa85f3218904b60969089053e42940c4909725563ed20edc4a51836051a0c4c23b1d5104b609681db0a9a06222dbd0771a923eba2a6c5c90bd6420a0edc18903b617242df84850b72198a0edc54d03b63d047dc8ced2135076e2df83931e763a9c0ed81031c1115362f585318b923d141828eb2890b16fc8fa84d718ee34da15fc2bf0d5d06260c484850dc64232242cf3908bf0c14752418983120a7c858414382862f520edc6cb0a61062614f818901be42620c4c29f0a9a3cfa096c6c90dbe04b4844908d211e084c0c490870b6230e461884cb203e0a8c0328f3883131b4c2ba8e06825b0624063812d1e82040c756412da14e04b484d81db1c1d093e0638aa9059e007c0ad824f0b6d076e1ec8b1b094a3ee2096c0c72176084c384921d033e0a8c135919b0f0a084c18681f303ea3ab421584bd025a117a0c4c1892152076c84e83d70b6230e41f784cb2052430c16780651e85076e0ed85751c21076e1ef81b90d0e082c7a185bf105248a41518d150b5240a20c4c0c70312076c84b8709243a16fc8fa87690612382c79e91a3103a12945fc41db890a15d470541898dca1b64063818902063a9c1eb85b1187230c458d84cb054612940328f9883130f340c485b1187230c42c184cb054606e40328df88313084c0ed8e0907be0c2424181890ee610ec91484131612345421190210dd72a7c20e46e58db2031c11182130dca3cec61c8f250dcf158473046e583b60f346e7818987be062236cc6e5018e1b642c58481071600446db46e58aea084c3698dce8dbf1b2436f829f2112423429c856f0dc7037c84346dfa14a422c8598f3f21621b7c84c83d70dc6383418485250ee51b8e06386e1802e1d7c75546df818e162c70686d984261b4e7018482874f0b641d384128d970ae491746c9a0ea41e4063829f20f61b2436591db1d451b2e35f9077163612947d746c9a0f641f400086c9038241da364c001187240740d18f36886f14942df414b802210dc0a546b9a022029c80a44e9855613a21a2c3450bfd1a2625386b880bb01745ed4491801a0fc400e84bb092211e434446c79cce068c74a46c3894a3efa35dc4a525511ae613c860e8d6f09d48dc469d8e621a72359c4a51fa506fe95081bf206d1abe14582668d570acc1fd46a59c124274851902107f63eca34fceb507463aba34dd09d214640841d1c6db07451a4e69383bc8d0f06e4919467d85562e2c3ea87aa8a77389442d8e20899319f413a868682d7297429d8aa709921b3c0b5468f83a24852034c31100d10d6e36d835a82ab297429d81548d1b0c442fa91bc853f14e414f468b8a3a01a2344c0bb072e) (ReplayFast.packedGroup 6 0x3cc79e85c51e8233ac90e8f370612373a115c23d041903ce08780cf8ba63cf2043c4ed0a0e033c011844f010e08ac25c80f32116081c16a8ea481e7113c2468b4901e6113c2e7876d06fd08ae06081a30e5e1074121804704560882246d0b921461db47e04087819e12348458fb11c0e41d484384a50426021c2e2908c891b033c24680c1021a12e2246c0cf235a051658e801481e740948fc907a819f062408790af20f21524109857f214a425c84487fb20463ed425290af0622382c24680870a3a14cc90990a723ee033c151826d028a1b1407984c88a0f13b42e9810f214a425c10385070aff040c7544507821e425c85282071ab2141c84483111f6a00543e1851d028e1fc491a85d100d642b2283c5d3215d13b6283855509d91526844907923f249da276c10f09da03dc2a4457b8dd61cba2a4d08920f247e48118521879e3aa2283c555021e15142e98ea889db03dc85742bd870e0af2271c3d90a4a166a1bac0c523490d6e064853907360ec422b857f09350af61cb82bd02250ce61ec84a50fd10ade2b78c7d17a9048626b8120855b2f5403d844108ca115a090d1f10b72213a087c0f9019203e40878339021e03e409082ad040e031c84542ad818e421a090c0f902420adc10382ad01c60d6a156c2070be642dc1ba84dd0b620ab21bac20723a90ade087825301f20adc8e580db0ba20dd215bc10f2132048415b90a109c60aac7d983130a4234aa271c10f239603e2090c0f9019203e408781210673427410390b28243043c07c8339018e04821adc5d120f50486103908b21720a748fc812120f50ce608780f9213206248e58ea70b4e2c220b5c4dd06b505560aa816a8307060c19c44b9a042421c85191f920ed12360d18067002911f61d684458e960f2221bc4dd06c50fd629c84990936141c276857f07350d7e1ec8436867314e40ad85531701019e0ad8853088a0ce4033832106be02821d0c5390f8503e612880f8830714e43108b8081f303e40c18f4302063aba0c1c0f9030609c63708f3e8307060c07c810f04e211f412983bf091a032c1fa80930742170c75981031e890e861d081031e6e0fcc7a3448d8be6123426b801b0ebe467c73c448d80361d7c747447d9e76040c7534271830603e4087827106ea17cc23e901f09ae30343fe447d87ea1fec79b81031d450fd679281031d1d0dd6810908720ee47e407190a284e303e4087827101f2006c2f981830ebe171c7478c391d5909c600d875f1d4d060e0c180f90ac23aaa0a5c14b122e2c5a0c1c27104a60efc1fa810f01f209c40c180f906ea158473c8eb31cc2129426a880304c5044e089826686eb0b2c2b08019077e001c730837382b600fe00c803f19860454023837309c909c613880f90ac20dd475243f58b86174406543758032001c2b083751cc239e40ad84a505fa3ad418885d11d46084c90982a300ca00fc26580471a322cca1bac5f31cf207e475942fda44614f42a94271821e03e40c1c5611d4d03e608780f9213a384485981832052334465b418381f23844138843b021e427469d919d1e863abc30a818284e303e45848eae8307062491740f9821e03e4138809304a617cc1df82fd2132383481290b907b20dd483d80cb07e6060a1bac5d1010a42da17ec2710126094c1df82fd06ea032c1fa84d709c6385470283a30b86384a1fac5f307ea37e21bac5f30ba20dd42718c390b8e383a1bacdf9097240b217ec2710126094c1df902109ae0bf483b80cb0d3617e217ed0a32042135c70483bf0ba213ac85086db1f661a9408582a306ea12344d882fd04cd0dd68108e091f66042c133826b082e0bf42bd89b084e309c41ba847d211641ec81280e323f242e223ec54901c636ac911847d1c0915262718e071c2a38148fc8df889c717cc1fa43758be60dd48458e0d204a048425ecdab244611f621d84191081048685c83110be6215c090437587ea37941ba8df887eb0f641fa91af1f310fd61ec8d4686c70c441ad42718be6426481082710b4e36aa138d0992042135c84390a3062247e41ad90770ba242820a7c4d5011103e60878271029e024c129810f077e01640658363015a170c21d845108fa132415183f51c1a03e483d43f5897a0f2469d83f4897b1f343e887f3243a2c5c25e44c9803e056c48a8064897b3ebc84184a520e511f683b90a3042613221b1c1a3021e0052131c01f02b6027c20e824304420c641b18262829f053c23e8dcf07b21494113447d821e3cea152c0e31e6d09c679d85f31e7e373c787823987b246ba0a7c10f029e08e4056843b047218542f982712116426485c907b164e0c4410990b123a6060a138c43b04721854152847d1c0e37947028271094a084c9098b3306970a8c1a5447d8be61522152c43b20ee38248518213090613242e1909a815b007c0d1815b013e107403380ad08fa04d211cc0150345053e2f984bd0c2a068c584843b04724264593814e847308e421d815b0a9237942528b33099613541528e12847310ec27182388c2b488c29e862089c7082c21d90a30ba2132615b8089214108e60ad85d101420adc03392070a3a08e225ecea71b6e11e421d854888f3007c0ad809f083a2a7c23c85de87eb135470942b7a13213548504271861a0c44429853d1c2902f623c80bd083908fe26e86aa83bb138c24d40598596)) (q (ReplayFast.packedGroup 6 0x122c26a905680d300842e885cd0a8a162c2148bd5041a02d421d833107a601a48bd84be80d32f5421d82b71d3a3a7c2f992af176100fe2e88d590596056c01f8058809f013c9664067a0e2414c0fc8fa68063378c7cf803119a900be2e68021005e171c03390a922ba444c8b38ff7062209d412d8793237e12a4720875f1dd5019e2e8810f0b8e00bc033807500d202bc28e80ab200245ec8bc852d20c902be3e18230815708ac04a844b1af62fd41eb843b19a502562fa914a80eb44748948fdd2212449425285f519fd01a60ad85c7004201a40818b09086202b422882d9099204d416880ae80d3056c03385c71ab2008400a817106e60b440d581450e5e025c20681e3068a02aa033c5c7004215142c5807b08522f5410680b50c220cc428a80f4805f174401785450206021c03385c700ea147404a8069020102562f985bf0456048429283d71a6501d60818d59082e10542288075027204dc0af809506420e441c782db03c2058a034c159221e456c034915882b318245d28119222e45b47fd831103ad04668e187f3170e051c7d04101a20644ac7f291351c624134274913280cf00bc3048d5902b6019c29984c905820b442e38431015f07fc055c0210356180c0f18096805f174415280ab0c122e943848731005e443c8ad915924aa416a017c0ab0b8e0a94057858b0c122e9408082310a3a47cc24e8119046214ac16c840d08920564017829705f20e1c18f81cc805f196432b802f03be145430186430412072c031415987221b5431c85fe820318245d288152352470c27584170826056428e841923e6127408081199a5200f45c3913282030c2c3048ba50202085c08c86950ad6440c1719134842f0c0410b81748617008453c4301804206ac81c410187220e3c36a84e117d903d632b8619052e0e1c17c8301028a02540b140ab854a056c0b8851d0a5602ac18582d9022a040426580f509163b9a185c15b1ab202ac2e8803f03561cba152c2a5015e162c2e3830b0ba210ec30482310a3a0d0c766860922f6466c91a922f233a0cdc1f383b3164e45ca19bd06920d60c44035423182e210540af823102720c8419d833708410c2e15280af0ba2104c20c86090b8e162c1d1917b06163a641f38af51de50f9e89d925122790e8e20b851d068717cc115c5bf23ea08aa0acc159082e14cc1d340af8c1235640108015016a16ac2d185c708522f541068611076a0f9c32b8619052e0e1c17c8301015e02540d6433189760ed218fc095028902d605a845105b20fdc96340b5816a0fdc20942d39692401a115cb29091608ac31a42a5810e18246ac815b02e21474299852b015617442c5837305460b0416881450b8e0e9c08a80af0202132c1698bdd0d0a03d4245917b054a446c88281ef19fd0c2e88d8af5220903d68fa82268157056c0b885330ba2132416082d1015605142248391017e03d2152cb8b236e0c4419840ab8ba215ec2d980aa84e32c6c64b83d71ca9098e57a887507590936593922f0a5e391a118cc810fb60d0a090c121228644ec71c905707be35ea090c121227a413c21b91048243135459487ef233a08c44038e3b1bfe04847134231a28a441c0909050845716fc8fa91f3094a122c26b8faa82e3154c20a414586420ba209ac2c1022e412204cc09f013208c420840af88d60cd409a40ad8b4216ac27280ae810f02b4304829f010d02b630480ad054a038c6578f370c120c7a056c0ad1e7e02b40b882a50046021c0b280c704e20512056c0ad031205c404380c7054a398416a85c5061505c6152817302de01ec2e2822a815b0a9418f818904c602b42e780db049a0dfc22780f7214205c45fb437f89b20e8a126c0f7049902b615280ad1f32113c07b876d204102b6152831f010e113c0564263810e3f04842844f042602b4817837f098e129475a823b214502b606380ad04c5107660c91f2863f174c15242bba5120c7c3c182bb0c66107a152c2a50126021a1dcc01b0ebd0a960878f3d054a021c12982430196170c087824320f2084c7da90a5212e129410390ad098e408c00f8491010e043c1219079214a3ed484b84a5042642b42639023234e42bc36d82070be20054056843b08a2186c264847b10610a960878243010e094c06590af214a0a9408790790772408c3e483a28773043c06385208487043c85790a50486425c7da85f12555090e0878f3d0aaa0ee20eec0c503b9021e1218347010d0a962e190ac8487107404380e3048612e42e982a48973113c2e9907720f61db47d7424384860ccc20ec10f010e090c20e90a5212e081c0719079003612463af8ea8883b043c20e8f3c810310a4040441d88e6090a185cdcf1e1e3cec2468f408487021c25c830b083a12440718e0520fa41dc12185f30ce912e62c2808686171714185449181c641ea246c4a50ce910762e9830b8616043c79e430b821e021c18580e320f10c2e0878fb5214a0c2c84b84a50be6382c33a85c7214d0c2e087830b1d51021e1288086877300848ed8ea886ff173c863434387220d0c5f7424d84864074901908284873ebc252907682e31b0c85040f387e2208c0b98170810f043c04380f31e7a090c02e8f39021e3cf412680c10dcd093625c810d05aa398202ec01d02e600340d283f10476001c5ce83b900ba124405d806f049a144c38a4243821e) (q (ReplayFast.packedGroup 6 0x8ae7c885f506221c2439881051e39078603f822701fb48a48fa80fc83770d7c115416b9bae05ac7b2417b8a7a36ac2e685d108fd04f62fa8e5a80e70944039412587b20e6c5c080e58876106457b4073827a01fc0dd819503c20394039868d1f0901ce039868d1bc103966e98f6f0bea0c440bd81252376399c7b381f50e6210c452580e483c33dac42f8f81258630b46b541bba44610640dd8277046207846eb83d925861f141d441e184ee0782118d2271ccd08ae2f58f6c8377489c738416b89c63e12072cf6f02d63da2039c3d904ee039417584a313d60b7c65f81bb0f8a1f0426687310de646ec0398812827b04f403f416b8be21c2209ec3bf0b0a1734156413984ea3c8a067ce5707b2451203fc0cf0ba63d642e9816b1ef60c442fa86b71e2d015e02b807e81b3129410382750e361da48fa80d701b20eac0a3813d006a147409c830d05dd085e2fa828a841b09d4392873101b2041409e830d06f247ca104c211040e3f920f7c42b170105ae2e9816b1eb107a62d6925e83c71734775416b8ba63cf40f18e69047630940b541e383c63ddc2e38f731cd2091c1d783b91ee23d8c6ea864d1e2d078e13b8e69048e3dc411d8f6303c34b0c25041d787321b3409540918b96094404841ab84f21e2a0c0cf5b040e3d5a0b5cf71040e3d8a0b3c0871f7500be2f9802e82b3094400ac5d3002904d694b8c628063021c86140158b9a00c400a85d10575038628e80e08063173409a8159221e00c488e80150be6000c2e3911b0716059a0acc5cd0ba204d4018815922aa00548ac85f302d6151c9204159800600541c585c7244e056209ac5cd026a00c4103800303020e2c8814181826a00c400a85d1040e1554309910d192e16fc242849d23ea47b4053874f221505f62f9852c80fb135c2df87fd245201f209ac0310232081c00a85d1026a155489785f30b8e05f48964135802a174408c82070aaa04d42f991490302451c0d5882f03971cc419e41ab840e030482941818ba2081c2aa914909aa000c2e380a7227e1ec47f5849d192209b483984c10f020d9c3f6850f0a26414c71b91bf255a0ff209ac5550b7e12142e882070b720bca090c41f035900c600a81210062443c2e3911b0b9a44742f9813502cf44140c08cfe826b15147664031824200c400a816b0b9a455409a85c702ce454a0b5c26d0a4615dc3d841678be61c246d682810c6d00c60908031002a489c00a85cd0b8e056676d8ef51d063bcc11383d70be61da458d8bff093a029c77b412b884a059c8f341218b9a0054018812b0ba2171c0ac81212226440c88882270be647d440a8fd70eda051c21384510a3a3d7c88a41218b9a05ac0c081ab0be604820d5cfdd224a1b4c8934121824233fc0818ece8303127405381ee82d7184c8869107245e13548ce88070ca904862df81210b6a12946f441598b8e174409580310b9a00540b581ab02b217cc0c08ff682b305646948c1e835744bc89685f302fb44cc7f2815904ea150c898416b8b8e174409580310b9a00540b586a102fa17cc0d5818184ea12940c08d6b03d22eba0d5d00920260f5c6368bfb093a1ae20c0c275094a0d340c0417d902a470c0ac91a90fe6098c20c84150a3a465c0a3848b09aa405a0b5c031002a489c00a85d10b9a05ac0b8c5f31dbd05ae0ac8ee31cfe058e24b8ee082b3029c24e8c91098247cc2d1851d1ebd05160ad82fc8257173408cc10f010e42a207ad1c3028648ba018c585002b174c2e68031018e0052018c03122f604d40ac801501ea046488791050ba2448426e85b10b8e477a08cc015006204d48bd811901ea1744095863d252904ae188812b02d618f4949412b90ae456207ac0c101e904660188135002a448c1a7929a8123021c8594083810e4272018c5d3006101f624e924b173900c600a80c7028a00c400a816302b2081c03e91032056475a03ec3110bea000c01087c3161210c4095808300fa07d4048811882c7051400a85cd040e05648a591350be616fc8fa87c30a3a174424584d522a1057e26a84d71d3d05162e880150b9a0514103800302b23b243638ed91dc610dc76f41598b5e00520a2c015040e000c1c58ee480631734018413787b2371a09ac10f2149048658d8cff1865046640a817d236d040626c83628063043c01840158ba6005207ad06b20863e8c18886b6816b09d4057c311065902ae1ef881880d3135419c40678216263a01fc5cd021d00be2fa9128802b173401785d1007e00545d280310b8e019c03480ab1fee45548b292a5225d02ae055912b22a63fcc67587231a5a18da055c5cd174a17440558ffb2266089c2528769083a0eb2055c5cd174a2e1c901851d0f863a042528ed880d32e94830905d1f42416c826905f0b3604642528c2e80cf173400a8ba5005e174401f85451d2e3b9c777856f0a3a2e1a018c24321510056017803f004235642e685c700d200c48bd80670ba200543af8ef31df213742d88eda802b48bc8ce8015161210ec1d9824d2275019e82780df20c500c6017803f0b9a171c03485d10062019c242809500ea347495f40758bea460a033c44b00cd00c6010802f0ba200fc2e38d5900d200c43af80750be6121203ac5f30ba201d482b8fab236241b203ac4d51d363a540a48e768063005458487c3087614742f98bf50062470c8f987f3094a) (ReplayFast.packedGroup 6 0xcf40d08013068710a408880ed077a130c21785ad19561b3c204840f06a6479a19ec0af025a0b8c107801303420e2a107ce67068e07646d5843b1dc23b6476f8edb0426083c241858e85c70b8c057833b843e3b2205ec453194a241405e857a81e310a408880f101da0ef4233840886631434195412d825a0cc4057821f066d0ce61098686866f32bc7334331815e04b419882511d92004c76b8ecd1cca068c2e585cf1d263b441bf8ed48663087c18fc5cb1dca3b7c188821323a60df2140c2811ce909860098261245247d41c18efb23f23bd2138cea104e23a720c3ce9523f23b7a096c31f030e3994096832d80260e2a18fc187060302bc7644187815e0b8c10f80a7093a3b647338c91068e14f46d58edb0bb210ec0c38e9485c702bc171821f8852087a171c1951dca3b641888e6706020f0476e82e31d2a11e421d845306b2120a180c5c31dc6474c10985c11dbd0bce2568cfe815f0c0417980af061336fc6578db086030bcc6dd80af05e636fc2e58dcb1b8a0c4410985cf23a637220eec53703b90bce17980af06023b2c6578e6486030bcc18085cb0b9e0c242e2831f05521ed43d9431f9e0a3a2c78085f309190c2e7398279042611d2184c251195e39aa180c2f3015e0d1c77382070ff63a5c1808dab24460bf4236815d02b6115a180c1d91cd10bce05782f3027239f476582511d9a129433a85c51d9d0bce17985cb06023a3474383110426173c8e98e8a8603172c12883011df63c1c25285f30cea171478143018bea0c4418084a50cea172c2e28efd0b9e084c8e98f0086030c442e582511dea084c8e985cf1df10bce1d28ef10bea0c4473482f31dd6084c8fc8687080a484c74b8ee923a6000400182a300ca056c0c18eef0996137c07f8ee7232a0cac5e18eec85e739a42fa8ca5083204d407ac5c11dd102be07a8347015d08e668284ad169d03d605780f51b7604966e581251b6105162e48dc4824b14e40c189051b6a47e46e240f5824a02be07a8207028a02ba07ac0f51b8203d411c85f31b66181c1eb8dc50b82370a11cc0f51b66129458d8c9707ae37242e18dc281eb02bc07a8145828a17cc77a81d91cd505161df82ea81eb03d41ec86070be63a1c2e48e8b1cfa0aa43da40f5815e03d411c8e7c81eb0f648d787fb1cee051472e40af81ea3b3407a80af0bea3bea057c0f51b823bec1888e6b05e602bc77c42f38b923bd410986870b2d02be1ec82a9238a02bc3ca83011d3103d617983090bea03d2184c2f31cfa08e46dd42f3861217d4179860707b2372a184c35f1b6612943fd8dcb1b6a0c448db8db106961ff2180d19d23220d4469d40f581ea0e5471742f38bea3a32177ce9b1b6a0c2474e42eb9b820d7c77342e3854e124a16dc55f04d10b662e49150856f001c0138e6881f703ec04a408b856e20ac90f8b090116326a0fdc5351ee5063e0fd818e8597128c15dc3d700ff01fc63342b781f62c2464d8c9f0f850ad60ad801f01fd0ab634e833c854b084c7bf42978566140a09dc43b02750a067378271862219ba131d22f23861fcc8ce838284c31dcc3cd883c80bb03cc02e41bf84a606fa126c1c704c1091e00a8468817b16cc05e4059818201620c1c0c10305090e0648f1e8463117401f422b802a41ea0acc159007d0436128810c841b05dc01f4015802a00fa0f0c1e104a23cfa0f0c03f1e6e038c1068f3b040e00fc79b81e11e7a043c7a385f50376398479c87fb1e4a15841af8dce841b078479e810f0b9216647a241e1810e17da0ddc25301c905ae2e5816f0a12171415a80b50722155a039c073019503c6318844081cb1704065403f84a2173401f80c703763dfc2e98f7101e20e940728e6b077205aa0ddc5cd0ba203c407281bb195216fc3b4820703c23c8473984a50772171c651827083c332a42f5414989aa171c7c381491e3906ee0788207007e174c7ba80931ef617c473483b91baa3c5c25286750b8e3dca095c30d03e503c60958f65025603c40dd85cd007e024c7b78f6903c217c479380c31cce0ee42e38dd309ea3d9a0f0c0931ede3da42f8848482fb0f9476e40958be60252095c22b0ba204ac11d8e7282571664078c5d31ec617342e88f751ee200fc7bc80e501e23ca4061802523b639a2078cf7b0be2480c24e8b9b1cd10396049803e816b479c232812a815f13740788a5680ff10ec5fb40738b82043a01fc07f007e09440728073015e06041dc8e64815f1734057807302fa02d20ebc275258502d60eb8f7f1f0a02d478c41d7840e0ee465487091cba081c252820c82fb02bc039807f077e36ac911853d0762115c2c381d7040e03042e88f7f1e323cac0be8f8283af0ee42a940af8b9a03947b48f571e2a09d411880af1edd06ee2e88f6c81eb17d47f140e58aea01ca025c399001a03b408884290256075c2fd804a80e7173403f83bf06b601fc0398f5d1ba203d443d8f5701ca138c7b040f580e63d6c03f8f5d03763d842f880f48377488c2158e64827317d476b40e59b56039491140d98fa21642039c25100e601fc0f080d91bae3d940bd8f850bea0d7a06cc17b048606ec09c85bf01b217ac1af85c91ed903667b480d91e3904e62fa813903e106ee2f985d10375090e6f083110bea1c2439881051b9907860f0822b847639aa0f0c07300fe07840bd822b0b9203d42fa85991f2d))))) (q (q (q (ReplayFast.packedGroup 6 0x3f946f68d290cea170c7fa40018056004c019800100a63c2c7788f070be60982029c013009339d405e8052800301242fa80330056004c00080a9016604ac07881111dde3bac776815b0426465c114851d08760262088c4a501aa3c2427f8dc681e317d477181631db102ce009800315520b3c14680f1022201bc0598e6882230b3c5548003016639c2078c2cf1552399c059c0650502137c19540a9815202cc08f80f11dde0dfc74b40f1894a057c06a81370fd102a62e180a91db23a5c6df87971dd102a62fa80f1094a037c06a8efe809300cc01580130b92012204ec18b1cd101262fa80a9025500ae019802b00920274076d0191fe237dc7fe84a305be0f6480d8b1b0b924b0204ec02b01da030c04e40ed8066012401580539dca3bc46e58d431d4101262aa829f009200ac019826d00a602768d28e7480a73a347858ef11b96014c750402b818e00ac1474049a08a03b421481110bda1a4a015c0490066087c015809d026b3a2473f8e811b660b7c745409d809200cc10f802b013a04ae7388e691b6239cc16f8e66813b00cc024821f0139047e6de8ee31d2a08fc76c402b8bea170c015811b9d0e084c6d986871d0900ae015809d8bea469c003809d016503c66de8e9504823b72059cedf1b8a3bac6a18e9c813b084c917870923221e1c0cf89f3054607d4095826a80df129406a402b832a00ac73382b71ce20b2c736404980921724019829f0b8203c403785f5030e3c8478d867b1e2901be2e083cd098a1724144863f051a469c4828ca508a6046c275854f0a36083c21183a70afa0272024c0330b9209b42fa85c100de0124054c90508a6147404dc76d17123b82037c5c1053e0442024ce71094e0772019c03304e60a7c77d8033023e0a7c01982c3052201bc2e585f50c46000c434826905460c341ae8e6b1dea09c42278213033e1dbc3c281f303ea1ad405482fb013605d4059804880df00cc037811f8016188a037c29f03d200cc311806f000621a41518c31053e3bd2037c5f50b82068471e8f7122a6329420c8134806701bc019822301a2059414f85cb22f6401c8bf84ad23861bc408f4223811600ca0b2c00f053e094c0458165048646b478c416581a2022c2e583090bea34142568799023f1c2490e800f053e031c3b082d9054a375c795819f167648c205dd15504fa3922019c0bb006602e6005801d02c900ce14f8efb053e02ec2e5917b006637bc80082130d0e17147ff4033853e02ec2e5917b00de0a7c1d284c50066172c725917704261a1c2e291708067172c0ca84ad04722c6c20c8413089e111c11182a5017248cc47780331b8102ee185829f00de3bec14f85f505d501be0f4806f001e08ec14f82e280df022c0f44055803a002c0b983f101e6208c037811f0a26015405d430b8016031c8d1829f1cd507a614f830a8223004c0768429022210240f483bc8617087c76d40d58bea08e46829195232e2c6c3cc86dd09a2133428f846101aa0cbc4ce4309801e0a7c16c8f808603031c3af42e39eca0b660118164855b040c1a08f2a850f005c0b24053894e014c67c418b9cd6397472f818b1ce10a0600f8ce502b627b2138c28d06290986772827d1b95083e0fe855a813b05d405f821d01390776736860f1ce505f60be8dbc834b05d4100868e830f05a46428f6282d33d8c7b986751ba9051666784e682770c641354139803202bc0058ecd02723b2c098ce652346081c76481a500fa3a4a096d1a31eb101b604a820722f500660578019066601b42c2801880db0064057800b034a01b4138812d0502102c130412d9de247e4775406d803202bc0d285c90ff6397c74b8e9f081605a474c4019803204b40368336825b02bc00c806d00161d4c2e5818680db02bc00c801d001604340034019825a006403680af02623b7c109800b1cce0d1c6d581a31db610ec30e4131803201b40ec8e66825b3b64036c019015e04c409d81450be606543fd806d1d0e3bf474e83d70c0e04b477a406d801601b43fd800b041e17241564145827602bc2f9800b0ff6170474e81dd23f504ee0988019015e0a1c0a2800b01be3bcc09d8e6c828b002c036c06d02890a1e05785c1068e0a1c136800b0b860ab48d1820f040e0a9c77a8e2d162d0ab673582ad1ce5083e8d1820703463a620eec207246d04c6057800b0ff63a5c73491a306ea081c773412d83ba175200cc0af001600640968b851ccd04b600c80af001604b40988b851ce904c6057800b0bea04c406f8145970a39b2098c0af001617045c28280825b002c5c28e68824b0b648a54019815e002c00c8ee50bea0c4433784051dbe399c1058017234624142298131013d0066057800b024a05142fa812d0342081c3fd91a3000e006472f41a181be3bca0a2cefb1cea04ee10391a2825b02bc143826d042d0496057800b1dce081c8d18e68815f04b46dd8125025a02bc09d81a11b7904ee092812d015e36f46e08309002605a46e485c91b8a084c6d881a31b5604ec6da4125825a049409680af1b7a05140098dcb1b62172c6e291f9034636d20a2cdbd002636fc6e58dc1062205a433781451b9104b6096820f05c603dc73242e3860204b6107812d015e172c17180f70b9e3974737830b1ce10b8e19b831e830f061c772420f825a0b8c107801303420e2c1a1420f860204b417180af041e) (ReplayFast.packedGroup 6 0x1140f58dfd1b7608dc68a404584763b32021c0370002421c844845f01f100de1288043008a00dc024912f04263b64081880d1c61012601b83291db100de01b8049013603bc08180fb003e1c2490e8111162e0a8c1db80650662099a088c1eb1c6d03ee07d8583036a37fc6c18e3881f7452482982971c6d03be3398709243a466c0778ee31dca3b7c26a83ef04261b6c3338583195a0f4c30b8681035e342476e409b8652012407d8381017a082c10c821d005a1c2490e819f0546044c482851d08a6026c2ce40fb81f6012689d80492272084c08840498092413c1c0820b02233b6c081880d1c650126159850b0b8244da01bc5c9009200dc2e181110206093a088cedd036e160c76f40378222040c01b8709027e48bc2df921d183a30846ff8e37233a47d465684d71a6e3454650848b087e10f427d851f0fad00de3398d731ae2416471d80370b864512024d13900922aa413685c3226e06dc6238cac80933b6c0818e33036a2c643b987130b86012207dc111020603ea088c4851d2903ee09f84851bfd0266625922f035e4674925805e808b0264021c2510086035c11d858b008a03ec0008673032a3bbc6df8ef11d0206d417b84b11dda3a5c308842900f602f41da860b1dd617542f485e704261b6c2268a5e81f7162c07d8111042616646e481b5033603f43b941118b323c1207dc905017a14740af8756808b162c3398ef91df637040da842917aa329421d8ef50426011458c40f19e0a1704780404384a2035c11d804309a601562e18ee88087162c07d85c90002038c07881110852184403d85c317aa15bc05a85df08360ed421d80430fb61b5434883d30cae0f1412287d10c5a487433f82ef0546097c26b805517d504467418dc11dce3a6477a81b516321dcc38991eb0b2d03ee00080e30ade11042e185c9049503c62c5824e81db0e9c2938324813300040ca81bb0131035e0008195019602e62e08118815f06d4625409981f2425a000c009000101461169000803315847964001800200640288001015e094406b40518002014405783331d9101460288099000202bc059853d177e0d841ce40b3801602cc05c40d780023b3473282071b250266128809881a309b414540bb8d9a279c10284350c02074431c40b9840249840d240b383a62192058c307031902a613c8207095a0eb464787c50a3a1c94398837080ab0544174405180a202a41288009000202bc00c800b00aa3f647ea820723463c4a028c0a90012000400c805104a23b347978e6480a3002400080190152094405780550b96184c1289105221601447ab40a98002002400c80af001602c405980b90176000476885f3015102e605980090002006405780b901463b2205cc0010012006405780b10132012c76440b38002002400c80af001602c42e080b3017202ee8878207025902e67698ecf05963b32059c00100120cea058c00900020064057800b00022e1473240a98002002c0988ecc80af003c4f382050872015c282409d86823cd204cc00102710026068800880a33494178402b818600aa000c0930001012671991371fce44ac8f5904e806745dc05d900080570a242ae4027801e063a004c00f1056022c64d89e7161246b43cf4001800209cc0638033004e00242e592c1000208ec00791ad0056305460f402b801e46b478a4027818e00cc00485cb0002003c8d6802719524aaa013c1950012172c000800f235a001c01382d5006608ec07d8215238648bc37891911ba63c9c7b5819f0216129c1518b3501ad00260458001800200ac2e580092582188c00585cb1b6617140284009805600040048623000621a415185cb18623c1a004c0330056002400086230006002c0248869054617d42e284a50b9630c477e86751b8901262fa80030016171443482a3013100ae0248e8d009200240008291058600cc2fa86230006002c015809d0b863a04001886905463a1c0a58e8a813b002c08d40519d0e0ce4742402b84d217040158f171e2a037c78d4049801200040198051013a000c00580490152170c43482a31dca02c477840a9806600040048051013a002c001886905463b946e58f03094a213204ec62300010146004800105220b0c01985f50c46000c00588690546014405485c30bea21a4151809d016502c625280b9162e1dcc8fa8147090e41cc28e84cb02be39cc2ec85ab016102e66e284ff1e0902ce76c8edf02963b8a054c099013b129491791f3255246748c8851d0832067c20882130876371469d8eea813306541e0882880a309a401585bf1cce36c42da8e6880572414652845308aa04cc11a40098002004c2aa80088003000405c802b0002002c1438e74805700ac0008033013217d400585bf23ea399c0288e691ce2427c72f409980160a1a029c429016a0ef42ed82568057000414f802b1cea002c1c5402b8bea002c14f8051018e162c04e4001806600042e58053258200ac72e8e891cfe113c2518bfd2551014e000803300a605ac73a8f2f1dc9014e2fa80010b96014c7378db104261a1c1b640538002014c2fa80330132084c2e28f2f1b7a1a1c76e40998b963cbc76f4053813200cc000801305b2172c0298e730ea60dfc72f40998b9e0002029c2d91cdd00ae0b58001806600ac009800101da00040158013006617d409a80531cfe36cc82384da80a7)) (q (ReplayFast.packedGroup 6 0x17242e085cd016e42dc8588559019502de2e585c90b82028477940af8bea0072050c283095a187c61b915881373bdc2e585c90b82026c8c2809d8b26457a04dc5cb17523bb2044c5cb0b9217040448099a0163fe480b90031f7a0f5c33983ef0bea4062044c5cb0b9217040448fff011f3edc8028ff3036e1a0c1eb86270bca05fc7d1882704da197c90e83f9171902262e585c90b82128c0448fb50d923ee2044c5c11d0a128c2e585c9036e02247fd8c371a36125413682771f560a8c5c68fe0811306dc2e584af07ae3a0203dce7f1dc201bc76d8ea70b92170476e8073850619cc25381b70c3e2cf417691510eca46fc37988150d521922037c5cb0b9217042e689f100e601bc83b90db21ba3f1486a90d7050631bc3a7406f8b9a17042e485cb00e601bc2e685c10b92172c03989f100f643dc87f86d321dd01ee2e485c10b9a01ec878822b21d61a0c141884508dd01ee2e085cd1d7e17242e683d717f63b12039c9f121c241e486990e321ce43947e382830d0631cc60c852880df3f3c7e48fcb18b63f42035cc6d1fa1018e043907e80ab105464e8412808b05cc0b5804380f608f40b7401d808600dc02a85cb008a00742b98f5c803b011401b801d00c6081c02a806b05aa3742035c04500aa3992031c055006e09447668b1d1eb50156021801d006e011402a8047808e02bc10382d50b96376c2c185c51a1901560228043006e09442e58f7f0ae6031c6eb82d51cd5011601b8b1d006e010c00e8045005a01541038f2f0b8a134c3254055806e172c2e2804304a23bd42888ef2808b09440578dc11e5e36ca00ec01d00aa3d5c01b8b1d0089015611d8e6501ee00da00ec0370086011400e823b0b8a00040ca81271895007600e8300808b00dc021804500aa172c76f82130b8a13dc76e405581e6011e2e284d31cd9011626980af0b8a370a021c0370002011402181e10b963cbc0b340438002172c021823b0105010e2e58042808b000404840438002021c7574031800200c201bc037008e081c02180d70032011488985730c8e3d62023c0430032443c1d08eca808b010c00c80d70b82134c888404381ae006401b8043040e04fc02292ab0cba3c5a022c5bf23ea076c74040438032035c0638043189606d414f85708087035c00c8ee71cd246240c183f50e1236b402180548067128c63f4019806e00cc022804700c639941d281eb03023d6c26980191e25018e62581af00c616fc035805f07a61492035c1eb1c564aac6f440639d9a134c7678e7d094a325c2ca4047806e16fc91480c90a72126424d849d099611149544033808a00dc019922f232220548df85bf0002038c0638073027e010c023806300d6006478e8f231b9a3c6c2b08f0d06fe18ba00cc5bf23ea129465090730032170c6ef85611e65006600c8dd880d7031c6eb809b054a169415640638b823c6c9558f7c808f031c40a91bf008616fc0398e6d1cd616fc8fa8e5d094a41cc2e18e72806700cc01b8045016e48bc8c88815237e031c09f804300c6040c023806b2556192c2e185eb1be901ae0638103011239247268213162e207c1518e01003e0af40328a77076d011e22985c1008e0262031c0c700c620548df80430002038c03580c7102a46fc02192ab1d0a170c2f58e8a80d718ec9179191233648d43c28ef31df63bd41098583162e06cc0d882a304d60c342e181f31df207dc36d82af00d6196c35887070805018e40a91bf008604fc22985c11de6011e3b6864a806700dc0228033008e16fc03980c7102a46fc8fa800101c6010c09f8c2d00c617040478ca100de158404e8f0d01aa3cc2037c00101c637346ee806f1bc1023e0638dd71efe0ab46c1862880c700040718f891e363df40378f8c808f16fc039800101c630b47358e711cea035472e4033806e011400080e3016e011c0638103065248bc8c8813f00662c5c72c8e5b1be601bc7244033818e04fc40a91bf0086000407180b7008e040c19485bf24520e940ca82a304d6099c1dd831905420e5c11085a900c600cc242803d183d00ce7278e0100660fcc72640638002038c1d285c30a4a394c6f88e4700de033a023c0c7016e030c8d180ef00c648bc8c885bf24522c5c0cf820b011e056c39780a10876011c2c083c8811f3bd42df91f5019a328474e4063816e03bc01680c7074a13140008195054609ac13383bb18960c6415080cd035e065c1cb830325522c6c110897908320f4c1ea80dd00c6287c099808f082103be6528419255203368238a3c818702dc00080e3027e36cc6e38dc100de372a05bc0730b7d026e1528b4107fd026665285c10832033472340898b86391a039c769245214e414c8be30996127423e4045800206540394037806e01147ab8045006e08ec7324045806e011400081e10ce606547b78f63053e3d9404c8f670b863db426a85c1042a3da4044843b1612399a04cc29f1eca16fc73392291612121421d8f27078a030c2b08d5c808b00dc0638044809308ec73a4045808a00040f0813f047610a40e78db0808b00040f08815237e010c11d8e6c808706dc05b850a806f00dc06b8043008a155488191d71d9207ac04c8e26808b010c01b82510aaa4412021c0c7006f094401b8043008a07ac32a4045808a162c71481b50b063b2c1829112808b162c02283cf03d636ea022d22f233a) (ReplayFast.packedGroup 6 0x1354154809d01c6241404790be813b01cc04c809b006601ec26a800103c2202c3f7826f0915026e03980010a6200aa04cc0730002172c2e085cd019601cc01585c1047619cc05784d31e0501fe01580730002038c11d807f015e3a3203fc02b047601cc03d80330b92170404c928b00fe06dc742409980e60004071807b006617240f08fbf1f82123c482408f8a3a4a1a03fc2a909aa29d48e787730ee209b48fa91b5071a41cc24591c50cd619b424e830d0d021904356854b0cae406203dc02b0b9608ec5ea84531cd101ce2e6802b0476172c75d8033005617242e6859904763b12037c21f0055017e15592cc806717340158033006f08ec75e40338066000407185cb0b92035c85b8679217100ce26980330b82000407180af22e900ce2e0802b04763bcc2e4802b04763be4154800101c60fb428585f5200d00ae2e48033005600dc037805f0066134c01b406f8002134c850405f805600cc00085cb00de425a01bc02b006600042e485c12286426c339806b228900ae01985c90b8200ac01b867300be45d48b9806b8bea19dc057405f806e134c0194037805600cc00085cb0b92170485281e121620f5c02f8eab006e040a02fc5c9005600cc00090b70b8242c40f085cb214a383415c87bf0a0210646524037800242dc85881e1214a017c0d781b9006e091a02fc001172a475201bc0050006366402f8517080e100491081230bdd00ae0358037006617242e0802b000242f400080e3218e17d406f402b80d600dc1038033005617242e080731f1607ac327407387ae01fc24e85250ece209403d406b806e00cc00085cb0b92170485684d322c100de01985cb0b8201cc04780370bea134c035408f811e00de8e1922f006e46d48c882a90f224712047c0010b6d01ce01980010056172c2e085cd09aa01cc1eb85bb0fd21f1c3e6849d237e1b5c8da838d00f6023c13689f50195023e00086570d0219ac15480ca80f736840db8da280e701cc01985c100f6022600080e280f717d42c9900e80e700cc9179191003a0aa43c891dc80df00cc00081e12132172c2e085cd01c62414065848f214501ae00090a70ce6458a019c03300de17242e6806b21ba13542e090d71a3e348c015860900e60f741ed807b238616fc64b87f32452122c1e485650a7e1a9c388844280f7437426a85f521be029c24e8b3308762c2475c4073806617242e6806b21ba01bc01587e707de12742fa80a721bd01ae03780330b82173403585f500e613542df81f9245247d4245851d1f960f5c57a874b176101ce2e485cd0bea170487c83d70f7a2c6a035c03300de01ac01585c90b82173403990f907ae05b403f407380e617042e681d91e9d01ce26a85bb0f9a1fcc0de406b8b82173487d85c9220201ac28e89051ea901be019802b0b961734869806f21d214f42e585cd21d215b46d5406f8b9617342fa806f0a3a105420c86bb1f8d01be43391f280d7135490285ba806717347a683291d7900ae2e585c90b821734015806b00de00cc039807b201a3ffc7fa84d5181501ee000808f0002128c03d86c91f6901ee33981b700f63fec04d8ffc80f706dc251820707ae30dc24a8bfb04da09dc15182671fc101ce0008098806700042e585c90b8200cc039807b22fa42d41f68673015e45fa03dc4a50002172c0718bf71ad6114c6d681e11b422ea413a80af22d501ce8c2809d22e100ce2e08073006601ec1948f7c80f710c407087c2806700042e081e1006642c2039c4ad0002172c2e4807303c201ec85b90a5033215640948e0d231e040a03dc001018501ce25680a1050606dc95d8c1905d901be2e085cd0b92172c015806b000201bc84c913722763f9c33983ed015e44f2037c5c10b9a17242e5802b00d600040378089212d01be2e085c90b9a172c015806b00e6000403787330ce601ec7f48fed1fe206dc04dc2e7015d01ee33985c1094e45048a783ed015d01ce0008fef21424534039914280df1354599843b161101ae4f8806b21b643747e290d321aa435c03d874f20ee1fb4141923880d701ac87090f121d63f2487783d708de1efc3e086ef0de628bc3ff81af0506279c115406b80d6438c87390e51f8e02dc0ea806f0fda122428e87c280df081c36e84270ffe06ac83c826d2196003c067406b80d626cc10382bb21f21d3c3f7919d096e387c0818f4e80d701ac7e5402b8b9617242e085cd00de00044f8807b00563f3c7e48fc71f963f4460884f10f8100ae2e685c10b92172c037807b000227c401590f721fe43bc63690e4805717342e085c90b9601bc03d800113e2026c87090f121d61a0c1eb846f0f7e1f048ce86ef0de62d0c2f287ff206e06bc1368279031a433410181fd00560b1c5c6409b8b9a17042e485cb00de01ec00089f101363aea067c2db171902de341820706aa0dec151826d04f2099c865409b800217042e68ebf0b9217340008c110f821fcc8398ec480f700044f890db21ba3f1486990d521ae1a0c3a784d50fde1fb43fe919d25b61b74403839f163e1ffc0d586451c320a8c13690c90d46002c634826521be064c0c8831b046501be037807a811344b47f28073226101be0378089013602dc06180cf0ce612b42e585c901aa109c30f88150bea45b206ac5cb01e9033e0618283095a17243048c370b2603c2061c03303c102de04d84ad0b96))) (q (q (ReplayFast.packedGroup 6 0xfe16480988037005c4144019807e011c00c85d304a2014c00d80570c463d6202bc5d304a2014c2e680571ef6006c029803f00d208147344069802e03440c9401b80a6006c01f80130ba6171c036405380a6023c2e8803f001e004c00d8db11ce6399c0348e5c811f00fc05a8053807e014c0e48009002e39b40e080df1ccd014e01f89e70382399c061822e8037011c00c803f0016006c0e38b3f10ca279c5f380b6808f094405583bf0b9a015c01f80470b8e18ec0098052808f173401f80b30016171c0e38697167e30ec4f381fd0462162404780bb007e002c162875d008d02ee31d829a816700fc0048e67002e02ac2df87691cd62c542e38cc88157174c05540b1838a0a541008326815700fc0048e6880db3dc478b8f63094a01b2053c0172531020600b922e80af1744040803f1ee2029c7b180571cd1029e1d280a70156171c03640ab807e171c34b80b304da02c400c40818ba2020405580bb01c20f5c2e38f8a81c3005c0538b1a8177029c06e40b3807e171c36680bb0166006c0e3869704620e24097808f0241037600b8c96814f127425180a6815702ac7c140b5801e39aa055c017016a3df41eb88150dae02ac0d785510bc600643158af5083227da055c0ab007d02d601f81c90157279c735408181023d947c185c7002e02ac00c803f1efa1a0c8e186f3085202d4259878c81571b342e380b4810302047b6803f00ae39ca040c5c7002e135401f80811ece02ac6e981c713ce399a040c0dd007e004c07080810031038600b803f09aa0c3c02b869907a639b400b85bf0d06470c9179229071a1bbc1e18b1f0c1a178206ecf7f1f1e05247b4801709e600fa053c0a70031035e25280c48197398c065823b1e91035600b8814819f005c2df40cb84a23d3478884a5002e094460f8f4c818b005c60f40c3802e037a00ec017003902c600b8144815f005c129801c809f1374155804e80d721a416682c5049a0dba00cc06b00310286155873a80d708ec7384047809a071c00d80b7167d006600b806b1ea6000400c8f7704a207847b580471f0101ae00c85d31eed006603580b1002e00040f0802f1f2a0efc00c825310be0a2a035c0171f2601ac7c08f6b185a325a035c06b01423cc401f8f530ff60d1c0578f948143005c0358f311ed602847c483d7010a3e4c00080b18ba23d4a050c0010b8e3d4a035c0c51ed601ac0008f53004a19a400b835f1bb901ae01f8f5303c20d1c7ca806b09a63e4c2e18f888133031c09d4095802e0bca036c01702d1012600b85b0805f00043124017805e174c017801700da056200bc0170b0a489c02484bd0b9a05c2024c5f303c500be0178049244e398c0ec836a805f012401785f5012a0ca47aa40958132012600080950a9a02540248001032a1fec2e580e48093000402485f5011240ba04dc49d014e27c204cc5f51d8d01d607f810714ee0c0c0584073998a09fa037c6d10535012603a804901120d1c0394049809201d403781e10b9a17d47aa809583d6005a03ac04900ea02241a39227002a0daa03ac04904a200540178017009207ac0c4406f802e00b419480bc809301bc02480c1001214f46d582fd0762056c0ae85cd079501be024806d801217cc2fa85cd1e0d01260368009002e00b405e8049068e01ba036c00900020daa025c5cd08ed01262fa8e74805f17cc2fa90fc8053030415a4027801e1f8c1248026802f00a404480490bea17cc0148001005e005c86281e106523ad200bc5f50be6012c7c8801710aa3c1a025c5c10bea134c7c683291e0500be2fa802f01410126025806d0bea17cc03a85f500da025402485f50be6172c89e913501322c243e1843b0a3a482409240998bea3b9204ac32908e63b9203ad14b08e63e42036c033074a17d42f9806d1e0e040c7c8404b80660282017cdcb06523782014c04b02b2012c2e6804b005200bc00485f31b8900be004801b0016071c2e38c3b167e064401782e5085211cc05a83bd19ae194451d402f838e002c0c8826d167e171c2e9801b0012026405987e30186026c05b821b1b1a0a8c1b2809f0876114407684b5014e00bc5d28095089609643ca919d07660f141eb80750be2460204dc1c701662cfc005801b0012026c0d6812f0be617d478340c3838e002c3f180b30ba22cfc2e385d300360024061809b035a086c1b4812f19ae01b40ef8115020e13942d083eb098217f432940c3803602dc8d1817b00d902de69a8cd7023a118a04cc1c70016064461d80090132016e0e3800b00360a6c18182f9039a016c6498daa813309440e3800b032230ec004806d1ab208c414d40298096013404980b70186028400585c701320ddc0c882c500a600a4135886100d9030e2e6804a816f024c02581c70b9a02862f9813c813713bc1688200813301341008b3e811f0954014404b8bea012c0478099013602761a3858521a9026e2e583471b56488c870843b08322c042e090ea81330944879408f809601fe2408032809701fc2f9808f21da012c86c82070132040c760404b8be6023c2fa90fd066610a40e7804a813317cc7a8408f8be617d487e85370f863b0203fc5f31c4100c62e7803080f7021c91d404382e6010a019c5c9005608ec2e0803300e601ec03f8099011e026c0a08f00813709d40e589f4811f026403d8073000200cc2e081e10136) (ReplayFast.packedGroup 6 0x403d40318092006c013803900021dac043803103721982018c001003600e4013876b010e012401485cb1c2212c4018401b8082009c01c82a700350126014848100ba0122020c029090201240008195006a000c020804b036e01747fa404b800200d47da85cb02cd0126024802700720a9c0018029040e012c07a8fe8809701240008029040e3eca024c027000200a41038481009209d4037404980ee009a01ac03901f200a2001c5550052000c07c80388007171c0018029040e1714869400580fe00a2001c04b0aaa01240138039054e067c1098003004e00a424082090b960142001c02700720a9c025819f033a033c0d7820b007200a426b8027054e081c002800324521c841e38d2b01d603a41e9843b02a2042401a809f00c2374a025d191010101260138039054e00a402584d700921dcc8c883228093000402585d700fa00e4014802703c20a9c26b8313079210ec063848101b601241df85c7000a067c105809f0b86048c16e84eb00ee034c4f4407d804e00a401c81a9054e135c18983c908b6012427d82070a32022c3ca879b07d2490c8c891f50fa603ac0cf848b25c215a41ab404b8aaa009c01c82a70002175c025807c8117009c13a8da7007101f60148207212e01ee2e5807a809f07844828118809300e408d8028804f007402480c7009e433c01385d32221009e01c802900fa009a027c0390052031c2e38027000617140298114804f012401482070902031c883801d0b8e009a024c0c7005212040248207003a009c02785d32205013e01c802909ae0efc10380c7009234f46a0804f210e120400e80270102033c07080ab233a490c8fa8d1509160f4c13d83db07ba14fc2b28b470b3e04242e8828501d2039c88682b102ad01260148049003a022c063809b84763ada045c5d30476031c765404f818e00a4240801d02ee00542aa8026809301f401c4029819200a400e8049005200e4153808905a5012601c8029054e012c01c804f0052022404e40298052013c11580491f92031c86682750135013e024800110563af2024c555002a171c01c80c7011601242e880a9223645cc26e804f07a60f647238697168e09b408480a0809f031c00a85c7223600e42de826d0d2e46840278e4681530124061808a8093174402480150006171c2e991530116031c887803922b2089c07d871304da064434b81af1c7a48ac10840498ba600e406385d10092443c8ac82ab169200a48ad4049811617442e380390b9a45bc8bc84dd0091022e2e9801501163b6a04ecd9d2171026e10b90f2810709d403bc039054e02ca037c033010500e606085550071012e13a80b280770074818403980723e7c063903f007640cc000902104ea022410b9058807717442e9803920ae413401c8111239100e601c80c9040e4634086924120d6488c044841900de171c05b91928073081c8c6810d2482462c025829d000201bc2e3919307ae011c0788723095612b40648217000609b401d8697032200e4700406f819240da025c2072316463401ec275042d00be2e790dc8057135486e4017811200f40158029005e005c2e1804b022601bc2c290dd09aa120404d80aa80df488c20c84a3015203747e8404b802e170c6d5853d0acd00f600b85c7012602249138eb6805f022400b802b0b8a0472014c0170b8e00a2015c5c7002d00a60448347244e3af200bc029195e00bc00b80ca80530d1c00b802901120472014c0170052161429e9223244e10b401580f9019600f42ec9032807b488c20c80c5016e308a015c0170052488c20c8121013900a62c280010ce600ac0874027a19a081c8644017804e174406081950a7a05ec00b82f10031009e0498347002a05ec02585d10ba6489c29e8195002e009c1a486c0802f0d1c91184191b5610ec2c28017005202643f9806f209e00f4839905680df02048ce80f9076644ea014c0b7010202d48ce803d10ea0ecc8b940178b0a024c00b910f20823f5c88b82e12205009e012802703ce0c7418b82c1038a173403b81ad044a364c032802902b6045c05684e505ea0582025c1fd038619c2013c093040a003c4f38ce700de4b2463c81c303ce009c14d8385009602c2013c9e70386003c10292c9004d048605b90ea802f005c2e9805b8a7a0bc40654017823a05ec91180170242056410282030126049402d8696824b106403b8124802f01dc2c2817b0ba2171c00b4121a44a05642e38585167e01dc0bd85d10242005e898912d1fca44ac00b9132824b171c090c0b5014e34a427c915280ef16142e685d102a9009e366802700ee1af4374847680df024c0ac84fd001e339c3028c7900dd047608e834721c104762c290d30d42047208fc0330ba904767e390e92446106425280b48237135c0554115803a432a07bc9050a3a03da089c11304a243ba089c11321b612044f880c4822708ec7614017802e1a22088c0170bd5041e00b835e81ff005c33a40fb802e151a07cc017090901f600b807c81ef005c41c4085802e021207ac0170a1503ce00b867c81e3005c58d40ef802e312a076c0170c1d039600b833e81c3005c69b40df802e0fba068c017232902ee00b920a816f005c57a40b5802e4aa2059c017171502ae00b87fc8133005c8e1408f802e07ca036c01723b901a600b91ae80af040c0654053802e098a023c0170e11)) (q (ReplayFast.packedGroup 6 0x2600a802b009600540048dbc806709440048eda80570054015800900023ae2015c0150056094400080091d7900ae0628015094a00240008e7a802b0944015801520ee094400a822b01ae3eba015c2510056426412881e1012200f40198039020e3832019c2511d5500ae0f0802b00662c747534033805600f40508ea680570784019802b03c200e401e8119018617047564033803a1fec0f0802b007a043c05080c3017a1704813402f84a200ca015c0990fe600ac1e99249014d00ae22783d10996205c178401b805600bc01b801b002e011486480c91e5e3f0a00dc02b005e00fc188805b003500fe015802f0b96011c398825b04ea3f340648caf00362c7417885cf0d163b1201bc251009e00ae021803f006e00ac028803d01f2041c7cd83411bcd014601580d7006d00ae02187c30a3a08ec01f803d006e026407c87f3206603242458341049e00aa021c04300a200fc01e8081233a00dc1298eb91d8a12dc00580ca80a300fc01e80cf0086170c75f83931d71010e01f8037007a02640a18080807f00dc0288e7b0b9e3b1401f81130506129c07685c51d7d00fe01b80d5235202643f98e7b188a31242e28ebf00863ae42528069028e02ac1f180b507c200fa028cb1d019500fe2a08563133900de1288ebd04a200dc58e8f4c806f024c128803721aa094c00d803321da00fc2cd80511e9900fe1288ebd161210ec01e843100ae00cc01b90d50b8601dc875803f03fe180c315847117e2017402a405784a200dc86a806b1d7a094401e843116121f0c22c8579020e11c402b845680d71724128803721aa033c1298051019500de128803680bb00e4698405780723872028c03d0b6a002a017c177007a014402b802f019201ac31e80c3020e04447e585c300b901ae0608017003500be02b809d007a00bc0284057813600f4028823b1cf6161400d8311020a03f43cd405184a2013e86682510c7a3f2201ec251009e00540288251009e005401e823b21a602548704051807a3aea027c21f009e014400480d71db1014612880091dcd013e0048e80807b00f4028805704a2007400090a5011242bc04c8b490fe60a9c754902300de425c7da8805009d015e0f58089003a3914269831100da022a028c2511ee239a411d8f6301ae3c5a01ec06b00ea0224000802d003a0144853807d007901461288001005a134c0f0805700a2425c40e811908a61db4852407580ea0944025801480eb01d48698057019501d612890e101b6032a035c06b017601ac00e800103c2011c0eb8f1680d700b403585c3001501ae12885c700d601d487080db21a501d60008039011202e401ecef1007a3a02035c429039d002e005801d00ba02a471180491b910176128801500e9002e069806b003a0384071800b0b26094400a80be8017038426a85c701d6002c0748e17094a034483981130fde01742e092db002e0a8c29d40eb80a2385c31180d1022503a60058de681c7094407185c71c39038e128803900a2002c00a8ebc81c3094407085c721c1038606d85c71c35036e12880510016005404a40d3803a094406980570072014400580151d71034e03580d30b8e3862069c0d31c36385c06d80111b71036e12880d31c3a469c0298dfa81a70944058c0b1002901ae12880d300d6047a04ac0d71f8d01ae12880150042010403f80490016036c7158def1c7a38cc04a806b1c95036e1288015001605dc06d881d01ae38c206dcdc9019e48a42dd8dbc81a7094406980db0092005206dc0d30072007470f40d3803a3afc12880150082002c6e1408f832e023a064c20d0195031e24e80f080eb01d471140a180120282012c15b004a3634001821b04060c8403d4073830a01cc001408d808e487496181ed011903063328216817f02fc73d404b8016012a05fc0391bcd02ee2e380ca8163008403f40ad87b20f5c6e140a181420782054c00b00a10286194810e80930084024409d803a4322045ce3f0b86390a041c2c105a205d203fc013000d01d601c8ec48007000c03a406b800601aa03ec00303f501ee00182e880ef000c15f406f80060f3a030c0030aa50176001886880af000c2c540518006468a025c00317050126001921e8083000c6ac40398006040a01ac00323b5001e00180068063112405f402f822243442e180c3219d006e763803121d2094401790f30036437a018c03121be00d40838e24806300c406540358006015a00dc01b019500c600d81ef21e500be01785c521f500be001802f05aa03fc712402f84a21acc8794029961211e2013c7fb0039006e0018011235a0f3c874903d05ae3b1a002d1ad000700a40028207006a000c00d8555005d000e00d80350006009c0148039017600c40894003800a174c00d8003000a01042e790f88083010400d8003006a005c87d4041806a006c0018027005200e415584d91f96081c86b80050902172c02e90f507f6387a01ac5d3000900c601c802909b2009c055849d01e500162aa8029006a081c00280172269001600280350052081c0188555225e00a41038035004e00e40808432806300a401a801b040e1554869401b803600e401380410ed600d4018800101c636748574041804e006c01a80030062000404190a68063006c001804900620104339808b1cae009c01c801b0082022c01880490006172c0a940418062) (q (ReplayFast.packedGroup 5 0x74001c00300360002001c15902ee0006002800100060024065825100060cb4002c00303c2002c0028011001a001c08c80bd0025001e2e78006800b003c001800b000a04640f083050027009c747400f83460782002c00503c1002e001800900c61724003c007007a002c0f08023000600d4043802f1d5d002e0038003000200f40048013000a032a003c0030016001c12883bf0012028c08f400b805e043a003c007015e000c0058015001e004c004807f0196007c029903a802b094400490f104a2004c0048ebd019614140d183d3010a40da005c007015e000c004908304a202bc115810f01ee0782003c02f0006043c12880130002002400590cd0196001c75b801f1736141403c803a801f004c072400b84a2004c00083bf0012002c1369045001e3f2470e80cb0346075416e84eb206e06fc0528066801f002c136877b0002003c00a84d500260004004800701b2243400f872d085636e4748805f1cf50056128801300020efc00481a303aa1fd4038858d099e3b12007c0090195002e00080090016032c128801300020efc004800f034607543fa842b1d89003e0098001001203644868731000e096400f842b05563a42005c251002600041df80091f92387487880cb0346075424f9036801309440588018800700ac00c802b0ba609440158015000600242e38049009617440058ef304a200f4040919d001e201c77c84cb09ba019474c400f84a23702005c003002a00ac02580490b8e174401e800b07ae01a46d98081233a12dc745400b807a002c2528e84801703c406e83d91ca9002602482a3001209b400782910ba6174401e800b002e02cc1288ecc802f0f6405980df1da9002e059800a801f012400782530ba2174c128800b007a0f6406680f0801f171c004826d054601240258251019a02cc76780ff1b75002600481a70319002602480090042012c10081fd04360d9404f8031012d002602485c70ba2012c004800f0ba600f2004c01705f20bfc02585d3007a00241eb80c70cad005e01081c50ba201341c783870096171c0d685d3007a00243f18293031a003c00b8025064201ec05b85dd17f9003e6e1825107b23bcc78086cb1d09002601e80d52352094406680ad0755000e0158015001200640018041001e173476f40038ba600cc00181e50082171c00780171dca39fc01e802d02fa00dc74a8029087617440a78ee28007174c01680330082003c2e3817d001e0084016803d079a39fc00b8ee5006e3a5402c815b004a3b240398003062206341688335159d00de08584d7029a35ec396851d01ce10540a88060804b061410181fd002e003c02c80830049) (ReplayFast.packedGroup 0 0x800301de00140008003008e1e1c398808d03e209740bc808e800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32908 : (runProg 6 (evenMask 217) (s32908,get4 s32908 0) p32908).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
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
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [63] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 60] [15] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h21 h50 h51 h57 h74 h77 h85 h101 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u6 := (R u21 (R u5 (R u1 Z200 1) 5) 21)
  have u7 := (R u21 (R u5 (R u1 Z206 1) 5) 21)
  have u13 := (R u21 (R u5 (R u1 Z211 1) 5) 21)
  have u37 := (R u21 (R u5 (R u1 Z213 1) 5) 21)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s32908 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3739,(R Z7274 u74 74),(R u65 Z19 65)⟩,⟨Z1138,Z5200,Z1138,Z1138⟩,⟨Z1865,Z5938,Z1865,Z1865⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),Z6772,(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩⟩,⟨⟨(R Z297 u69 69),Z3884,Z7498,(R Z297 u69 69)⟩,⟨Z1325,Z5374,Z1325,Z1325⟩,⟨Z2083,(R Z6128 u7 7),Z2083,Z2083⟩,⟨Z3052,(R (R Z6908 u6 6) u74 74),Z3052,Z3052⟩⟩,⟨⟨Z560,Z4842,Z7632,Z560⟩,⟨(R u96 Z1450 96),Z5521,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2259 48),Z6363,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7025 u6 6),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4983,Z7838,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1639 32),Z5649,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2433 112),Z6592,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3515,(R Z7155 u7 7),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,Z7310,(R u65 Z126 65)⟩,⟨(R Z1196 u85 85),Z5236,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1951 101),Z5991,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨(R u115 Z2820 115),Z6814,(R u115 Z2820 115),(R u115 Z2820 115)⟩⟩,⟨⟨(R (R Z374 u6 6) u7 7),Z4750,Z7529,(R (R Z374 u6 6) u7 7)⟩,⟨(R Z1359 u74 74),Z5405,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2141,(R Z6168 u7 7),Z2141,Z2141⟩,⟨Z3105,(R Z6931 u6 6),Z3105,Z3105⟩⟩,⟨⟨(R Z617 u74 74),Z4910,Z7716,(R Z617 u74 74)⟩,⟨(R Z1514 u85 85),Z5542,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R (R Z2317 u13 13) u37 37),Z6410,(R (R Z2317 u13 13) u37 37),(R (R Z2317 u13 13) u37 37)⟩,⟨Z3352,(R (R Z7051 u7 7) u74 74),Z3352,Z3352⟩⟩,⟨⟨Z967,Z5021,Z967,Z967⟩,⟨(R u96 Z1657 96),Z5693,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2472 112),Z6668,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3564,(R Z7179 u74 74),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z175,Z3842,Z7344,Z175⟩,⟨(R u96 Z1232 96),Z5318,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z1998 u37 37),(R Z6046 u6 6),(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2962,Z6852,Z2962,Z2962⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z4779,Z7561,(R u77 (R u65 Z443 65) 77)⟩,⟨Z1394,Z5436,Z1394,Z1394⟩,⟨(R Z2184 u74 74),(R Z6210 u74 74),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z6967 u6 6),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z693 u6 6) u13 13),Z4930,Z7756,(R (R Z693 u6 6) u13 13)⟩,⟨(R u96 Z1558 96),Z5576,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2350 48),Z6495,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3430,(R Z7089 u7 7),Z3430,Z3430⟩⟩,⟨⟨Z1015,Z5064,Z1015,Z1015⟩,⟨Z1770,Z5748,Z1770,Z1770⟩,⟨(R u115 (R u113 Z2602 113) 115),(R Z6724 u6 6),(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩,⟨Z3637,(R Z7214 u74 74),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z191,Z3866,Z7369,Z191⟩,⟨Z1283,Z5342,Z1283,Z1283⟩,⟨(R u48 Z2041 48),(R Z6078 u6 6),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3006,(R (R Z6887 u6 6) u7 7),Z3006,Z3006⟩⟩,⟨⟨Z522,Z4806,Z7598,Z522⟩,⟨Z1412,Z5474,Z1412,Z1412⟩,⟨Z2230,Z6268,Z2230,Z2230⟩,⟨Z3234,(R Z6998 u6 6),Z3234,Z3234⟩⟩,⟨⟨(R u77 Z765 77),Z4951,Z7785,(R u77 Z765 77)⟩,⟨(R u96 Z1602 96),Z5609,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2401,Z6547,Z2401,Z2401⟩,⟨Z3488,(R Z7127 u7 7),Z3488,Z3488⟩⟩,⟨⟨Z1041,Z5118,Z1041,Z1041⟩,⟨Z1830,Z5801,Z1830,Z1830⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6747 u7 7),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3677,(R Z7246 u74 74),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3759,(R Z7279 u74 74),(R u65 Z62 65)⟩,⟨(R Z1142 u85 85),Z5206,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1869,(R Z5960 u7 7),Z1869,Z1869⟩,⟨Z2787,Z6796,Z2787,Z2787⟩⟩,⟨⟨Z332,Z4735,Z7513,Z332⟩,⟨Z1335,Z5382,Z1335,Z1335⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6132 u7 7),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3075,(R (R Z6914 u6 6) u74 74),Z3075,Z3075⟩⟩,⟨⟨Z565,Z4859,Z7693,Z565⟩,⟨(R u96 Z1457 96),Z5526,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2273 112),Z6374,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3320,(R Z7034 u6 6),Z3320,Z3320⟩⟩,⟨⟨Z926,Z4993,Z926,Z926⟩,⟨(R u96 Z1645 96),Z5657,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2437 112),Z6629,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3527,(R Z7160 u7 7),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3820,Z7316,(R u65 Z130 65)⟩,⟨(R Z1200 u85 85),Z5240,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u118 (R u101 Z1956 101) 118),Z6002,(R u118 (R u101 Z1956 101) 118),(R u118 (R u101 Z1956 101) 118)⟩,⟨(R Z2837 u117 117),Z6830,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨(R Z379 u6 6),Z4761,Z7535,(R Z379 u6 6)⟩,⟨Z1375,Z5414,Z1375,Z1375⟩,⟨Z2151,(R Z6178 u74 74),Z2151,Z2151⟩,⟨Z3113,(R Z6950 u6 6),Z3113,Z3113⟩⟩,⟨⟨(R u77 Z650 77),Z4915,Z7729,(R u77 Z650 77)⟩,⟨(R u32 Z1530 32),Z5548,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u101 Z2329 101),Z6416,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3393,(R Z7059 u7 7),Z3393,Z3393⟩⟩,⟨⟨Z979,Z5030,Z979,Z979⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5697,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2476 112),Z6696,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3589,(R Z7185 u74 74),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z179,Z3852,Z7351,Z179⟩,⟨(R u96 Z1241 96),Z5328,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u101 Z2007 101),(R Z6051 u6 6),(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6865,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4786,Z7578,(R u77 (R u65 Z450 65) 77)⟩,⟨Z1399,Z5447,Z1399,Z1399⟩,⟨(R Z2188 u74 74),(R Z6224 u74 74),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R Z3182 u54 54),(R Z6982 u6 6),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u77 Z705 77),Z4934,Z7764,(R u77 Z705 77)⟩,⟨(R u32 Z1573 32),Z5582,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2363 48),Z6512,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3436,(R Z7097 u7 7),Z3436,Z3436⟩⟩,⟨⟨Z1019,Z5068,Z1019,Z1019⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5754,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u115 (R u113 Z2612 113) 115),(R Z6729 u6 6),(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩,⟨Z3644,(R Z7220 u74 74),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z285,Z3870,Z7381,Z285⟩,⟨(R (R Z1305 u81 81) u121 121),Z5346,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R u48 Z2048 48),(R Z6092 u6 6),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z6892 u6 6) u7 7),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4814,Z7604,(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1419 32),Z5480,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2238,Z6280,Z2238,Z2238⟩,⟨Z3252,(R Z7003 u6 6),Z3252,Z3252⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4957,Z7794,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1606 96),Z5617,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2405 48),Z6557,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3496,(R Z7133 u7 7),Z3496,Z3496⟩⟩,⟨⟨(R u21 Z1051 21),Z5132,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1844,Z5837,Z1844,Z1844⟩,⟨(R u115 Z2664 115),(R Z6753 u74 74),(R u115 Z2664 115),(R u115 Z2664 115)⟩,⟨Z3686,(R Z7251 u74 74),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3763,(R Z7287 u74 74),(R u65 Z68 65)⟩,⟨(R u21 Z1159 21),Z5215,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z5968,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨Z2797,Z6802,Z2797,Z2797⟩⟩,⟨⟨Z336,Z4740,Z7519,Z336⟩,⟨Z1342,Z5389,Z1342,Z1342⟩,⟨Z2116,(R Z6142 u7 7),Z2116,Z2116⟩,⟨Z3081,(R Z6919 u6 6),Z3081,Z3081⟩⟩,⟨⟨Z590,Z4883,Z7699,Z590⟩,⟨(R u21 Z1484 21),Z5534,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2280 112),Z6389,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3328,(R (R Z7040 u7 7) u74 74),Z3328,Z3328⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5001,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u96 Z1649 96),Z5666,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2462 48),Z6641,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3536,(R Z7169 u7 7),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z159,Z3825,Z7321,Z159⟩,⟨(R u32 Z1209 32),Z5258,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u118 (R u101 Z1960 101) 118),Z6016,(R u118 (R u101 Z1960 101) 118),(R u118 (R u101 Z1960 101) 118)⟩,⟨(R u118 Z2867 118),Z6839,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z386,Z4769,Z7546,Z386⟩,⟨Z1379,Z5418,Z1379,Z1379⟩,⟨Z2162,(R Z6192 u74 74),Z2162,Z2162⟩,⟨(R Z3127 u57 57),(R Z6956 u6 6),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R u77 Z657 77),Z4921,Z7738,(R u77 Z657 77)⟩,⟨(R u32 Z1534 32),Z5559,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u101 Z2335 101),Z6428,(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3399,(R Z7065 u7 7),Z3399,Z3399⟩⟩,⟨⟨Z990,Z5046,Z990,Z990⟩,⟨Z1753,Z5707,Z1753,Z1753⟩,⟨(R u112 Z2480 112),(R (R Z6713 u6 6) u7 7),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3615,(R Z7204 u74 74),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z183,Z3857,Z7356,Z183⟩,⟨(R u96 Z1247 96),Z5332,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u101 Z2018 101),(R Z6063 u6 6),(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨Z2991,Z6870,Z2991,Z2991⟩⟩,⟨⟨Z475,Z4792,Z7586,Z475⟩,⟨Z1403,Z5455,Z1403,Z1403⟩,⟨Z2200,Z6242,Z2200,Z2200⟩,⟨(R u118 Z3193 118),(R Z6988 u6 6),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z724,Z4938,Z7768,Z724⟩,⟨(R u32 Z1577 32),Z5588,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2377 112),Z6532,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3452,(R Z7103 u7 7),Z3452,Z3452⟩⟩,⟨⟨Z1027,Z5072,Z1027,Z1027⟩,⟨(R Z1813 u97 97),Z5773,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u115 (R u113 Z2616 113) 115),(R Z6737 u7 7),(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,⟨Z3651,(R Z7225 u74 74),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z289,Z3875,Z7393,Z289⟩,⟨Z1312,Z5354,Z1312,Z1312⟩,⟨(R u112 Z2064 112),(R Z6106 u7 7),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3032,(R (R Z6898 u6 6) u7 7),Z3032,Z3032⟩⟩,⟨⟨Z544,Z4826,Z7616,Z544⟩,⟨(R u32 Z1426 32),Z5493,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2242,Z6289,Z2242,Z2242⟩,⟨Z3261,(R Z7008 u6 6),Z3261,Z3261⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4965,Z7820,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1628 32),Z5624,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2409 48),Z6565,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3503,(R Z7138 u7 7),Z3503,Z3503⟩⟩,⟨⟨(R u21 (R u5 Z1062 5) 21),Z5156,(R u21 (R u5 Z1062 5) 21),(R u21 (R u5 Z1062 5) 21)⟩,⟨Z1848,Z5859,Z1848,Z1848⟩,⟨(R u49 Z2692 49),(R Z6758 u74 74),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3701,(R Z7256 u74 74),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3769,(R Z7291 u74 74),(R u65 Z116 65)⟩,⟨Z1184,Z5222,Z1184,Z1184⟩,⟨Z1924,Z5977,Z1924,Z1924⟩,⟨(R Z2810 u51 51),Z6808,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R Z348 u69 69),Z4744,Z7524,(R Z348 u69 69)⟩,⟨Z1355,Z5397,Z1355,Z1355⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z6153 u7 7),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3100,(R Z6925 u6 6),Z3100,Z3100⟩⟩,⟨⟨Z611,Z4904,Z7704,Z611⟩,⟨(R u77 Z1504 77),Z5538,(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨(R u112 Z2287 112),Z6398,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3337,(R (R Z7046 u7 7) u74 74),Z3337,Z3337⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5014,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1653 96),Z5679,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2466 48),Z6652,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3559,(R Z7174 u74 74),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3829,Z7328,(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1218 32),Z5271,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u118 Z1969 118),(R (R Z6034 u6 6) u74 74),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2891,Z6846,Z2891,Z2891⟩⟩,⟨⟨Z401,Z4774,Z7551,Z401⟩,⟨Z1385,Z5424,Z1385,Z1385⟩,⟨Z2170,(R Z6198 u74 74),Z2170,Z2170⟩,⟨Z3147,(R Z6961 u6 6),Z3147,Z3147⟩⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z4926,Z7750,(R u77 (R Z669 u69 69) 77)⟩,⟨(R u96 Z1548 96),Z5571,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u101 (R u77 Z2339 77) 101),Z6445,(R u101 (R u77 Z2339 77) 101),(R u101 (R u77 Z2339 77) 101)⟩,⟨Z3420,(R Z7084 u7 7),Z3420,Z3420⟩⟩,⟨⟨Z999,Z5057,Z999,Z999⟩,⟨(R (R Z1761 u97 97) u114 114),Z5737,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u112 Z2484 112),(R Z6718 u6 6),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3619,(R Z7209 u74 74),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z187,Z3861,Z7361,Z187⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5336,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2032 48),(R Z6073 u6 6),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2997 u114 114) u121 121),Z6878,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4800,Z7593,(R (R Z484 u2 2) u9 9)⟩,⟨Z1408,Z5466,Z1408,Z1408⟩,⟨Z2205,Z6253,Z2205,Z2205⟩,⟨Z3211,(R Z6992 u6 6),Z3211,Z3211⟩⟩,⟨⟨(R Z749 u7 7),Z4943,Z7780,(R Z749 u7 7)⟩,⟨(R u32 Z1581 32),Z5597,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2387 112),Z6536,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3462,(R Z7119 u7 7),Z3462,Z3462⟩⟩,⟨⟨Z1037,Z5093,Z1037,Z1037⟩,⟨Z1822,Z5778,Z1822,Z1822⟩,⟨Z2645,(R Z6742 u7 7),Z2645,Z2645⟩,⟨Z3658,(R Z7241 u74 74),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z293,Z3880,Z7492,Z293⟩,⟨Z1317,Z5362,Z1317,Z1317⟩,⟨(R u112 Z2071 112),(R Z6116 u7 7),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u115 Z3043 115),(R (R Z6903 u6 6) u74 74),(R u115 Z3043 115),(R u115 Z3043 115)⟩⟩,⟨⟨Z551,Z4832,Z7621,Z551⟩,⟨(R u96 Z1440 96),Z5512,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2249 48),Z6352,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7020 u6 6),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z894,Z4972,Z7828,Z894⟩,⟨(R u32 Z1633 32),Z5632,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2429 112),Z6577,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3509,(R Z7143 u7 7),Z3509,Z3509⟩⟩,⟨⟨(R (R Z1121 u6 6) u54 54),Z5194,(R (R Z1121 u6 6) u54 54),(R (R Z1121 u6 6) u54 54)⟩,⟨Z1858,Z5868,Z1858,Z1858⟩,⟨(R u118 Z2775 118),Z6765,(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3708,(R Z7262 u74 74),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3741,(R Z7275 u74 74),(R u65 Z21 65)⟩,⟨(R u118 Z1139 118),Z5201,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1866,(R Z5954 u6 6),Z1866,Z1866⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),Z6778,(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩⟩,⟨⟨(R Z298 u69 69),Z3886,Z7499,(R Z298 u69 69)⟩,⟨Z1327,Z5375,Z1327,Z1327⟩,⟨Z2084,(R Z6129 u7 7),Z2084,Z2084⟩,⟨Z3054,(R (R Z6910 u6 6) u74 74),Z3054,Z3054⟩⟩,⟨⟨Z561,Z4848,Z7688,Z561⟩,⟨(R u96 Z1451 96),Z5522,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2260 48),Z6365,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7026 u6 6),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z920,Z4984,Z7839,Z920⟩,⟨(R u32 Z1642 32),Z5652,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2434 112),Z6594,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3519,(R Z7156 u7 7),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,Z7311,(R u65 Z127 65)⟩,⟨(R Z1197 u85 85),Z5237,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u118 (R u101 Z1953 101) 118),Z5992,(R u118 (R u101 Z1953 101) 118),(R u118 (R u101 Z1953 101) 118)⟩,⟨Z2823,Z6816,Z2823,Z2823⟩⟩,⟨⟨(R (R Z375 u6 6) u7 7),Z4751,Z7530,(R (R Z375 u6 6) u7 7)⟩,⟨Z1360,Z5406,Z1360,Z1360⟩,⟨Z2144,(R Z6170 u74 74),Z2144,Z2144⟩,⟨Z3107,(R Z6946 u6 6),Z3107,Z3107⟩⟩,⟨⟨(R u77 Z645 77),Z4911,Z7717,(R u77 Z645 77)⟩,⟨(R u32 Z1520 32),Z5543,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2318 u13 13),Z6411,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3357,(R (R Z7052 u7 7) u74 74),Z3357,Z3357⟩⟩,⟨⟨Z968,Z5023,Z968,Z968⟩,⟨(R u96 Z1658 96),Z5694,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2473 112),Z6670,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3572,(R Z7181 u74 74),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z176,Z3847,Z7346,Z176⟩,⟨(R u96 Z1235 96),Z5319,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2001 u7 7) u37 37),(R Z6048 u6 6),(R (R Z2001 u7 7) u37 37),(R (R Z2001 u7 7) u37 37)⟩,⟨Z2965,Z6854,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z446 65),Z4781,Z7562,(R u65 Z446 65)⟩,⟨Z1395,Z5442,Z1395,Z1395⟩,⟨(R Z2185 u74 74),(R Z6212 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z6968 u6 6),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R Z694 u13 13),Z4931,Z7757,(R Z694 u13 13)⟩,⟨(R u96 Z1559 96),Z5579,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2351 48),Z6500,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3432,(R Z7091 u7 7),Z3432,Z3432⟩⟩,⟨⟨Z1016,Z5065,Z1016,Z1016⟩,⟨(R (R Z1787 u3 3) u33 33),Z5749,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u115 (R u113 Z2603 113) 115),(R Z6725 u6 6),(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩,⟨Z3639,(R Z7216 u74 74),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z192,Z3867,Z7377,Z192⟩,⟨(R Z1301 u81 81),Z5343,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u48 Z2044 48),(R Z6080 u6 6),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3009,(R (R Z6888 u6 6) u7 7),Z3009,Z3009⟩⟩,⟨⟨Z531,Z4807,Z7599,Z531⟩,⟨Z1413,Z5475,Z1413,Z1413⟩,⟨Z2231,Z6269,Z2231,Z2231⟩,⟨Z3235,(R Z6999 u6 6),Z3235,Z3235⟩⟩,⟨⟨Z775,Z4952,Z7786,Z775⟩,⟨(R u96 Z1603 96),Z5610,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2402 48),Z6548,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3489,(R Z7128 u7 7),Z3489,Z3489⟩⟩,⟨⟨(R u21 Z1044 21),Z5120,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1832,Z5816,Z1832,Z1832⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6748 u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3680,(R Z7247 u74 74),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3760,(R Z7280 u74 74),(R u65 Z64 65)⟩,⟨Z1148,Z5211,Z1148,Z1148⟩,⟨Z1870,(R Z5962 u74 74),Z1870,Z1870⟩,⟨Z2790,Z6797,Z2790,Z2790⟩⟩,⟨⟨Z333,Z4736,Z7515,Z333⟩,⟨Z1337,Z5383,Z1337,Z1337⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6133 u7 7),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3077,(R (R Z6915 u6 6) u74 74),Z3077,Z3077⟩⟩,⟨⟨Z567,Z4861,Z7694,Z567⟩,⟨(R u96 Z1458 96),Z5528,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2274 112),Z6377,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3322,(R Z7035 u6 6),Z3322,Z3322⟩⟩,⟨⟨(R Z930 u81 81),Z4994,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1646 96),Z5659,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2457 48),Z6630,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3528,(R Z7161 u7 7),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z139,Z3821,Z7317,Z139⟩,⟨Z1201,Z5241,Z1201,Z1201⟩,⟨(R u101 Z1957 101),Z6004,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨Z2840,Z6832,Z2840,Z2840⟩⟩,⟨⟨Z380,Z4762,Z7536,Z380⟩,⟨Z1376,Z5415,Z1376,Z1376⟩,⟨Z2154,(R Z6180 u74 74),Z2154,Z2154⟩,⟨Z3115,(R Z6952 u6 6),Z3115,Z3115⟩⟩,⟨⟨(R u77 Z651 77),Z4916,Z7734,(R u77 Z651 77)⟩,⟨(R u32 Z1531 32),Z5550,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u101 (R u77 Z2330 77) 101),Z6424,(R u101 (R u77 Z2330 77) 101),(R u101 (R u77 Z2330 77) 101)⟩,⟨Z3394,(R Z7061 u7 7),Z3394,Z3394⟩⟩,⟨⟨(R u115 Z980 115),Z5035,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5702,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2477 112),Z6700,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3596,(R Z7186 u74 74),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z180,Z3854,Z7352,Z180⟩,⟨(R u96 Z1242 96),Z5329,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u101 Z2014 101),(R Z6058 u6 6),(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z2984,Z6866,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z452 65),Z4789,Z7579,(R u65 Z452 65)⟩,⟨Z1400,Z5448,Z1400,Z1400⟩,⟨Z2189,(R Z6228 u74 74),Z2189,Z2189⟩,⟨(R Z3184 u54 54),(R Z6983 u6 6),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u77 Z706 77),Z4935,Z7765,(R u77 Z706 77)⟩,⟨(R u32 Z1574 32),Z5583,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2364 48),Z6520,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3437,(R Z7098 u7 7),Z3437,Z3437⟩⟩,⟨⟨Z1021,Z5069,Z1021,Z1021⟩,⟨Z1796,Z5760,Z1796,Z1796⟩,⟨(R u115 (R u113 Z2613 113) 115),(R Z6730 u6 6),(R u115 (R u113 Z2613 113) 115),(R u115 (R u113 Z2613 113) 115)⟩,⟨Z3645,(R Z7221 u74 74),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z286,Z3872,Z7382,Z286⟩,⟨(R (R Z1306 u81 81) u121 121),Z5351,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R u48 Z2050 48),(R Z6094 u6 6),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6894 u6 6) u7 7),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4816,Z7612,(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),Z5481,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2239,Z6284,Z2239,Z2239⟩,⟨Z3253,(R Z7005 u6 6),Z3253,Z3253⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4958,Z7795,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1607 96),Z5618,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2406 48),Z6560,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3498,(R Z7134 u7 7),Z3498,Z3498⟩⟩,⟨⟨(R u21 (R u5 Z1052 5) 21),Z5137,(R u21 (R u5 Z1052 5) 21),(R u21 (R u5 Z1052 5) 21)⟩,⟨Z1845,Z5849,Z1845,Z1845⟩,⟨Z2671,(R Z6754 u74 74),Z2671,Z2671⟩,⟨Z3688,(R Z7253 u74 74),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3764,(R Z7288 u74 74),(R u65 Z71 65)⟩,⟨(R u21 Z1161 21),Z5216,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z5973,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨Z2807,Z6804,Z2807,Z2807⟩⟩,⟨⟨Z344,Z4741,Z7520,Z344⟩,⟨Z1348,Z5390,Z1348,Z1348⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z6144 u7 7),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3092,(R Z6921 u6 6),Z3092,Z3092⟩⟩,⟨⟨Z591,Z4888,Z7701,Z591⟩,⟨(R Z1489 u13 13),Z5535,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u112 Z2281 112),Z6392,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3331,(R (R Z7042 u7 7) u74 74),Z3331,Z3331⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5005,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u96 Z1650 96),Z5668,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2463 48),Z6644,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3553,(R Z7170 u7 7),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z160,Z3826,Z7322,Z160⟩,⟨(R u32 Z1210 32),Z5259,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u118 Z1962 118),Z6020,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2870 118),Z6841,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z389,Z4770,Z7548,Z389⟩,⟨Z1380,Z5421,Z1380,Z1380⟩,⟨Z2164,(R Z6193 u74 74),Z2164,Z2164⟩,⟨(R Z3130 u57 57),(R Z6957 u6 6),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u77 Z660 77),Z4922,Z7739,(R u77 Z660 77)⟩,⟨(R u32 Z1535 32),Z5564,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u101 (R u77 Z2336 77) 101),Z6436,(R u101 (R u77 Z2336 77) 101),(R u101 (R u77 Z2336 77) 101)⟩,⟨Z3412,(R Z7066 u7 7),Z3412,Z3412⟩⟩,⟨⟨Z991,Z5053,Z991,Z991⟩,⟨Z1756,Z5716,Z1756,Z1756⟩,⟨(R u112 Z2481 112),(R (R Z6714 u6 6) u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3616,(R Z7205 u74 74),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z184,Z3858,Z7358,Z184⟩,⟨Z1254,Z5333,Z1254,Z1254⟩,⟨(R u101 Z2019 101),(R Z6064 u6 6),(R u101 Z2019 101),(R u101 Z2019 101)⟩,⟨(R (R Z2993 u114 114) u121 121),Z6871,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z478,Z4793,Z7588,Z478⟩,⟨Z1405,Z5457,Z1405,Z1405⟩,⟨Z2202,Z6244,Z2202,Z2202⟩,⟨(R u118 Z3201 118),(R Z6989 u6 6),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R (R Z745 u7 7) u13 13),Z4939,Z7776,(R (R Z745 u7 7) u13 13)⟩,⟨(R u32 Z1578 32),Z5589,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2378 112),Z6533,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3454,(R Z7104 u7 7),Z3454,Z3454⟩⟩,⟨⟨Z1029,Z5078,Z1029,Z1029⟩,⟨Z1818,Z5775,Z1818,Z1818⟩,⟨(R u115 (R u113 Z2617 113) 115),(R Z6738 u7 7),(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩,⟨Z3652,(R Z7226 u74 74),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z290,Z3876,Z7394,Z290⟩,⟨Z1313,Z5356,Z1313,Z1313⟩,⟨(R u112 Z2065 112),(R Z6108 u7 7),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u115 Z3033 115),(R (R Z6899 u6 6) u7 7),(R u115 Z3033 115),(R u115 Z3033 115)⟩⟩,⟨⟨Z545,Z4828,Z7617,Z545⟩,⟨(R u32 Z1430 32),Z5498,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2243 48),Z6292,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3262,(R Z7016 u6 6),Z3262,Z3262⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4969,Z7821,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1630 32),Z5625,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2410 48),Z6567,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3505,(R Z7139 u7 7),Z3505,Z3505⟩⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z5182,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨Z1854,Z5861,Z1854,Z1854⟩,⟨(R u49 (R u21 Z2694 21) 49),(R Z6760 u74 74),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,⟨Z3703,(R Z7258 u74 74),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3771,(R Z7292 u74 74),(R u65 Z117 65)⟩,⟨Z1191,Z5225,Z1191,Z1191⟩,⟨(R (R Z1946 u6 6) u37 37),Z5986,(R (R Z1946 u6 6) u37 37),(R (R Z1946 u6 6) u37 37)⟩,⟨(R Z2813 u51 51),Z6809,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R Z349 u69 69),Z4745,Z7525,(R Z349 u69 69)⟩,⟨(R Z1356 u74 74),Z5398,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z6156 u7 7),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3101,(R Z6926 u6 6),Z3101,Z3101⟩⟩,⟨⟨(R Z612 u74 74),Z4905,Z7712,(R Z612 u74 74)⟩,⟨Z1505,Z5539,Z1505,Z1505⟩,⟨Z2292,Z6400,Z2292,Z2292⟩,⟨Z3339,(R (R Z7047 u7 7) u74 74),Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5015,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1654 96),Z5684,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2467 48),Z6657,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3560,(R Z7175 u74 74),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z172,Z3830,Z7330,Z172⟩,⟨(R u32 Z1219 32),Z5309,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1977,(R (R Z6036 u6 6) u74 74),Z1977,Z1977⟩,⟨Z2946,Z6847,Z2946,Z2946⟩⟩,⟨⟨Z403,Z4775,Z7553,Z403⟩,⟨Z1388,Z5430,Z1388,Z1388⟩,⟨Z2176,(R Z6200 u74 74),Z2176,Z2176⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z6962 u6 6),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z4927,Z7752,(R u77 (R Z670 u69 69) 77)⟩,⟨(R u96 Z1549 96),Z5573,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u77 Z2340 77),Z6448,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3424,(R Z7085 u7 7),Z3424,Z3424⟩⟩,⟨⟨Z1005,Z5059,Z1005,Z1005⟩,⟨(R (R Z1762 u97 97) u114 114),Z5739,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u112 Z2485 112),(R Z6720 u6 6),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3620,(R Z7211 u74 74),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z188,Z3862,Z7363,Z188⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5337,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2035 48),(R Z6074 u6 6),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2998 u114 114),Z6880,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z512,Z4801,Z7594,Z512⟩,⟨Z1409,Z5467,Z1409,Z1409⟩,⟨Z2208,Z6254,Z2208,Z2208⟩,⟨Z3222,(R Z6994 u6 6),Z3222,Z3222⟩⟩,⟨⟨(R u77 Z761 77),Z4944,Z7781,(R u77 Z761 77)⟩,⟨(R u32 Z1582 32),Z5599,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2388 112),Z6541,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3463,(R Z7121 u7 7),Z3463,Z3463⟩⟩,⟨⟨Z1038,Z5095,Z1038,Z1038⟩,⟨Z1824,Z5785,Z1824,Z1824⟩,⟨Z2646,(R Z6744 u7 7),Z2646,Z2646⟩,⟨Z3660,(R Z7242 u74 74),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3881,Z7494,(R Z294 u69 69)⟩,⟨Z1321,Z5367,Z1321,Z1321⟩,⟨(R u112 Z2073 112),(R Z6118 u7 7),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3044,(R (R Z6904 u6 6) u74 74),Z3044,Z3044⟩⟩,⟨⟨Z555,Z4837,Z7622,Z555⟩,⟨(R u96 Z1444 96),Z5513,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2253 48),Z6357,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7021 u6 6),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4978,Z7829,(R (R Z904 u2 2) u17 17)⟩,⟨(R u32 Z1634 32),Z5633,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2430 112),Z6578,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3510,(R Z7144 u7 7),Z3510,Z3510⟩⟩,⟨⟨Z1133,Z5197,Z1133,Z1133⟩,⟨Z1859,Z5870,Z1859,Z1859⟩,⟨(R u118 Z2776 118),Z6766,(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3710,(R Z7263 u74 74),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R Z7276 u74 74),(R u65 Z25 65)⟩,⟨(R u118 Z1140 118),Z5202,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1867,(R Z5956 u6 6),Z1867,Z1867⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),Z6793,(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩⟩,⟨⟨Z299,Z4733,Z7500,Z299⟩,⟨Z1328,Z5376,Z1328,Z1328⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6130 u7 7),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3061,(R (R Z6911 u6 6) u74 74),Z3061,Z3061⟩⟩,⟨⟨Z563,Z4849,Z7690,Z563⟩,⟨(R u96 Z1452 96),Z5523,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2261 48),Z6366,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7032 u6 6),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z921,Z4990,Z7840,Z921⟩,⟨(R u96 Z1643 96),Z5653,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2435 112),Z6596,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3521,(R Z7157 u7 7),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3799,Z7313,(R u65 Z128 65)⟩,⟨(R Z1198 u85 85),Z5238,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1954 101),Z5994,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R u115 Z2830 115),Z6817,(R u115 Z2830 115),(R u115 Z2830 115)⟩⟩,⟨⟨(R (R Z377 u6 6) u7 7),Z4752,Z7532,(R (R Z377 u6 6) u7 7)⟩,⟨Z1368,Z5407,Z1368,Z1368⟩,⟨Z2145,(R Z6172 u74 74),Z2145,Z2145⟩,⟨Z3108,(R Z6948 u6 6),Z3108,Z3108⟩⟩,⟨⟨(R u77 Z647 77),Z4913,Z7719,(R u77 Z647 77)⟩,⟨(R u32 Z1521 32),Z5544,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R (R Z2319 u13 13) u37 37),Z6412,(R (R Z2319 u13 13) u37 37),(R (R Z2319 u13 13) u37 37)⟩,⟨Z3359,(R Z7054 u7 7),Z3359,Z3359⟩⟩,⟨⟨(R u115 Z969 115),Z5028,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨Z1712,Z5695,Z1712,Z1712⟩,⟨(R u112 Z2474 112),Z6672,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3578,(R Z7182 u74 74),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z177,Z3848,Z7347,Z177⟩,⟨(R u96 Z1236 96),Z5320,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2002 u7 7),(R Z6049 u6 6),(R Z2002 u7 7),(R Z2002 u7 7)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6855,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u65 Z447 65),Z4782,Z7563,(R u65 Z447 65)⟩,⟨Z1397,Z5444,Z1397,Z1397⟩,⟨(R Z2186 u74 74),(R Z6220 u74 74),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3158,(R Z6969 u6 6),Z3158,Z3158⟩⟩,⟨⟨(R (R Z695 u6 6) u13 13),Z4932,Z7758,(R (R Z695 u6 6) u13 13)⟩,⟨(R u96 Z1560 96),Z5580,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2359 48),Z6506,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3433,(R Z7093 u7 7),Z3433,Z3433⟩⟩,⟨⟨Z1017,Z5066,Z1017,Z1017⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5751,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u115 (R u113 Z2604 113) 115),(R Z6727 u6 6),(R u115 (R u113 Z2604 113) 115),(R u115 (R u113 Z2604 113) 115)⟩,⟨Z3641,(R Z7217 u74 74),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z193,Z3868,Z7379,Z193⟩,⟨(R (R Z1302 u81 81) u121 121),Z5344,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u48 Z2045 48),(R Z6085 u6 6),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3018,(R (R Z6890 u6 6) u7 7),Z3018,Z3018⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4812,Z7602,(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1414 32),Z5476,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2236,Z6270,Z2236,Z2236⟩,⟨Z3236,(R Z7000 u6 6),Z3236,Z3236⟩⟩,⟨⟨Z777,Z4953,Z7792,Z777⟩,⟨(R u96 Z1604 96),Z5611,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2403 48),Z6553,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3493,(R Z7130 u7 7),Z3493,Z3493⟩⟩,⟨⟨(R u21 (R u5 Z1045 5) 21),Z5126,(R u21 (R u5 Z1045 5) 21),(R u21 (R u5 Z1045 5) 21)⟩,⟨Z1834,Z5827,Z1834,Z1834⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6750 u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3683,(R Z7248 u74 74),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3761,(R Z7281 u74 74),(R u65 Z65 65)⟩,⟨(R u21 Z1149 21),Z5212,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1899 101),(R Z5964 u74 74),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2795,Z6799,Z2795,Z2795⟩⟩,⟨⟨Z334,Z4737,Z7516,Z334⟩,⟨Z1338,Z5384,Z1338,Z1338⟩,⟨Z2110,(R Z6134 u7 7),Z2110,Z2110⟩,⟨Z3078,(R (R Z6916 u6 6) u74 74),Z3078,Z3078⟩⟩,⟨⟨Z568,Z4862,Z7695,Z568⟩,⟨Z1466,Z5529,Z1466,Z1466⟩,⟨(R u112 Z2275 112),Z6380,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3324,(R (R Z7037 u7 7) u74 74),Z3324,Z3324⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4995,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1647 96),Z5660,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2458 48),Z6632,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3531,(R Z7162 u7 7),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z141,Z3822,Z7318,Z141⟩,⟨(R u32 Z1203 32),Z5248,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u118 (R u101 Z1958 101) 118),Z6005,(R u118 (R u101 Z1958 101) 118),(R u118 (R u101 Z1958 101) 118)⟩,⟨Z2865,Z6833,Z2865,Z2865⟩⟩,⟨⟨Z382,Z4765,Z7537,Z382⟩,⟨Z1377,Z5416,Z1377,Z1377⟩,⟨Z2156,(R Z6182 u74 74),Z2156,Z2156⟩,⟨Z3121,(R Z6953 u6 6),Z3121,Z3121⟩⟩,⟨⟨(R u77 Z654 77),Z4917,Z7735,(R u77 Z654 77)⟩,⟨(R u32 Z1532 32),Z5552,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u77 Z2331 77),Z6425,(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3395,(R Z7062 u7 7),Z3395,Z3395⟩⟩,⟨⟨(R Z983 u81 81),Z5036,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5704,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2478 112),Z6704,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3613,(R Z7187 u74 74),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z181,Z3855,Z7353,Z181⟩,⟨(R u96 Z1244 96),Z5330,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u101 Z2015 101),(R Z6061 u6 6),(R u101 Z2015 101),(R u101 Z2015 101)⟩,⟨Z2985,Z6867,Z2985,Z2985⟩⟩,⟨⟨Z471,Z4790,Z7581,Z471⟩,⟨Z1401,Z5453,Z1401,Z1401⟩,⟨Z2191,(R Z6229 u74 74),Z2191,Z2191⟩,⟨(R u118 Z3189 118),(R Z6985 u6 6),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R u77 Z707 77),Z4936,Z7766,(R u77 Z707 77)⟩,⟨(R u32 Z1575 32),Z5585,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2375 112),Z6524,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3439,(R Z7100 u7 7),Z3439,Z3439⟩⟩,⟨⟨Z1023,Z5070,Z1023,Z1023⟩,⟨Z1798,Z5767,Z1798,Z1798⟩,⟨(R u115 (R u113 Z2614 113) 115),(R (R Z6731 u7 7) u74 74),(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩,⟨Z3647,(R Z7223 u74 74),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z287,Z3873,Z7386,Z287⟩,⟨Z1307,Z5352,Z1307,Z1307⟩,⟨(R u112 Z2058 112),(R (R Z6102 u7 7) u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z6895 u6 6) u7 7),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z541,Z4817,Z7614,Z541⟩,⟨(R u32 Z1424 32),Z5488,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2240,Z6286,Z2240,Z2240⟩,⟨Z3258,(R Z7006 u6 6),Z3258,Z3258⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4959,Z7796,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1608 96),Z5619,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2407 48),Z6561,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3500,(R Z7135 u7 7),Z3500,Z3500⟩⟩,⟨⟨(R u21 (R u5 Z1056 5) 21),Z5150,(R u21 (R u5 Z1056 5) 21),(R u21 (R u5 Z1056 5) 21)⟩,⟨Z1846,Z5852,Z1846,Z1846⟩,⟨Z2673,(R Z6755 u74 74),Z2673,Z2673⟩,⟨Z3697,(R Z7254 u74 74),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3765,(R Z7289 u74 74),(R Z87 u74 74)⟩,⟨(R Z1173 u7 7),Z5217,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z5974,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨(R Z2808 u51 51),Z6805,(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨Z346,Z4742,Z7521,Z346⟩,⟨Z1351,Z5391,Z1351,Z1351⟩,⟨(R Z2131 u97 97),(R Z6145 u7 7),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3094,(R Z6922 u6 6),Z3094,Z3094⟩⟩,⟨⟨Z600,Z4900,Z7702,Z600⟩,⟨(R u77 Z1498 77),Z5536,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨(R u112 Z2285 112),Z6396,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3333,(R (R Z7043 u7 7) u74 74),Z3333,Z3333⟩⟩,⟨⟨Z936,Z5012,Z936,Z936⟩,⟨(R u96 Z1651 96),Z5669,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2464 48),Z6648,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3555,(R Z7171 u7 7),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z161,Z3827,Z7323,Z161⟩,⟨(R u32 Z1212 32),Z5261,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u118 Z1966 118),(R (R Z6029 u6 6) u7 7),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2878 118),Z6842,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z391,Z4771,Z7549,Z391⟩,⟨Z1381,Z5422,Z1381,Z1381⟩,⟨Z2165,(R Z6194 u74 74),Z2165,Z2165⟩,⟨(R Z3131 u57 57),(R Z6958 u6 6),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z4923,Z7740,(R u77 (R Z665 u69 69) 77)⟩,⟨(R u96 Z1546 96),Z5565,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u77 Z2337 77),Z6440,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3417,(R Z7067 u7 7),Z3417,Z3417⟩⟩,⟨⟨Z992,Z5055,Z992,Z992⟩,⟨(R (R Z1759 u97 97) u114 114),Z5728,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2482 112),(R Z6715 u6 6),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3617,(R Z7206 u74 74),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z185,Z3859,Z7359,Z185⟩,⟨Z1255,Z5334,Z1255,Z1255⟩,⟨Z2022,(R Z6065 u6 6),Z2022,Z2022⟩,⟨(R (R Z2994 u114 114) u121 121),Z6872,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4798,Z7590,(R (R Z481 u2 2) u9 9)⟩,⟨Z1406,Z5464,Z1406,Z1406⟩,⟨Z2203,Z6250,Z2203,Z2203⟩,⟨(R u118 Z3202 118),(R Z6990 u6 6),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R Z747 u13 13),Z4940,Z7778,(R Z747 u13 13)⟩,⟨(R u32 Z1579 32),Z5591,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2385 112),Z6534,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3455,(R Z7106 u7 7),Z3455,Z3455⟩⟩,⟨⟨Z1031,Z5079,Z1031,Z1031⟩,⟨Z1820,Z5776,Z1820,Z1820⟩,⟨(R u115 Z2626 115),(R Z6739 u7 7),(R u115 Z2626 115),(R u115 Z2626 115)⟩,⟨Z3654,(R Z7238 u74 74),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z291,Z3878,Z7490,Z291⟩,⟨Z1315,Z5359,Z1315,Z1315⟩,⟨(R u112 Z2067 112),(R Z6113 u7 7),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u115 Z3034 115),(R (R Z6900 u6 6) u7 7),(R u115 Z3034 115),(R u115 Z3034 115)⟩⟩,⟨⟨Z548,Z4829,Z7619,Z548⟩,⟨(R u32 Z1431 32),Z5505,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2247 48),Z6349,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3264,(R Z7018 u6 6),Z3264,Z3264⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4970,Z7822,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1631 32),Z5626,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2411 48),Z6568,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3506,(R Z7141 u7 7),Z3506,Z3506⟩⟩,⟨⟨Z1095,Z5189,Z1095,Z1095⟩,⟨Z1856,Z5862,Z1856,Z1856⟩,⟨(R u49 (R u21 Z2699 21) 49),(R Z6762 u74 74),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,⟨Z3704,(R Z7259 u74 74),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3773,Z7307,(R u65 Z118 65)⟩,⟨Z1194,Z5226,Z1194,Z1194⟩,⟨(R (R (R Z1948 u6 6) u37 37) u54 54),Z5989,(R (R (R Z1948 u6 6) u37 37) u54 54),(R (R (R Z1948 u6 6) u37 37) u54 54)⟩,⟨(R u115 Z2818 115),Z6811,(R u115 Z2818 115),(R u115 Z2818 115)⟩⟩,⟨⟨(R Z350 u69 69),Z4746,Z7527,(R Z350 u69 69)⟩,⟨(R Z1357 u74 74),Z5402,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2136,(R Z6160 u7 7),Z2136,Z2136⟩,⟨Z3103,(R Z6928 u6 6),Z3103,Z3103⟩⟩,⟨⟨(R Z614 u74 74),Z4906,Z7714,(R Z614 u74 74)⟩,⟨(R u77 Z1508 77),Z5540,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨Z2295,Z6408,Z2295,Z2295⟩,⟨Z3341,(R (R Z7049 u7 7) u74 74),Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5017,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1655 96),Z5686,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2469 48),Z6660,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3561,(R Z7177 u74 74),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z173,Z3831,Z7331,Z173⟩,⟨(R u32 Z1221 32),Z5312,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1983,(R Z6038 u6 6),Z1983,Z1983⟩,⟨Z2958,Z6849,Z2958,Z2958⟩⟩,⟨⟨Z404,Z4777,Z7555,Z404⟩,⟨Z1389,Z5434,Z1389,Z1389⟩,⟨Z2179,(R Z6205 u74 74),Z2179,Z2179⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z6964 u6 6),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z671,Z4928,Z7753,Z671⟩,⟨(R u96 Z1556 96),Z5574,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u101 (R u77 Z2341 77) 101),Z6493,(R u101 (R u77 Z2341 77) 101),(R u101 (R u77 Z2341 77) 101)⟩,⟨Z3427,(R Z7086 u7 7),Z3427,Z3427⟩⟩,⟨⟨Z1010,Z5062,Z1010,Z1010⟩,⟨(R (R Z1763 u97 97) u114 114),Z5740,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u112 Z2487 112),(R Z6721 u6 6),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3632,(R Z7212 u74 74),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z189,Z3863,Z7366,Z189⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5338,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2038 48),(R Z6075 u6 6),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2999,(R (R (R Z6884 u6 6) u7 7) u74 74),Z2999,Z2999⟩⟩,⟨⟨Z518,Z4803,Z7595,Z518⟩,⟨Z1410,Z5472,Z1410,Z1410⟩,⟨Z2209,Z6258,Z2209,Z2209⟩,⟨Z3223,(R Z6995 u6 6),Z3223,Z3223⟩⟩,⟨⟨(R u77 Z763 77),Z4945,Z7783,(R u77 Z763 77)⟩,⟨(R u96 Z1599 96),Z5601,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2389 112),Z6542,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3465,(R Z7124 u7 7),Z3465,Z3465⟩⟩,⟨⟨Z1039,Z5108,Z1039,Z1039⟩,⟨Z1826,Z5787,Z1826,Z1826⟩,⟨Z2647,(R Z6745 u7 7),Z2647,Z2647⟩,⟨Z3672,(R Z7244 u74 74),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3882,Z7495,(R Z295 u69 69)⟩,⟨Z1322,Z5372,Z1322,Z1322⟩,⟨(R u112 Z2074 112),(R Z6120 u7 7),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u115 Z3045 115),(R (R Z6906 u6 6) u74 74),(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨Z557,Z4839,Z7629,Z557⟩,⟨(R u96 Z1445 96),Z5514,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2254 48),Z6361,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7023 u6 6),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4981,Z7830,(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1636 32),Z5637,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2431 112),Z6580,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3512,(R Z7152 u7 7),Z3512,Z3512⟩⟩,⟨⟨(R u118 Z1134 118),Z5198,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1860,Z5871,Z1860,Z1860⟩,⟨(R u118 Z2780 118),Z6768,(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3733,(R Z7264 u74 74),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3758,(R Z7277 u74 74),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u118 Z1141 118),Z5203,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1868,(R Z5958 u7 7),Z1868,Z1868⟩,⟨(R u118 (R Z2786 u114 114) 118),Z6795,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z331,Z4734,Z7512,Z331⟩,⟨Z1333,Z5381,Z1333,Z1333⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6131 u7 7),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3074,(R (R Z6913 u6 6) u74 74),Z3074,Z3074⟩⟩,⟨⟨Z564,Z4852,Z7691,Z564⟩,⟨(R u96 Z1456 96),Z5525,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2269 112),Z6373,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3318,(R Z7033 u6 6),Z3318,Z3318⟩⟩,⟨⟨Z923,Z4992,Z7842,Z923⟩,⟨(R u96 Z1644 96),Z5655,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2436 112),Z6600,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3525,(R Z7159 u7 7),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3800,Z7314,(R u65 Z129 65)⟩,⟨Z1199,Z5239,Z1199,Z1199⟩,⟨(R u101 Z1955 101),Z5996,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨(R u115 Z2832 115),Z6829,(R u115 Z2832 115),(R u115 Z2832 115)⟩⟩,⟨⟨(R Z378 u7 7),Z4758,Z7533,(R Z378 u7 7)⟩,⟨Z1374,Z5412,Z1374,Z1374⟩,⟨Z2146,(R Z6177 u74 74),Z2146,Z2146⟩,⟨Z3109,(R Z6949 u6 6),Z3109,Z3109⟩⟩,⟨⟨(R u77 Z648 77),Z4914,Z7728,(R u77 Z648 77)⟩,⟨(R u32 Z1523 32),Z5547,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u101 Z2326 101),Z6414,(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3392,(R Z7058 u7 7),Z3392,Z3392⟩⟩,⟨⟨(R u115 Z971 115),Z5029,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨Z1723,Z5696,Z1723,Z1723⟩,⟨(R u112 Z2475 112),Z6692,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3579,(R Z7184 u74 74),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z178,Z3849,Z7349,Z178⟩,⟨(R u96 Z1238 96),Z5321,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u101 Z2004 101),(R Z6050 u6 6),(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6863,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z4785,Z7566,(R u77 (R u65 Z449 65) 77)⟩,⟨Z1398,Z5445,Z1398,Z1398⟩,⟨(R Z2187 u74 74),(R Z6221 u74 74),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3181,(R Z6970 u6 6),Z3181,Z3181⟩⟩,⟨⟨(R Z697 u6 6),Z4933,Z7763,(R Z697 u6 6)⟩,⟨(R u96 Z1561 96),Z5581,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2361 48),Z6508,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3434,(R Z7094 u7 7),Z3434,Z3434⟩⟩,⟨⟨Z1018,Z5067,Z1018,Z1018⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5752,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u115 (R u113 Z2605 113) 115),(R Z6728 u6 6),(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩,⟨Z3642,(R Z7218 u74 74),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z284,Z3869,Z7380,Z284⟩,⟨(R (R Z1304 u81 81) u121 121),Z5345,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R u48 Z2047 48),(R Z6090 u6 6),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6891 u6 6) u7 7),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4813,Z7603,(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1418 32),Z5477,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2237,Z6272,Z2237,Z2237⟩,⟨Z3250,(R Z7002 u6 6),Z3250,Z3250⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4956,Z7793,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1605 96),Z5616,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2404 48),Z6556,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3495,(R Z7131 u7 7),Z3495,Z3495⟩⟩,⟨⟨(R u21 (R u5 Z1050 5) 21),Z5128,(R u21 (R u5 Z1050 5) 21),(R u21 (R u5 Z1050 5) 21)⟩,⟨Z1843,Z5834,Z1843,Z1843⟩,⟨(R u115 Z2660 115),(R Z6751 u74 74),(R u115 Z2660 115),(R u115 Z2660 115)⟩,⟨Z3684,(R Z7250 u74 74),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3762,(R Z7282 u74 74),(R u65 Z67 65)⟩,⟨Z1155,Z5213,Z1155,Z1155⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),Z5966,(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,⟨Z2796,Z6800,Z2796,Z2796⟩⟩,⟨⟨Z335,Z4738,Z7518,Z335⟩,⟨Z1340,Z5385,Z1340,Z1340⟩,⟨Z2113,(R Z6136 u7 7),Z2113,Z2113⟩,⟨Z3080,(R Z6918 u6 6),Z3080,Z3080⟩⟩,⟨⟨Z588,Z4867,Z7698,Z588⟩,⟨(R u21 Z1471 21),Z5531,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u112 Z2279 112),Z6388,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3326,(R (R Z7039 u7 7) u74 74),Z3326,Z3326⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z4996,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u96 Z1648 96),Z5665,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2460 48),Z6640,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3533,(R Z7168 u7 7),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z158,Z3823,Z7319,Z158⟩,⟨(R u32 Z1206 32),Z5252,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u101 Z1959 101),Z6008,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨(R Z2866 u54 54),Z6838,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z385,Z4768,Z7538,Z385⟩,⟨Z1378,Z5417,Z1378,Z1378⟩,⟨Z2159,(R Z6184 u74 74),Z2159,Z2159⟩,⟨(R Z3126 u57 57),(R Z6955 u6 6),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R u77 Z656 77),Z4920,Z7737,(R u77 Z656 77)⟩,⟨(R u32 Z1533 32),Z5558,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u101 Z2332 101),Z6426,(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3397,(R Z7064 u7 7),Z3397,Z3397⟩⟩,⟨⟨Z989,Z5041,Z989,Z989⟩,⟨Z1749,Z5706,Z1749,Z1749⟩,⟨(R u112 Z2479 112),Z6712,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3614,(R Z7202 u74 74),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z182,Z3856,Z7355,Z182⟩,⟨(R u96 Z1245 96),Z5331,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u101 Z2016 101),(R Z6062 u6 6),(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z2988,Z6868,Z2988,Z2988⟩⟩,⟨⟨Z472,Z4791,Z7582,Z472⟩,⟨Z1402,Z5454,Z1402,Z1402⟩,⟨Z2193,Z6238,Z2193,Z2193⟩,⟨(R u118 Z3192 118),(R Z6986 u6 6),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R Z723 u74 74),Z4937,Z7767,(R Z723 u74 74)⟩,⟨(R u32 Z1576 32),Z5586,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2376 112),Z6528,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3451,(R Z7101 u7 7),Z3451,Z3451⟩⟩,⟨⟨Z1025,Z5071,Z1025,Z1025⟩,⟨(R u115 Z1799 115),Z5768,(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u115 (R u113 Z2615 113) 115),(R Z6734 u7 7),(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩,⟨Z3649,(R Z7224 u74 74),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z288,Z3874,Z7387,Z288⟩,⟨Z1309,Z5353,Z1309,Z1309⟩,⟨(R u112 Z2061 112),(R (R Z6104 u7 7) u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u115 Z3030 115),(R (R Z6897 u6 6) u7 7),(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨Z542,Z4819,Z7615,Z542⟩,⟨(R u32 Z1425 32),Z5489,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2241,Z6288,Z2241,Z2241⟩,⟨Z3260,(R Z7007 u6 6),Z3260,Z3260⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4960,Z7819,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1627 32),Z5620,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2408 48),Z6564,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3501,(R Z7136 u7 7),Z3501,Z3501⟩⟩,⟨⟨(R u21 (R u5 Z1058 5) 21),Z5151,(R u21 (R u5 Z1058 5) 21),(R u21 (R u5 Z1058 5) 21)⟩,⟨Z1847,Z5857,Z1847,Z1847⟩,⟨(R Z2680 u114 114),(R Z6757 u74 74),(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3699,(R Z7255 u74 74),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3767,(R Z7290 u74 74),(R u65 Z115 65)⟩,⟨Z1180,Z5220,Z1180,Z1180⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),Z5975,(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨(R Z2809 u51 51),Z6807,(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨(R Z347 u69 69),Z4743,Z7522,(R Z347 u69 69)⟩,⟨(R Z1354 u74 74),Z5396,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z6148 u7 7),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3099,(R Z6923 u6 6),Z3099,Z3099⟩⟩,⟨⟨Z601,Z4903,Z7703,Z601⟩,⟨(R u77 Z1502 77),Z5537,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u112 Z2286 112),Z6397,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3335,(R (R Z7044 u7 7) u74 74),Z3335,Z3335⟩⟩,⟨⟨Z941,Z5013,Z941,Z941⟩,⟨(R u96 Z1652 96),Z5671,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2465 48),Z6649,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3557,(R Z7172 u7 7),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3828,Z7325,(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1215 32),Z5266,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1968,(R (R Z6030 u6 6) u7 7),Z1968,Z1968⟩,⟨(R u118 Z2879 118),Z6844,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z392,Z4773,Z7550,Z392⟩,⟨Z1382,Z5423,Z1382,Z1382⟩,⟨Z2167,(R Z6196 u74 74),Z2167,Z2167⟩,⟨Z3135,(R Z6960 u6 6),Z3135,Z3135⟩⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z4924,Z7748,(R u77 (R Z666 u69 69) 77)⟩,⟨(R u96 Z1547 96),Z5567,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u101 Z2338 101),Z6444,(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3418,(R Z7082 u7 7),Z3418,Z3418⟩⟩,⟨⟨Z993,Z5056,Z993,Z993⟩,⟨(R Z1760 u97 97),Z5731,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2483 112),(R Z6717 u6 6),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3618,(R Z7208 u74 74),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z186,Z3860,Z7360,Z186⟩,⟨(R (R Z1275 u9 9) u17 17),Z5335,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2028,(R Z6066 u6 6),Z2028,Z2028⟩,⟨(R (R Z2996 u114 114) u121 121),Z6873,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4799,Z7591,(R (R Z483 u2 2) u9 9)⟩,⟨Z1407,Z5465,Z1407,Z1407⟩,⟨Z2204,Z6252,Z2204,Z2204⟩,⟨Z3207,(R Z6991 u6 6),Z3207,Z3207⟩⟩,⟨⟨(R (R Z748 u7 7) u13 13),Z4942,Z7779,(R (R Z748 u7 7) u13 13)⟩,⟨(R u32 Z1580 32),Z5592,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2386 112),Z6535,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3460,(R Z7118 u7 7),Z3460,Z3460⟩⟩,⟨⟨Z1036,Z5081,Z1036,Z1036⟩,⟨Z1821,Z5777,Z1821,Z1821⟩,⟨Z2628,(R Z6741 u7 7),Z2628,Z2628⟩,⟨Z3656,(R Z7239 u74 74),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z292,Z3879,Z7491,Z292⟩,⟨Z1316,Z5360,Z1316,Z1316⟩,⟨(R u112 Z2070 112),(R Z6114 u7 7),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3035,(R (R Z6901 u6 6) u74 74),Z3035,Z3035⟩⟩,⟨⟨Z550,Z4831,Z7620,Z550⟩,⟨(R u32 Z1432 32),Z5508,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2248 48),Z6351,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7019 u6 6),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z883,Z4971,Z7827,Z883⟩,⟨(R u32 Z1632 32),Z5631,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2428 112),Z6574,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3508,(R Z7142 u7 7),Z3508,Z3508⟩⟩,⟨⟨(R u21 Z1100 21),Z5192,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1857,Z5865,Z1857,Z1857⟩,⟨(R u118 Z2774 118),(R Z6763 u74 74),(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3706,(R Z7261 u74 74),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3774,Z7309,(R u65 Z125 65)⟩,⟨(R Z1195 u85 85),Z5228,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z1950 u6 6) u54 54),Z5990,(R (R Z1950 u6 6) u54 54),(R (R Z1950 u6 6) u54 54)⟩,⟨(R u115 Z2819 115),Z6812,(R u115 Z2819 115),(R u115 Z2819 115)⟩⟩,⟨⟨(R Z352 u69 69),Z4749,Z7528,(R Z352 u69 69)⟩,⟨(R Z1358 u74 74),Z5404,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2138,(R Z6164 u7 7),Z2138,Z2138⟩,⟨Z3104,(R Z6930 u6 6),Z3104,Z3104⟩⟩,⟨⟨Z616,Z4907,Z7715,Z616⟩,⟨(R u77 Z1511 77),Z5541,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨Z2301,Z6409,Z2301,Z2301⟩,⟨Z3351,(R (R Z7050 u7 7) u74 74),Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5020,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1656 96),Z5692,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2471 48),Z6664,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3563,(R Z7178 u74 74),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z174,Z3832,Z7343,Z174⟩,⟨(R u96 Z1229 96),Z5317,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1994,(R Z6045 u6 6),Z1994,Z1994⟩,⟨Z2959,Z6850,Z2959,Z2959⟩⟩,⟨⟨Z405,Z4778,Z7556,Z405⟩,⟨Z1390,Z5435,Z1390,Z1390⟩,⟨Z2183,(R Z6208 u74 74),Z2183,Z2183⟩,⟨(R Z3155 u117 117),(R Z6965 u6 6),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R Z692 u6 6) u13 13),Z4929,Z7755,(R (R Z692 u6 6) u13 13)⟩,⟨(R u96 Z1557 96),Z5575,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2349 48),Z6494,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3428,(R Z7088 u7 7),Z3428,Z3428⟩⟩,⟨⟨Z1014,Z5063,Z1014,Z1014⟩,⟨Z1765,Z5743,Z1765,Z1765⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z6722 u6 6),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3633,(R Z7213 u74 74),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z190,Z3864,Z7368,Z190⟩,⟨Z1281,Z5339,Z1281,Z1281⟩,⟨(R u48 Z2039 48),(R Z6076 u6 6),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3005,(R (R Z6885 u6 6) u7 7),Z3005,Z3005⟩⟩,⟨⟨Z519,Z4804,Z7596,Z519⟩,⟨Z1411,Z5473,Z1411,Z1411⟩,⟨Z2225,Z6260,Z2225,Z2225⟩,⟨Z3226,(R Z6997 u6 6),Z3226,Z3226⟩⟩,⟨⟨(R u77 Z764 77),Z4946,Z7784,(R u77 Z764 77)⟩,⟨(R u96 Z1600 96),Z5608,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2390 112),Z6545,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3467,(R Z7125 u7 7),Z3467,Z3467⟩⟩,⟨⟨Z1040,Z5117,Z1040,Z1040⟩,⟨Z1828,Z5788,Z1828,Z1828⟩,⟨Z2648,(R Z6746 u7 7),Z2648,Z2648⟩,⟨Z3675,(R Z7245 u74 74),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3883,Z7497,(R Z296 u69 69)⟩,⟨Z1324,Z5373,Z1324,Z1324⟩,⟨(R u112 Z2076 112),(R Z6126 u7 7),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3048 u121 121),(R (R Z6907 u6 6) u74 74),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z559,Z4840,Z7630,Z559⟩,⟨(R u96 Z1446 96),Z5520,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2255 48),Z6362,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7024 u6 6),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4982,Z7831,(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1637 32),Z5642,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2432 112),Z6588,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3514,(R Z7154 u7 7),Z3514,Z3514⟩⟩,⟨⟨(R u118 Z1137 118),Z5199,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1864,Z5872,Z1864,Z1864⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),Z6769,(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,⟨Z3735,(R Z7272 u74 74),Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32908 ok32908)
