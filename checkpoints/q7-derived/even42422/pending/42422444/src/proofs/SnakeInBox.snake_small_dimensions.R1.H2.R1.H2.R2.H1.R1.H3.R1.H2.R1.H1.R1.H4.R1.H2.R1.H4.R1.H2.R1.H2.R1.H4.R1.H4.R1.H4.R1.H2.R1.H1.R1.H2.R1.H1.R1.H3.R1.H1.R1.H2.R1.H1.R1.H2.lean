import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s14838 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 78069889384462) (lf 90117) (lf 90117)) (lf 1548449) (lf 3293467) (lf 9298239990318203011150)) (node (node (lf 7527046286980976582788) (lf 950310) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 14027448525) (lf 3514795) (lf 88520753250326)) (node (node (lf 17044242358287) (lf 7748524308352129875994) (lf 17044242358287) (lf 17044242358287)) (lf 8523604059) (lf 9371846792941266337816) (lf 1157562556476244038)) (node (node (lf 11879702701) (lf 135247850012710) (lf 11879702701) (lf 11879702701)) (lf 69827377979451) (lf 9298239963929923944478) (lf 639588120282644492))) (node (node (node (lf 1543577607) (lf 909805197302775822) (lf 1543577607) (lf 1543577607)) (lf 4899528711) (lf 3162411) (lf 141296371859464)) (node (node (lf 927837191354318991) (lf 111063962566726) (lf 927837191354318991) (lf 927837191354318991)) (lf 12544308438262711230546) (lf 3277179) (lf 10804838436)) (node (node (lf 1319057) (lf 111055640870948) (lf 1319057) (lf 1319057)) (lf 909351) (lf 7527046286976412385308) (lf 141303753916524)) (node (node (lf 65424633258023) (lf 7382859826) (lf 65424633258023) (lf 65424633258023)) (lf 68727329366077) (lf 9150503889449974857772) (lf 76970377658380))) (node (node (node (lf 900812294652559497) (lf 115458787917846) (lf 900812294652559497) (lf 900812294652559497)) (lf 1486230763086635018) (lf 3408193) (lf 141296640311308)) (node (node (lf 47832447049751) (lf 16509747310) (lf 47832447049751) (lf 47832447049751)) (lf 5973401673) (lf 6346391609265000529936) (lf 111061479538726)) (node (node (lf 10920724719606218145800) (lf 115456103563300) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 69826572574799) (lf 8043681221830785957916) (lf 7748272096877392019464)) (node (node (lf 67623924949019) (lf 945864780647383110) (lf 67623924949019) (lf 67623924949019)) (lf 1056889) (lf 9372062977818008420398) (lf 82472901722126))) (node (node (node (lf 13624369291) (lf 557092) (lf 13624369291) (lf 13624369291)) (lf 100344827939109294114897932) (lf 3260747) (lf 2105380)) (node (node (lf 10404369013426366930954) (lf 82470754467862) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 50033349713947) (lf 7379400274593406222360) (lf 141301337702468)) (node (node (lf 12617908397) (lf 135247849619494) (lf 12617908397) (lf 12617908397)) (lf 2023543) (lf 7379535385880762466334) (lf 74771354501128)) (node (lf 8523341883) (lf 3482023) (lf 9150566947541339553850) (lf 7748308128972945932302)))) (node (node (node (node (lf 1204357) (lf 78072573739022) (lf 1204357) (lf 1204357)) (lf 1450145) (lf 3440925) (lf 9298239993616737894484)) (node (node (lf 25840603766799) (lf 13556596786) (lf 25840603766799) (lf 25840603766799)) (lf 1522266157846528083) (lf 3506545) (lf 141297579229210)) (node (node (lf 86441664369572614550798350) (lf 3355754532) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 778329) (lf 7379409283991684235292) (lf 141300801060938)) (node (node (lf 168229171789875) (lf 7248314418) (lf 168229171789875) (lf 168229171789875)) (lf 1702429936633724986) (lf 9297942734051098345516) (lf 9395798028))) (node (node (node (lf 4764852231) (lf 945833994456023054) (lf 4764852231) (lf 4764852231)) (lf 13826064583) (lf 3309867) (lf 725157614727577612)) (node (node (lf 82209907429036952849055752) (lf 13288505414) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1769685) (lf 3416479) (lf 141300800765988)) (node (node (lf 1315079681447600132) (lf 111055641018404) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 1646761) (lf 7600842270470639566876) (lf 141303753916526)) (node (node (lf 3825655861) (lf 108858899480644) (lf 3825655861) (lf 3825655861)) (lf 140754468946108) (lf 9298086849239174463532) (lf 945832893065084940))) (node (node (node (lf 5033271307) (lf 135249997512726) (lf 5033271307) (lf 5033271307)) (lf 113813212455051) (lf 3522881) (lf 88520216051726)) (node (node (lf 819742003801809042) (lf 891795194289356822) (lf 819742003801809042) (lf 819742003801809042)) (lf 5973286937) (lf 7379454313390888255504) (lf 17247928358)) (node (node (lf 163831125229612) (lf 137447141654564) (lf 163831125229612) (lf 163831125229612)) (lf 8523735087) (lf 9298140883638609985564) (lf 9127116808)) (node (node (lf 137451705696443) (lf 108859436679238) (lf 137451705696443) (lf 137451705696443)) (lf 2105593) (lf 9372080995515052818484) (lf 9529868302))) (node (node (node (lf 42333143932939) (lf 884772) (lf 42333143932939) (lf 42333143932939)) (lf 1695823) (lf 3162451) (lf 1318980)) (node (node (lf 102814874558603) (lf 909809595349286934) (lf 102814874558603) (lf 102814874558603)) (lf 120410684874907) (lf 8043492068447412797464) (lf 10805477444)) (node (node (lf 7449468967) (lf 111058459639846) (lf 7449468967) (lf 7449468967)) (lf 8523800631) (lf 8855274911780210950174) (lf 945830694041976840)) (node (lf 8523341871) (lf 3211535) (lf 9298239987019668127816) (lf 78068681310222)))) (node (node (node (node (lf 872488965) (lf 945833992576860174) (lf 872488965) (lf 872488965)) (lf 46734412161093) (lf 3178789) (lf 9298276037806919712880)) (node (node (lf 43433863667727) (lf 950322) (lf 43433863667727) (lf 43433863667727)) (lf 120410953392339) (lf 3342709) (lf 909815645750247450)) (node (node (lf 1318945) (lf 115454224154660) (lf 1318945) (lf 1318945)) (lf 1777873) (lf 8855148809891132719132) (lf 1126010968322555978)) (node (node (lf 12617973941) (lf 108859436351538) (lf 12617973941) (lf 12617973941)) (lf 139654890217658) (lf 7822257251347178405932) (lf 135249326424076))) (node (node (node (lf 13745036271623) (lf 1107963581578461198) (lf 13745036271623) (lf 13745036271623)) (lf 40136939708425) (lf 3227955) (lf 88520081588236)) (node (node (lf 14161207443) (lf 13556940874) (lf 14161207443) (lf 14161207443)) (lf 119311441748167) (lf 3506559) (lf 17247879204)) (node (node (lf 2751782919) (lf 108858899480612) (lf 2751782919) (lf 2751782919)) (lf 16711753897) (lf 7527109337371195686940) (lf 630578719186059272)) (node (node (lf 8120639529) (lf 115456103563332) (lf 8120639529) (lf 8120639529)) (lf 115457138711704186097745982) (lf 7822230230848925761582) (lf 76973196476428))) (node (node (node (lf 221195) (lf 108861986488346) (lf 221195) (lf 221195)) (lf 119860593516682) (lf 3227973) (lf 141296774529038)) (node (node (lf 10330573028833030774792) (lf 82466727837718) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 14564368585) (lf 7527109330774125920272) (lf 141300800766002)) (node (node (lf 1417261) (lf 7248166950) (lf 1417261) (lf 1417261)) (lf 140753663295664) (lf 8043537107742221467678) (lf 9127706632)) (node (node (lf 8389107771) (lf 1107996566927294538) (lf 8389107771) (lf 8389107771)) (lf 3227907) (lf 8855337977568157040698) (lf 115458251046926))) (node (node (node (lf 24740957888517) (lf 16778215460) (lf 24740957888517) (lf 24740957888517)) (lf 114912858267791) (lf 3342675) (lf 2105452)) (node (node (lf 8043618172539944263818) (lf 909811792090529818) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 137453652033690) (lf 7527109335172172431384) (lf 141304022384708)) (node (node (lf 11812593806) (lf 1108000964973576230) (lf 11812593806) (lf 11812593806)) (lf 136905775308983) (lf 8043681222930297585694) (lf 891787500392595464)) (node (lf 516153) (lf 3457297) (lf 9150548943038434689100) (lf 78069889286158)))) (node (node (node (node (lf 4630618117) (lf 7748524301755060109326) (lf 4630618117) (lf 4630618117)) (lf 1459212463588810756) (lf 3326245) (lf 1319041)) (node (node (lf 113811198713999) (lf 14093533252) (lf 113811198713999) (lf 113811198713999)) (lf 119861130453138) (lf 3506553) (lf 141297579835418)) (node (node (lf 270353) (lf 135247849373732) (lf 270353) (lf 270353)) (lf 1712289) (lf 6862945485923151052828) (lf 141301337931858)) (node (node (lf 12617973941) (lf 1126010965704917042) (lf 12617973941) (lf 12617973941)) (lf 2072701) (lf 9297996777246626889772) (lf 76970377641996))) (node (node (node (lf 79791760605869319544422404) (lf 10066739222) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 119310502125705) (lf 3359031) (lf 945844441829752844)) (node (node (lf 17044108140551) (lf 14093811794) (lf 17044108140551) (lf 17044108140551)) (lf 118211661586583) (lf 6862891436130552741904) (lf 141304022384676)) (node (node (lf 3691307015) (lf 111058056986660) (lf 3691307015) (lf 3691307015)) (lf 62129722466349) (lf 9150422815860589019164) (lf 639585916427550728)) (node (node (lf 33539064487963) (lf 137447141654596) (lf 33539064487963) (lf 33539064487963)) (lf 140754603131070) (lf 9371783754641110941742) (lf 891789699818504204))) (node (node (node (lf 10403029131) (lf 10335666202) (lf 10403029131) (lf 10403029131)) (lf 42336231399437) (lf 3457353) (lf 1157562552718147598)) (node (node (lf 50029859676187) (lf 82470620151830) (lf 50029859676187) (lf 50029859676187)) (lf 52232909905995) (lf 7600977371862391160848) (lf 8657944626)) (node (node (lf 7315234853) (lf 111055641018406) (lf 7315234853) (lf 7315234853)) (lf 68727329169461) (lf 9297933719155262193694) (lf 74770146426888)) (node (node (lf 12684992669) (lf 7785529452) (lf 12684992669) (lf 12684992669)) (lf 3318163) (lf 9298077849736501100602) (lf 135249460641806))) (node (node (node (lf 6346382602072256233604) (lf 13556596774) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 114363102478478) (lf 3408225) (lf 2105460)) (node (node (lf 10478164998020239958028) (lf 84669777625114) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 6241820701) (lf 7822320290746845429784) (lf 141300532609094)) (node (node (lf 3288703017) (lf 135247849947174) (lf 3288703017) (lf 3288703017)) (lf 13872528070710125068344) (lf 8855419026968287068190) (lf 78074720927756)) (node (lf 1564849) (lf 3490073) (lf 9298276018015710412876) (lf 78072707858446))))) (node (node (node (node (node (lf 90119) (lf 891790796242960398) (lf 90119) (lf 90119)) (lf 2105533) (lf 3326235) (lf 9372062995410194464846)) (node (node (lf 1171471) (lf 16509747238) (lf 1171471) (lf 1171471)) (lf 14027448521) (lf 3539297) (lf 141297311383574)) (node (node (lf 34636696870935) (lf 84670180868122) (lf 34636696870935) (lf 34636696870935)) (lf 6376087583) (lf 6346391615862070296604) (lf 945866983227408458)) (node (node (lf 16174686381) (lf 1126035154961088550) (lf 16174686381) (lf 16174686381)) (lf 68727731871803) (lf 8043618178033072422952) (lf 639588120685297676))) (node (node (node (lf 2617319431) (lf 909805197436993550) (lf 2617319431) (lf 2617319431)) (lf 5839052807) (lf 3195179) (lf 88519813742600)) (node (node (lf 9346855575561) (lf 115462009143366) (lf 9346855575561) (lf 9346855575561)) (lf 14497259730) (lf 3309947) (lf 10805084196)) (node (node (lf 29140078370853) (lf 115454224252964) (lf 29140078370853) (lf 29140078370853)) (lf 974887) (lf 8043555121041219354652) (lf 137449758998636)) (node (node (lf 65424633258007) (lf 7785529394) (lf 65424633258007) (lf 65424633258007)) (lf 114852675792889672658288700) (lf 9298077842039919706156) (lf 945832893064986636))) (node (node (node (lf 1138699) (lf 10067214358) (lf 1138699) (lf 1138699)) (lf 1486237360156401674) (lf 3440961) (lf 10805690382)) (node (node (lf 47832446984199) (lf 16778215534) (lf 47832446984199) (lf 47832446984199)) (lf 5973401625) (lf 6862900443329807499280) (lf 141300800765990)) (node (node (lf 101166882300040) (lf 1108000964973576228) (lf 101166882300040) (lf 101166882300040)) (lf 69826572574767) (lf 8043699236229295472668) (lf 639585921125171208)) (node (node (lf 8254873627) (lf 945864780781600838) (lf 8254873627) (lf 8254873627)) (lf 1056881) (lf 8855355988668131672116) (lf 84671925010446))) (node (node (node (lf 1155085) (lf 13288128548) (lf 1155085) (lf 1155085)) (lf 114912724082829) (lf 3293515) (lf 1318950)) (node (node (lf 10404369013426501148682) (lf 891795194289618966) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 67626072694811) (lf 8043483061248158040088) (lf 17247862852)) (node (node (lf 103365905588364) (lf 108858899480614) (lf 103365905588364) (lf 103365905588364)) (lf 8523817079) (lf 7527109338470707314718) (lf 891787497708077064)) (node (lf 4228309023) (lf 3514795) (lf 9298140900131284402234) (lf 693632410490978318)))) (node (node (node (node (lf 1204363) (lf 78072707956750) (lf 1204363) (lf 1204363)) (lf 2105521) (lf 3473693) (lf 9372081013107238862932)) (node (node (lf 43432789811215) (lf 14093533234) (lf 43432789811215) (lf 43432789811215)) (lf 185823237144659) (lf 3539313) (lf 141297579343898)) (node (node (lf 87421577519247) (lf 4563714084) (lf 87421577519247) (lf 87421577519247)) (lf 729169) (lf 7526983236581629083676) (lf 141300801110090)) (node (node (lf 168229171806259) (lf 7382532146) (lf 168229171806259) (lf 168229171806259)) (lf 139105067032763) (lf 6862999537914772619308) (lf 111060070252556))) (node (node (node (lf 2617434119) (lf 9076743918260092289038) (lf 2617434119) (lf 2617434119)) (lf 14362935495) (lf 3326251) (lf 10805673996)) (node (node (lf 79724190736521) (lf 115462277578826) (lf 79724190736521) (lf 79724190736521)) (lf 1761367) (lf 3506557) (lf 141301337702436)) (node (node (lf 25841275035655) (lf 115454224400420) (lf 25841275035655) (lf 25841275035655)) (lf 16712081609) (lf 6863008536317934354460) (lf 141304022384750)) (node (node (lf 3825655833) (lf 108859033698372) (lf 3825655833) (lf 3825655833)) (lf 17181941948) (lf 9371873825534146887724) (lf 76973062111244))) (node (node (node (lf 1812062219) (lf 10335059994) (lf 1812062219) (lf 1812062219)) (lf 981897982156300426) (lf 3547567) (lf 909815644944941070)) (node (node (lf 963857191877664914) (lf 909809593067274262) (lf 963857191877664914) (lf 963857191877664914)) (lf 8120901657) (lf 6420241635954756255760) (lf 141304022384678)) (node (node (lf 163830319906826) (lf 4563812390) (lf 163830319906826) (lf 163830319906826)) (lf 69826438094895) (lf 9371927859933582409756) (lf 9127215112)) (node (node (lf 1126004373065261210) (lf 945866979670638666) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 2105585) (lf 8043618185729653817398) (lf 9530015758))) (node (node (node (lf 24740957921293) (lf 901156) (lf 24740957921293) (lf 24740957921293)) (lf 61028197556295) (lf 3227987) (lf 13288874054)) (node (node (lf 6862900449933387776138) (lf 909809595483504662) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 138003407855771) (lf 7527046284777389129752) (lf 17247928388)) (node (node (lf 7449468943) (lf 1126010965704917030) (lf 7449468943) (lf 7449468943)) (lf 69826975031351) (lf 9150422816960100646942) (lf 74774173220872)) (node (lf 8523341855) (lf 3244303) (lf 8855365009061525962828) (lf 945833992576598030)))) (node (node (node (node (lf 2483101701) (lf 78072708104206) (lf 2483101701) (lf 2483101701)) (lf 46734412128261) (lf 3227941) (lf 9372063014101892137072)) (node (node (lf 81605370651179753903570950) (lf 16509747250) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 120410953375891) (lf 3252619) (lf 945844442769276954)) (node (node (lf 270367) (lf 7248068644) (lf 270367) (lf 270367)) (lf 2105561) (lf 9150296715071022415900) (lf 1157562556744679498)) (node (node (lf 12617973941) (lf 945866977925742642) (lf 12617973941) (lf 12617973941)) (lf 1144052860663316666) (lf 8043618180232095678508) (lf 137448349712396))) (node (node (node (lf 22541666230281) (lf 84672461881366) (lf 22541666230281) (lf 22541666230281)) (lf 12101460473106039095304) (lf 3277107) (lf 88520081686540)) (node (node (lf 14161240211) (lf 135253487173706) (lf 14161240211) (lf 14161240211)) (lf 135804250415303) (lf 3539327) (lf 17247928356)) (node (node (lf 30239724199943) (lf 108859033698340) (lf 30239724199943) (lf 30239724199943)) (lf 136355549610152) (lf 7896044218846057807900) (lf 78074452492296)) (node (node (lf 8120639513) (lf 7382859844) (lf 8120639513) (lf 8120639513)) (lf 115457138711701987074490430) (lf 7600896323561772761134) (lf 76973599129612))) (node (node (node (lf 5033385995) (lf 111061009776666) (lf 5033385995) (lf 5033385995)) (lf 1679437) (lf 3260741) (lf 141296774578190)) (node (node (lf 1269787) (lf 82467935797270) (lf 1269787) (lf 1269787)) (lf 1794139) (lf 7896044212248988041232) (lf 141301337702450)) (node (node (lf 3288703013) (lf 7382384678) (lf 3288703013) (lf 3288703013)) (lf 68727597867093) (lf 6862963501421172195358) (lf 9127755784)) (node (node (lf 8389107741) (lf 1126010965705211978) (lf 8389107741) (lf 8389107741)) (lf 3252619) (lf 9371846811632964010042) (lf 9530343438))) (node (node (node (lf 42334217805837) (lf 409638) (lf 42334217805837) (lf 42334217805837)) (lf 113813078204559) (lf 3424597) (lf 1056878)) (node (node (lf 8043618172539877081226) (lf 84669777608730) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 137453651968154) (lf 7822257240352062128152) (lf 1157536168196784198)) (node (node (lf 104465417232526) (lf 1126015363751493670) (lf 104465417232526) (lf 104465417232526)) (lf 139654621749462) (lf 7600977379558972555294) (lf 891787500795248648)) (node (lf 516145) (lf 3490065) (lf 9150666036628746534988) (lf 909805195020779534)))) (node (node (node (node (lf 4630814725) (lf 891790798793261070) (lf 4630814725) (lf 4630814725)) (lf 1459212463857246212) (lf 3211559) (lf 17247862817)) (node (node (lf 783713206245908618) (lf 884804) (lf 783713206245908618) (lf 783713206245908618)) (lf 1744981) (lf 3539321) (lf 141297579884570)) (node (node (lf 1319071) (lf 137447141064740) (lf 1319071) (lf 1319071)) (lf 140751985574048) (lf 7379454319987958022172) (lf 141301337981010)) (node (node (lf 1499191) (lf 115455969345586) (lf 1499191) (lf 1499191)) (lf 68727732084845) (lf 9371783753541599313964) (lf 891789696731217932))) (node (node (node (lf 756688309946753156) (lf 10066886678) (lf 756688309946753156) (lf 756688309946753156)) (lf 13490512009) (lf 3359035) (lf 1157540562351046668)) (node (node (lf 30238650343447) (lf 137453047332946) (lf 30238650343447) (lf 30238650343447)) (lf 135804116164759) (lf 7379400270195359711248) (lf 108856349081633)) (node (node (lf 10846928735012546469894) (lf 111058459639844) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 68726792233005) (lf 9297996768450533867548) (lf 639585918440816648)) (node (node (lf 34638576115739) (lf 909835983628353606) (lf 34638576115739) (lf 34638576115739)) (lf 2105473) (lf 9298077843139431333934) (lf 945832894810177548))) (node (node (node (lf 13624254603) (lf 10335715354) (lf 13624254603) (lf 13624254603)) (lf 59928551710733) (lf 3162443) (lf 10805755926)) (node (node (lf 50029725442059) (lf 82470754369558) (lf 50029725442059) (lf 50029725442059)) (lf 52232909905947) (lf 9372062961325334003728) (lf 141304022384690)) (node (node (lf 4094009357) (lf 115454224400422) (lf 4094009357) (lf 4094009357)) (lf 1675407239156768852) (lf 6862972508620426952734) (lf 74771354386440)) (node (node (lf 4228341815) (lf 135247849963628) (lf 4228341815) (lf 4228341815)) (lf 3326211) (lf 8855364999165921312826) (lf 675618011847245838))) (node (node (node (lf 7526974222789667537028) (lf 14093533222) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 7583965261) (lf 3440993) (lf 17248993398)) (node (node (lf 103364831715482) (lf 1107970178647638042) (lf 103364831715482) (lf 103364831715482)) (lf 8389369933) (lf 7896107267041817853976) (lf 108862456578118)) (node (node (lf 3288702993) (lf 7785529382) (lf 3288702993) (lf 3288702993)) (lf 1153058410315055288) (lf 9150566932148176764958) (lf 639588115450806284)) (node (lf 1564833) (lf 3522841) (lf 9372081008709192351820) (lf 78073110511630))))) (node (node (node (node (node (lf 141837671120900) (lf 909805195020877838) (lf 141837671120900) (lf 141837671120900)) (lf 1515681) (lf 3375389) (lf 9372081009808703979598)) (node (node (lf 17043571204107) (lf 557106) (lf 17043571204107) (lf 17043571204107)) (lf 14027432137) (lf 3285391) (lf 141297311399958)) (node (node (lf 52228882915351) (lf 1107970178648227866) (lf 52228882915351) (lf 52228882915351)) (lf 8523604055) (lf 6715326497336932417564) (lf 1157540566511796298)) (node (node (lf 32439284441139) (lf 108856349327410) (lf 32439284441139) (lf 32439284441139)) (lf 69827243499579) (lf 7527055302971760164908) (lf 9395535884))) (node (node (node (lf 1543626759) (lf 9076707889463073259534) (lf 1543626759) (lf 1543626759)) (lf 118211393167559) (lf 3244331) (lf 141296371875848)) (node (node (lf 44531361898505) (lf 13288439878) (lf 44531361898505) (lf 44531361898505)) (lf 14497259730) (lf 3342715) (lf 17247535140)) (node (node (lf 1315075283132653572) (lf 7785037860) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 581671) (lf 6862972507520915324956) (lf 141304022384748)) (node (node (lf 93696104730989123407855638) (lf 135247849963570) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 114852675792889672121417788) (lf 9371864818334892130348) (lf 76970377756684))) (node (node (node (lf 1812045835) (lf 10067230742) (lf 1812045835) (lf 1812045835)) (lf 1486237360290619402) (lf 3473729) (lf 725164211931660302)) (node (node (lf 10256777031044749778950) (lf 82465922514966) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 8120901717) (lf 7526983229984559317008) (lf 10805428262)) (node (node (lf 3959808045) (lf 7785529380) (lf 3959808045) (lf 3959808045)) (lf 62129856700463) (lf 8855419025868775440412) (lf 639585921259388936)) (node (node (lf 94905178124558541550665754) (lf 108859034009670) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 2105599) (lf 9298239976024551850036) (lf 9529753614))) (node (node (node (lf 15944059559947) (lf 13556596772) (lf 15944059559947) (lf 15944059559947)) (lf 13960323274) (lf 3342667) (lf 2105382)) (node (node (lf 87421711769747) (lf 82470620397590) (lf 87421711769747) (lf 87421711769747)) (lf 67626072629275) (lf 6862900447727854010392) (lf 10805428292)) (node (node (lf 1433647) (lf 108859436351526) (lf 1433647) (lf 1433647)) (lf 69827109511255) (lf 7896044219945569435678) (lf 945830694041829384)) (node (lf 8523341879) (lf 3547567) (lf 9371927876426256826426) (lf 7748326143371455447054)))) (node (node (node (node (lf 9799024772) (lf 891790796243107854) (lf 9799024772) (lf 9799024772)) (lf 2105505) (lf 3490077) (lf 9298239994716249522262)) (node (node (lf 43433863553039) (lf 884786) (lf 43433863553039) (lf 43433863553039)) (lf 185823505580115) (lf 3178869) (lf 88521021358106)) (node (node (lf 855771900802187414) (lf 108856349081636) (lf 855771900802187414) (lf 855771900802187414)) (lf 1056857) (lf 7600770212876601507868) (lf 1107996569813041226)) (node (node (lf 64324987412517) (lf 108858899480626) (lf 64324987412517) (lf 64324987412517)) (lf 140204578660539) (lf 7527109346167288709164) (lf 9396125708))) (node (node (node (lf 4764917767) (lf 78072708431886) (lf 4764917767) (lf 4764917767)) (lf 14362984647) (lf 3457327) (lf 725164211797442572)) (node (node (lf 114908697043081) (lf 13556875338) (lf 114908697043081) (lf 114908697043081)) (lf 47834326425623) (lf 3359103) (lf 17247862820)) (node (node (lf 3154452519) (lf 7382532132) (lf 3154452519) (lf 3154452519)) (lf 16712081577) (lf 8043600157037493141532) (lf 141303753916532)) (node (node (lf 3825639465) (lf 108859436351556) (lf 3825639465) (lf 3825639465)) (lf 69827243729007) (lf 9298140892434703007788) (lf 891789696731480076))) (node (node (node (lf 122891) (lf 10335076378) (lf 122891) (lf 122891)) (lf 113263389532298) (lf 3178821) (lf 945844441963970574)) (node (node (lf 963870386419859607) (lf 945838390623109142) (lf 963870386419859607) (lf 963870386419859607)) (lf 14564384981) (lf 7600833256674315042832) (lf 17247535154)) (node (node (lf 163831125213194) (lf 111055640870950) (lf 163831125213194) (lf 163831125213194)) (lf 13577380161132323012656) (lf 6862945487022662680606) (lf 9127362568)) (node (node (lf 1126004373065261210) (lf 945866979804856394) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 3162371) (lf 7600959380553625829434) (lf 108861181181966))) (node (node (node (lf 42333143965709) (lf 950308) (lf 42333143965709) (lf 42333143965709)) (lf 61028197556239) (lf 3277139) (lf 13557309514)) (node (node (lf 8043492070650799079562) (lf 1125982378402889750) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 138003407790235) (lf 7379508360984463310872) (lf 141303753916484)) (node (node (lf 91277957943850287122137102) (lf 115455969345574) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 140204444672215) (lf 9297996769550045495326) (lf 74774575874056)) (node (lf 17114325179) (lf 3293455) (lf 9298086866831360507980) (lf 78072707842062)))) (node (node (node (node (lf 4630585349) (lf 1107963581578117134) (lf 4630585349) (lf 4630585349)) (lf 1459212463857270853) (lf 3260709) (lf 9372081028500401651824)) (node (node (lf 81605370723237347941498886) (lf 13288128580) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 117661972979858) (lf 3424633) (lf 1157540563290570778)) (node (node (lf 270365) (lf 7382286372) (lf 270365) (lf 270365)) (lf 1777825) (lf 9297870667660967264284) (lf 141301337915474)) (node (node (lf 1507509) (lf 111057922768946) (lf 1507509) (lf 1507509)) (lf 138555311210682) (lf 8855274919476792344620) (lf 693631310979350540))) (node (node (node (lf 40133852274697) (lf 10066624534) (lf 40133852274697) (lf 40133852274697)) (lf 14027399367) (lf 3309875) (lf 88520081833996)) (node (node (lf 115459056910483) (lf 14093746258) (lf 115459056910483) (lf 115459056910483)) (lf 119311441649815) (lf 5829873768000938803216) (lf 141303753916452)) (node (node (lf 3691372583) (lf 108859436351524) (lf 3691372583) (lf 3691372583)) (lf 68727060930637) (lf 8043618171436002656284) (lf 5534662808028219293704)) (node (node (lf 16711622839) (lf 7785529412) (lf 16711622839) (lf 16711622839)) (lf 1153061709118619838) (lf 7896044228741662457902) (lf 891789699281633292))) (node (node (node (lf 614411) (lf 115459056353306) (lf 614411) (lf 614411)) (lf 44535388921925) (lf 3293509) (lf 1157560353694859278)) (node (node (lf 17044376608779) (lf 909809593067290646) (lf 17044376608779) (lf 17044376608779)) (lf 51133398278219) (lf 8043618164838932889616) (lf 17247862834)) (node (node (lf 3288702989) (lf 135247849472038) (lf 3288702989) (lf 3288702989)) (lf 68727597867061) (lf 7527046288075924013086) (lf 675614713312362504)) (node (node (lf 12685107357) (lf 115456103776338) (lf 12685107357) (lf 12685107357)) (lf 3260675) (lf 8043699252721969889338) (lf 9530359822))) (node (node (node (lf 112709673787525) (lf 557094) (lf 112709673787525) (lf 112709673787525)) (lf 114363102478534) (lf 3318163) (lf 2105454)) (node (node (lf 1286173) (lf 84665751093274) (lf 1286173) (lf 1286173)) (lf 8389369947) (lf 7896044216647034552344) (lf 945864784204152902)) (node (node (lf 12752117902) (lf 7382859814) (lf 12752117902) (lf 12752117902)) (lf 139654621749430) (lf 8043699237328807100446) (lf 945830695786921992)) (node (lf 96718788214909369626001440) (lf 3211543) (lf 9298239989218691383372) (lf 945833992576614414)))) (node (node (node (node (lf 9463472261) (lf 891790799330131982) (lf 9463472261) (lf 9463472261)) (lf 1630279) (lf 3309863) (lf 725157614459142152)) (node (node (lf 927828394321764490) (lf 901188) (lf 927828394321764490) (lf 927828394321764490)) (lf 48933972369477) (lf 3187075) (lf 1125988427864424474)) (node (node (lf 1319069) (lf 4563812388) (lf 1319069) (lf 1319069)) (lf 974959) (lf 8043537106642709839900) (lf 17247879276)) (node (node (lf 31339772796951) (lf 115456103563314) (lf 31339772796951) (lf 31339772796951)) (lf 68727732084797) (lf 7600977387255553949740) (lf 945832893064970252))) (node (node (node (lf 900803498022609028) (lf 108861718052886) (lf 900803498022609028) (lf 900803498022609028)) (lf 972891882211819656) (lf 3350935) (lf 141296640294924)) (node (node (lf 30238650327047) (lf 950380) (lf 30238650327047) (lf 30238650327047)) (lf 135804116066455) (lf 7600761199080276983824) (lf 108862456250406)) (node (node (lf 1384489) (lf 1107996566926999588) (lf 1384489) (lf 1384489)) (lf 8523751535) (lf 9371783744745506291740) (lf 7305550239107557474312)) (node (node (lf 3959840795) (lf 909835983762571334) (lf 3959840795) (lf 3959840795)) (lf 1056895) (lf 9298086850338686091310) (lf 945832894944395276))) (node (node (node (lf 10403045515) (lf 311332) (lf 10403045515) (lf 10403045515)) (lf 44535388872717) (lf 3195211) (lf 10805788698)) (node (node (lf 50031738724379) (lf 1107967979624382486) (lf 50031738724379) (lf 50031738724379)) (lf 67626341195851) (lf 5829873772398985314328) (lf 141300532297796)) (node (node (lf 7315234829) (lf 7248314406) (lf 7315234829) (lf 7315234829)) (lf 1675405039931916340) (lf 8043564129339985739806) (lf 74774172958728)) (node (node (lf 4228341807) (lf 137447141703790) (lf 4228341807) (lf 4228341807)) (lf 3350935) (lf 9371873833230728282170) (lf 675618011981463566))) (node (node (node (lf 7527046280383705464964) (lf 884774) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 5436416017) (lf 3473761) (lf 16778535034)) (node (node (lf 103364831715468) (lf 84669777723418) (lf 103364831715468) (lf 103364831715468)) (lf 8389369885) (lf 8043681219631762702360) (lf 141300532625478)) (node (node (lf 3288670225) (lf 135247849963558) (lf 3288670225) (lf 3288670225)) (lf 2056315) (lf 9298140884738121613342) (lf 639588117464072204)) (node (lf 2105535) (lf 3244315) (lf 8855392031758801862734) (lf 1107963581577871374))))) (node (node (node (node (node (lf 1138821) (lf 945833992576712718) (lf 1138821) (lf 1138821)) (lf 2105529) (lf 3391773) (lf 9298140914424935563348)) (node (node (lf 17043571204103) (lf 13288128562) (lf 17043571204103) (lf 17043571204103)) (lf 1728595) (lf 3482023) (lf 88520753315862)) (node (node (lf 52231030431771) (lf 1125984577426145306) (lf 52231030431771) (lf 52231030431771)) (lf 8523603999) (lf 6862900449926877265948) (lf 141300801044554)) (node (node (lf 168228903354419) (lf 115454224400434) (lf 168228903354419) (lf 168228903354419)) (lf 1702428837122097210) (lf 8855220876281263800364) (lf 9395552268))) (node (node (node (lf 2617368583) (lf 945833994321805326) (lf 2617368583) (lf 2617368583)) (lf 117661570236615) (lf 3260715) (lf 1125988426656464904)) (node (node (lf 82209907429036952849072140) (lf 13288456262) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1745106) (lf 3391869) (lf 141300532297764)) (node (node (lf 1315079681179164676) (lf 108856349327396) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 2040009) (lf 7527055294175667142684) (lf 17247928430)) (node (node (lf 135252682408119) (lf 137447141654578) (lf 135252682408119) (lf 135252682408119)) (lf 114852675792886373586534460) (lf 8855364991469339918380) (lf 891789696731332620))) (node (node (node (lf 106507) (lf 10067279894) (lf 106507) (lf 106507)) (lf 120410416455883) (lf 3506497) (lf 88520215904270)) (node (node (lf 10256777044239291965446) (lf 82467935780886) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 8120901705) (lf 8043492064049366286352) (lf 17247879206)) (node (node (lf 3959791627) (lf 135247849963556) (lf 3959791627) (lf 3959791627)) (lf 8523735119) (lf 9150566931048665137180) (lf 9127100424)) (node (node (lf 104466222637210) (lf 108859436662854) (lf 104466222637210) (lf 104466222637210)) (lf 2105597) (lf 9372026952319524274228) (lf 9529769998))) (node (node (node (lf 42332338626571) (lf 14093533220) (lf 42332338626571) (lf 42332338626571)) (lf 13960323212) (lf 3490125) (lf 1318962)) (node (node (lf 102814874558611) (lf 891795196973989910) (lf 102814874558611) (lf 102814874558611)) (lf 138003407855819) (lf 7379409281792660979736) (lf 17247879236)) (node (node (lf 3154436111) (lf 945866977925742630) (lf 3154436111) (lf 3154436111)) (lf 8523800663) (lf 8043618172535514284062) (lf 891787497708224520)) (node (lf 4228243487) (lf 3211529) (lf 9298239979323086733370) (lf 78067876003854)))) (node (node (node (node (lf 1089541) (lf 909805195021025294) (lf 1089541) (lf 1089541)) (lf 9445588753034933305504) (lf 3359007) (lf 9298239996915272777818)) (node (node (lf 25840603750407) (lf 901170) (lf 25840603750407) (lf 25840603750407)) (lf 185823505596499) (lf 3309941) (lf 891801247240732698)) (node (node (lf 855771900802154638) (lf 111055640772644) (lf 855771900802154638) (lf 855771900802154638)) (lf 106390194915959185433296928) (lf 8043492070646436053020) (lf 1157560357721391178)) (node (node (lf 64325524299813) (lf 108859033698354) (lf 64325524299813) (lf 64325524299813)) (lf 139654890217690) (lf 7600896322462261133356) (lf 9396142092))) (node (node (node (lf 1122313) (lf 78073111101454) (lf 1122313) (lf 1122313)) (lf 1646665) (lf 3162419) (lf 141296639705100)) (node (node (lf 10403111059) (lf 13556891722) (lf 10403111059) (lf 10403111059)) (lf 65426781003799) (lf 3383707) (lf 10805428260)) (node (node (lf 3691323431) (lf 909835981346619428) (lf 3691323431) (lf 3691323431)) (lf 16174882985) (lf 7379535384781250838556) (lf 1157562559697469558)) (node (node (lf 3825541145) (lf 111058056986692) (lf 3825541145) (lf 3825541145)) (lf 115457138711704186634616894) (lf 9298239971626505338924) (lf 909804095509397516))) (node (node (node (lf 5033287691) (lf 10335174682) (lf 5033287691) (lf 5033287691)) (lf 119860459298954) (lf 3195205) (lf 141296774512654)) (node (node (lf 10330573028833030774806) (lf 82470754353174) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 14564384969) (lf 7527055287578597376016) (lf 108862456250418)) (node (node (lf 163831125229578) (lf 115454224252966) (lf 163831125229578) (lf 163831125229578)) (lf 13577380161132188794928) (lf 7379454321087469649950) (lf 9127690248)) (node (node (lf 4094124061) (lf 111058057265226) (lf 4094124061) (lf 4094124061)) (lf 3195139) (lf 8043681238323460374586) (lf 111060204470286))) (node (node (node (lf 42334217707533) (lf 16509747236) (lf 42334217707533) (lf 42334217707533)) (lf 114912858300615) (lf 3293523) (lf 14094180434)) (node (node (lf 8043618172539944263826) (lf 84664945770522) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 137453652033738) (lf 7379535382582227583000) (lf 137449758998596)) (node (node (lf 12752126127) (lf 115456103563302) (lf 12752126127) (lf 12752126127)) (lf 140204444672183) (lf 9371783745845017919518) (lf 891787500258377736)) (node (lf 17114325151) (lf 3440913) (lf 8855401037858544992332) (lf 78068681326606)))) (node (node (node (node (lf 2483134469) (lf 7453376396575170412558) (lf 2483134469) (lf 2483134469)) (lf 1459208065542299652) (lf 3309861) (lf 9372081032898448162936)) (node (node (lf 81605370723245044522893318) (lf 13556596804) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 119860996235410) (lf 3449251) (lf 141297579819034)) (node (node (lf 270361) (lf 7784939556) (lf 270361) (lf 270361)) (lf 2105553) (lf 9371657643955939688476) (lf 115459526344786)) (node (node (lf 1540277) (lf 111058056986674) (lf 1540277) (lf 1540277)) (lf 139654822838458) (lf 9150422824656682041388) (lf 7305604284502109274124))) (node (node (node (lf 79791760605864921497911300) (lf 10066640918) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 14564270279) (lf 3326259) (lf 909815644810723340)) (node (node (lf 1237015) (lf 14093762642) (lf 1237015) (lf 1237015)) (lf 135804116164807) (lf 6420169578360718196752) (lf 137449758998564)) (node (node (lf 3154436103) (lf 945866977925742628) (lf 3154436103) (lf 3154436103)) (lf 68727060930605) (lf 8855274910680699322396) (lf 639585916293333000)) (node (node (lf 1531963) (lf 135247849963588) (lf 1531963) (lf 1531963)) (lf 140754603163838) (lf 8855274920576303972398) (lf 891789699415851020))) (node (node (node (lf 9597722763) (lf 10335649818) (lf 9597722763) (lf 9597722763)) (lf 59928551710789) (lf 3342661) (lf 1125988427059118094)) (node (node (lf 32437673631771) (lf 945838390623125526) (lf 32437673631771) (lf 32437673631771)) (lf 51133398278171) (lf 7527172381168909221904) (lf 7382384673)) (node (node (lf 3020201997) (lf 137447141163046) (lf 3020201997) (lf 3020201997)) (lf 66528305913909) (lf 8043555122140730982430) (lf 675614713446580232)) (node (node (lf 16980091067) (lf 9224480037820018114642) (lf 16980091067) (lf 16980091067)) (lf 3293443) (lf 8855355991966666555450) (lf 9530408974))) (node (node (node (lf 112710479093893) (lf 13288128550) (lf 112710479093893) (lf 112710479093893)) (lf 936862535504150670) (lf 3375457) (lf 1319028)) (node (node (lf 10478164982626875817996) (lf 909811792090546202) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 6241869853) (lf 8043618169236979400728) (lf 108858899480609)) (node (node (lf 3288719401) (lf 7785512998) (lf 3288719401) (lf 3288719401)) (lf 13872528070710259286072) (lf 8043744273325080887326) (lf 945830695921139720)) (node (lf 1564861) (lf 3424537) (lf 9372026965513663807564) (lf 78072573640718)))) (node (node (node (node (lf 1006706695) (lf 7748542316153569624078) (lf 1006706695) (lf 1006706695)) (lf 5839069255) (lf 3424553) (lf 10805641224)) (node (node (lf 927837190414786698) (lf 16778215492) (lf 927837190414786698) (lf 927837190414786698)) (lf 64327135158341) (lf 3219847) (lf 1157562553523453978)) (node (node (lf 1319065) (lf 108856349179940) (lf 1319065) (lf 1319065)) (lf 909383) (lf 6862963500321660567580) (lf 17247928428)) (node (node (lf 30239992635415) (lf 1126015363751493682) (lf 30239992635415) (lf 30239992635415)) (lf 68727329366109) (lf 8855355984270085161004) (lf 76973196214284))) (node (node (node (lf 900812294115631236) (lf 111060741341206) (lf 900812294115631236) (lf 900812294115631236)) (lf 1663051) (lf 3375425) (lf 88520082178060)) (node (node (lf 47830836371463) (lf 950382) (lf 47830836371463) (lf 47830836371463)) (lf 1108004270018969750) (lf 8043483056850111528976) (lf 108860308766758)) (node (node (lf 22542605918217) (lf 115455969345572) (lf 22542605918217) (lf 22542605918217)) (lf 7584210991) (lf 7527172387765978988572) (lf 7453124191697502322696)) (node (node (lf 8254873651) (lf 909835984165224518) (lf 8254873651) (lf 8254873651)) (lf 1056893) (lf 9298239972726016966702) (lf 1107962482066833420))) (node (node (node (lf 13624270987) (lf 409636) (lf 13624270987) (lf 13624270987)) (lf 59928551661581) (lf 3244363) (lf 1318948)) (node (node (lf 50031738740763) (lf 1125982378402299926) (lf 50031738740763) (lf 50031738740763)) (lf 67626072694859) (lf 6862891440528599253016) (lf 141300800766020)) (node (node (lf 103365905588364) (lf 7382532134) (lf 103365905588364) (lf 103365905588364)) (lf 1675407238955171892) (lf 8043600158137004769310) (lf 74774575628296)) (node (node (lf 4228341791) (lf 1126035154961088622) (lf 4228341791) (lf 4228341791)) (lf 3449251) (lf 8855419042361449857082) (lf 7453160223793056235534))) (node (node (node (lf 7527046286980976582794) (lf 901158) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 7583965201) (lf 3490145) (lf 17249026170)) (node (node (lf 1302559) (lf 84669777870874) (lf 1302559) (lf 1302559)) (lf 6376087639) (lf 9298059816646293913624) (lf 141300532674630)) (node (node (lf 7583703057) (lf 137447141654566) (lf 7583703057) (lf 7583703057)) (lf 69827377979483) (lf 9371927861033094037534) (lf 7453124193896525578252)) (node (lf 1548473) (lf 3277083) (lf 9150666037728258162766) (lf 1125977980355788814))))))
set_option maxRecDepth 524288 in
private def p14838 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1ec0c081d902c1293e11a8a4d846e0c6a2ddc5bb0435292e10b847988f209020fbc395075607dc1dc4a45889a085a235c28b08d611a422f844d048211e410a448389060a3a51cc5bb042d0fb61f6842894570c8c463c31d10fd1d56116822b04d208bc4fc82408dff0f740a5449d827e12722e4c3f5018d16ee22680048a970564094445982ce052a223c3d7086a061a119c44708b208ca24fc755002a231a24ec0130249125e122848d8556121e134822c890b0b84114822b04d20aac12286050879120e30289fa88fb00841eb4479845e09a4114442f831a061c217812888eb015423a442d802e04921e6c29f051505b60b6842d079911de1458a0f043511d617081bd048a062c239c43708c910f6170828e87e327d412241e5816617220d4c1e503510e9e08b83f0822b04541d343b180c228e21d2c3bf074903e608a80f886f30f041bc437787820dda07bc11501ed0ebe1de83ae82330ef41d840a9823202a2053c119014d0d3e1e1834e81a3045c06840cf822e033a1d1c3bf07450f3e21e83ce886f10f421b4403887a100a200c475080110b6243842c88cf125c23943ff890a0ffa1f3c49f07cd112624e848c861f120c187444788fa0c3a222c479061d0f6e23b830e83eb111c0fa43cd888a07d2002c3cd00090f3e1ed800482270f3c002410982260422221c1190a95107e1a285ba821f046c087410d823604321a8c3cb06a10eae1e383aa87730f141dc437b87920dea1dbc3c5076d0ed61e283b487530f1c1d44141828207d42218497083d10fe0c581750299101e0fa830f08ce11220e2c1f5038a101c21f444b887e07d2219c1f5089611220fcc18b029e05d6515843280fb015c055807c82e305c40fc81748c17012c30546c78dfe1be2247c3250d8d118e1c4848f08c50f561ea800494870f1c1e28390947f00742fd4a1b878e0f1450d43ed88ea0fb251cc2e904a128a61e383c505ce0e3a250c4850941286e176838e8dff0e6c37f460f87960f1c257860f0702177a50ac3350b4927f602982e50489177602a8a148bb70d141e583c50bb60d0c2ee442b88560e2421e84a487070e041bf8a1a81cb0e141c18192813701ec072809a8db71c7413586f88c83015451445ad8c82057438e434b8b260e042d6434586960d1425744d98d32070c39544cf899e136404884c48c2f16941e583c70bd616761a0859d066e17b2305c101004a0fae04b800513fa0faa2e4c10f01e50a16142831a869b0f0c1a640fd823a03f21d2c1d3074915fe0c6888687e306cc165830f07e2033a0c9c3c7078a0c4c154860b0792185c10382030cf20d5c0c985c889030c4c15443f389020fca2a5c17f04fe029a29ec05914850e9e17e80f9074e12ac206c4810819145e2bf854b0a7a037c28b457f8afe15bc06c85e48d171a2c0e181bd0db51a2e34f81bf0d1515fe06e80d70afd1bb60e1814c8ce30a44152461580ba28fa309c11705fa03e22fdc0af01e10fde24b83f68b8f110c0fa44af878a0f2c1e386150792184c1038203033228e42e343ef822e034405483f7092e0fba21cc4af08710fe624083f881f3074c07c447b861e029c1f0847c87e30fdc24b847a87c30f841f8440f895e103a2fbc6ed04ae1c3a2d2c3c5079617dc1e385fb0ce20cdc52285a488ab086c22a81269493085c22a8124948f00740b14a458416080c0b04a438166003222cc48708b1290600e800c947f02bc0064a3d80b60032254c0610019129e25484a69477006c10d8457083204a222ac41707f711d422a43e587ca0fea51cc3550cf128de31e81570d5928d6027824094671c04135872a946307240794a2f851e11b6002846d090a0f523c8c10b01d9198615c822c81f702cc02e800c81d3047407d40e781d2039c00643df861e0f7c23d4495861e0ebc249847687bf0f7c24a837681e3016400640ef81e2002c077465f8cc2197c1074441888207d235cc32510a112b63c383230f2111fe0df818a88cf0f9424143e387c611fc187436b8902119a0d4c1a906d607d41d9843f092712bc25643f5893e0fd21fec49307f91a9635286a3041d117622e83f48d6f1adc35c820e8ccb198c332820e945b0ffc515c485084d28a61208a2793ee053222ec49f08b92896121860588be11aa247c475094511be190878e8877124c1f54407895e10ea1d9c3bd07650f66254840686bf11bc1af83d9091d16ee1e583c7078a18141a186008b0f0f1c2c385ba94470c5c0068a21803a099a50fc9ff04890f461e88004943b015450dc24513ee053a50cc04d02ce053a1eec3dd0855285e21483d7800a0f641eb4a15848a27dc4f243e9893e0fa222fc49308bd109600d812887a7109409283d3082510661ee84189427071c1c84a1188221082507c44d08d127a600289e90251281e0c48a070519283623a846e941712142364a09851e062c503c46f08ea10d2217c42f082312742084a05831a0622501c4850865280612189ff800a117c4fec49307a1027e02b809e93f701541214589803604922c3c3cb078e16242c349f993e2085a4fbc42913eb11d423149f384ae090a4f8c45b089b127422649ef87920f1415b83728b130f2c1e38339067616fa2c3c589066a161a4f6c12713d700144f4c411093a0f324f3c05700192796028814e93c7124c212441b893e106a4f0c05102d2053a144c2ab0511) (q (ReplayFast.packedGroup 6 0x1b820c8c055144e27ea04fc6e707960f24199822f0d62006c01487090e3a095c10b845314161c9c18b8265013e0aac0c883bb06c20f3438c419187960f2418b802904ca1c2438e86e704ae16941e3820b04061ca41b185f90be60cdc0b085a0813f16941e483c506e61ca41b183670be101d61128332805319d404f807500520e6c33c4029862600a415183cb078e064c190833d0c121b241e383c907961844103820306ae06442e2420d83260f2c1e385b90b7907961e483c506ea066c36981870e360634355410d867a16ba074c4af066a064a04fc6cb0b6501d603a868307920f1418e872106e60af437c407581f601d434b80290e2a0f241e283751436066c39286d5037e027c0c58435141a0a2c371829f0e3d039e50486d4813f0f241e282ab055e0dcc390407581a600a438a83c7078a080c0fe807514261c9203ac0d3078a080c0fe837d05c6070c17881cd0bca0cf43074029878a080c0fe8a29005201d404f80e90d061c9415d810d039a1a5c0e181e513de09cc39080e7075a04042b741e581d21be404f40e98626083404f80e9067a28a4074827b03fa080c0e683c50416064c19b81610b3503a60f280ff00ea28a410181fd0526073407482470d160f2c1e3820b0406179c2eb833b02c21652074ca2903fa080c07f8293039a12bc1e583c70d1603a42f385df0a6e0dfc06c869e83cb079451483c70416080c12482bb0d3e1a6c0b08689073605642ac42bb84920a4e514820303fa018417480b314610926014831303fa0434106c2e901660aa414b41e5805228a41e2820303fa034c08681cd03ca1a2c2b741e5945207f410180d3039a00a4086809f07960f1c0f2833d0b0215a41c0831f0e01079651481fd0406034c0e68029021a027c03a820b13de09cc0b980e702d6156c0e185aa81f70c7439040e78c9e196432a83ad03260e6c329409f805201d40f2868501ce03ec514865109b209cc04f41e5841a079416980e701f600a4514871d0d0a1cac34c804b0202038c20084a3070e0e6c393420d81ce03ec13d41e581ce03ec0148a29040607f4127805f039a07f408686850d321944080829281f70184174824e81cf01d40148a2907920f1418b831304a6091c12482bb01660a6414b82ab0536099c03180e7010609cc34282bf0dfa1b9c1ba802d0336079407f80fb001e086c2e4844e83cb080c0fe8a3081cf0c5c03a82470166099c1248029041a07f408781e501da01dc07342bb9452136415d43b187da025a15dc0290d0a0aec04fc09f0d310aee01481fd021a01d41238a29040609cc34286990ca204040e682938e560f1c1e284d90ace15b41bf856e80eb28a410181fd0762073403a83b104f728a43454075805207f41d8810d14520f2c1e483c5062e0c4c10582bb091e05cc02f809d04a2093413380ab00ea00341498373045a08f4216862104f605642df442d8902174215dc3b100520a1c3428699013e1c6438e86b102b20f241e2820b040605842cd83630b2d027e373871d0dfa00b402886b102b2006c34a40299452082c10181fd01620aec1d88661039a10b4345809f02e6123c37e86990ca216b4028802900b6162c511824c8b171b9c37e871d062e0c4c11e8625046200542f48a38891f176c247409f862e082c0fe805f049a0034133807502de027a240c5cd0682174a216ca2905760ec413dc203041605840fe81cd07960f241e383c5040e1a2c0c8858f0b3616542cb85990b160d0413d42bb89020ae415d80b106260aa410181fd145207241e583c9078e082c103829705d2091c345819102c210b42c8858b0b2a165c2c6859906ae0cd438f442d878e19d421685d90df30c7c37c442d885a12ba2ecc339066e1762310c6f90dc608c431044818162120414a47198e5227bc38c45e987960f1c19c833b0bd1121602984848d6f082c103820303fa1c940ac86b68c5f28dc0ac815d0c5d292600d821a943b0f1c1e2838f07220b4c0db8a1c8de7006c52446c38de60c9436146ff80aa1bfa521c43714091bfe37f82408d9b085c4f885b68d97080c0fe8a431436071a35aca17029d19fe08080968cf7063400d8454885710ac0a745bf863a1ad2209ca090d99039602a8589082e0394209438380aa0e0a1f8c3f1085116e61a085be81cb27d44f1824501ca05322dbc05504810cfe1a4833f095d16ce19086ca891f16cc1e583c5091e16e22d5c31d0e5d123e1a085b6885b19fc1d6867a8777123c37e42fb82ae104421642dd863e1bca163c34507960f142d383430b550b16023814a84f70d54393426185f60eec1bf82dd095e09ec13083e300360b1c1628218844f0b44166822694d70bac059829691c3095c10d824305360b4c14b4695942e053207dc0fb0a7a1e0231dc0b111c118e617580b30531083e31d8639041d1a4e34a8693041d29a650b814a94bf0a7c44047a184b6095c3d0446b94be114422f824104d211ac1164a67800a113452b418383060d42532c3a105ea101a531c45f04852986169828c94bf0854117822b08d70aac2354a5d851608bc52dc2ab04551bfe37f8464949b0ae4330822b0506293252cc01500420f4252bc25704352936526822a94ab0f4451c845f08f1294e0c5808194060f5203fc081000e01fa528c29505620c6a0ebc397071e075c1d541b5836a0dea11ac235045107660d1818a8303) (ReplayFast.packedGroup 6 0x29e1028201023e0a7c0cc866f09da0b9c1ac83a909fd029608f84fd0236139c08e84e105e60df41c6838b0a0213fc18381eb01f210142498119063a0eba043c11f023a13840048007001e046c32e80ed014a0ba433680a705f2021a053c11f0236139c33484f9043201a422680cb09f6196c05f80550009021e08d811d0012001c32e80ed014a0bac1028201023e021c0cc83a909da0d6427f4087823e047427080f708160f842048467080a103c05282870cba046c2738009000e003c15083090616021c08481f3014d021e08d811d01da0ba433682d3023e139c04380850116287a052c0070012047408d865d01d603b408f84e10cd20c5433782a509f20be414f80f7081a12ac19c80a505dd0ce61be838b09fe074c1d140a5823e0474270862b062a0a9427c82f901ee0f643378669053a001c004811b0cba03ac0db80ed05a6139c30c801d0c3e0444176867d0672022404280a508560c1c22243398236047400480070cba03b417680eb023e139c0fd8341076e0ce21a0c11f0236139c0fd8405081e04241838501071a0eda19fc15100fd0ce60f5850080d30c54338406782420474033806909750cce11d822885a305fc13f834c859b0b44166822a86370a2c18bca0f04310c4e02f827304990b7614f828483ff08a40ff822c859f0b7c16e41ff859e07fa16ec245057f18141474285850a086a15dc47105150a8e02683ce850b283c1464275839203aa135c2cd032d0986173824e8493095c2db422580be093a106c2bd0459025e01283e907ea025c24680c6805300a4527420b80522932103c02914a107fe0148284832f00a418d4195832e07fc0ca420381ca15f20fec0d90a75079621b8188834f0574162419b860e07ac24a41938a8615d406b85d482e702cc17580ec8293163429080d70aa90436281855701ba154a07dc1c3029d03a60cf818681cf0af40d340e58bc6035c2a4409985ca070c2ee407582ba1bfa014c075065200a203ec01d00f900a601480990e0e1aa40ac870900ea04f436f870b0b12105c20a8a0d1406039411582ab063a1c3c4f783cd03c9039601486c2813301d409e8029062e099404c80e50406082c0b083c9078e1c9c35886e704ae05642d182250b410396101820b02c2026418b802904ca01d409e80e904ae03ec114826901ca1acc07385890b6e27d420b40e584ae080c1058161062e00a4132819b062e00a413285a50406082c0b081fd01ca0d0c19b816f0b0d03ee2d283cb078e0c5c13a86170b3a0aec13540e98406082c0b08099062e00a4132820703fa1a940ac819b01d20c7c36e40e981d2081c101820b03fa1a940ac86eb07960f1c086839b068a092437840e5862e00a413282070406066407d40998416080c0b080e50e3a00a418b820b03fa02640a48275083e05bc106414983261b8c38f8029078e0c4c15f8725075a1c844f782a30e2a0bbc14f82df0c0d039613482290db50266014871d00ea04f418b82650e3e1b8c0a483390d5a0ccc031833f0e3a0b7412a80550036186c03a813d143a1c940728153069e12241f9836b01320d54093841707f627d4130824481330f241e2820b03fa170430181730106026422184da85bb0d0c1a0838305b90ce638e84af068e0cfc15f83830e490cce1e583c9078e169419e85f5044a17ca16eca1d0e49089600d835506a611520cdc5a507960cf42cf41498d5a006c1e483c70c5e18f42c48259082e168c2d083fb06a6086a07dc3cb07920f1c2fa85f306aa170a073c1590e3d027e170828c80eb027c0cd8193067a066c0a480fb07960f241e383c50c02039c03a837281cf0f1c1e5819b0292180407d80e707960f1c16e85f5078e0f241e58611032600a42fb833306ca089430642dd80520c5c132419b829203ec073809f00520f2c1e4831704ca066c19982dd095e0ce41a285f30bd608942f783650e5a0e6c15f872e868b00a418e85f686730f2c1e483c506260dcc4f78225054617fc2f585fd04ae0d4c37542dd862e00a41328335067a16920cdc0fb01ce00a416e819b0e260e6c38542dd813e00a418e870e83370f141e38391036e0e3c169802907920dcc1ba89ef0556066c3828a090da10b1e0298244857f0cfc50e42bb82b2167a157c01b042d052618b802904ca039c04f82bb055e052215dc34703250abe1a08a1482930d1c25740fb81ce00a404f83c7078a03ec1c7839105a606dc157834504d605640a4842913ea0b744fd834701d109ae354826b0d4d0abe101820b02c200a418b827501ce0f2c1e382af0b52180419c82650bd90abe101820b02c200a418b827501ce027c15d820304160584014831704ea039c04f83cb0b4e0cd415740fb8052027c16e820304160584073809f07960f1c07d826b14661a9c0ac86c703260d042d740fb8406082c0b08029062e09d4073809f01f60b1c20f82bb86760abe132861681f7080c105816100520c5c13a80e707960f1c07d86b70b52169c19a86fe81f700a418b827501ce027c101820b02c20c7c35383c7063e1b1c0ac85a881cf027c37c86ad013e03ec014870707960f241e2837306ea27bc155819b0e2a039c39282df051e11a422683330dc61c7c117801b05270a7c10c40e78e2a0f1c1e2838f07220b4c0db80e684f7280c0c34249878a0f1c1c881b7071e0b4c1e4837306ea27bc155819b0826))) (q (ReplayFast.packedGroup 6 0x14d409084d50236159c088820102fa05fc16581b303a60394083810500d103960e982fd04fe05fc16581b3080e040c1d340d181ae00f408f84f7023a14d409084d50236159c0fe8315040a044410080d1035e06ac2c185cb065a064c2ef851704fe0eac1bd833101ca0d842e782fd0592066a06bc03d0236159c08e8201077e05f2068c03d03b6073c068811f09ee047429a812109aa046c2b381fd0222080410481f508820fcc06b84a70b9e04342c180330756039419582fd074a177c13f83370152164c0318162821b00f40ed81cf01a204320edc11b0ace04740f581e30a2e064c2e541cf823a00f429a811b0ace08040e9817d87560392086c11f09ee048426a811103ea035c19885ce81af0fe416481de81a3048426a817d02fe160c19685de807b07f4090811b02220474107803d01ae073c26380d106120c3416182c9059615dc2b8857b021a069428b81db03e210cc0be817f0aa20cbc2bc41f1823606bc198855083b70c5410284b3075e0d841bd41a583f60db41dc410d823604740ed81e10abe064c28b40d1823600f406b8121098e083c0688551006605f40d781830af209fc1f7811b023a0804104806300d6058c08640d1823600f406b8121098e083c0fe8111023a08040d280d103e206ac0d9855f0af60cb42bc827f0326145c140836106e215dc18283af09620f8c1d5823085030c540da419383f60dbc1dc40d1807a035c08d80d103ba15740bdc20903f605ba068c03d01ae048408d84c706320824068817f03250346088803d01ae06940e785c707ee083c0bd80d083bf00d406841a582360f0c1e08579065a15ea0c9c3510af105ee01e811b01ae083c09084c7006a0ca42b8404180c6099a01ec11d040200f41d58548807b046c08e850f03be048425f820f0632074401e854703660b2c0bd804107320e4c16581b3077e04440fd843309360ddc1b083b882f7047408d81fd03f61c8c0bd83b50a2e046c08e850f060e0efc09084bf0222060c2a2817f04fe10cc203849b073e0de20c1c31904120d420bdc3bf023a048425f811106320d841bb849b086601060bd817f0a46060c2a2403d8732083c0d2839303fa1c8c08e8121097e046c0208545066a0cdc0c985230076189c01a80330a820cc428e403b82420c6408f803d0662288401d403d82420804104811f148e00f2020c11d024212fc08f832d0656147402080330c4d06960fd83b903a20efc08d811d0a1e077c09084bf041e044418c820906c20dbc29680bb03560d442a2817f037a112c21c81a483fb07ec1be83b703f909d6090811b098605fc2b4426b823604742b580d90a7107ce08d811d03e5091e08d811d023e137c06c84e48463035c17e857c841f046c08e811f09d2035c2714203878206cc16583de83fb08041be83a90242046c08e83190a2e080c0fe84d5041e08c40bd817f0696060c2ef4231823a14d4100837d0752178c17e81d30236159c18381eb023e13dc09084d5077a0444118843309660ecc12385df06c6178419585cf04fa0b242034247822210cc245812105a21352118c11b0ace0c1c08f84f7024213541de8111035e06cc2c185e1065a177c13f8331069a173c24482c907c5083e08d811d0a2e08041be83a9040607f418c820906a20cf42ef4203823604741c28381040507f608d811d06fe07ce0fe856c839b21b414f88608333055c0924143809a116208cc04b079d042602883ce81f308ac141822c81cf0ec40a740d580aa299a065c009000e1e42064c281053209ac14b40a7856e08b2033c01d13cd00c60538067048e032402380e701f2087418a831901aa007411e80cb0061039e090811d008601ec06ac31f0c7d032e118831f0c45032602180c9013a19aa064c04d0c850196102811b03f6047c06480e7019500c6032803080cf0b4c06a8043049a094c334867700020b72032c121023a019c26b80650a7d0276090811b04e6027207bc0f7064a0c7c36240f9863e1b9207bc6fb06421af206ac0d50086013407b8051008e03e41028201041207ec10782e90c5903e6100820902c2048408d811d00fe091c04e40f781aa193417480510c89036e118803081ab029402180550236047410081fb0e06033e059817304e9029602a80510d21021e02a80470c6d021637a831f0e2d01a606783f70b8d00c6102862b040207ec104865f003a187c0188069027e1992034c121040a08240a184c88063001c004862b003a01a4052861f006600c41008205041207ec32f8669001e046c08e80d5010a03b42b8865d01b6021a06ac007001218ac00e8069014a187c01980310cd20804102820903f6197c007811b023a0214076808701aa1972052c61f0066081408e82090286146a042c62b003a187c0348033006208141048007001e046c04281430a9d02163348201040a08240fd865f0242046c08e8087010a190c04e80a50de6054403f8247014f015433640a582420474100820904a6058403f4087824204740028a390822094c19f812480d318ac00e861f0012003c08d811d023e1384273808701aa036427e806905f20292034c6690236047c27c821900d2115c06583cf0042196a052c669010e034c08f811b09ce047427080d901ae13bc05284fd014e03dc1c5833909fe12ac20680f881ef047c08e84e10236139c04380d301ae13bc10081fb0399) (q (ReplayFast.packedGroup 6 0x8ac169828882870f5c0a1435386421eda10ac2ab05a608ac127822f04a608520dac25703690d1e0ac8231804a05ac53440058462095c002832d068e22421a8c32110b10d3e190888e8463001414c8005065a22244488231053e09cc19c83290f910cb61358886824b22a414f826b10c62284428801b065a05640288417085204940a5812d10ed0d36190890886972534183c321132d02a6190898e800b0c1c0548257000a0d1e14f805508d50016054886d003622040158004860f02a41358307005621da183c26b10c622a400d818d060d0d1607180c103150d0e1ff80e2836b06d4242845b045e29121a0c485004208ec3af433f84d622a219ec23b09090c9e0de89e081df03bc10d40a981520c9a0ffc09d03fd0cee151833988e2115c0f94337864224ca054c0a906610cd619088f286632174190886a81530a7c135801b01520aac19883fb065a0864117822b11410cc60c6832f882e152a196c00b07f6283452480ef81de0a3208cc02502310cae0ac827e865300941514327917e0c8444041e38566078a0ffc31304e607fa18dc05305c227ca0dac05303690c3e14f88bc85e3095c17842cd859a222a186c88b0166213a185c2c9061305640bac1bd04fe05d4502430782b201544f440d181a20e5a13fc05104fd0c0e45580b1107d0c0642980b311550bfe0a3818885fb20d4058886685f322d4058884285ef02cc43342f5916a02cc42b42c985ea0b24058883285eb034c05982c885e3014c1708a25013f0a7c04f4221853e0882175c2c30f310b4600c8784859b02c441c42cb917202c442342c9908202bc42a42c3802e218215fc29f1121088e02283ce8443088c110831a85770b4c12742b58b760f3c129847114c2093a157c18d11010aa602283d68543038c20084348533006c42f428580362172128c2ed04a10a0e0ac89e8828710a40a141e5837a0792140c839015e213a13fc1bd029909f6057884a84f7215c057884284630a7c11842758c762672135c31f064a21fa054c29f0151098e49983211219060618f88be81cf0b8402980e680fb02ac004800b030201f2123c02b048d0936009874c848f05a45344239853e22a2081c29f020508c60058251049a0b4c1298284843f298c228420f882e080e1fd89f508f20aba0fec1590252105c0fac3fb141a07ce52e821883cf016c0f3819704de09320f8c323064220c2056c0ad04f107be08e812100f1030e0de84370212030c0c541eb890e0b1a0f3c263032d041608287d083c708e411541e185620b3414a41df85520a520e8c1d10fad076e15882370455074e093827b082907460c687c8839f0b840de8a06836b0b8412140a9831a006c14580a908d210442268129067629220d9c47108ae0a2c10f8218835f0c8c41841ab864220ba0d4c18d1015069611b82b50455066e0c987c683330c84414419386421f520c1c7c706421fb20bfc31d0ff905f60be8471087905f602983ce82f70b84163416f85ce09840648250800b015400283d7082210a402a8159029604b40924163847608aa08ac2e100a62802074c18d01d1043e02881bd01022812086c43505a60fec12782531491041e1788032820b0a7c3eb40ef85a603ba081c02d055a042415d40ef84a6093a073c46d051903961de81a881bb013407340d983a6045206bc0170331027602f809c81a307bc08740cd857a08aa054c18d06be0a2a034c2b7053101060358530807b285c162403b857e090a019c03302360474077865c806700ec08e803d0066037c090811b01ba12d40c1851104fe05fc1e1811f09ba07f410083ab0a2a0bd40e880a90a2e078402082c90596142419385128083046c08f811d09ba0c5408883db080e124c0d581b3075e14142898361036900ee01e811d023608040fd83010082145a019c12102360c64104803b098600cc13f83510ad100ce18c820906a200f4123803304d60b2c088811b023a00ec28382f700d202a428b830107c6122409084c30ad20cf416840a9840207ec020c3b707560e52019c069023600ec01e811d019a00cc02082ff060215940d2851680d3046c01d8201077e01a2019c11b0076047401e824705860b242b28561034a145c068832b04ea046c2b480cd0242130c10481fb0662153401980a907e612241a6834302de156a068c11b0242130c08e85070632018c03682670ac5033608d8121098609fc13e856906561582020c03d0236047401d850705ee0484261824702220f8c222830f09560f641f280410ad20cb4195854d0ac206bc0ef4041807a046c08e803b0a0e0bdc12381fd04020c641d581f3074a0cd42b180410c2501a61d5856c807708041d58121023a00f406c84b9030614dc13f817f0236033428b83bd00d20c0c12381fd022207cc1c982f50e460cdc19a851f0a6200ec13581b30596101c1f183a109320de201dc121023a12e401d8627006a00cc29783310a31033608e803d01b20c6410480cd06a214da066c069007a03640fd83b906c2033413580d1007a091c090811d01b212e413f83030222080a066c121023a036425c827f02fe0f0c181824702360444100811f0326069429580cd0a6602ec0d5868105860eac3438a6503e5034608e820105ea0eac29d4069823a00f406c81e702f6149201ec03d0632082403483510bbd01a608f803d09ee03442f080d7023a) (ReplayFast.packedGroup 6 0x79217ac051073625a210ac0c3137e26ec184892e821b0c844de40c385ea043406140ef88e2115c07740c383fe0c4c14f80c300b60b4410a42bb86421e7a061c005001a003c061410d80360bd40ff810d00860aec19c829f06c225ec3fd834712ed0aee08c83cf00560e0c18487fa821b07fc00d810d053e0d843fd897706de25ea061c339080610dc02881bd0186042412982bb0179085619c8361042a2452189c91706422512086c01b0672043408c83610186094c18940c3843611dc0618456821b06f40c68a07021a281217ac3af05ea2434184896285eb00ac17a8262876f0a7c45843b58862062a189c96506261fea1d9c321114d088e00c822287630d844b243af93920c844b243ad80a21bb21d1c3a303150eae19087ee87530c744aa43a7864226821d2c04f07ad0e8e1b483888743250c18e8940873f012c0e08358873706f41ac439982d6013435a4081837e0094026808103b10a8e01382a2872f0c844ed439586460cb21c9c2e1037a11d42468a088723231c441438f80a6012c40f438d802a11f21c5c10101c50e1621b80bc870700ac01287f686b300ac1ac436180560d821a2c02114b20f5451783fd14060d121c0c2e106f50dfe12c846a86f70f3c5178465092d07ce14f81f286f301540df8a5286ef0c8411d875086eb0c844ea437380aa09120f5c1350315072e0f581ca862f009c0df804d0605072e14f8317013d041e0fd82010396041a1b8c16902b201440a540fb80a203ea164c2c912dd0a0622b846505010afe19089d28433086415f890486df0564028823086db0d3c4394365863a224a19fc33f11650d0e1908966845b09cc11642f785ee22da19fc31d115d0cbe19089d0865b0c84460432b82b20cac02881bd08520cbc21f4143809a050a185c04b004a04041a183d48553006415442fd863a2462125c04f00921dea10bc21705a6094c12542f98646224a166c321115d0b2e190893885930c744b842bf864623e2140c25700a6292a13ec47303b109ee02a8a5484330c8418e88fa817b038c05e818a83db07b41dc41fd88ca27ea092c25700a61d52005c26d067d0016135800b114a09ac002800b03fa0864057812504d60864005800503fa02bc42882f111510866135800b000a20f20fec83d0162228a0e7c321138504ce19088e6801700140998281026622340998005059a224415f82f111120cb4025800b004e21ca0dac8eb06422352005c1b50036002c1e782188287009c0a141b590be04ce09981b5015e215c0da813304fa006c05780050592073c42d41b5800a04cc13d81b50036001409982c9108e073e14f818d03f906d60028834826704cc0da82cb031a0be414f81ce85f3001417c82cb036a001418542cb826606d416582f110d10b2e00282fc836b04cc436801b059606d445e42cb800a0b2a10ac1bd00a20f744f0836c826704cc1b2836f053e0dc410a8437037a28144344371826622b20f2c18d03ca0ce21b7c13311790d96099800505f104ce099836f06c90856005847108ae0a3410a828a86df07fc1b7801b00a206f4195830902b210a421f83d7027222021b7c86b00a206f4190886d053e0db423883390516005415581630e8d0db61ee814f02d61f9a1b2c00505fa0c2c1654303942e2862099c13300362192099c005060601440de836d12760a7c19c836507ba10dc0a7818b026621e21b6c1bd00a20564195843f10f210a4197c13907ad0bde05888448493067c223421f80321e7204bc3211281001610f826b10c6087c434836d043e001417b836f109606f4028832f033e0c8c04b886f0f8a0adc0ff822d10ca09a4435824913ee27821b7c21f000a219a04bc1670202286404b842286db087c42f436180a206f41acc19f14a50cee0b3860a865f087c42e40dd820206f406e430d84b21eea180c15902950a0e19088b6843f0cbc015830d06020a0c10f801b065a014c52a825711190cbe10f8872865b1f240ff8888861b006c141804b043e223c1a3888c8603087c19642a1849227c452b4283843e0014186421f8676006c14182a1043e21f217ac01b021d0a86015810e8507087c00282f4843f0cec00d83610676087c059830905060d640c6801b065e0c0402a800505410c06180836b11ed0c060ff87e2843f0cec184800506760a0c1ac821f033607fc02a8300843f006c19d818d065e0d6410f836b000a0c0210fc33b05060d64002823f03fe087c3f24361833e05642174283804a063400d804d05050d7e45b80b310b10d66184800504d6214413580b311450cfe0b5860a8677224419d833f00a200ac45e801b06bd0cfe45e833b067e0d843e381ff1162014c12b820306b10dae12b820286cf05ac0a74361917a012c00d802506bf0f5c1acc42906550d5e13881968677216c00280b311710a8618081ff0f85087e05988ab03fe1f420f5c22f090902d6150818a8137087c10d400586be001203ec2e108e2119421e82ab03d500161ab833b06c2001414380b7016a0d6419c805508d60f3c12982590042002400587d30f1a1d3c03e80ab01350d961e7833886c70bb4127436186c20d7e00d835e86c30d5c19d8361000a22b21b0c1ff000a1f4a19dc35706b2009419d435f800a21a21acc29f000a22f21abc00504d622921aac0450efd0a2649c8321121d086623884570b760864129822f049e)))) (q (q (ReplayFast.packedGroup 6 0x16c11e81cb01ee0274018803304a628e4117811307ea0f4421d80650082190c0808229008a09a401a8092808b08bc0328a5b01890106001802d0632099c02d823d0c3d00ce32e804b008a010c016866902c218ac321823d03de027430f80db0cd500c60838064805b0c6413280038cd2000c03681e48007019410082090066018c01680030202057c03540038062000c0be865c805b00cc018800302fa01941028201041207ec020864500be0274112804704c21a3c1698693055a00b2020c0030082017c32140418062000c13080410c9a027404240418006019404f804100ca027c03782ad0d9d01be001824f05a600cc02280b9145d00b60168a2e80db048408e82308007000c019c121023a058403f862a800700cc07280028067018c0434003800600c4037803280d701ac036406f82c2019408d811d0cba19b402e81730cde001407680eb05a606dc241809b018202fc03540338c8619b4032802502c202ec23285b713f609a4169808b006605940db86b480d7048408d811d00de142c03584c480df048408d811d00e601bc25a4003800602940b0866d044611940228121023609640a385b705a609a401981b70d6a059404580a10c850296001806502420474088816100fe18dc052811f0c51029606980a50c6e08040fd81bb0181047e005863e8223048408e81bd02c201fc3194003824204740b0807f0222000c08f81bd0c65047e0db811b023a09640a4815700ca00ac350411180ca00ac3604003824204740b0807f00ca00ac001863104b2026c0ab86a0820f0084012861c81cb096433640cf85ca0c2a060c12102360f3c35a846502ca091413480a080db048408d811d0aaa140c03684c08123024435a409b80ca046c08f814d09d6155404d8428817b05ac35a40bb8652019205cc065005600b435e409b81720f5a02cc269143d010604e8646806308040fd81c9042e041c333804100b219a433b826b0cba00c433e40598082199c090811d00b21ba431a868d00fe05440ba86a280b301041008667042e041c0fd81c90242047432e862b0cfa01fc0df8151017501061008667042e041c0fd81c90066046c08e80eb043a033c02c862b017a0102038c15702e900c600c8065006600c41ac82d3023e0a3c05d807106160efc1ce81550712026c20082a901c2038c05c807309e1026e0328111085210d44f2847f069207a40ce816c81130a6c04d404182c2019401982d300821bbc388865704b20ca40fe4041824204740df80890c92192c12c858d00821342044c1bf00ca00cc01882d302220c6401283d707a210a421a84a308be05340a7847f03b206241c4815502b605940b580e504a2022c044870d056e09da05ec0190cd102ee032803300620b4c08f83ad087e10a421384011406038c05e80bb01820f5c27884f504260a4427940718946129420083dd086e03840a680bd00e20f5a147c387094612942008385055109ae0de81bf0d3905ee059817a84b7055c0a5423d803a08f210ec11b023a018410e80ec82f7046c08e82e900c203b2032c0650cb50236136817a8113048408d85b50aca0224269408b8242046c08e808b099e02342c2806b0a4d0236044808d0ae5094601882d313f60914134808a84930a6c52442438036049a10ec2e905da041a06dc3150632087406d423d82c207ba06dc23d01b5033e02e80ce8463058403f422d802604fc4f641bb85a606ea032c26b0cd6019410bc0050cd1041e083811b023a08040fd821703920184075407584b6059c03a408b8242046c116808b046201cc2608091099508c6090811b023a12dc04884b48117046c08e806f011601b4281422d846201b41164231824204742668073097906461298190845b046c08e85290112143210bc20103f607241778032819f046c08e820103f6033a10ac3f10295030e01180c283cb006431541cb802a187a0b0c201041205820e3c05513fe16da0ddc1c70065016602c805b05e506e615f896a8363012c1c5418b90ea060e52f887a828f012412c8242828b055c0a140b7864a02dc00d8337016e006400d801506460c844a3875d0d5e1e7c0b182b303cd040e14f80ee816f0c9408180b7066d040e0818321114e0c840bc8007033e060c0a2814708e2115c3ea822d04e60aac114828f045e085a0c1c3210faa09cc1bb822882f3067c015817881cb0c1407240d9877e03620c0c019058505f6030836281a3018412840b7800a07fc04f819f016e0c840c188f302ce013418b81f9129206dc176806101a203ca0a2c13f033e00841c68359082e107424e81450275051e20c8437093a051c0c54179809a044c0f2841b02ce04ec09181428207027c081804300c2016c02f817911de1f8c3ca8157046223e20bcc09f066a079404f818d0642240a0a0c1b701fe03ca081c0050019039e0b381f8813f027c07383250509039e04f81030301030e4f5849c813f027c00d80c301ce050448b82f1122505060cf839281cf027c00d80c3126a0bc4498409f8186027c0e582e100a6039c0be82ab02c605040de834482830d843af40e780560d0204fc0c3013e0ec414f80e70056243204fc2e100a6085414f809f031a039c2348a0703ca00842088449037606e435d86bf024e04a41ae81b102f2050210ac965005608e407341e580560922061c0c3042a219400d82f5053e) (q (ReplayFast.packedGroup 6 0x3440398273025605f4176807701a209cc05480b7026501de30a8077017501ce02f805b00e602140fb824d013a04a40a1817902b22392042c05b000a064400d8085027e041402682a30642030c081815913b1021600f801b050e02143a580b7036e03f4077407380be06ac51f817d04a60184039880d0ece077c4d4407380c2006c039813f00360804102829f0cf501ce39e81d70edd01860d2807280bf0c9402f815f00be0aec0b8805f015e03441768269008e018414381a9032a073415387c5004e059c15181af07a216c423880ff0876048414580c7012a0aac00280a302c61d6a085c167004e1ad40a081ae815f053c19a805f864a074404580d104e60d4c00b808b03a2034413982ed00be07844d58157008e091c47180af0216031a0f0c1d102fa094c04580d104e6055c0908239147507460a7808b03fe1ae2045c1d1011605160a2812883a3053c0e8806106a107460d580d105da09a400280c701fe006c0c981af809a009c0b383ea8357053c1a841a985a20baa0afc1ff04c5053e190810710d5049e011802703221cda00ac05b123a2494002829f03221d6400a82b4820f0c94083411d8eee0dc43ba411b864626da082c01b050e07440828209024d041e0838109803605ba083c11d023601cc02d814f034a07fc0af801f020e0c844da810f1315041e02883d70212040c08381aa82bf016c0fb411b8236005c00d808a823704740ff814f02be009c08d81298642204a08dc027035e046c20b83210f02055c0d48128835f009c0d5415f829e04740ff805107ae042422b8471035e057c0f0810f0139078601e87b2835f10a40ff81f3020e20bc1038782820f10a40b381071179065e0b38106823b047400d812b864226aa08ec11d00b6053c0b9812b00ce06bc0cb8051004607841e7818d020626120cbc1fd0ec504ae02882050256065a102c9c702b2084a100c98d02b2082a095c05b000a040c09583ce835f271c3b9815900a2030a0cbc9a902b206ba095c02304090476190814f032e02e408e820f0402261208ec1970172030c0698213035e04ac08e421382862072107c05f1392040c20c83cf02621622105c143100506be0a1880c82570a7c095847108ae12441e6828d14920a4c0d782db05ae097412f82c10dee08ca095c41907ba088c2c480270256069c40d4209883203ba0cbc0d3032d081e0ab80c4840b009c0c8873c84030cac4d441fd86561dba0fdc32b1035051600b8144829f0c840a741b185ce06c20a7c1fb138607fc41489b113aa05640a741fb85ce05cc0fd81b180d206c20fdc9c513920c244c741f782e629020fac465028d07be012815083db0c7442c41e983460de20f3c46306e507961a8884c83c3008c11641b3831a0a7c5034043808629520a5c29f0365028605083fb0295074e098813903a504be00d89ed025e111a0efc15902ce041c508849c83bb0c944804003800608aa0a5c0550295076601383a4817f0a7c00d818d03ea02fa0ebc1590285000e001822882bb0154007837a80070ac4001414982921eec0ab893e829305740a441b183ae07b40fb40fb838603ec51681b080f7119403d4089856e022403440c38026030a0eac3231029072e00d821e83930c8c41540118392005c008875a83931e640098730838b0bec21041bb88520b4c1fd8249052d06ce11083cf0365068649088f1126e027c46540e7834206f407341b78036106421b83cf05fe10920d7c3bf07820d6a0d6c05504b2083c06b4191803a28f20a8c3d1079e117c03dc45711c101e603c807b02a206420cec1c30361065e02880470f2d05de0b3810707da012c012867e803f007c0158176803f007c3ee80230e69007e0138025003d063e01580270fbd0626190894e82f705ec4cf82e5132505ee17082e3133103760b580dc803f007c3ab4177804a008439c40dd804a03720bac321136105ce002889d000a0c8443a416f864222720b6c3211259057e0b6815f0fe105b60b3816b12bd00f6023803c82cb0154180414d8092096a0a5c01b02b2105c2148589025205340a581ad02ee06340c781dd0389026e02881bd013627920b0c1bd0d69057e0b4881282b7015410a4155835e1fe20a7c01b0285048609089910afe247a0a4c1590f390486431818d1151021e1158237010d039e02680e6823f1fd43f187ef0fba027c3f8411d8f2e1ee43d387b506121e6a08dc3fb141a07ca088c28510e9041e026830081fb211c420829f107503de02f806e81e700543a480f186421d42076c00901d70adc02240e5856e077a06dc05b00dd032e0268366819300144f340c781e603b40ea80fc818b05a416240c184da096451a40bf882e090a044c29505a6022205dc0cb0c2902e605c893102ba1e6a05cc15902ae1ed2052c97b031a254a01ec157002e00f2050c01b14ad0276190898a813710a420080e0812708ec0664091931209644ca408b86421ec2043c0f900c502163a5818d0ea501fe1e9814c807f08ec01f400380060d5a039c00303cd01be001816e80db000c0644029800600a2035c00304150196001820680c7000c0cb4045800603e40f0819680770b7c01d4041803a03c201ac003054a0adc07c819680670adc31c4031879e11940488244805b11740634003805a000c0bd86670cde01940168669016e198a001c65d0cd200b418c800304ce) (ReplayFast.packedGroup 6 0x25fc3fc897d004a07a200bc017006f0ae407c8661047e09e200bc01703ca1fbc46889570047070c06740178166223c075836480271fbc01288d080231ddc03387bc800305cc0004003864a0eca000c3250002004c00183b2801b0c8c424400180260034000801b00210006000800d002e006c01f400d850605bc192803d00da0154009800100ba020c01483b3001a03c4011813f01860f3c089815d14aa054c190833907ce0b6416a8255053a084401c8037022e19cc23d403f864201fa00ac02b008e005201ec06d0052004c19080670f1d00a60248075002b0f5c20b803c8003004c000801700360044033878880030c94009804f0002000e01480028003013c00a81e500ae014c000803f0ed2008c4c3816102d226c201fc00103ca00fc011805307ae0f3c214828113aa0c9c4cd403f8eea00fc08e404f802a079402b805301520c843b88023011500560008013002a013c11d800302e9013e02780158026079402b8001002a0194199823b00ce09a400181bd0292190412b830c80cb079402980010026073c033807d017209fc1ee807b138d005602b8015002601e4199806704d209c4042806505360a8403980910f55021619982690026019c000899d0f5205a412c81570dfd01e6009805700f2019c4c787a702d209640ab808503760b1203cc001039d015e00a8001021a0c844e6803581d60cfa000c32503ca02341708035002e006c0078001069e004c00881bd067a1eb402b80ab00f203d4070809b07fa04d41da4011801e279c008408d806a006c00a8896811706f41eb8161086a07aa01ac32501160d3c01a81e480fb043c0c681d2806b0cac0de82e1011a04ac19e807d148600d2046c1b3117900d602989ad006a1db2045c01503ca0d3c1958321139d02160ab814713ee031201ac0230701004e0b980350026005c00d801d03ca0c843b5807f80821ec201ac035032500f601e812d01ad01d609b8131038a053201ac015059a00d40a18159113500d601a8167009a009c0ec81430d6a10740978123030a04ea01ac01d03ca00d4009801700361d8402087a4809f0c8419289aa806b0c9401a804f1016200c404805502d20594214836b1001013e01a801d03ca01fc054804f074e065c0ac842107ba104424e80750eca01ec3b04075832e10a40278333008209a41b580750f4901fe00e837d06421b5c36c89a11316268c14f80a080e716dc4f8821a806b0054183401d864a0074084819300fe014c01383cf0642263c4c582811341007600a8035003a02c40c7805f00e601de00d889680e7012c045405980b20cca01ac325003a005403980350026008c3e780530f9605443e9403580e600d43998073003a006c3e68163056e075201ac073003a005401a873d0e7e014c39f806b0e761d0c00f8150806b01cc00e87cd006a07c2039c07300ee006c1264077864a007400a808500ee007400a8323004e012c1e889e3011a0c840cb89b2811b012c0138151072e0adc0728295062209e41134085821a0c8c02282b7116501fe0258027010901ce192807300fe0074035833304d2006c41d8177113501fe039801b112900d615b81e3006a0a5203bc04b004e0f444f18321012901ce00a801d00e60ecc19982690096009c0b381af0d6a037c50f40738096009c1e889e3021a01ac1998269032e025a00ec01d00e601dc00d881080ef01cc00e80770036004c39d4077864a007403980150036203c19e880c80e70074039801b02e901ce192801d0036005403b832100e626ca03bc01b00b501ce17080130036059c0ac815b04d226ac199876a80b70c844d7401d864a01dc039801500b62064413838f02b2201c0de80c300fe1d0409e801c80ef0054039808d00ed00fe1ee8280803b007419980ad007d023601383a50852065c1ba407783ae272a039c077002a01cc0468129013a008c242832104761d1204ec1150642095c416408d903605640fd820a80e7205c410805102b2030c39f816300e60f5c214827f100901ce0c782bd00e501de00a808d00ee0054025802701170f5c214808a812f0cec4744095832e2712046c04b004e0f3c232810d011a271418d89aa810b06f41814077809601da02fc3211045016e00a805f1132016c0a287af0f5a1df403bc027070101ce191882480bf017c01387d1004e00543bc802700e6096417082dd0fad01ce01387ce80bf01cc02f807300ee005402d83cf08ca1f4406088b680ef00544554073802a016c039808500ee11ba042c05b07aa282c042408b832e22b2042c3b7051901de1e781f480e70b84036c0150599016e029804b06a90056192801500c2016c19b406182e606c200ac01500b6025a02fc3210f79016e03082ed01a205f402d805f04e6005419281ce80c3017c030817301ed018602f8107002a07fc0ee405f8116017c0b980da80bf00540cc801511320054045805f00360184192806c80c3006c00a817900c22102036c1d71381017e40389870036075c4cd405b816601b200ac32500e6017c0d5817d05da034400a827300ee249c48f80b711910056039816d00e606ac042805f01a209a4176805b000a005405b87db0322013424f810a802b01cc02f8005024e1fa40268014810b017c039808500c2249a042c07300be06ac02d808506421fb41518061020624d2042c00f0bf501ce192805f0356))) (q (ReplayFast.packedGroup 6 0x8412b811104f500360338a41003a010a005c2570016003200bc8750032012443d88810316052c00b8876803b009401587c68027004c1a7401b90fe0c7c43b401780920dfa00ac28300230c941908010802701540df8013037e01541bc81350d69002611f80088023001c453400f832a0a9c01185b0801b0e541c8400b819a005c106400980160034165800b0012214c006800f000a006c0208323065e058c15e878b002a20fa007c00b112d003643c800b801e0154006800b003a004400c82590052058c155803b10e1004600e8009001a003c008805502c60ccc1558269059e1e4a00ec00900160034008801d0032096419982690b6e071c23283dd000204dc0d38868803b000415d4011800a01040f2400f8016001c141400d801e003402a816306660aac13482cf113d003e005800102d9002e004817300160044033800f0f4221d40b98067000e1e1c024801c801f05cc0088067001d00460f2801102e621d4020824b0f42001c00ec18b08d500460b98041001f1e34024895d04b20c3c235400b800e21ea004c00906960024007800b00220c8c49e800901a6001c04981a08023003c0048928801f003c008801b01a6007c0de808b002704e409b81f88023002402d800f801221e2005c00b0012256404f88d502c60af419f400b8012001c1a189cc80130cf4004800703122672004c33d00120034003800500ce072c029800f04b229540058321026206b44a0400b800e002c488400f80ce00bc003801106421e8a005c25900a6055c101842904fd00260038009001e002c0bd833d000e248c4a788070036009c02980588017003c004833d000e219c029801b0026007417281c1005a083406682bd04d208bc09282c7001611841ff8a030942038450280d9070d00b60e0801b00a6001c01687f506b21f82016c2e50036014c00380cf11ae009c02c401d800e22ea009c007002600740e487f4803b0704172801b00a6001c1998269058e287c2308027140612841d189708027001c4b9832313ad003e19e800d800e2262004c33d001a014c003816306660aac15e82690012003c49187eb127e23344888257020200940cf802d0481003e003800901a6007400d896d11ae047c08c8280801b0cf400680070741003600e8007059100264ad80011255001e0358007056e021a003c391001a00c41c88009067e00ac02a8321000e26dc009800f003203243df403186460e4200fc05500a2214a004c1db0012018a005c25913f2051a004c26f0469001e003801f01da002417c89528013007c003832101da0ea2003c0070062007c0768154800f00c400f80ed0012001c0078033128e002c03588ce8017002c49c806f01022522019c031006601ac4224033803e003c0bc8031003e00cc076897c8067007c0078081003e0024003803300de00c44bf40338062002c45740318062007c18e80ed0fb100c6190801f006203b418e806b11b900c600f80ed0012001c007800b004a0cfc037831d0062260a00fc287003e00cc01a803712a600e413a80eb05f100e60b989a7101600e447e82e900d20be201cc323134a01a4169816701f500de01a83ab006a0d3401a8033003e0c8401b894b0072234405880eb075100e60b9801b007223d41748069075100e6012804b07aa0c741ff895500d20b4c0ce40378642255a01ac03510d60c840b980eb05f900d6019801f006a00e43ea80b101660a1c01b889d003621fc17b8287073e0d7a01bc97f1372241c476801b006d00e601c87f901d607c201cc039007a006c18b887e807b257c01e88ff05d201a408d403d92be03ac07389b6807325fc01c890705d201a419189de807303ac07389de806f009c02583d5140603a44ee403582e600cc2548a3d01d60c84256831d043201c44c04033803e002c01980b3016207941a581b5006a0a240258077037207041ac8878806b017c3f94033801600d2018c1bf0731007e030800b0512000443c400b803e002a011c2af10b9002e005802305322214011c00b0046002c007853d006201ac42487c1106e039c41940318016003c29e819b006223041908882806307b4073887f04da0372011c181007e1e2200bc269045e1b32005c01f0016005c196401f847e008a00bc3230015004e4db803913b5002e035801f11a20154018801700d6007c01981e50016004c3f8803d12bd004e02a800500260542005c97500161fda019ca6b0536004c4a580d512a1007e0358055003e234c46c8257000a022451588dc803f015400f80319226242c3f3800503dd007e01981e5037a01540358031006e0adc0b1801f07a2043c4f1897b01961fea019c017006628ac4bc87fd007a25f201bc05312c225e401b87fc8063068c0228447030e00941c1843700621fc2022c31d014900fe00d82d0807b01341a34023856e008a01cc00502a100de08c8031800a01ea011c0a701f209e200bc037002e00e40f281bd00461f9c48d80cf1189008e0de80550046007c0b18333056e09a401888df0fba2374172809903ce023c1b480b4806300943ff87fd04fa27f2011c1bd00aa0f441fe802311be1f74172803101c5008e087802300161fea011c97f00461fe201cc017007202cc02282b7007e00f4012817e807b00fc01e831d130500fe18e88dc807b06fc02a80bd06f2068c3fe4039802e02cc02282b711b6) (q (ReplayFast.packedGroup 2 0x230a005c321002a22bc19880b700160c8c190884501262302005c3210ea204fc005400782de001600d800710f2001443a4007800e21d40c1801b03fe05c43e3800710fe05ac00740078022001a005c0bf117d0016002887c800f001c00d40058222002c41b8007000a005c3c3400584ae0444002800d0e92) (ReplayFast.packedGroup 0 0xdb4002800306620014003800b0002002407983210026)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14838 : (runProg 6 (evenMask 217) (s14838,get4 s14838 0) p14838).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6219 := (m.poolC false [9, 54] [63] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h10 h21 h50 h51 h57 h67 h74 h83 h85 h89 h110 h111 h114 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u118 := (R u116 (R u114 (R u113 Z2549 113) 114) 116)
  have u122 := (R u116 (R u114 (R u113 Z2550 113) 114) 116)
  have u98 := (R u116 (R u114 (R u113 Z2551 113) 114) 116)
  have u82 := (R u116 (R u114 (R u113 Z2552 113) 114) 116)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s14838 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z7118 u89 89) u98 98),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u96 Z1650 96),Z3447,Z5833⟩,⟨⟨Z299,(R (R (R (R Z7224 u10 10) u74 74) u83 83) u122 122),Z299,Z299⟩,(R u112 Z2058 112),Z3763,(R Z6274 u118 118)⟩,⟨⟨Z735,Z7454,Z735,Z735⟩,(R u48 Z2404 48),Z5020,Z6600⟩,⟨⟨(R u96 Z1229 96),(R (R Z7630 u83 83) u122 122),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z3109,Z5308,(R Z6897 u119 119)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z7147 u118 118),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u51 Z1775 51),Z3517,(R Z6012 u118 118)⟩,⟨⟨(R Z351 u67 67),(R (R Z7257 u10 10) u74 74),(R Z351 u67 67),(R Z351 u67 67)⟩,(R Z2159 u10 10),Z3870,(R (R Z6350 u82 82) u83 83)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7514 u82 82) u89 89),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u51 (R u49 Z2588 49) 51),Z5093,(R Z6684 u118 118)⟩,⟨⟨Z1375,(R (R (R Z7723 u89 89) u118 118) u119 119),Z1375,Z1375⟩,Z3176,Z5478,(R (R Z6961 u83 83) u98 98)⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R Z7181 u10 10) u74 74),(R Z192 u67 67),(R Z192 u67 67)⟩,(R (R Z1894 u33 33) u53 53),Z3615,(R Z6088 u119 119)⟩,⟨⟨Z531,(R (R (R Z7288 u10 10) u74 74) u119 119),Z531,Z531⟩,(R u48 Z2247 48),Z4769,(R Z6418 u83 83)⟩,⟨⟨(R Z1014 u52 52),(R (R Z7548 u82 82) u119 119),(R Z1014 u52 52),(R Z1014 u52 52)⟩,Z2795,Z5152,Z6741⟩,⟨⟨Z1485,(R Z7777 u118 118),Z1485,Z1485⟩,(R u48 (R u32 Z3283 32) 48),Z5585,(R (R Z7037 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R (R (R Z7205 u10 10) u74 74) u82 82) u98 98),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1950,Z3666,(R (R (R Z6180 u10 10) u74 74) u82 82)⟩,⟨⟨(R Z643 u9 9),(R (R Z7349 u89 89) u119 119),(R Z643 u9 9),(R Z643 u9 9)⟩,Z2313,Z4911,(R Z6544 u98 98)⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R Z7595 u83 83) u98 98),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,Z2999,Z5258,(R (R Z6829 u89 89) u98 98)⟩,⟨(R u32 Z1576 32),Z3335,Z5744,Z7061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7123 u89 89) u118 118),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u96 Z1655 96),Z3454,Z5848⟩,⟨⟨Z308,(R (R (R Z7240 u10 10) u74 74) u89 89),Z308,Z308⟩,(R (R Z2105 u9 9) u33 33),Z3831,(R Z6296 u82 82)⟩,⟨⟨Z748,(R (R (R Z7490 u82 82) u83 83) u89 89),Z748,Z748⟩,(R u48 Z2457 48),Z5063,(R Z6616 u119 119)⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z7692 u89 89) u98 98) u118 118),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R (R Z3131 u53 53) u57 57),Z5429,(R (R (R Z6907 u10 10) u74 74) u98 98)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z7154 u119 119),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R (R Z1814 u67 67) u97 97) u115 115),Z3524,Z6030⟩,⟨⟨Z379,(R (R (R Z7262 u10 10) u74 74) u122 122),Z379,Z379⟩,(R (R (R (R Z2188 u74 74) u98 98) u110 110) u122 122),Z3875,(R Z6372 u82 82)⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R (R Z7523 u82 82) u98 98),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,(R u116 (R u114 Z2670 114) 116),Z5107,(R Z6696 u119 119)⟩,⟨⟨(R u32 Z1414 32),(R (R Z7736 u98 98) u118 118),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R (R Z3207 u110 110) u122 122),Z5486,(R Z6985 u89 89)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z7186 u10 10) u74 74),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1901,Z3619,(R Z6130 u98 98)⟩,⟨⟨(R Z559 u67 67),(R Z7311 u82 82),(R Z559 u67 67),(R Z559 u67 67)⟩,(R u48 Z2260 48),Z4789,(R (R Z6440 u83 83) u122 122)⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R Z7563 u82 82) u119 119),(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,(R u51 Z2805 51),Z5185,(R (R (R Z6751 u10 10) u74 74) u83 83)⟩,⟨⟨(R (R Z1514 u85 85) u89 89),(R (R Z7791 u119 119) u122 122),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u112 (R u96 Z3309 96) 112),Z5652,(R (R (R Z7042 u10 10) u74 74) u89 89)⟩⟩,⟨⟨⟨Z256,(R (R (R (R Z7210 u10 10) u74 74) u82 82) u118 118),Z256,Z256⟩,Z1977,Z3697,(R (R (R Z6194 u10 10) u74 74) u98 98)⟩,⟨⟨Z652,(R Z7372 u118 118),Z652,Z652⟩,Z2339,Z4932,(R (R Z6558 u98 98) u122 122)⟩,⟨⟨(R u21 Z1161 21),(R (R Z7609 u83 83) u122 122),(R u21 Z1161 21),(R u21 Z1161 21)⟩,(R u51 Z3017 51),Z5264,(R Z6841 u98 98)⟩,⟨(R u32 Z1581 32),Z3384,Z5784,(R (R Z7084 u82 82) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z7130 u98 98),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1723,Z3488,Z5869⟩,⟨⟨Z320,(R (R (R (R Z7245 u10 10) u74 74) u89 89) u122 122),Z320,Z320⟩,Z2110,Z3849,Z6318⟩,⟨⟨Z777,(R (R Z7494 u82 82) u83 83),Z777,Z777⟩,(R u112 Z2481 112),Z5069,Z6626⟩,⟨⟨(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R Z7702 u89 89) u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122)⟩,(R (R Z3153 u117 117) u121 121),Z5457,(R (R Z6915 u10 10) u74 74)⟩⟩,⟨⟨⟨Z146,(R Z7168 u119 119),Z146,Z146⟩,Z1822,Z3557,(R Z6050 u83 83)⟩,⟨⟨(R u65 Z447 65),(R (R (R Z7269 u10 10) u74 74) u122 122),(R u65 Z447 65),(R u65 Z447 65)⟩,Z2217,Z3885,(R (R Z6388 u82 82) u119 119)⟩,⟨⟨(R u51 Z946 51),(R (R Z7534 u82 82) u118 118),(R u51 Z946 51),(R u51 Z946 51)⟩,(R u116 Z2674 116),Z5139,(R Z6721 u98 98)⟩,⟨⟨(R u32 Z1431 32),(R (R Z7750 u98 98) u119 119),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z3235,Z5514,(R (R Z6997 u98 98) u119 119)⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),(R (R Z7193 u10 10) u74 74),(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,(R (R Z1923 u97 97) u117 117),Z3635,(R Z6156 u119 119)⟩,⟨⟨(R Z591 u10 10),(R (R Z7321 u83 83) u89 89),(R Z591 u10 10),(R Z591 u10 10)⟩,(R u112 Z2279 112),Z4850,(R Z6504 u89 89)⟩,⟨⟨Z1095,(R (R (R Z7583 u83 83) u89 89) u118 118),Z1095,Z1095⟩,(R (R Z2890 u118 118) u119 119),Z5203,(R (R (R Z6760 u10 10) u74 74) u119 119)⟩,⟨⟨(R u32 Z1523 32),(R Z7813 u119 119),(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z3321,Z5713,(R (R Z7046 u10 10) u74 74)⟩⟩,⟨⟨⟨Z264,(R (R (R Z7214 u10 10) u74 74) u82 82),Z264,Z264⟩,Z2010,Z3706,(R (R (R Z6216 u10 10) u74 74) u118 118)⟩,⟨⟨Z668,(R Z7403 u82 82),Z668,Z668⟩,(R (R Z2344 u110 110) u111 111),Z5003,(R Z6568 u98 98)⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),(R Z7616 u83 83),(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,Z3035,Z5272,(R Z6852 u119 119)⟩,⟨(R u32 Z1628 32),Z3395,Z5804,(R (R Z7097 u83 83) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z7138,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1736 u33 33) u50 50),Z3496,(R (R Z5887 u10 10) u74 74)⟩,⟨⟨Z336,(R (R (R Z7250 u10 10) u74 74) u98 98),Z336,Z336⟩,(R (R Z2135 u97 97) u121 121),Z3863,(R Z6336 u119 119)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7499 u82 82) u83 83),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u112 Z2485 112),Z5077,(R Z6640 u119 119)⟩,⟨⟨(R (R (R Z1359 u74 74) u82 82) u122 122),(R Z7711 u89 89),(R (R (R Z1359 u74 74) u82 82) u122 122),(R (R (R Z1359 u74 74) u82 82) u122 122)⟩,Z3158,Z5462,(R (R Z6949 u82 82) u98 98)⟩⟩,⟨⟨⟨Z165,(R (R (R Z7177 u10 10) u74 74) u89 89),Z165,Z165⟩,Z1853,Z3572,Z6074⟩,⟨⟨Z517,(R (R (R Z7275 u10 10) u74 74) u122 122),Z517,Z517⟩,Z2230,Z4757,(R Z6400 u82 82)⟩,⟨⟨(R u51 Z956 51),(R (R Z7542 u82 82) u119 119),(R u51 Z956 51),(R u51 Z956 51)⟩,Z2750,Z5145,(R Z6735 u83 83)⟩,⟨⟨Z1472,(R (R Z7765 u98 98) u119 119),Z1472,Z1472⟩,(R (R Z3262 u111 111) u119 119),Z5541,(R Z7006 u122 122)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R Z7198 u10 10) u74 74) u119 119),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1931,Z3656,Z6168⟩,⟨⟨Z622,(R (R Z7327 u83 83) u118 118),Z622,Z622⟩,Z2306,Z4868,(R (R Z6519 u89 89) u119 119)⟩,⟨⟨(R u21 Z1102 21),(R (R Z7589 u83 83) u98 98),(R u21 Z1102 21),(R u21 Z1102 21)⟩,Z2965,Z5220,(R (R Z6795 u82 82) u89 89)⟩,⟨⟨(R u96 Z1559 96),(R (R (R Z7843 u118 118) u119 119) u122 122),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z3326,Z5723,(R (R Z7051 u10 10) u74 74)⟩⟩,⟨⟨⟨Z294,(R (R (R Z7219 u10 10) u74 74) u83 83),Z294,Z294⟩,(R (R Z2027 u111 111) u119 119),Z3759,(R (R (R Z6224 u10 10) u74 74) u122 122)⟩,⟨⟨(R Z697 u10 10),(R (R Z7419 u83 83) u119 119),(R Z697 u10 10),(R Z697 u10 10)⟩,(R u48 Z2361 48),Z5014,(R Z6584 u118 118)⟩,⟨⟨(R u32 Z1212 32),(R (R Z7625 u83 83) u118 118),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R Z3078 u52 52),Z5303,(R (R Z6884 u10 10) u74 74)⟩,⟨(R u96 Z1645 96),Z3437,Z5814,(R (R Z7103 u83 83) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z7119 u89 89),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u96 Z1651 96),Z3449,Z5836⟩,⟨⟨Z300,(R (R (R Z7225 u10 10) u74 74) u83 83),Z300,Z300⟩,(R u112 Z2061 112),Z3764,(R Z6276 u118 118)⟩,⟨⟨Z736,(R (R Z7483 u119 119) u122 122),Z736,Z736⟩,(R u48 Z2405 48),Z5058,Z6602⟩,⟨⟨(R u96 Z1242 96),(R Z7632 u83 83),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z3115,Z5368,(R Z6898 u122 122)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z7148 u119 119),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u51 Z1785 51),Z3519,(R Z6014 u119 119)⟩,⟨⟨Z354,(R (R Z7258 u10 10) u74 74),Z354,Z354⟩,(R (R (R Z2183 u98 98) u110 110) u122 122),Z3871,(R (R Z6362 u82 82) u98 98)⟩,⟨⟨Z894,(R (R Z7515 u82 82) u89 89),Z894,Z894⟩,(R u51 (R u49 Z2590 49) 51),Z5097,(R Z6686 u118 118)⟩,⟨⟨Z1376,(R (R (R Z7727 u89 89) u119 119) u122 122),Z1376,Z1376⟩,Z3181,Z5479,(R Z6964 u83 83)⟩⟩,⟨⟨⟨Z194,(R (R (R Z7183 u10 10) u74 74) u118 118),Z194,Z194⟩,(R (R Z1896 u33 33) u53 53),Z3616,(R (R Z6102 u10 10) u74 74)⟩,⟨⟨Z532,(R (R (R Z7289 u10 10) u74 74) u119 119),Z532,Z532⟩,(R u48 Z2249 48),Z4773,(R Z6420 u83 83)⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R Z7550 u82 82),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,Z2796,Z5160,(R Z6743 u118 118)⟩,⟨⟨(R u21 Z1486 21),(R Z7778 u119 119),(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R u48 (R u32 Z3284 32) 48),Z5621,(R (R Z7038 u10 10) u74 74)⟩⟩,⟨⟨⟨Z247,(R (R (R Z7206 u10 10) u74 74) u82 82),Z247,Z247⟩,Z1954,Z3668,(R (R (R Z6182 u10 10) u74 74) u83 83)⟩,⟨⟨(R Z644 u9 9),(R Z7353 u98 98),(R Z644 u9 9),(R Z644 u9 9)⟩,Z2314,Z4916,(R (R Z6552 u98 98) u118 118)⟩,⟨⟨(R (R Z1147 u82 82) u118 118),(R (R Z7600 u83 83) u118 118),(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,(R u51 Z3004 51),Z5259,(R Z6830 u89 89)⟩,⟨(R u32 Z1578 32),Z3337,Z5745,(R Z7069 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7124 u89 89) u119 119),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u96 Z1656 96),Z3455,Z5852⟩,⟨⟨Z309,(R (R (R Z7241 u10 10) u74 74) u89 89),Z309,Z309⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3832,(R Z6308 u89 89)⟩,⟨⟨Z761,(R (R (R Z7491 u82 82) u83 83) u98 98),Z761,Z761⟩,(R u48 Z2465 48),Z5064,(R Z6620 u122 122)⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z7693 u89 89) u98 98) u119 119),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,Z3141,Z5432,(R (R Z6909 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z7156,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R (R Z1815 u67 67) u97 97) u115 115),Z3525,(R (R Z6034 u10 10) u74 74)⟩,⟨⟨Z380,(R (R Z7265 u10 10) u74 74),Z380,Z380⟩,Z2189,Z3878,(R Z6376 u82 82)⟩,⟨⟨Z942,(R (R Z7524 u82 82) u98 98),Z942,Z942⟩,(R u116 Z2671 116),Z5127,(R Z6700 u119 119)⟩,⟨⟨(R u32 Z1419 32),(R (R Z7737 u98 98) u119 119),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R (R (R Z3210 u110 110) u118 118) u122 122),Z5487,(R (R Z6987 u89 89) u118 118)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R (R Z7188 u10 10) u74 74) u82 82),(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1919 u97 97),Z3620,Z6138⟩,⟨⟨(R Z560 u67 67),(R Z7312 u82 82),(R Z560 u67 67),(R Z560 u67 67)⟩,(R u48 Z2261 48),Z4799,(R Z6448 u83 83)⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R (R Z7578 u83 83) u89 89) u98 98),(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,Z2807,Z5186,(R (R (R Z6753 u10 10) u74 74) u89 89)⟩,⟨⟨(R Z1515 u89 89),(R Z7798 u118 118),(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u112 (R u96 Z3310 96) 112),Z5658,(R (R (R Z7043 u10 10) u74 74) u98 98)⟩⟩,⟨⟨⟨Z261,(R (R (R (R Z7211 u10 10) u74 74) u82 82) u119 119),Z261,Z261⟩,Z1989,Z3701,(R (R Z6198 u10 10) u74 74)⟩,⟨⟨Z665,(R Z7373 u119 119),Z665,Z665⟩,Z2340,Z4957,(R (R Z6560 u98 98) u122 122)⟩,⟨⟨(R u21 Z1164 21),(R Z7611 u83 83),(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z3018,Z5265,(R (R Z6844 u98 98) u119 119)⟩,⟨(R u32 Z1582 32),Z3385,Z5792,(R Z7088 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z7133 u98 98) u119 119),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1730,Z3491,Z5870⟩,⟨⟨Z322,(R (R (R Z7246 u10 10) u74 74) u89 89),Z322,Z322⟩,Z2122,Z3854,Z6322⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R (R Z7496 u82 82) u83 83) u118 118),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u112 Z2482 112),Z5070,Z6628⟩,⟨⟨(R (R (R Z1356 u74 74) u89 89) u122 122),(R Z7705 u89 89),(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,(R Z3155 u117 117),Z5459,(R (R Z6916 u10 10) u74 74)⟩⟩,⟨⟨⟨Z158,(R (R Z7173 u10 10) u74 74),Z158,Z158⟩,(R Z1843 u52 52),Z3559,(R Z6058 u89 89)⟩,⟨⟨(R u65 Z450 65),(R (R Z7270 u10 10) u74 74),(R u65 Z450 65),(R u65 Z450 65)⟩,Z2223,Z3886,(R (R Z6392 u82 82) u122 122)⟩,⟨⟨Z953,(R (R Z7535 u82 82) u119 119),Z953,Z953⟩,(R u116 (R Z2679 u115 115) 116),Z5142,(R (R Z6731 u10 10) u74 74)⟩,⟨⟨(R u32 Z1432 32),(R (R (R Z7759 u98 98) u118 118) u119 119),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z3236,Z5534,(R (R Z6998 u98 98) u122 122)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z7194 u10 10) u74 74),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1924,Z3637,(R Z6160 u122 122)⟩,⟨⟨Z618,(R (R Z7322 u83 83) u98 98),Z618,Z618⟩,Z2295,Z4853,(R Z6508 u89 89)⟩,⟨⟨(R u21 Z1096 21),(R (R (R Z7584 u83 83) u89 89) u119 119),(R u21 Z1096 21),(R u21 Z1096 21)⟩,Z2958,Z5211,(R (R (R Z6761 u10 10) u74 74) u122 122)⟩,⟨⟨(R u32 Z1535 32),(R Z7814 u119 119),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z3322,Z5716,(R (R (R Z7048 u10 10) u74 74) u118 118)⟩⟩,⟨⟨⟨Z267,(R (R (R (R Z7216 u10 10) u74 74) u83 83) u89 89),Z267,Z267⟩,Z2016,Z3710,(R (R (R Z6219 u10 10) u74 74) u119 119)⟩,⟨⟨Z670,(R (R Z7407 u82 82) u119 119),Z670,Z670⟩,(R (R Z2345 u110 110) u111 111),Z5005,Z6572⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R Z7617 u83 83),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,(R (R Z3046 u115 115) u121 121),Z5277,(R Z6853 u122 122)⟩,⟨(R u32 Z1629 32),Z3397,Z5811,(R Z7099 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z7140 u118 118),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1737 u33 33) u50 50),Z3500,(R Z5934 u118 118)⟩,⟨⟨(R Z347 u67 67),(R (R (R (R Z7252 u10 10) u74 74) u98 98) u118 118),(R Z347 u67 67),(R Z347 u67 67)⟩,Z2136,Z3864,(R Z6340 u122 122)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z7500 u82 82) u83 83),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u112 (R (R Z2487 u110 110) u111 111) 112),Z5078,(R Z6644 u122 122)⟩,⟨⟨Z1360,(R (R Z7713 u89 89) u118 118),Z1360,Z1360⟩,Z3163,Z5463,(R Z6950 u82 82)⟩⟩,⟨⟨⟨(R Z188 u67 67),(R (R (R Z7178 u10 10) u74 74) u98 98),(R Z188 u67 67),(R Z188 u67 67)⟩,(R u116 Z1854 116),Z3589,Z6076⟩,⟨⟨Z518,(R (R Z7277 u10 10) u74 74),Z518,Z518⟩,Z2231,Z4758,(R Z6413 u83 83)⟩,⟨⟨(R Z957 u17 17),(R (R Z7543 u82 82) u122 122),(R Z957 u17 17),(R Z957 u17 17)⟩,Z2754,Z5146,(R Z6738 u98 98)⟩,⟨⟨Z1478,(R Z7771 u118 118),Z1478,Z1478⟩,Z3264,Z5557,(R Z7017 u118 118)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z7199 u10 10) u74 74) u122 122),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1934,Z3661,(R (R Z6170 u10 10) u74 74)⟩,⟨⟨Z627,(R (R Z7328 u83 83) u119 119),Z627,Z627⟩,Z2308,Z4902,(R Z6532 u89 89)⟩,⟨⟨(R u21 Z1103 21),(R (R Z7590 u83 83) u98 98),(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R (R Z2967 u50 50) u57 57),Z5224,(R (R Z6796 u82 82) u98 98)⟩,⟨⟨(R u32 Z1573 32),(R (R Z7844 u118 118) u119 119),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z3327,Z5728,(R Z7054 u82 82)⟩⟩,⟨⟨⟨Z295,(R (R (R Z7220 u10 10) u74 74) u83 83),Z295,Z295⟩,(R u48 Z2044 48),Z3760,(R (R Z6228 u10 10) u74 74)⟩,⟨⟨(R (R Z720 u74 74) u110 110),(R Z7421 u83 83),(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,(R u48 Z2362 48),Z5015,(R Z6586 u119 119)⟩,⟨⟨(R u32 Z1215 32),(R (R (R Z7627 u83 83) u119 119) u122 122),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R Z3101 u122 122),Z5304,(R Z6888 u83 83)⟩,⟨(R u96 Z1646 96),Z3439,Z5816,(R (R Z7104 u83 83) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R Z7120 u89 89),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,(R u96 Z1653 96),Z3451,Z5837⟩,⟨⟨Z302,(R (R (R (R Z7238 u10 10) u74 74) u89 89) u98 98),Z302,Z302⟩,(R u112 Z2067 112),Z3823,(R Z6280 u119 119)⟩,⟨⟨Z737,(R Z7484 u119 119),Z737,Z737⟩,(R u48 Z2407 48),Z5061,Z6604⟩,⟨⟨Z1255,(R (R Z7688 u89 89) u98 98),Z1255,Z1255⟩,Z3121,Z5422,(R (R (R Z6903 u10 10) u74 74) u82 82)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z7150,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1796,Z3521,(R Z6016 u119 119)⟩,⟨⟨Z360,(R (R (R Z7260 u10 10) u74 74) u118 118),Z360,Z360⟩,(R (R (R Z2184 u74 74) u98 98) u110 110),Z3872,(R (R Z6364 u82 82) u98 98)⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R (R (R Z7519 u82 82) u89 89) u122 122),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,(R u51 (R u49 Z2591 49) 51),Z5104,(R Z6688 u118 118)⟩,⟨⟨Z1383,(R (R Z7728 u89 89) u119 119),Z1383,Z1383⟩,Z3182,Z5480,(R (R Z6982 u89 89) u98 98)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R (R Z7184 u10 10) u74 74) u119 119),(R u1 Z199 1),(R u1 Z199 1)⟩,(R (R Z1897 u33 33) u53 53),Z3617,Z6110⟩,⟨⟨(R Z534 u9 9),(R (R Z7307 u82 82) u83 83),(R Z534 u9 9),(R Z534 u9 9)⟩,(R u48 Z2254 48),Z4775,(R (R Z6434 u83 83) u119 119)⟩,⟨⟨(R u21 Z1044 21),(R (R (R Z7561 u82 82) u119 119) u122 122),(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z2797,Z5183,(R Z6744 u119 119)⟩,⟨⟨Z1489,(R (R Z7787 u118 118) u119 119),Z1489,Z1489⟩,(R u112 (R u96 Z3300 96) 112),Z5648,(R (R (R Z7039 u10 10) u74 74) u82 82)⟩⟩,⟨⟨⟨Z249,(R (R (R Z7207 u10 10) u74 74) u82 82),Z249,Z249⟩,(R (R (R Z1971 u98 98) u110 110) u118 118),Z3670,(R (R (R Z6184 u10 10) u74 74) u83 83)⟩,⟨⟨Z645,(R (R Z7357 u98 98) u118 118),Z645,Z645⟩,Z2315,Z4926,(R (R Z6554 u98 98) u119 119)⟩,⟨⟨Z1148,(R (R Z7602 u83 83) u122 122),Z1148,Z1148⟩,Z3005,Z5262,(R Z6832 u89 89)⟩,⟨(R u32 Z1579 32),Z3339,Z5746,Z7075⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R Z7128 u98 98),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,(R u96 Z1657 96),Z3456,Z5858⟩,⟨⟨Z310,(R (R (R (R Z7243 u10 10) u74 74) u89 89) u118 118),Z310,Z310⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3842,(R Z6310 u98 98)⟩,⟨⟨(R Z773 u111 111),(R (R Z7492 u82 82) u83 83),(R Z773 u111 111),(R Z773 u111 111)⟩,(R u48 Z2466 48),Z5065,Z6622⟩,⟨⟨Z1316,(R (R Z7700 u89 89) u118 118),Z1316,Z1316⟩,Z3147,Z5455,(R (R (R Z6912 u10 10) u74 74) u118 118)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z7163 u118 118) u119 119),(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R (R Z1817 u67 67) u97 97) u115 115),Z3540,Z6042⟩,⟨⟨Z392,(R (R (R Z7267 u10 10) u74 74) u118 118),Z392,Z392⟩,Z2204,Z3880,(R (R Z6384 u82 82) u118 118)⟩,⟨⟨(R u51 Z943 51),(R (R (R Z7527 u82 82) u98 98) u119 119),(R u51 Z943 51),(R u51 Z943 51)⟩,(R u116 Z2672 116),Z5133,(R Z6704 u122 122)⟩,⟨⟨(R u32 Z1424 32),(R (R Z7738 u98 98) u122 122),(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z3222,Z5501,(R Z6992 u98 98)⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),(R (R (R Z7189 u10 10) u74 74) u83 83),(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,(R (R Z1920 u97 97) u117 117),Z3632,Z6142⟩,⟨⟨(R Z563 u67 67),(R Z7313 u82 82),(R Z563 u67 67),(R Z563 u67 67)⟩,(R u112 Z2269 112),Z4805,(R (R Z6496 u89 89) u98 98)⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R Z7580 u83 83) u89 89),(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,(R Z2865 u52 52),Z5197,(R (R (R Z6754 u10 10) u74 74) u98 98)⟩,⟨⟨(R Z1516 u85 85),(R Z7799 u119 119),(R Z1516 u85 85),(R Z1516 u85 85)⟩,Z3317,Z5709,(R (R Z7044 u10 10) u74 74)⟩⟩,⟨⟨⟨Z262,(R (R (R (R Z7212 u10 10) u74 74) u82 82) u122 122),Z262,Z262⟩,Z1993,Z3703,(R (R Z6202 u10 10) u74 74)⟩,⟨⟨Z666,(R Z7394 u119 119),Z666,Z666⟩,Z2341,Z4981,(R Z6564 u98 98)⟩,⟨⟨Z1173,(R (R Z7613 u83 83) u118 118),Z1173,Z1173⟩,Z3031,Z5266,(R (R Z6845 u98 98) u122 122)⟩,⟨(R u96 Z1602 96),Z3388,Z5794,(R (R Z7091 u82 82) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z7135 u98 98),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1733 u33 33) u50 50),Z3493,Z5871⟩,⟨⟨Z323,(R (R (R Z7248 u10 10) u74 74) u98 98),Z323,Z323⟩,(R (R Z2133 u97 97) u121 121),Z3860,Z6324⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R (R Z7497 u82 82) u83 83) u119 119),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u112 Z2483 112),Z5071,(R Z6636 u118 118)⟩,⟨⟨(R (R (R (R Z1357 u74 74) u82 82) u89 89) u122 122),(R (R Z7707 u89 89) u118 118),(R (R (R (R Z1357 u74 74) u82 82) u89 89) u122 122),(R (R (R (R Z1357 u74 74) u82 82) u89 89) u122 122)⟩,(R (R Z3156 u117 117) u121 121),Z5460,(R Z6933 u83 83)⟩⟩,⟨⟨⟨Z159,(R (R (R Z7174 u10 10) u74 74) u82 82),Z159,Z159⟩,(R u116 Z1850 116),Z3560,(R Z6062 u98 98)⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R (R Z7273 u10 10) u74 74) u118 118),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,Z2224,Z4751,(R Z6396 u82 82)⟩,⟨⟨(R u51 Z954 51),(R (R Z7536 u82 82) u122 122),(R u51 Z954 51),(R u51 Z954 51)⟩,Z2748,Z5143,Z6732⟩,⟨⟨(R u96 Z1446 96),(R (R (R Z7763 u98 98) u119 119) u122 122),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R Z3259 u119 119),Z5536,(R Z7004 u118 118)⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),(R (R Z7195 u10 10) u74 74),(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,Z1925,Z3639,Z6164⟩,⟨⟨Z620,(R Z7324 u83 83),Z620,Z620⟩,Z2300,Z4854,(R (R Z6516 u89 89) u118 118)⟩,⟨⟨(R u21 Z1098 21),(R (R Z7586 u83 83) u89 89),(R u21 Z1098 21),(R u21 Z1098 21)⟩,Z2959,Z5213,(R Z6765 u82 82)⟩,⟨⟨(R u96 Z1548 96),(R (R Z7823 u118 118) u119 119),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z3323,Z5720,(R (R (R Z7049 u10 10) u74 74) u119 119)⟩⟩,⟨⟨⟨Z286,(R (R (R (R Z7217 u10 10) u74 74) u83 83) u98 98),Z286,Z286⟩,(R (R Z2024 u111 111) u119 119),Z3756,(R (R (R Z6220 u10 10) u74 74) u119 119)⟩,⟨⟨Z671,(R (R Z7412 u83 83) u89 89),Z671,Z671⟩,(R u48 Z2351 48),Z5006,Z6574⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z7623 u83 83) u118 118) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,(R (R Z3047 u115 115) u121 121),Z5280,(R Z6864 u118 118)⟩,⟨(R u32 Z1642 32),Z3424,Z5812,(R Z7100 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z7142 u122 122),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1765,Z3505,Z5958⟩,⟨⟨(R Z348 u67 67),(R (R (R (R Z7253 u10 10) u74 74) u98 98) u119 119),(R Z348 u67 67),(R Z348 u67 67)⟩,Z2138,Z3866,Z6346⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R (R Z7512 u82 82) u89 89) u98 98),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u51 (R u49 Z2586 49) 51),Z5083,(R (R Z6676 u118 118) u119 119)⟩,⟨⟨Z1363,(R (R Z7714 u89 89) u119 119),Z1363,Z1363⟩,Z3165,Z5473,(R Z6952 u82 82)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z7179 u10 10) u74 74),(R Z189 u67 67),(R Z189 u67 67)⟩,(R Z1866 u98 98),Z3613,(R Z6084 u118 118)⟩,⟨⟨Z529,(R (R (R (R Z7284 u10 10) u74 74) u118 118) u122 122),Z529,Z529⟩,Z2235,Z4760,(R Z6414 u83 83)⟩,⟨⟨Z989,(R Z7544 u82 82),Z989,Z989⟩,(R u51 Z2792 51),Z5147,Z6739⟩,⟨⟨(R u21 Z1483 21),(R Z7772 u119 119),(R u21 Z1483 21),(R u21 Z1483 21)⟩,(R u48 (R u32 Z3274 32) 48),Z5564,(R Z7018 u119 119)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R (R (R Z7202 u10 10) u74 74) u82 82) u83 83),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1937,Z3663,(R (R Z6174 u10 10) u74 74)⟩,⟨⟨Z628,(R Z7330 u83 83),Z628,Z628⟩,Z2309,Z4904,(R Z6536 u98 98)⟩,⟨⟨(R u21 Z1105 21),(R (R (R Z7592 u83 83) u98 98) u118 118),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R (R Z2970 u50 50) u57 57),Z5230,(R (R Z6802 u82 82) u119 119)⟩,⟨⟨(R u32 Z1574 32),(R (R Z7850 u119 119) u122 122),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z3328,Z5731,(R Z7055 u83 83)⟩⟩,⟨⟨⟨Z296,(R (R (R (R Z7222 u10 10) u74 74) u83 83) u118 118),Z296,Z296⟩,(R u48 Z2048 48),Z3761,(R (R Z6230 u10 10) u74 74)⟩,⟨⟨(R (R Z723 u74 74) u110 110),(R (R Z7440 u89 89) u119 119),(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,(R u48 Z2364 48),Z5016,(R Z6588 u119 119)⟩,⟨⟨(R u32 Z1218 32),(R (R Z7628 u83 83) u119 119),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z3105,Z5305,(R Z6891 u98 98)⟩,⟨(R u96 Z1647 96),Z3445,Z5819,(R Z7105 u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z7121 u89 89),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u96 Z1654 96),Z3452,Z5845⟩,⟨⟨Z305,(R (R (R Z7239 u10 10) u74 74) u89 89),Z305,Z305⟩,Z2083,Z3830,(R Z6282 u122 122)⟩,⟨⟨Z740,(R Z7485 u119 119),Z740,Z740⟩,(R u48 Z2411 48),Z5062,(R Z6612 u118 118)⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z7690 u89 89) u98 98),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R (R Z3130 u53 53) u57 57),Z5427,(R (R (R Z6904 u10 10) u74 74) u83 83)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z7153 u118 118),(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1812 u97 97) u115 115),Z3522,Z6026⟩,⟨⟨Z377,(R (R (R Z7261 u10 10) u74 74) u119 119),Z377,Z377⟩,(R (R (R (R Z2187 u74 74) u98 98) u110 110) u122 122),Z3874,(R Z6368 u82 82)⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R (R Z7522 u82 82) u98 98),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,(R u116 (R u114 Z2668 114) 116),Z5106,(R (R Z6692 u119 119) u122 122)⟩,⟨⟨(R (R Z1408 u83 83) u89 89),(R (R Z7729 u89 89) u119 119),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,Z3184,Z5484,(R Z6983 u89 89)⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),(R (R (R Z7185 u10 10) u74 74) u122 122),(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,Z1899,Z3618,(R Z6126 u89 89)⟩,⟨⟨(R Z538 u9 9),(R (R Z7310 u82 82) u98 98),(R Z538 u9 9),(R Z538 u9 9)⟩,(R u48 Z2259 48),Z4779,(R (R Z6436 u83 83) u119 119)⟩,⟨⟨(R u21 Z1050 21),(R (R Z7562 u82 82) u119 119),(R u21 Z1050 21),(R u21 Z1050 21)⟩,(R u51 Z2804 51),Z5184,(R (R (R Z6750 u10 10) u74 74) u82 82)⟩,⟨⟨(R (R Z1513 u85 85) u89 89),(R (R Z7788 u118 118) u122 122),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u112 (R u96 Z3306 96) 112),Z5649,(R (R (R Z7040 u10 10) u74 74) u83 83)⟩⟩,⟨⟨⟨Z251,(R (R (R Z7208 u10 10) u74 74) u82 82),Z251,Z251⟩,(R (R (R Z1976 u98 98) u110 110) u118 118),Z3677,(R (R (R Z6190 u10 10) u74 74) u89 89)⟩,⟨⟨Z650,(R Z7366 u119 119),Z650,Z650⟩,Z2338,Z4927,(R (R Z6556 u98 98) u119 119)⟩,⟨⟨(R u21 Z1160 21),(R Z7605 u83 83),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u51 Z3016 51),Z5263,(R Z6839 u98 98)⟩,⟨(R u32 Z1580 32),Z3352,Z5748,(R (R Z7082 u82 82) u83 83)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z7129 u98 98),Z35,Z35⟩,(R u96 Z1658 96),Z3460,Z5864⟩,⟨⟨Z317,(R (R (R (R Z7244 u10 10) u74 74) u89 89) u119 119),Z317,Z317⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3848,Z6314⟩,⟨⟨(R Z775 u111 111),(R (R Z7493 u82 82) u83 83),(R Z775 u111 111),(R Z775 u111 111)⟩,(R u48 Z2471 48),Z5068,Z6624⟩,⟨⟨Z1325,(R (R Z7701 u89 89) u119 119),Z1325,Z1325⟩,(R (R Z3152 u117 117) u121 121),Z5456,(R (R (R Z6913 u10 10) u74 74) u119 119)⟩⟩,⟨⟨⟨Z141,(R (R Z7167 u119 119) u122 122),Z141,Z141⟩,Z1818,Z3553,(R Z6048 u82 82)⟩,⟨⟨(R u65 Z443 65),(R (R (R Z7268 u10 10) u74 74) u119 119),(R u65 Z443 65),(R u65 Z443 65)⟩,Z2205,Z3881,(R (R Z6386 u82 82) u119 119)⟩,⟨⟨(R u51 Z945 51),(R Z7531 u82 82),(R u51 Z945 51),(R u51 Z945 51)⟩,(R u116 Z2673 116),Z5138,Z6712⟩,⟨⟨(R u32 Z1430 32),(R (R Z7744 u98 98) u119 119),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z3234,Z5504,(R Z6993 u98 98)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R (R Z7191 u10 10) u74 74) u89 89),(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1922 u97 97) u117 117),Z3633,(R Z6152 u118 118)⟩,⟨⟨(R Z588 u10 10),(R (R Z7316 u82 82) u119 119),(R Z588 u10 10),(R Z588 u10 10)⟩,(R u112 Z2273 112),Z4817,(R Z6498 u89 89)⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R Z7581 u83 83) u89 89),(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,(R Z2866 u52 52),Z5198,(R (R (R Z6759 u10 10) u74 74) u118 118)⟩,⟨⟨(R u32 Z1522 32),(R (R Z7808 u118 118) u119 119),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z3319,Z5712,(R (R Z7045 u10 10) u74 74)⟩⟩,⟨⟨⟨Z263,(R (R (R Z7213 u10 10) u74 74) u82 82),Z263,Z263⟩,Z2004,Z3704,(R (R Z6206 u10 10) u74 74)⟩,⟨⟨Z667,(R (R Z7398 u82 82) u83 83),Z667,Z667⟩,(R (R Z2342 u110 110) u111 111),Z5002,(R Z6566 u98 98)⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R Z7614 u83 83) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,Z3032,Z5267,(R Z6851 u118 118)⟩,⟨(R u96 Z1608 96),Z3394,Z5803,(R (R Z7096 u83 83) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z7137,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1735 u33 33) u50 50),Z3495,Z5872⟩,⟨⟨Z326,(R (R (R Z7249 u10 10) u74 74) u98 98),Z326,Z326⟩,(R (R Z2134 u97 97) u121 121),Z3861,(R Z6332 u118 118)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z7498 u82 82) u83 83) u122 122),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u112 Z2484 112),Z5072,(R Z6638 u119 119)⟩,⟨⟨(R (R (R (R Z1358 u74 74) u82 82) u89 89) u122 122),(R (R Z7708 u89 89) u119 119),(R (R (R (R Z1358 u74 74) u82 82) u89 89) u122 122),(R (R (R (R Z1358 u74 74) u82 82) u89 89) u122 122)⟩,(R (R Z3157 u117 117) u121 121),Z5461,Z6937⟩⟩,⟨⟨⟨Z164,(R (R (R Z7175 u10 10) u74 74) u83 83),Z164,Z164⟩,(R u116 Z1852 116),Z3561,Z6070⟩,⟨⟨Z512,(R (R (R Z7274 u10 10) u74 74) u119 119),Z512,Z512⟩,Z2229,Z4754,(R Z6398 u82 82)⟩,⟨⟨(R u51 Z955 51),(R Z7539 u82 82),(R u51 Z955 51),(R u51 Z955 51)⟩,Z2749,Z5144,(R Z6734 u82 82)⟩,⟨⟨Z1466,(R (R Z7764 u98 98) u119 119),Z1466,Z1466⟩,(R (R Z3261 u111 111) u119 119),Z5538,(R Z7005 u119 119)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z7197 u10 10) u74 74) u118 118),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1930,Z3641,Z6166⟩,⟨⟨Z621,(R Z7325 u83 83),Z621,Z621⟩,Z2302,Z4859,(R (R Z6517 u89 89) u119 119)⟩,⟨⟨(R u21 Z1101 21),(R (R Z7587 u83 83) u89 89),(R u21 Z1101 21),(R u21 Z1101 21)⟩,Z2962,Z5217,(R Z6766 u83 83)⟩,⟨⟨(R u96 Z1549 96),Z7832,(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z3325,Z5721,(R (R (R Z7050 u10 10) u74 74) u122 122)⟩⟩,⟨⟨⟨Z291,(R (R (R Z7218 u10 10) u74 74) u83 83),Z291,Z291⟩,(R Z2025 u111 111),Z3758,(R (R (R Z6222 u10 10) u74 74) u122 122)⟩,⟨⟨(R Z693 u10 10),(R Z7415 u83 83),(R Z693 u10 10),(R Z693 u10 10)⟩,(R u48 Z2352 48),Z5007,(R Z6581 u118 118)⟩,⟨⟨(R u32 Z1206 32),(R (R (R Z7624 u83 83) u118 118) u122 122),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R Z3077 u52 52),Z5298,(R Z6865 u119 119)⟩,⟨(R u96 Z1643 96),Z3434,Z5813,(R (R Z7102 u83 83) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z7145,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u51 Z1773 51),Z3510,(R (R Z5962 u10 10) u74 74)⟩,⟨⟨(R Z349 u67 67),(R (R (R Z7256 u10 10) u74 74) u98 98),(R Z349 u67 67),(R Z349 u67 67)⟩,Z2144,Z3868,Z6348⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z7513 u82 82) u89 89),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u51 (R u49 Z2587 49) 51),Z5091,(R (R Z6680 u118 118) u122 122)⟩,⟨⟨Z1374,(R Z7717 u89 89),Z1374,Z1374⟩,Z3175,Z5477,(R (R Z6955 u82 82) u119 119)⟩⟩,⟨⟨⟨(R Z190 u67 67),(R (R Z7180 u10 10) u74 74),(R Z190 u67 67),(R Z190 u67 67)⟩,Z1871,Z3614,(R Z6086 u119 119)⟩,⟨⟨Z530,(R (R (R (R Z7287 u10 10) u74 74) u119 119) u122 122),Z530,Z530⟩,(R Z2240 u111 111),Z4763,(R Z6415 u83 83)⟩,⟨⟨Z992,(R (R Z7547 u82 82) u118 118),Z992,Z992⟩,(R u51 Z2794 51),Z5148,Z6740⟩,⟨⟨(R u21 Z1484 21),(R Z7773 u122 122),(R u21 Z1484 21),(R u21 Z1484 21)⟩,(R u48 (R u32 Z3280 32) 48),Z5582,(R Z7032 u119 119)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R (R Z7204 u10 10) u74 74) u82 82) u89 89),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1943,Z3665,(R (R (R Z6178 u10 10) u74 74) u82 82)⟩,⟨⟨Z634,(R Z7331 u83 83),Z634,Z634⟩,Z2312,Z4910,(R Z6540 u98 98)⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R (R (R Z7593 u83 83) u98 98) u119 119),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,(R (R Z2971 u50 50) u57 57),Z5253,(R (R Z6815 u83 83) u122 122)⟩,⟨⟨(R u32 Z1575 32),(R Z7851 u119 119),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z3333,Z5743,Z7060⟩⟩,⟨⟨⟨Z297,(R (R (R (R Z7223 u10 10) u74 74) u83 83) u119 119),Z297,Z297⟩,(R u48 Z2050 48),Z3762,(R (R Z6232 u10 10) u74 74)⟩,⟨⟨Z724,(R (R Z7449 u98 98) u119 119),Z724,Z724⟩,(R u48 Z2402 48),Z5019,(R Z6592 u122 122)⟩,⟨⟨(R u32 Z1221 32),(R (R Z7629 u83 83) u119 119),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z3108,Z5306,Z6893⟩,⟨(R u96 Z1648 96),Z3446,Z5832,(R Z7106 u83 83)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14838 ok14838)
