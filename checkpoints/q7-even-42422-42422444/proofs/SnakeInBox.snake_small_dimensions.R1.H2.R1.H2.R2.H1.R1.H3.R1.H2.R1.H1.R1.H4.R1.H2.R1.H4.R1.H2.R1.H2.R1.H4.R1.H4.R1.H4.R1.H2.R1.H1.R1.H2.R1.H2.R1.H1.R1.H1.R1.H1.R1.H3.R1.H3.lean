import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s15874 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 82472901722126) (lf 57349) (lf 57349)) (lf 101717107957927) (lf 860199) (lf 9297870667660967264284)) (node (node (lf 43433863553039) (lf 747680004066017302) (lf 43433863553039) (lf 43433863553039)) (lf 12819226783) (lf 68727732084845) (lf 9372026945722454507560)) (node (node (lf 32437539397643) (lf 13153894436) (lf 32437539397643) (lf 32437539397643)) (lf 990906280989720716) (lf 3490077) (lf 9372081032898448162936)) (node (node (lf 101166882300070) (lf 115462009143366) (lf 101166882300070) (lf 101166882300070)) (lf 8120901657) (lf 3514795) (lf 6567671468958578475016))) (node (node (node (lf 2617368583) (lf 9076545759876487626766) (lf 2617368583) (lf 2617368583)) (lf 3825541145) (lf 17114734767) (lf 9371783744745506291740)) (node (node (lf 82209907429036952849055752) (lf 10067181590) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 2105529) (lf 1056895) (lf 9371864822732938641460)) (node (node (lf 990895282853224588) (lf 115454224449572) (lf 990895282853224588) (lf 990895282853224588)) (lf 14027432137) (lf 3277107) (lf 17248190490)) (node (node (lf 1360121175480778766) (lf 884840) (lf 1360121175480778766) (lf 1360121175480778766)) (lf 122060556427474) (lf 3506553) (lf 747672307484622856))) (node (node (node (lf 110512261243017) (lf 945833994053369870) (lf 110512261243017) (lf 110512261243017)) (lf 104466222637234) (lf 1675405039931916340) (lf 8043564129339985739806)) (node (node (lf 117108257235091) (lf 82471560216598) (lf 117108257235091) (lf 117108257235091)) (lf 1468216364308684806) (lf 3326211) (lf 8855419042361449857082)) (node (node (lf 999887088878010510) (lf 11140956198) (lf 999887088878010510) (lf 999887088878010510)) (lf 119311307530437) (lf 3260741) (lf 17247830042)) (node (node (lf 168228903354419) (lf 97864722759730) (lf 168228903354419) (lf 168228903354419)) (lf 16980353181) (lf 3539327) (lf 9076599799773481287688))) (node (node (node (lf 42333143965709) (lf 11946590258) (lf 42333143965709) (lf 42333143965709)) (lf 16980091061) (lf 66528440393833) (lf 8043699237328807100446)) (node (node (lf 1252030385236402182) (lf 945853783786012698) (lf 1252030385236402182) (lf 1252030385236402182)) (lf 1486237360290627659) (lf 3211543) (lf 9371927886321861476428)) (node (node (lf 1368103) (lf 107764085456946) (lf 1368103) (lf 1368103)) (lf 16577618119) (lf 3539277) (lf 141299190431794)) (node (node (lf 101716973740181) (lf 945864778902487110) (lf 101716973740181) (lf 101716973740181)) (lf 106390194915959185433296928) (lf 8043492068447412797464) (lf 9395535884)))) (node (node (node (node (lf 1196170) (lf 747675606019506190) (lf 1196170) (lf 1196170)) (lf 100617327796375) (lf 8121098345) (lf 9371720694350722990108)) (node (node (lf 113809185431691) (lf 82470351699990) (lf 113809185431691) (lf 113809185431691)) (lf 1056831) (lf 114852675792889672658419772) (lf 9371783753541599313964)) (node (node (lf 10404369013426501156891) (lf 852004) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 13893165199) (lf 3260709) (lf 141296371826696)) (node (node (lf 101166882300040) (lf 135253218738246) (lf 101166882300040) (lf 101166882300040)) (lf 1777817) (lf 3408241) (lf 78074452492296))) (node (node (node (lf 4765048839) (lf 9530064910) (lf 4765048839) (lf 4765048839)) (lf 12416639145) (lf 17114456239) (lf 8043735265026314502172)) (node (node (lf 7674638256168252850316) (lf 10067329046) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 9445588753034933305504) (lf 2105599) (lf 9371846809433940754486)) (node (node (lf 52228882915351) (lf 115455700910116) (lf 52228882915351) (lf 52228882915351)) (lf 22683484243) (lf 3391797) (lf 141301338243154)) (node (node (lf 855780697969049742) (lf 16375513196) (lf 855780697969049742) (lf 855780697969049742)) (lf 8389369947) (lf 3244411) (lf 1107960283042971656))) (node (node (node (lf 109962438312073) (lf 78073513705486) (lf 109962438312073) (lf 109962438312073)) (lf 4094124085) (lf 138555110105300) (lf 8043600158137004769310)) (node (node (lf 117108525703317) (lf 115454224138266) (lf 117108525703317) (lf 117108525703317)) (lf 44535120453701) (lf 3482023) (lf 9298239979323086733370)) (node (node (lf 1318945) (lf 7231925408891845099558) (lf 1318945) (lf 1318945)) (lf 117112149942421) (lf 3424585) (lf 2105380)) (node (node (lf 100617462112403) (lf 1107983372787712050) (lf 100617462112403) (lf 100617462112403)) (lf 6375989279) (lf 9371648630159615164432) (lf 74774978576392))) (node (node (node (lf 112709673787531) (lf 14094073938) (lf 112709673787531) (lf 112709673787531)) (lf 4228341791) (lf 113643749955257345633878072) (lf 9150566932148176764958)) (node (node (lf 12282224791) (lf 107759119400986) (lf 12282224791) (lf 12282224791)) (lf 1679437) (lf 3424537) (lf 9372081009808703979598)) (node (node (lf 12215189671) (lf 11946229810) (lf 12215189671) (lf 12215189671)) (lf 14966907031) (lf 3277139) (lf 17247977546)) (node (node (lf 134702322573461) (lf 115455700910154) (lf 134702322573461) (lf 134702322573461)) (lf 1826977) (lf 9372026936926361485336) (lf 97865930522636)))) (node (node (node (node (lf 2483134469) (lf 945833992576598030) (lf 2483134469) (lf 2483134469)) (lf 7010591510958326464662) (lf 66528037642281) (lf 6863008536317934354460)) (node (node (lf 927837190414786698) (lf 7748380190965030502422) (lf 927837190414786698) (lf 927837190414786698)) (lf 1564833) (lf 140754468700348) (lf 9371927868729675431980)) (node (node (lf 51129237069837) (lf 945853783786012708) (lf 51129237069837) (lf 51129237069837)) (lf 7583965261) (lf 3522857) (lf 141297177444366)) (node (node (lf 11068532865973856010252) (lf 884810) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 67626206978075) (lf 3506545) (lf 882786899952435208))) (node (node (node (lf 22541666230281) (lf 801718806245687310) (lf 22541666230281) (lf 22541666230281)) (lf 16711622837) (lf 13577380161131920359472) (lf 9371927859933582409756)) (node (node (lf 12013707411) (lf 9076680872263355498518) (lf 12013707411) (lf 12013707411)) (lf 1459212463588810756) (lf 3162371) (lf 9372026953419035902006)) (node (node (lf 34636696838159) (lf 8188133412) (lf 34636696838159) (lf 34636696838159)) (lf 1744981) (lf 3408193) (lf 141297310793750)) (node (node (lf 3288670225) (lf 16375562356) (lf 3288670225) (lf 3288670225)) (lf 8389369933) (lf 3391869) (lf 107761266884616))) (node (node (node (lf 5033271307) (lf 1212442) (lf 5033271307) (lf 5033271307)) (lf 8389107765) (lf 2023543) (lf 7600896314765679738910)) (node (node (lf 954848893111279762) (lf 13153894426) (lf 954848893111279762) (lf 954848893111279762)) (lf 99135754527527676485861384) (lf 3211529) (lf 9372080998813587701818)) (node (node (lf 270353) (lf 7748524314949199642662) (lf 270353) (lf 270353)) (lf 134704470204565) (lf 3162443) (lf 17248600134)) (node (node (lf 102266796662930) (lf 1107993268392116292) (lf 102266796662930) (lf 102266796662930)) (lf 2089183) (lf 8043618164838932889616) (lf 78074720927756))) (node (node (node (lf 112710479126669) (lf 1212538) (lf 112710479126669) (lf 112710479126669)) (lf 4228243487) (lf 1153058410180837560) (lf 9372080983420424912926)) (node (node (lf 84628054252200188107210760) (lf 108859839004698) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 59928551710733) (lf 3244315) (lf 9298239996915272777818)) (node (node (lf 57727112241189) (lf 108864805060676) (lf 57727112241189) (lf 57727112241189)) (lf 1108007568621060246) (lf 3424597) (lf 141303619682408)) (node (node (lf 9002857885867424759956) (lf 115455969525842) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1810593) (lf 6420178592157042720796) (lf 115458116829196)))) (node (node (node (node (lf 1543577607) (lf 7231871352502177021966) (lf 1543577607) (lf 1543577607)) (lf 3825655833) (lf 62129722466349) (lf 8043618171436002656284)) (node (node (lf 9346855575561) (lf 107762206408726) (lf 9346855575561) (lf 9346855575561)) (lf 1548449) (lf 14093889002893577273406) (lf 8043618181331607306286)) (node (node (lf 10478164998020239958028) (lf 1107993268392067108) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 7583965201) (lf 3326257) (lf 141296774512654)) (node (node (lf 12617883788) (lf 14093713490) (lf 12617883788) (lf 12617883788)) (lf 67626072694811) (lf 3408249) (lf 7305586267904576503816))) (node (node (node (lf 79791760605864921497911300) (lf 945833992576909326) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 67624059232283) (lf 68727597867093) (lf 8043537107742221467678)) (node (node (lf 14161436819) (lf 1107967979624677398) (lf 14161436819) (lf 14161436819)) (lf 13691846853) (lf 3260675) (lf 8043699252721969889338)) (node (node (lf 86441664369572614550798358) (lf 108862791794726) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 64327672045637) (lf 3522881) (lf 141297311383574)) (node (node (lf 11879702697) (lf 9076680887656518287410) (lf 11879702697) (lf 11879702697)) (lf 14832853149) (lf 3359103) (lf 9127657480))) (node (node (node (lf 9597722763) (lf 115458653700132) (lf 9597722763) (lf 9597722763)) (lf 12685107381) (lf 140204444672183) (lf 9150422816960100646942)) (node (node (lf 1237015) (lf 851994) (lf 1237015) (lf 1237015)) (lf 114912455614601) (lf 3440913) (lf 9372026963314640552008)) (node (node (lf 1319057) (lf 945847188192903206) (lf 1319057) (lf 1319057)) (lf 16577667271) (lf 3342667) (lf 2105452)) (node (node (lf 64324987412517) (lf 945863682075279428) (lf 64324987412517) (lf 64324987412517)) (lf 761945) (lf 5829873772398985314328) (lf 81373256695820))) (node (node (node (lf 918828892453732493) (lf 135249863295080) (lf 918828892453732493) (lf 918828892453732493)) (lf 17114325179) (lf 69827243499579) (lf 9371783751342576058408)) (node (node (lf 7969822190145161576584) (lf 945847186716147748) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 114912724033677) (lf 3375389) (lf 9372081016405773746266)) (node (node (lf 89462576903014139050622984) (lf 134153572876356) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 8120901717) (lf 3408225) (lf 141303753916524)) (node (node (lf 34638307680279) (lf 135248118464616) (lf 34638307680279) (lf 34638307680279)) (lf 1712289) (lf 7600770212876601507868) (lf 801717706465624076))))) (node (node (node (node (node (lf 90117) (lf 7748308128972945932302) (lf 90117) (lf 90117)) (lf 135802102669491) (lf 974919) (lf 9371657643955939688476)) (node (node (lf 43432789794823) (lf 10066624534) (lf 43432789794823) (lf 43432789794823)) (lf 516157) (lf 68727732084829) (lf 9372080988917983051816)) (node (node (lf 50029725442059) (lf 13288128548) (lf 50029725442059) (lf 50029725442059)) (lf 1695823) (lf 3359007) (lf 88520216551438)) (node (node (lf 96768366002312) (lf 13288407110) (lf 96768366002312) (lf 96768366002312)) (lf 1777877) (lf 3539297) (lf 630578722809937928))) (node (node (node (lf 4764852231) (lf 97866064740366) (lf 4764852231) (lf 4764852231)) (lf 8120639529) (lf 2089167) (lf 9371846795140289593372)) (node (node (lf 79724190736521) (lf 10067214358) (lf 79724190736521) (lf 79724190736521)) (lf 1450145) (lf 1056893) (lf 9372026952319524274228)) (node (node (lf 1302559) (lf 6979928100) (lf 1302559) (lf 1302559)) (lf 16174948553) (lf 3309875) (lf 17248190500)) (node (node (lf 11879702695) (lf 16375513192) (lf 11879702695) (lf 11879702695)) (lf 14899970267) (lf 3539321) (lf 9127100424))) (node (node (node (lf 92369178460297) (lf 9076743918260092289038) (lf 92369178460297) (lf 92369178460297)) (lf 12752224443) (lf 139104933028053) (lf 6862999530218191224862)) (node (node (lf 99516339626131) (lf 1107967979893473302) (lf 99516339626131) (lf 99516339626131)) (lf 13893181639) (lf 3350935) (lf 9150566947541339553850)) (node (node (lf 999903581619609750) (lf 134151559610406) (lf 999903581619609750) (lf 999903581619609750)) (lf 121510330785989) (lf 3293509) (lf 17247862810)) (node (node (lf 168229171789875) (lf 945853785262669874) (lf 168229171789875) (lf 168229171789875)) (lf 6376087631) (lf 5829873768000938803216) (lf 801715508650328072))) (node (node (node (lf 42334217805837) (lf 13154549828) (lf 42334217805837) (lf 42334217805837)) (lf 16980091037) (lf 66528440393817) (lf 8043708244528061857822)) (node (node (lf 10268893331) (lf 97864722563098) (lf 10268893331) (lf 10268893331)) (lf 1486230763086635018) (lf 3227927) (lf 9372026965513663807564)) (node (node (lf 3691307015) (lf 108863597101106) (lf 3691307015) (lf 3691307015)) (lf 14161600663) (lf 3162451) (lf 141300398391364)) (node (node (lf 134702591025331) (lf 1107994367903744070) (lf 134702591025331) (lf 134702591025331)) (lf 1827037) (lf 9371765728147973521432) (lf 945832893064970252)))) (node (node (node (node (lf 872488965) (lf 9529753614) (lf 872488965) (lf 872488965)) (lf 135801968418983) (lf 7584161865) (lf 6862972507520915324956)) (node (node (lf 96217938927759) (lf 1107967979624366102) (lf 96217938927759) (lf 96217938927759)) (lf 96718788214909369626001440) (lf 114852675792889672658288700) (lf 9371864818334892130348)) (node (node (lf 10404369013426366930954) (lf 884772) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 999913480378695822) (lf 3309861) (lf 17248124940)) (node (node (lf 1417261) (lf 13288554566) (lf 1417261) (lf 1417261)) (lf 14564368537) (lf 3441009) (lf 7231763262812585050120))) (node (node (node (lf 1122313) (lf 115458251046926) (lf 1122313) (lf 1122313)) (lf 12416639129) (lf 139654084542638) (lf 8855419025868775440412)) (node (node (lf 7674638256168252850312) (lf 7231925400095752077334) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1613893) (lf 2105597) (lf 9371864823832450269238)) (node (node (lf 34636696870927) (lf 1108000964973576228) (lf 34636696870927) (lf 34636696870927)) (lf 185823505580115) (lf 3506485) (lf 17248190568)) (node (node (lf 3288703017) (lf 16509747308) (lf 3288703017) (lf 3288703017)) (lf 6241869853) (lf 3277179) (lf 91268592222216))) (node (node (node (lf 1138699) (lf 82473304490006) (lf 1138699) (lf 1138699)) (lf 4094124061) (lf 138555110105268) (lf 9371765731446508404766)) (node (node (lf 117110136316053) (lf 8187576346) (lf 117110136316053) (lf 117110136316053)) (lf 40136939708425) (lf 3514795) (lf 9372026955618059157562)) (node (node (lf 270367) (lf 7748434242956652068902) (lf 270367) (lf 270367)) (lf 134704470319253) (lf 3457353) (lf 17247830052)) (node (node (lf 102266796671155) (lf 1107983372787744818) (lf 102266796671155) (lf 102266796671155)) (lf 8523603999) (lf 6862900443329807499280) (lf 74774978822152))) (node (node (node (lf 95118293049483) (lf 1212520) (lf 95118293049483) (lf 95118293049483)) (lf 8523341883) (lf 1153058410315284696) (lf 9298140884738121613342)) (node (node (lf 819742003801809042) (lf 107760327360538) (lf 819742003801809042) (lf 819742003801809042)) (lf 51132458688581) (lf 3473689) (lf 9372026969911710318676)) (node (node (lf 12215238823) (lf 11946262578) (lf 12215238823) (lf 12215238823)) (lf 16577716375) (lf 3293523) (lf 141301337915474)) (node (node (lf 134702859460757) (lf 135247849914442) (lf 134702859460757) (lf 134702859460757)) (lf 1810649) (lf 9372080980121890029592) (lf 107761535320076)))) (node (node (node (node (lf 4630618117) (lf 78072305188878) (lf 4630618117) (lf 4630618117)) (lf 9076653869361651925158) (lf 66527500509225) (lf 9371765730346996776988)) (node (node (lf 927837191354318991) (lf 747680008763654166) (lf 927837191354318991) (lf 927837191354318991)) (lf 2105535) (lf 1153060609204125884) (lf 9372026947921477763116)) (node (node (lf 10478020867438799962124) (lf 97863514603556) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 5436448785) (lf 3522861) (lf 1157532865903755278)) (node (node (lf 12617908397) (lf 16375513162) (lf 12617908397) (lf 12617908397)) (lf 67626341195803) (lf 3539313) (lf 81372987867144))) (node (node (node (lf 40133852274697) (lf 7748515294555805351950) (lf 40133852274697) (lf 40133852274697)) (lf 12416524441) (lf 111225898279994892218925104) (lf 9372026939125384740892)) (node (node (lf 14161191059) (lf 891795194558070806) (lf 14161191059) (lf 14161191059)) (lf 1459212463857246212) (lf 3187075) (lf 9372062982216054931510)) (node (node (lf 52228882882575) (lf 135248118464548) (lf 52228882882575) (lf 52228882882575)) (lf 48933972369477) (lf 3440961) (lf 17248206870)) (node (node (lf 7583703081) (lf 16509780086) (lf 7583703081) (lf 7583703081)) (lf 6241755165) (lf 3416479) (lf 108860778528776))) (node (node (node (lf 1812062219) (lf 1212452) (lf 1812062219) (lf 1812062219)) (lf 4094009373) (lf 8523817079) (lf 7822257243650597011486)) (node (node (lf 954862087250813074) (lf 13288128538) (lf 954862087250813074) (lf 954862087250813074)) (lf 114912455614661) (lf 3244303) (lf 9371864833728054919240)) (node (node (lf 1319071) (lf 891803993872318502) (lf 1319071) (lf 1319071)) (lf 9003002018649834406084) (lf 3244363) (lf 2105418)) (node (node (lf 1482805) (lf 107760327409732) (lf 1482805) (lf 1482805)) (lf 1826975) (lf 9371864802941729341456) (lf 675621317361451020))) (node (node (node (lf 112711552868493) (lf 882803393432158258) (lf 112711552868493) (lf 112711552868493)) (lf 8523341855) (lf 69827377979483) (lf 9371765736944066543656)) (node (node (lf 10330573028833030774792) (lf 11140382756) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 59928551661581) (lf 3277083) (lf 9372026973210245202010)) (node (node (lf 57727112241161) (lf 13153943620) (lf 57727112241161) (lf 57727112241161)) (lf 1108004269683425430) (lf 3539285) (lf 141303753916520)) (node (node (lf 1098981675520925844) (lf 1108000964973756498) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 2105561) (lf 6641539521041959993372) (lf 9396092940)))) (node (node (node (node (lf 2617319431) (lf 747675608435441678) (lf 2617319431) (lf 2617319431)) (lf 8120639543) (lf 68726792233005) (lf 8855274910680699322396)) (node (node (lf 82209907356971112272592904) (lf 108861718052886) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 2105533) (lf 14093889002893308837950) (lf 9372026949020989390894)) (node (node (lf 103914386137229) (lf 945864778902454308) (lf 103914386137229) (lf 103914386137229)) (lf 14027448525) (lf 3162419) (lf 1157559254183215118)) (node (node (lf 103365905588364) (lf 14093746258) (lf 103365905588364) (lf 103365905588364)) (lf 67626072629275) (lf 3424633) (lf 675614717875765256))) (node (node (node (lf 92919001391241) (lf 78072305500174) (lf 92919001391241) (lf 92919001391241)) (lf 67624193450011) (lf 68727597867061) (lf 6862963501421172195358)) (node (node (lf 945853788350218387) (lf 945838392099880982) (lf 945853788350218387) (lf 945853788350218387)) (lf 14228717765) (lf 3285391) (lf 9298077849736501100602)) (node (node (lf 86441664369572614550798350) (lf 11140677670) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 12544200349672429731908) (lf 3547567) (lf 1157559254720086038)) (node (node (lf 11879653521) (lf 945853783786209330) (lf 11879653521) (lf 11879653521)) (lf 14832804045) (lf 3383707) (lf 135249057988616))) (node (node (node (lf 9530605707) (lf 135249863295012) (lf 9530605707) (lf 9530605707)) (lf 16980091067) (lf 16712130743) (lf 9297996769550045495326)) (node (node (lf 30238650343447) (lf 884762) (lf 30238650343447) (lf 30238650343447)) (lf 972891882211819716) (lf 3457297) (lf 9372081006510169096264)) (node (node (lf 29140078370853) (lf 9076743931454231822374) (lf 29140078370853) (lf 29140078370853)) (lf 14564253847) (lf 3375437) (lf 17248993398)) (node (node (lf 64325524299813) (lf 1107993268392362052) (lf 64325524299813) (lf 64325524299813)) (lf 761937) (lf 6862891440528599253016) (lf 82472767504396))) (node (node (node (lf 1171471) (lf 10066542614) (lf 1171471) (lf 1171471)) (lf 12819292335) (lf 1702428837122097210) (lf 9371864816135868874792)) (node (node (lf 7969822190145161560200) (lf 91266444738596) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 121509793800333) (lf 3391773) (lf 9298276037806919712880)) (node (node (lf 89464347826474012186542088) (lf 135253084520516) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 5973385241) (lf 3440993) (lf 10805526636)) (node (lf 30239992635415) (lf 9445732885817342951584) (lf 8043492070646436053020) (lf 945832894541742092))))) (node (node (node (node (node (lf 141837671120900) (lf 9529671694) (lf 141837671120900) (lf 141837671120900)) (lf 101717107859607) (lf 974887) (lf 6862945485923151052828)) (node (node (lf 81605370651179753903570950) (lf 801723200399769622) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 516153) (lf 68727732084797) (lf 9371765739143089799212)) (node (node (lf 50031738724379) (lf 606244) (lf 50031738724379) (lf 50031738724379)) (lf 43435743043599) (lf 3490079) (lf 17247830049)) (node (node (lf 101166412513416) (lf 13288439878) (lf 101166412513416) (lf 101166412513416)) (lf 1777865) (lf 3178861) (lf 666610819303325704))) (node (node (node (lf 2617434119) (lf 107761669537806) (lf 2617434119) (lf 2617434119)) (lf 8120639513) (lf 2089135) (lf 8043699236229295472668)) (node (node (lf 97316510998665) (lf 134150485868566) (lf 97316510998665) (lf 97316510998665)) (lf 2105521) (lf 1056889) (lf 9372080995515052818484)) (node (node (lf 17044242358287) (lf 135247849668644) (lf 17044242358287) (lf 17044242358287)) (lf 1728595) (lf 3326259) (lf 141299190759474)) (node (node (lf 12819226791) (lf 16509747304) (lf 12819226791) (lf 12819226791)) (lf 14765744338) (lf 3187075) (lf 882780298319003656))) (node (node (node (lf 109961364504713) (lf 945833995261329422) (lf 109961364504713) (lf 109961364504713)) (lf 12617998514) (lf 139104933028021) (lf 8043591150937750011934)) (node (node (lf 117108525670547) (lf 294938) (lf 117108525670547) (lf 117108525670547)) (lf 13826064583) (lf 3416479) (lf 9298140900131284402234)) (node (node (lf 999903581619609742) (lf 135251071254566) (lf 999903581619609742) (lf 999903581619609742)) (lf 121510330785941) (lf 3342661) (lf 141303619682330)) (node (node (lf 168229171806259) (lf 945853786470629426) (lf 168229171806259) (lf 168229171806259)) (lf 8523604059) (lf 6862891436130552741904) (lf 7305793433487435923464))) (node (node (node (lf 86321394720907) (lf 13288767558) (lf 86321394720907) (lf 86321394720907)) (lf 4228341815) (lf 113643749955258445950812216) (lf 8043735266125826129950)) (node (node (lf 12282175639) (lf 107757106135066) (lf 12282175639) (lf 12282175639)) (lf 1486237360156401674) (lf 3277079) (lf 9372062994310682837068)) (node (node (lf 100617059377319) (lf 11945984050) (lf 100617059377319) (lf 100617059377319)) (lf 16577618071) (lf 3195219) (lf 141300532723782)) (node (node (lf 103915996995733) (lf 108859839037510) (lf 103915996995733) (lf 103915996995733)) (lf 1827033) (lf 8043618169236979400728) (lf 91268860657676)))) (node (node (node (node (lf 2483101701) (lf 801718802353258510) (lf 2483101701) (lf 2483101701)) (lf 105015642742935) (lf 8121032777) (lf 6862999529118679597084)) (node (node (lf 113811198713999) (lf 82471559659542) (lf 113811198713999) (lf 113811198713999)) (lf 1564861) (lf 114852675792886373586534460) (lf 9371900847131911159852)) (node (node (lf 10404369013426501148682) (lf 16509747236) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 7583965263) (lf 3326245) (lf 141296640262156)) (node (node (lf 59926672416805) (lf 14093533258) (lf 59926672416805) (lf 59926672416805)) (lf 16711885001) (lf 3457393) (lf 81372987555848))) (node (node (node (lf 13745036271623) (lf 9530310670) (lf 13745036271623) (lf 13745036271623)) (lf 12416622761) (lf 13577380161132188991568) (lf 9150566931048665137180)) (node (node (lf 7674638256168252833928) (lf 801723204292198422) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 46734412161093) (lf 2105593) (lf 9371873831031705026614)) (node (node (lf 52228882915343) (lf 115456908869668) (lf 52228882915343) (lf 52228882915343)) (lf 22683533395) (lf 3506487) (lf 141303619944564)) (node (node (lf 3288702993) (lf 999532) (lf 3288702993) (lf 3288702993)) (lf 8389369941) (lf 3309947) (lf 7231871349203642138632))) (node (node (node (lf 1006739467) (lf 10067542038) (lf 1006739467) (lf 1006739467)) (lf 8389107771) (lf 138554908508340) (lf 7379535385880762466334)) (node (node (lf 117110136348821) (lf 11140382746) (lf 117110136348821) (lf 117110136348821)) (lf 57729259970569) (lf 3547567) (lf 9298276008120105762874)) (node (node (lf 270365) (lf 7748515307749944885286) (lf 270365) (lf 270365)) (lf 119311307415701) (lf 3490121) (lf 141298385092646)) (node (node (lf 100067639189650) (lf 945863679390859332) (lf 100067639189650) (lf 100067639189650)) (lf 1827035) (lf 8043492064049366286352) (lf 1107960283312078856))) (node (node (node (lf 112710479093899) (lf 1212524) (lf 112710479093899) (lf 112710479093899)) (lf 4228309023) (lf 9445854497302812229816) (lf 9371927861033094037534)) (node (node (lf 1253401) (lf 108856617779226) (lf 1253401) (lf 1253401)) (lf 59928551710789) (lf 3490073) (lf 9372081013107238862932)) (node (node (lf 1384489) (lf 135251876560946) (lf 1384489) (lf 1384489)) (lf 16577519767) (lf 3342675) (lf 141301338030162)) (node (node (lf 846777897163571348) (lf 8188133450) (lf 846777897163571348) (lf 846777897163571348)) (lf 1810641) (lf 6198817663272125448220) (lf 108861046964236)))) (node (node (node (node (lf 4630814725) (lf 1107963581577854990) (lf 4630814725) (lf 4630814725)) (lf 9076653869361651925142) (lf 68727060930637) (lf 7600896313666168111132)) (node (node (lf 927837191354310794) (lf 747680009703178262) (lf 927837191354310794) (lf 927837191354310794)) (lf 1548473) (lf 14093889002893577470014) (lf 9372062976718496792620)) (node (node (lf 10478164982626875817996) (lf 1107983372787269668) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 7583965257) (lf 3359023) (lf 1157540562485264398)) (node (node (lf 11812577420) (lf 16509747274) (lf 11812577420) (lf 11812577420)) (lf 67626072694859) (lf 3178869) (lf 6124994647185017716744))) (node (node (node (lf 40134926016521) (lf 882783599270068238) (lf 40134926016521) (lf 40134926016521)) (lf 16711622825) (lf 140753663295664) (lf 9372062967922403770396)) (node (node (lf 12013723795) (lf 945838390623420438) (lf 12013723795) (lf 12013723795)) (lf 117111747322053) (lf 3195139) (lf 9372080996614564446262)) (node (node (lf 52231030431767) (lf 97867675353126) (lf 52231030431767) (lf 52231030431767)) (lf 51132995625029) (lf 3473729) (lf 1157532866440626198)) (node (node (lf 7583703057) (lf 7748515314347014651954) (lf 7583703057) (lf 7583703057)) (lf 8389369885) (lf 3506557) (lf 9127411720))) (node (node (node (lf 5033287691) (lf 107762072191012) (lf 5033287691) (lf 5033287691)) (lf 8389107757) (lf 8523800631) (lf 8043618172535514284062)) (node (node (lf 954862087519248530) (lf 606234) (lf 954862087519248530) (lf 954862087519248530)) (lf 119310502125765) (lf 3375377) (lf 9298140907827865796680)) (node (node (lf 1319069) (lf 91266445033510) (lf 1319069) (lf 1319069)) (lf 9003002018649834291348) (lf 3260747) (lf 17248698450)) (node (node (lf 31339638579237) (lf 945863680867319876) (lf 31339638579237) (lf 31339638579237)) (lf 14966972575) (lf 9372026932528314974224) (lf 9933258764))) (node (node (node (lf 112711552966797) (lf 108861584261190) (lf 112711552966797) (lf 112711552966797)) (lf 12819325111) (lf 69827377979451) (lf 8043618178033072422952)) (node (node (lf 84122774184073) (lf 882796790993436708) (lf 84122774184073) (lf 84122774184073)) (lf 100344827939109294114947084) (lf 3293467) (lf 9298276025712291807322)) (node (node (lf 57727112224777) (lf 115461874925636) (lf 57727112224777) (lf 57727112224777)) (lf 1108007568620961942) (lf 3318163) (lf 17247977576)) (node (node (lf 1499191) (lf 135247849947240) (lf 1499191) (lf 1499191)) (lf 1777825) (lf 6715326497336932417564) (lf 135249326424076)))) (node (node (node (node (lf 4764803079) (lf 7748380186566983991310) (lf 4764803079) (lf 4764803079)) (lf 3825639449) (lf 1639378441399271468) (lf 9150422815860589019164)) (node (node (lf 82209907429036952849072140) (lf 10066935830) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1515697) (lf 1153061708849987774) (lf 9371765743541136310324)) (node (node (lf 121506572181645) (lf 108858631045156) (lf 121506572181645) (lf 121506572181645)) (lf 14027448521) (lf 3195187) (lf 1157560353694859278)) (node (node (lf 1433647) (lf 135254024044626) (lf 1433647) (lf 1433647)) (lf 122060556427474) (lf 3449251) (lf 9076473698983914684424))) (node (node (node (lf 110511187435657) (lf 1107963581578166286) (lf 110511187435657) (lf 110511187435657)) (lf 67623924949019) (lf 66528305913909) (lf 8043555122140730982430)) (node (node (lf 86321931657363) (lf 945838393307840534) (lf 86321931657363) (lf 86321931657363)) (lf 14228750533) (lf 3293443) (lf 9371864826031473524794)) (node (node (lf 86441664369572614550765582) (lf 115459861659686) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 12544308438262711230546) (lf 3178821) (lf 1318938)) (node (node (lf 16174686377) (lf 97863514800178) (lf 16174686377) (lf 16174686377)) (lf 16980353229) (lf 3408255) (lf 9127804936))) (node (node (node (lf 1155085) (lf 11141283878) (lf 1155085) (lf 1155085)) (lf 12685058221) (lf 17114783927) (lf 9371783745845017919518)) (node (node (lf 30238650327047) (lf 16509747226) (lf 30238650327047) (lf 30238650327047)) (lf 972891882211819656) (lf 3490065) (lf 9371900864724097204300)) (node (node (lf 1315075283132653572) (lf 91267653238822) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 14967005383) (lf 3391821) (lf 2105466)) (node (node (lf 11363716799950966136882) (lf 107760327655492) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 729169) (lf 8043483061248158040088) (lf 9395453964))) (node (node (node (lf 25840603766799) (lf 801723200399687702) (lf 25840603766799) (lf 25840603766799)) (lf 12819292319) (lf 1702429936633724986) (lf 9298140890235679752232)) (node (node (lf 32437673631771) (lf 1107976775717404708) (lf 32437673631771) (lf 32437673631771)) (lf 120960239378628) (lf 3440925) (lf 9372063014101892137072)) (node (node (lf 97318121824393) (lf 13154336836) (lf 97318121824393) (lf 97318121824393)) (lf 8120901705) (lf 3473761) (lf 141303753949302)) (node (lf 65424633258007) (lf 974953) (lf 8855148809891132719132) (lf 81373390209038))))) (node (node (node (node (node (lf 1204363) (lf 945833992576516110) (lf 1204363) (lf 1204363)) (lf 105015642841255) (lf 581671) (lf 9371702679952213475356)) (node (node (lf 81605370723245044522893318) (lf 945838390623109142) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 516145) (lf 68727732019293) (lf 8043618180232095678508)) (node (node (lf 50031738740763) (lf 14093533220) (lf 50031738740763) (lf 50031738740763)) (lf 14027448519) (lf 3178789) (lf 17247862817)) (node (node (lf 828759099802173576) (lf 134153707094086) (lf 828759099802173576) (lf 828759099802173576)) (lf 2040025) (lf 3285391) (lf 639585916293333000))) (node (node (node (lf 4764917767) (lf 108861181181966) (lf 4764917767) (lf 4764917767)) (lf 12416639157) (lf 1695919) (lf 9371864809538799108124)) (node (node (lf 114908697043081) (lf 135249997512726) (lf 114908697043081) (lf 114908697043081)) (lf 2105505) (lf 1056881) (lf 8043618185729653817398)) (node (node (lf 34636696870935) (lf 8187887652) (lf 34636696870935) (lf 34636696870935)) (lf 185823505580115) (lf 3375413) (lf 141300398719044)) (node (node (lf 11745419407) (lf 999528) (lf 11745419407) (lf 11745419407)) (lf 14899962066) (lf 3219847) (lf 945830694041714696))) (node (node (node (lf 109962438246537) (lf 1107963581578412046) (lf 109962438246537) (lf 109962438246537)) (lf 12752216242) (lf 136905641074869) (lf 6863008537417445982238)) (node (node (lf 99516339658901) (lf 4966350874) (lf 99516339658901) (lf 99516339658901)) (lf 1646665) (lf 3449251) (lf 9371927876426256826426)) (node (node (lf 8191210140627843072142) (lf 11141070886) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 134704470319301) (lf 3342663) (lf 17247977498)) (node (node (lf 102816619602099) (lf 97863783481394) (lf 102816619602099) (lf 102816619602099)) (lf 6376087583) (lf 8043483056850111528976) (lf 1107960283043282952))) (node (node (node (lf 95117487743115) (lf 1212490) (lf 95117487743115) (lf 95117487743115)) (lf 4228341807) (lf 113643749955258445145505848) (lf 8855419026968287068190)) (node (node (lf 10671546515) (lf 945863679390810138) (lf 10671546515) (lf 10671546515)) (lf 1486237360290619402) (lf 3408153) (lf 9372081008709192351820)) (node (node (lf 11678318759) (lf 115460666966066) (lf 11678318759) (lf 11678318759)) (lf 16577716423) (lf 3227987) (lf 17247830090)) (node (node (lf 134702859460787) (lf 945864781586907206) (lf 134702859460787) (lf 134702859460787)) (lf 2105567) (lf 9371864807339775852568) (lf 6567788564747913576460)))) (node (node (node (node (lf 4630585349) (lf 882783596853886990) (lf 4630585349) (lf 4630585349)) (lf 135801968320663) (lf 66528037642313) (lf 8043591149838238384156)) (node (node (lf 783713206245908618) (lf 91269531746326) (lf 783713206245908618) (lf 783713206245908618)) (lf 1564849) (lf 140754468896956) (lf 9298140892434703007788)) (node (node (lf 1286173) (lf 999460) (lf 1286173) (lf 1286173)) (lf 5436465169) (lf 3408169) (lf 141296640294924)) (node (node (lf 59926403915789) (lf 852042) (lf 59926403915789) (lf 59926403915789)) (lf 1794139) (lf 3482023) (lf 9933225992))) (node (node (node (lf 13745036271621) (lf 135249460641806) (lf 13745036271621) (lf 13745036271621)) (lf 12416622745) (lf 13577380161132188794928) (lf 9298140883638609985564)) (node (node (lf 10134659219) (lf 7748515298953851863062) (lf 10134659219) (lf 10134659219)) (lf 1459208065542299652) (lf 2105585) (lf 9371900852629469298742)) (node (node (lf 52231030431771) (lf 135247849914404) (lf 52231030431771) (lf 52231030431771)) (lf 119860996235410) (lf 3350935) (lf 141303754162294)) (node (node (lf 7583703085) (lf 135256305746036) (lf 7583703085) (lf 7583703085)) (lf 6241820701) (lf 3342715) (lf 97865662087176))) (node (node (node (lf 1812045835) (lf 882788000269369366) (lf 1812045835) (lf 1812045835)) (lf 4094074909) (lf 1135043461982617780) (lf 7527109338470707314718)) (node (node (lf 810733705035423890) (lf 11945787418) (lf 810733705035423890) (lf 810733705035423890)) (lf 99135754527527676485877768) (lf 3383707) (lf 9372062984415078187066)) (node (node (lf 270361) (lf 891803990651093030) (lf 270361) (lf 270361)) (lf 121510330671253) (lf 3539273) (lf 17248436274)) (node (node (lf 102266662445202) (lf 107759119450180) (lf 102266662445202) (lf 102266662445202)) (lf 1827023) (lf 9371765723749927010320) (lf 639588115316588556))) (node (node (node (lf 112711552835723) (lf 16509993078) (lf 112711552835723) (lf 112711552835723)) (lf 8523341879) (lf 1153058410315055288) (lf 9372026940224896368670)) (node (node (lf 10330573028833030774806) (lf 945864778902454298) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 42336231399437) (lf 3522841) (lf 9150666044325327929434)) (node (node (lf 22542605918217) (lf 11946377266) (lf 22542605918217) (lf 22542605918217)) (lf 999917878626533526) (lf 3391829) (lf 17247862888)) (node (node (lf 1098981675520925874) (lf 135248118464586) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 2105565) (lf 6346391615862070296604) (lf 9395847180)))) (node (node (node (node (lf 1006706695) (lf 91268994875406) (lf 1006706695) (lf 1006706695)) (lf 9076653869361651826838) (lf 68727060930605) (lf 7822257242551085383708)) (node (node (lf 1187857) (lf 97866601611286) (lf 1187857) (lf 1187857)) (lf 1548465) (lf 115457138711704186634616894) (lf 9372080991117006307372)) (node (node (lf 85837127663781805736280076) (lf 107757106135076) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 5436416017) (lf 3506479) (lf 141296774479886)) (node (node (lf 103365905588364) (lf 999498) (lf 103365905588364) (lf 103365905588364)) (lf 50033349713947) (lf 3252619) (lf 82472499068936))) (node (node (node (lf 40134926082057) (lf 9076680867865308987406) (lf 40134926082057) (lf 40134926082057)) (lf 1531963) (lf 2007157) (lf 9372080982320913285148)) (node (node (lf 14161207443) (lf 82470352011286) (lf 14161207443) (lf 14161207443)) (lf 116561924391109) (lf 3227907) (lf 8043681238323460374586)) (node (node (lf 52231030431759) (lf 107763280150566) (lf 52231030431759) (lf 52231030431759)) (lf 64327135158341) (lf 3506497) (lf 141297311350806)) (node (node (lf 91882494582086001678942224) (lf 882803390479368242) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14832853197) (lf 3539325) (lf 115457848393736))) (node (node (node (lf 5033385995) (lf 9932718116) (lf 5033385995) (lf 5033385995)) (lf 8389107741) (lf 17114800375) (lf 8855274911780210950174)) (node (node (lf 954862087519273109) (lf 14093533210) (lf 954862087519273109) (lf 954862087519273109)) (lf 110514274869385) (lf 3408145) (lf 9371927884122838220872)) (node (node (lf 1319065) (lf 1107976775717699622) (lf 1319065) (lf 1319065)) (lf 14564352199) (lf 3293515) (lf 2105448)) (node (node (lf 33538661834789) (lf 9076743947946906239044) (lf 33538661834789) (lf 33538661834789)) (lf 778329) (lf 9372080975723843518480) (lf 801722106928054284))) (node (node (node (lf 774704907479523466) (lf 115458653880402) (lf 774704907479523466) (lf 774704907479523466)) (lf 12819325103) (lf 68727731871803) (lf 9297996775047603634216)) (node (node (lf 7969822190145161576596) (lf 91264431472676) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 100344827939109294114897932) (lf 3326235) (lf 9372063002007264231514)) (node (node (lf 57727649128457) (lf 13154189380) (lf 57727649128457) (lf 57727649128457)) (lf 1108007568218308758) (lf 3375457) (lf 141303619682412)) (node (node (lf 31339772796951) (lf 1108019656671527016) (lf 31339772796951) (lf 31339772796951)) (lf 2105553) (lf 6862900449926877265948) (lf 9396240396)))) (node (node (node (node (lf 1543626759) (lf 747675610448707598) (lf 1543626759) (lf 1543626759)) (lf 8120639541) (lf 17114734799) (lf 9297996768450533867548)) (node (node (lf 82209907429036952849072136) (lf 115458787917846) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1515681) (lf 2105473) (lf 8043618184630142189620)) (node (node (lf 990895282853224596) (lf 1107994367903711268) (lf 990895282853224596) (lf 990895282853224596)) (lf 14027448465) (lf 3227955) (lf 141296774627342)) (node (node (lf 11142112670088899641358) (lf 14093860946) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 122060556427474) (lf 3473785) (lf 9127018504))) (node (node (node (lf 110512261177481) (lf 78073513459726) (lf 110512261177481) (lf 110512261177481)) (lf 104466222637234) (lf 68727329169461) (lf 9371720695450234617886)) (node (node (lf 99516071190675) (lf 1107967979624923158) (lf 99516071190675) (lf 99516071190675)) (lf 1630279) (lf 3318163) (lf 8043735281518988918842)) (node (node (lf 855771900802154638) (lf 11140923430) (lf 855771900802154638) (lf 855771900802154638)) (lf 12544308438262711230532) (lf 3227973) (lf 2105370)) (node (node (lf 1466419) (lf 1107983372787466290) (lf 1466419) (lf 1466419)) (lf 14832738461) (lf 3506559) (lf 801715507442368520))) (node (node (node (lf 24740957921293) (lf 801732003069575206) (lf 24740957921293) (lf 24740957921293)) (lf 12685058205) (lf 139654621749430) (lf 8043681222930297585694)) (node (node (lf 1252017190694215686) (lf 999450) (lf 1252017190694215686) (lf 1252017190694215686)) (lf 972891882211803272) (lf 3522833) (lf 9298140910026889052236)) (node (node (lf 1315079681179164676) (lf 1107976775986495526) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 14967005335) (lf 3490125) (lf 141299190399026)) (node (node (lf 11363716799950966136868) (lf 1107993268660912196) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 1056857) (lf 6862900447727854010392) (lf 747674506507878412))) (node (node (node (lf 43432789811215) (lf 945838390623027222) (lf 43432789811215) (lf 43432789811215)) (lf 17114325175) (lf 2072701) (lf 9371927866530652176424)) (node (node (lf 50029859676187) (lf 11945787428) (lf 50029859676187) (lf 50029859676187)) (lf 120960239378572) (lf 3473693) (lf 9372081028500401651824)) (node (node (lf 101716168335497) (lf 13288161350) (lf 101716168335497) (lf 101716168335497)) (lf 5973286937) (lf 3490145) (lf 5239505895649074839560)) (node (lf 93696104730989123407757334) (lf 860231) (lf 9150296715071022415900) (lf 9933275150))))))
set_option maxRecDepth 524288 in
private def p15874 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x174c18c84ab0dce1a2c20b870704aa06bc24f805d026a028426b80ad098a16c4244443388221d5a17bc4ad0956112a0c5c2af0a86057209ac4ad09521b9425586e705420a6c21b843b08721a8436e81f3019a032c31385e7029a0ed412b81190702089407980fb89f616cc27340ad895212ac37383ef07ce0a6c149824307461af423b86e0811b0a9414d819280f3043c0c5841700be01e4387408b895212bc358808b0d520c5425686b3081e12ac35a82f70d0a105c24f81af08661634264857d0a6a162c26384e901f61ddc21d869d015a178c112814f011a0df4150829b03e6033407781350c250bde25484af0d6212b4359808b0d52103c25586b514c212a425686b3015a178c112814f01161aa41be84af0d620c5417b8a6f00ea01cc30985cf036a297c26c84db098e132427485350afa04d40784511899a144217bc4a9015a178c04586a9005600cc52b85ce815b023425484ad0d660a9414d80ad0aba166c06580c90d3a184c10f82f70335166e07d872d0abb03ec04684a9095a1acc25586b505420a6c21d869d019607ca056c4a9095e1ac425686b301161aa420784ab015a1ad217bc05d095212bc35884ad0d66022c354840f06fa12ac35a849f14b6166c20a85cf00e61aaa07dc437011a12a425786b1095a1acc04586a9081e0df425586b507ee0fbc3b78417082a1a1435580fb0602017403980750b9e184c2cd8225043e178c34e80cb0e5503ee0468351095212bc35884ad0d66022c354840f0e55023604582bb011902b634284170edd023625486af07de0fdc25484ab0d6a12bc358808b0d52023417e86aa811b1054156876281170fdc1f98a310056299c04582bd05bd022e1fb8a3100560fcc16e8a6b055612a425786b109561ad453386ab082a1c1c18883b1146200ac25686b3093e0a94150876f082219cc0c3816b015a017432582f701f6157426285790b120f8404585cf036a10ba045c4a907ee0a9c15280ab011a022c52840ad8952299c3558a3100560fdc15382a5015a29342e7464b895212bc35884ab0d6a299c3558415146200ac1fb82a7054a016452380ab0e32192c2e7807f05861ab2535ca3100560fcc1fb82de94cf28c401583f707e628bc25484af0d6212b43598a670ce6104411184ab0d6a127c1fb83ef0d5e10e41bc83ad08d21664262856f067e0aac17e40fb946200ac25484ad0d660fcc15382a10702178c07d80c10011166e25584a90d6a095c1da84af0d620c640da8151095a1acc24f82a708d216642cd84c5098e13ec26c857b022e02741f0812d00f6291c3254a67946200ac532c2a505420622518c4a9095a1acc25786b1054a0a8451884110ce629940c44a4d895212bc35884ab0d6a10541f782a705361c3c0308a4c94cb12a425786b1095a1acc51884110ce600fc2e780410bc6299c53283ef054e0a6c5358a6d14de1a1402f8a4c94df0a9414d819a94db12ac25486b5095e1ac4152829b0e1e105c0cd868494d712a425786b1063212b43598381029e0174534c0a114c7136426384e901e504d606c84ab09521ad424f83e7054e0a4c1da825707c20a2c09a81430c9528c625484af0d6212ac35a83f707de1dbc20b84150d0a1aac5188a6914c60c0402e807300ea173c3098151036a0ed412b8a5f09ae131427d8118946312a425786b109561ad420a86ab082e1a1425686b307e60a9c15282a10536089453385e301f628ac0cd80af146129a638484a9095a1acc357837909561ad421c849f08d2166c26384d9095e1ac43b784150d56105c34282a5053629940cd8a5f80ba01cc2e7815114bd299e11182250ce601042f14a65836606d4339803f0b9d298e25484af0d6212ac35a82b514c31aac20a876e94bf0c640504a5d836a0c642194a5b84ae0ed4234848d0b3229662d985b094af0fdc15382a500e602b22a1c50b0aea150a52ac4cd09dd1cbe39784610e55294e23b874694a31ab41e4864a949f0fbc153829b024129360908612949701541714a49865a15a600285690b0e12e2523c29307ce0512522c1b902ca061a521c2c3061510d62578434948314c4145414182a6050251fc5b909f128f626685829477131c2cd4a398b6615ba2bfc4cb0afe0f822afc5810abd16e62dd85b889c3169c2704927925a0e5c4934597821a159c278c59709e128de1bc833e946b0d440f74a3382ae28ac1f982a8946301bc004425d84ba07ba09fc153027d28be15a82de945b09d411f4553865a154c2704923924a0ff4491438b871628ae0ab80f894530b94513c50d0acd2896001810d08f613d42ba85ac9447095c50e4a218b2e134a50fc0b90162216224dc4a10935287625183b5051604642988a1b8b6613ea50cc4a708620a2c2c6858f0a69107620e85508b530d2419744bb8006043427984bb0aaa0b9a2c2c5670967165c2d4441d8966161420e44e58b0e1392504c0b9001112fe50482e6896f12dc00244bd800a12fc25e45538b4e1592286c5970aa5130e261850c942f14f42b14a0f8386283c195456b8aea15aa50ac5870ad1284e057800894230cb40e28a0f8ad615d429145078b4a141a506c4ad09560d2c22445218b0e1482505c2e5141300142a98a078b2e12da502c01502b9280650082ae8aaf15d42ab4a0385da0b92500c5510a7b169429e49ff82be27f600285070b4a12c24fdc0590011) (q (ReplayFast.packedGroup 6 0x1a8c21d80bd001202bc061873a80cb12ac25484af0dfe12b437e80370d4610ec073866f007617a4112838100ba127c150829301b2036c0458065042a11442328599098a13ec04680670c6502360a783b50b9d019e25484ad095e1bf401d85e9044a0e0424f84ab0dfe00dc351843b01b2039c33780db01160a841498065042a11442328599098a16c4294825107de0a9c14d811f03ba02f400480c3018a1d1437583ad091608f408b4065895e12a401d80e70cde036425586ff095a1bf401b86a3087603241f983ef07ce0a9c14d80cd06e202e4004805900ca18cc035811f00da1a4c506808d00f1019608780cf0e4204943884037895212bc06484ad0dfa00ec2f482250702017425586ff07de0a9c14d803700ca03340d5800900b2019c08f8633076a095c0e341ad81fe294a0d5c0b50172061a0d4c72f0e59033625684a90416117a032c037095212b425786fd007617a41128381029e017425586ff01620334004805900ce03cc27384e9098a131c27d84d90b9e18cc035806500da1a4c2ea8079035a0c4c0504067895e12a41fb82a7054a0a84015818901561a0401885d4806f00dc0e481aa806f06a401b84a9095e1a0406483f707e60a8414d82df005605a40d5843700ce07b20e3c14f0b15019e25484ad095e1bf401d85e90702053c24f82a10526019c2f38451042906ae15081c6806f00ec0248036819b12ac25484af0dfe0ed41d68633019a1baa033c4a9095e039c33784ad0dfa00ec2f482250702053c25586ff093e0a6c14980d9015e03bc00484e9098e08fc29986cb049a09a414581b103561754033869283530a840d481c7853607ba0d4c1a902da074c25484af01ce19bc25686fd007617a41c0814f093e0a941508293086e15f417481c7039207c406d808b042a11442f3802b031107c625484ad095e1bf41128381029e12ac37f849f01de1cc439a84e709da005426684c509960eb42b785a1067a11941928451030d072625684ab09be11220e3c57d095212b425786fd007617a41128381029e12ac37f80d9015e03bc00484e700da131431980d1076a0d4430941a985420a6c0f6418787e60f9c1b841798b3a13a2073c13901ce002207dc633076a173c07d80ee82ef14cc14540e787ce0a9c14980e7028504e61538059148d04de1f782a70536047a08bc2410d95032625784a9026e04e400480c901ce19ba064c4ab095212bc37f829b026e04e400483ef054e02bc08f863304ae00ec2f48179086e02d406c84ad0dfa08941c0814f093e0a9415082930192131427385310b3203c42348465005611440c382130d02022c0bb85d2819312ac25484af0dfe0a6c09b813900120fbc15380af023e18cc12b83b5007617a405b814f00ba0f9c27d80c9022d04e625784a9054e0a941498059027206a4523869b0cde01f42ea806900ce01e4209875882f312ac25484af0dfe12b437e82a1053602bc05a81f10d4610ec3964137895212bc01d85e90e6604dc09c800902f212ac37f84ad0dfa071c351843b0e5a00ec39984a9095e17a409b8139001205e417b81c7895e12a41f382a705420a6c14981ed0392022c0a180db0cdd05e625784a907ce0a9c15082930162050c108866f01b6022a0adc2a1053607bc05881f2827312ac25484af0dfe0fbc1f3829b0526016412183a30e3e1b2c23b86f2826f1ccc25484af07ce0a9c149807b028e19bc092873e81cb02e40f840e3829e29a205fc4e90b3a136201dc03b01c600ec06c805d095e12a4153800900b202f452386330cde039425584a9095e1bfc12b83b5029a0fbc1f3826d026e045c27c84cf0a0604e41e380be826f12a425783ef07ce03fc05fc3a30de500ee15282a105360a4c01d8a32817b01b42be403b8076002415382a107e603dc25584a9095e1bfc25686fd07de0f9c14980b3018202fc05e81430dd6113c319866f08721d14064c0ff07421bca01dc2a705420fcc07b84ab095212bc37f84ad0dfa0f9c1498059028e19bc01d863301921574036806b0dd601e43498439011b106c3bb403b82960164015805d095612a425786ff095a1bf424f82a505360a4c1da82570b9e13ec262850f0a620234349803b0d02088c0d5828b04e209b4134869b01161b2c0d48a2d02c2071c0bc815b0d4500ee25484ad095e1bf4020803b0db217540d684af095212ac37f83b5062e127c1be814d0af20f8429884d704ae0fcc15080a1013a00ac01981370bd20a2c515821b01cb039404546278312135c01580a08c270fdc1f784fb0b9e017418045e7844a119407985a10bc7160427645d384da0a2a2e7c257023104d620881348b37048406844c98992136a1b7c3f307ce02cc057836e8b1703cc07d81188afb01e42be87588a871ce43b082a1052608543bc81fd0115104e25784ab0952104c2a186fe8afb12ac254857d082a106404686968afb12bc25584a90dfe0234209455d895a12ac06480c7089d150e20c8696882712bc2548542806f12bc25684a90dfa17a434086d9082600dc3844543882a106c34940c3895a12ac06280c3089d137e150829b146a07b2266c2b30a86057a244c4cd09bd112e0b7874c826b00c438440ad824a1c5a03cc08d095212b437284ab0dce12bc37183ef054e0a94150829b0d16105c3b7840f08221b4c33d8189005600fc2e980790c4e048425784a90dc6) (ReplayFast.packedGroup 6 0xdc03b84110d060a94150818900760b5c25484ab007e175c096803d005612b438080410bd60e04112806501c501de01a84ab09520a9c1f982a505421d2c05085eb01561c2407c818900ee112c34140a1895612a425687010702028203bc0ad00de1dc425584a9095a1c0415282a1019a08243b9816908c606240508076815b01bc3b8874b095612a4150829b03de1d7c0ec86a4815712ac25482a707ce0a4c07a81470e6e045433840a1815600ac01e80a0815712ac25484ad0e0200dc15383f7054a0a84055818901cd028625584a9095a1c041128705006e127c38480f3025a0284276403580760afc25584a9095a1c0401b86db062a103c1be8035059e152c2c784eb0e0a02b42f5822501e502b625484ab015a1a9401b84ad0e021b6c20780350e561c14384831506fa00ec15f82cf0a9216742bd849f054e0f9c14980f50196031c0a387370dda18dc3388133075e0f82056c035006e12ac25484ad0e021b6c20787090e561c1403787710e960c541be803b057e0b3c2a5858f09d615342c08537093e0a9c1fb83e7054a0a4c10f843d03b603cc37685eb018203d400481470e6e02b4338813101520a2c0da85d6806b12ac25486db054e0fdc15282a1005602ac2eb803501b501ce38d871708c21c72035c353066e1bb2032c05d095612a41fb83ef149e0c0431b80610dcd00ee1fb803b07e60b7403284a909560fdc15282a7007602ac2eb84ad0e0200dc36d840f0e2e1c2404c870c80cb12ac25482a707ce0a4c09c84ab0952019431b805d006e0fdc15282a7007602ac2eb8319036a0fbc1f3830b0dd2030c07f83a30df1019625584a900d601cc3388065001101ce1538a4680d701cc09b8037095612a425687010db6103c057813480cb12a425583f7054a0a9c01d80ab0bae00dc1f3806b00da0c2c34b86e70dd21064032407387ee00ec1f982dc807712ac25484ad0e0200dc015803b081e104436d8683025a010401f85eb0bae08941c0831901c6017401b84a9095612b4380803b081e1b6c2088683007e175c02083f707e60b6c03782a707de0a94150829b030201a403980d702b6166a06bca4f01ad01ce02e84ab09520a9c1f7829b056a1b9c0308071824218da034c06f095612a4256870105420a6c0d4872d03e61c8c06686a503b21c9201ec02b095612a42568701006e0a9c1fb82a507ba0f6c18c83110bae1b9c054803f007a01cc038805d0d0617ac34b86370446094c0e3403b80d204b401b84ab0952127c1fb83e7007610c4186830b0dd100ee01584ab095216342c7813b0bd600ec09a413b89d6167c38284ab095212b4380849f07e60f9c112838108ce03c422880d906e904b601b84ab095206cc0da8683007e175a034c4ab095204d4034803b0bd501a625584a9095a1c0424f82250db60df4015813501b2053c0788037062a13bc29d8583054e0f9c149806907c204b409cc1450ce104b638b812d0e8101a601b84ab09521b6c18a802b095a1c041be80d9029e089407884ef0a76153c16882ab093e13b42c085a108d203b403782a707ee0fcc1f782a506721bb41aa80af008a002405480690dce0bac3b34135895612a41f38293054e051c33887170e6e045609287408227160426e409d836a0c6404e40e78bae04d434140ad895612a409c80590ce202b43a040db83121a0a03bc0410bd501be25684ab00de12a4380803708121caa03ac36f001101be25584a900de01d403b84ad0e0200dc1fb83f305b6023636d840f0ead01d625584ad06a21122037ca6f095212ac2be80730bae01d431b806f00ba0232061c15100fe0f2404e84d509b616ec2c7850309fe04ec1418112814316042c88430811b00dc18c81b502a212ac25484ad0e020a9c1f783e7054a0a841498009016602bc1cf81430df219c41d580ff022a1d0427d84110b66189c34140778afa023402e807700da01a40508757095612a425687010afa00dc1fb83ef054a0a84208840f0d061b6c0c482d705f9028621b8037095a12a424f82a50542030c31a86090b9206bc12a841702a20c6406d85b1098a135c2c480a114ba00ac20881890c0d030e2be8437006e12b4254849f07ee0fbc0a683b504ae04640d584fd082e131c17e86950ae20aac1a88a370d1901de04684a907de0f9c153829b0526002406180b3016202bc03b8143030e182412083a101cd061e046805d006e12ac25481ad082e18dc0c384ab09520a4c1f382a7028600dc20b8671095a117c0fa874f0eaa072439f41ad85260f9c1538143095a12ac25485430e861d843b5845f03ea06b431b8671039303fc07e8a10835b095421b849f0e0e06ac25684a90c6a00dc15282a10ede104420786070c4600fc0c441ab876a173c0d5848c80cf019c03c41ab8b6a047e2c08500818b03143188621020e180a062c0c50cba03fc3634117856a0c0207dc73f0eba08f43a740e7895612a434b863f0d2206b434440db895612a431b849f07de0f9c24683a9074618c2064c037095a12a436784110cf1031608280fd0cd902f611e8a10811b0fdc1f782ff0af9022e16b804480cf104c387406580fe1c6201bc0370e161d6425484af006e0a6c152819b0d26063c3a4403b81ea1caa01bc4ab095212bc37f84ad0dfa017401d85e9029e0e04112806501f60fbc153829b023e019425584a9095e1bfc25686fd006e))) (q (ReplayFast.packedGroup 6 0xe8a215c3290563285c158427f84fe10aa16fc2c5070a0b7a219c20d02d510c6115816887e70b1401ac3cd00690f4e1e983f2881f103c0e4442f8352156220ac1a702d50e1e22f838701cd0fee1ca83fa806b0e1401a43fb85ce0fde513832c87df143452543e78a7a0aba0a0c3d302810f461c380e4873b08d4073421f843e10ec0ee427f87a209fa13ec09301d30f4c074827d01f509fe13f845d01950bf60f381ca8553046c067426184c2031a117c3b707760cba034c3eb023a0d1406a80d1045e28aa01ac03500d10a3601a83fa848f00d41544245848a0a341234293887219aa10dc0ff0c3d01fe19b821a80f30f2c13980c080e7189433080fd0d7100de2f7863d020a18ea01ac75d085e00d41b084330ead00d63ab8759006e0fbc1f3839d0ea610bc1fb8755072a0a4c01a807f086201e420a807305fa0b5c5324079895e12b42558078887b07ec0e044398d8a03f4317440d816616a203cc6f508121bc2039c4ab00f21b7c23a807288170e5c19542af802a0aba064c521038102f61cc80bc806f032401b83ff0ec9032601b840b06c20322205c0370eda0fbc1f3839d0ed2103425784ad08161bbc1cb8746854f015c1534037881600dc21c8473081a12bc25683ef07ce0e8c3774439881612bc25684ab081a1bea14dc015056503260648774831700540c540c987fa1df2040c015140100d614d80c9006a020214dc4af095a12ac14d803508e61b2436684110ced0a6e255807f0536104433e84750ce90a6e25684ab0dea11d4361429385360a4c121443387fa1d6a218c4ab09521adc36b84750da910be3a883ff0ead10b60ec801509990bfe17f85408833148c0e24413866e0c9a207ca5902790fce14080cc87c3006c012879887bb0bb415982e506620e3c19743db83ea05a21e4c01304a90ece28682e4874302e40e8439f801e1e821c4ca1f12210df61fe891c84ab12dc16d850d04a90de60e2852101190dc63c6800f10a90dbe183831086ab07f40e243538172073a1a5c3fd12510cf60598345065d0ce61fe88fa86430d1c15e42e3855e095612a82e2862f14f415742db85b60aba18ac2e7144e0caa152c39705490c4e16b82ba86230b4c162415d82de0572186c01d0f290c2e27080e085ff285419642f7802a00343d642eb83b2070216dc53d00090b4600b84bc859f12f429181c0828f11040a3851a856b0bec15e415d801a0572153c397058a0c0c152c2e70543289c0d5428b85ae0ada141c1a702cd097618482c4833b06740b54255858e0c0c1624241841205aa11fc01102b9088e07a80d084370ca450b82b2842b06b42ac421386060b9a0d5c397065905360a681aa8423053450e41f3829a288a035c37b00d507c60a685ce8233053408c41ef8942125a0f6c4a10931054625084948137054404d41dd894a11920edc4a7085903ce0a780f281df053c07740f1829e03c20e4c4a30915071e251848c836f129c21741b38a76144a0d7c5810a0904d62978134826714bc09941ad8a5e14920d4c52f09ed065e2ba84f4830f161c279415b8b4e13420a3c5a50b2905162c183e0828715ec1f0413d8af20f8209dc57707c104e629b828a826f14d414541358a3206da002c4b1000904ce2608004826312d4002409f82a2027a096c14b027900ee0ab803a80c70944031409d82a20272090c22d04b902a60ac80a8822b055409040fb82a6050a07bc15701ed03e6255849281cf12b423840e5895a11ba06dc4ad08d9035e256846a819b054c0a240cb89521272063c4ab0921030e255848e81830a2c1f08a3d0a7102b6145853b0a7102ae051808e80df014c03740a18b761452046c4b90009021e2c385aa810312b425480370dee104433f407f895e12ac01b86f108ea1b0203bc05707360b9a03ac47d0b0a0cb201ac47908ee00d2039c4ab00f21aec23986b880e301fc040864080df049400f8087000a281c269406b829a0884079406986420edc1fd4067894e10c2032c15100c20ecc08c406389460eb421f848c807b02cc1a5832e80770e2407b4035807600f401a8059095612a414d8293001202c411f80fb0da100f601a805900c6002201dc3ef07ee00ec180803c80c712ac254806f07e600ec1f783550dda12b438082a105361cb4393843d066e1a940728728807b12ac25482a707de0a9414d86e7032e1a5c033806300e100ee01a807b095612a42568701006e0fdc1f9803b007a1bb41bc8065081e104436d868305ba00fc020802b025a175c2f581510632027c1128a6280cb019401d80750e5500f601d803d00d20194004406986de1caa01ec03b006a01ec25584a9095a1c0401b83f707e6103c20886db0d060b7415a803f005604b402086e70bae17ac18881510079019601d803500f612ac25484ad0e0200dc15383f707e60fbc14d8059024218dc0a68757081e104436d868305ba00fc015812d0082175c2f58319007b08941c08a63013d00ee01d8037095612a4256808d0e0100ee16b84ab095212b43808037054a0a840c484330d0500d625584a9095a1c0401b82a5054200ec01a803d0e2e103c20886db0d060b5c0c4403d806a00ec03784ab095212b4380803d06c201ca01ec0350e2601bc38d84ab09520fcc1f7806b0e2900d625584a9095a1c0401b82a5054200d439584110d0601a40c04035806a12ac25484ad0e02) (q (ReplayFast.packedGroup 6 0x29642df814902aa0ea40e4857f04a20dec30684470c2d017e0aa802f01fe0fe4151805f086a186a02fc031005e109402f815902aa03fc2e2860b00fa0c640da84a7078e08ec0a4838100ca15fc28b8591033e1004033406582aa0a641f883a9018e187a02fc0cb077500c60ac8155005e03fc2e2823b02a60a1c139812b024e09c413680c50c16184421081010c360eec18c80bf006203cc302402f805e0fe4151847302ae00bc2f2805f0d860e04112806502aa18640ac85d102a619540a48299054606d418c807100d6094c0c9868680e3055c2f281590ba2054c32a812b024e09c413680bf0d321a9c0158031089619d2035c06b063206d406081390222044c2f1809d024a03ba035c1b5025e04a4227405f80ca00bc0ab85e502aa05642e881530caa06dc1fa807300be088410c821d0cea1a9c34f813702021b04062831907960e740ab85e502aa18640a98655029210dc22384450d7e10e41d7837b081d019601783f90546129c239405f805e024c039805f02ae17940aa861902b217440a98655036e0fd414f8149027229042f18a5900e219d4018806b0d7e01940734071805e024c039805f02b217440db813700e20c64360409382a619540aa827304da031408086a680e70554017861902a6195414c83f1049e095c34f8177087101c60ab85e502aa18640a9865507ea052409c8a410bc629641ce80650d7e0ebc1bd80c1025203ba032c437088610e41da81c880bf05642e881b5026e1b02017c1b702b2054c0a481550526054407e824b0b9a00bc1eb83df07b20dec1c086650cd2017c06580c500ca01c403980ac80e30fd40a98221043a18e43228447073901961fa829f02a617042db81ef08a2036c21b844300c9017e0a9815504ca09ac3248101018900be0a9815101fa05642e6824b052605540178639006206c41108165018a01c4333831901c6054c0aa82990546017402f819b006d01c60ac81530b9a052420f84210cc6024c320830f00e2099c381809e82cb0a4c110815902a603f42e6824b0292128413581dc805f054c0a880fd052600bc10c82250c9219a422d816482ef111407c416587ea0a7c072410187ea0a7c22c80e4805f054407e8153005e099c13286410c9203ce0b2829f05460602017c15101fa05640a985cd005e01ce0da810080cb0724335402f8292054407e8227049605dc0bc829300e603ca016c0f300ca0cfc016802f05b500ce01980f2844f054c2538101826e199a039c15302a203f41fc82a300e6129c21a866680e705440a980fd052605642e6802d020200bc099856d0066197c015824b07ea05240aa83f9015a04e42b9811f00ca01cc1138a2f0cc9089e1fc83f1075e046402e830105560cb419d41dd806206c41f780f282a30fc414c815502a2031c317415182a605542fd8269052609340a8862d044a05540ac85c702920fe415184350c5606d418c8a1902aa0a8c1fc8435081218aa0a8c24d0946054c0aa85fb04d205642e38293036e0fd414f814907f20a8c06580c5086a0394073862b08a210dc0da81510b7a170452c80ad039208741d6860f088e18a2065c3e90522115c06541b787d20a4411380cb08ae089c1f88299018e054c0aa8239036e041c08284770c0106de1f48291019611440ac8155077606dc0ee828501fe171418c830f0c36107c30a41dd84760e0411283f10532031c10d84a307260e440ac814902aa0fe4151857f0b4210d40ee848501820a2407f85c5036a186a144c15902a6172c0da8656836f0fc414c80c7043608ec1f482910196114414481b68777054c0aa865901fe187210dc15302aa086a144c15902aa0a1407f82710b8a182c18c84210c350a160ac81530b960c641878657083e194211dc15302aa055c2ed80ff0bbd06de143828505120e4c1c88153029205541fc82a3070215fc2d08591086a077424081b70cae03fc30d423987d20a4411380cb08a20fc414c80c702b2054c0a483f90546055c21a8475047219542e886c50bca1b0c36084a304ae08941c081b506320eec52a80ad024e03ba11cc15902a6052411c823b052603f4334866b0b9a11c4333447582b205240aa81570c3218bc31685c70bba18ac11c823b08e3128c1128381036a0c6405683bb8b46164c0ee8481036d0a4e0a9815502ae178407e85dc844f0fc414c80c702b2054c0aa83f90546031414982270ba20eec0da84728777055430c83f10532031c36283b504ae054c32a83cb04e612840a483f905460eec05685c1093611442388473886a1b02238c14902ae17940ac85d107ea0a7c18c80c10702039436143bb82ae17941fa829f0432089435386c308b6039209bc3f9054610d204fc09f099204da149c15302aa11e423a8292844f054c0aa84730437086c32d4217844e085a1c1c3bb07060a320a7c2c5058e10aa0a5c14f0296037a237c231088e039a236c053026511ae1078414854b015c152446983320e642cb42e78ab20b9a233c33101a9119616a82ba88270cac2c2847a847f063c11f42b1866e0ac4209446383f6284222ec16f0315113e07783ef82f205da1f2c2990522090a14bc257039108b6116822702d106661cc832c832b065414b819886ef008c18283ef096d03c60da831900cd02fe112838101e202fc04f437386ee0f941b9444b84522912220c399065510fe1d2843b86ba) (ReplayFast.packedGroup 6 0x43406e81c4845302c4434421986fe08a41c488c9080223e410c80e905da015c408892d024a0e6c11e829105c90dfe05983fd06c2216a1bdc309034e09fc20a437980aa0952118c44d089208c41e84377802e11b219fc3fd11b90cee1fe88a6865311fc194432b847a243a194c1d308990c9e0578864829b0e5c02b82ed02990c664ce820587fa266208ec205023908861108998862f0084236430f817202cc430430187fa25b217fc0130fc50b9e200899885b707ec1bc42d987fa2672166c40113850b2e074882a856724f4059885c8547130c0d681168543015c4b2429f8802260a14ec05702790a66092808d09ca038214bc0b310a10a4e2008908852310bc0864197832e07120a6c14d05650a26466828788022362142c401137909f6058885284cf0bb4133426f90ca02c44b141778612069c20a8283007e05dc13e403f8612069c20a828304fa00fc162411385da0a84089426b802a2422134c1870219099e08982a70aa20b1c18b426582260a9c2a882c707cd095e12b898e84c30ff44c44257880224ea074c007034e105418480e90129093e11e898a812f093c05c80968497092c05880b5109d094e02b83971405044e02b8112849f22ac05b89b4843b0bb410e424d80ae0c140c582e6849722ac057887283df07bc05b80b910f909260588850843f092405b821e8493227c11dc0b3109908e643380af113908ae4ba80b310c501be182806e845308a405980af110d08a642580b710b1089e1cb8a48844b21ac0598998844302dc450421f815e21a210ec057072e28a419b840a84370ffc4aa421990ae02cc490421187fe263a0f8c3ff114107be43f80b511c103ee1ea80fa83db0ffc4e180b110ed077602781328223076408841c99282063c3f24197821a065c29141c187fe25a20dbc1f5082906d61ff89a2812f02d44574047812e011a0d8c3ff1251067e1ff886a83370ffc4bb4177837605da0c9c23d08d1062e011846c830b0ffc43580af1141060e1ff88d882f30bfc157417782ce05ac114818882cb0b340ba818a82bf03745084159804e03ba0abc2cb066e10aa0aac3ff133102761cb80570139054e1ff890880c301840234151801a1e420a6c3b30a7d052e100816a8293015c402414587a603aa0a1c84107fa210a06dc40501b504f617682548277009c25e4139890211ea09bc27504ee05aa08ec17f02d103de11580f681ab02cc1a2811d01a904be416812b87fa20ba093c81307fa2052064c15f01921422090c40307fe211a07fc0b901fd040e26181ad0205045e0ec810282270e5c17241118a16041e29181038206057a082c3ff1059040e0b683db0381040605880ff8416073207ec56d065103ce16c82c481e302e40e640ef81ca039e2b681aa81cb015c09940e381c610141fe881e81c7208406dc401108d033e19385630a7a0a6a065c4051029031e40d8401107503161cb8057141503060ec843c817f15a422040a983b208f41cc8a0e813f033c1c580d4813b15a41954079894201e2049c05506ed01f612b814c80e7009c0a5407186a20aea035c185053a060a033c3b503e101961c6839c80c308cc07b405f863e02a201bc3a707c60e92019c1a302d500c6107816a805b00b439e402f87ee0b92016c3f5053e05640a9814902aa0a641f88157036e00bc0168107020a17642e181370bfa129c18c80310066031413580c703da18042de85b90752093452c813b03920e0421b80e70bfd00ce0188155005e00b4083815902a604142e181370bfa0c64253814905320fc4019803701e216442bf83a9018e180201bc02f005a041c0828033006205540ac81530b8604dc2fe8319036a129c0ab85d9036e0fd414f814905320fc4151805f08a2031c3bd86010752093420b813d028615fc01b8a591476072421b80e70bfe0894208821f027217b42f98265024217d4105818080bf05540a983f5053e039420485fe806705540a981570bb20e0406585fe80630554017802d020a041c0a983f100620934124860104c217ca018c02d005e041c082815302aa0f1406283c30bf210a42f8826702ae176406585ff044a05642e181370bfa0c640da814908122862016c15902a60fe415180310b96017c09b802f047600b41dd83810292054c0aa80310bee0eac0198061018a0f142bf859102b2172c32b80f102a600c4017802d0776102432b406187f20a8c21a8153006200cc017823b005a0eec1c081550bee0eac0a480610afe164432b82890812019a030c02f02a600c41e184230ca100b60198153006200bc0aa806500c200b41e280cb018900ce0a9803107f20a8c253803280c3054c01881550bee00bc11d83f5053e0dec1bf86530c9a032c06281370512018407280e708de116c22186430c8e086c128821d04de0842030c15302b2172c0aa85f707f20fc402e8061022e193a032c15302b2172c1fc82a300bf0c64019402d805e054c0aa80310bee0eac0a4857f027a05142da8a1b147229540164033886a195a016c02f02a6055401885f702060eac11d81b707ea0a7c016843701cd00b60a981590b9605542fb829907e20a5c32d80f9088611143298643043a093c019802c806305640aa802f01fe171409b861b0632054c02f80c5094200c41e3823b036e0fd414f814905320fc40f685bf018e086c1d4857f07020eec07384370b7a)))) (q (q (ReplayFast.packedGroup 6 0x8b41234323883a0b92187c1f504710ae615c82c486130d3c06943078236027a17ac015001e1e8a170c56b03550b7e1e683a285ab0ff44c742cb93660ff44d3427788062672080c1b30202082c0ee81d104ee05aa164c3cf02ad0ae61e782b885830b1416a836904a10ae615c82bb063607ca106c433041a0a0407542b587fe100c43c42af855e22e41b189e2855f0d841b288b2854b0d0c1a0829084ef096413b8246853308f43de429186ba0942146c401139109e61e7830704a109ae4b0897d047a2342134c16f02e21ee2016c0b3069200b20bfc17d02fe091a133c347005900d603c8902805b00b401a4157805a055a0f9c02d03e507de01681f684b700b41f94251805a0a32123c02d048d00be1ca802e848704cc2a382c0842f0c145254203804e29220fcc39b1415056e1cd808c8263008c25e40398072056c098402d87d20fc41d1802c826b006c09a402d87ca00b20fbc1f3056a119414641f3869a0d3c14641df84f2090a01dc233007507761058032837b068c0b381bd04fd076e12d8242838f071c47683d713c1071e0e389e7073623ba0e3c397072a23c207cc3c101f106ce10181e10399064e0d284328323014c170418d900e20e41cd8844830b06140c5c18b072e0e644e9418b93b20e6c4e6418591d6239c1ca88e481f703ec46588c9072a231a07dc92707360e6449040e18742085c1a940918aa60382047c08f01f60242043c23d010d00d601a82ba82f7014417782e4806b0af401a832e82af0aec1c182b88143028449c4069816601a203ec4a300f900ae01583ff04d600ac0ac898e829b101c49f402b80560054009800300c61f844fd880b024a24141cb80e703520cac086402b82ae00ac133830e81bb0e944c7402b805609a44cb402b90520534031802b01ba012c004402b85560eec184802b058a0b7c191837a82bf25141fe893e829b095c0a6823d128e053411e8401134d05764ab840113d5055e4bf824f029b03bc1cb805702be043427885670355047e20089f88233047c08c40dd873202f406e8a4882730c14152413593fa0572094c02501dd026e027829101350426201896c81cb258c05a889a819f100c4ca40ad88060ffc4d240a9931201fe1fe898280f3100c4864075864e226a031c06303060b2c03188d280cf0ffc4ae406380c6019c1ff89a680e7100c4d9406780c60b2c4c5406380c605341ed81c080c7018c0c2814c80c7018c0a6823d07320cb42b681ad0386009c04d8567096613c405e81f903ee0f8c03a847b04a201fc0ef85270a5616e408f8067021204a424d4063829a02b40c28399047a100c0548015004e0cb405e8075149215942b385630ada07d40fb81f9009e138427884b30a0e14f40d6807308f6070c128816902da281403184870836063414d82af03e60ccc16480790211018e12884a100fa0424094849b0b7a296403181c70762033a056c0e5029a02b41c940e5880e0532056c23d0732118c050c3ff127d026e00981dc80ff0e641968567096613c405e81f9047a0f8c03a847b00fe000c0098193021604a40338a3f093501fe1cc832d0ace12cc11e847b090604e42b681ad0386094403a84a1004e0ffc2b284e100e602f40fc81f708c60a6403f8a4901ca062c0ab82c9009e0bd42ad85610abe02842888489036602b42c881a102f6026c0c881db026905361ed82cb12c60b2c1ed83df07de0f9c00a8399059626144bf8253029a0ca42aa43e787ce0fbe165890287cf0b2c054898686530cc4043c521010e070c194847a87c707f450843df847a258a1edc1bf049202c41ed8403080e219c437885d054a082c18284150ffd0f6e05882cb10c90f5e1cc89e485970c941eb80b105950f661fe883a829f0cdc0a743d7844a03a44b543d587fa26f21e9c01f07a3015425e43c787fa256a1a5c34b12550f16202890c8787003c3d440dd81ba064a1ddc7c9007e20fa1dac01f076701541714339867223f21d7c90d07fa2422151c015066e0a8c07e43ad880a0eae20089a487530ff44aa43a7880a24ea1d2c3fd13290e7600b80ee86ff0b9c49e431588021fea170c12502190896112829781d2266a112c297002a089214bc29705c10b6e01282da852f0a5c18a80e913210c56074830f872e015c5248057072e039c0d481ad052208f44d6422581d2242a0a4c0550291053e112814e85c70e5452442e181d2236a054c33701510a5e14b80af059703a443642b1880222ea14ec40111410a661cc82b0852f03a44514225872a0c0c18a421f841e082c05d41138a8a156417140e981d20c3c074811302f308a44b34113822603a40bc821984322592089c24901d3044c14c80e907fa0892089c21f01d2044c00a829706fe2634059886685330a64059836110dd0a66074893d131a03a414b821f0226005414e801f05950a5e14b88d6843f03a410f423980a6007c14c40e981d20b840bc838c81d30b840748179127503a60bc8113002a03a411c8997105209a61cc823d011b014c00f812504d202320bcc39702f10b8646a8179072a237a0bcc2ed022605e418183f705c105e616282c702f10e4e44780af10b9086605888668227231410c811312090e4611e81c486130c2441f42498492233a1c6c401131d0e2e202899487130e6c1724381880a27ca1bfc0250539086610c822485c70bb402b82e28523) (q (ReplayFast.packedGroup 6 0xb0c023808484ab10d413f416780c20d8c05c813706ae0d7410382010602059a030c36100c108c60a88370832f0054429406186c60182093c2f501d31ec40068900814f0bdc0cb4061846203a416b82c506ae029c030831f06520c4a065c255019600541e340e981d2049c07480c1002a20dc1fe883484ab202400a8818846303a4060828d04aa096c1ab8230851b1e1400687fc846308c403482f90521096e17a880f001a1e2a12ac255001a00443bf42558f0e002c3e7411f880a047a128c95f07fa2572074c0c101d2094444583fd11110946006825104b609543ce425b84c6029c1ed4255801a0ff43cd4251802a22620edc3c31231065e1cf88f481d303040748197020e00340ed82630f820ff43df41db802209541d0419783b60ec4060890d0006065a0edc0c101d2003400881db04a2098c12d87cc84c70b5c1ab82c504c609e212dc3fd0f9509463c180a70fb1076e06080e9009209140a08125047a0e6c25d8655060610fc12d83430579065e0fe804902e3049406dc23d01b503a606080e902e226e41fe89b682e30054083c91507fa244a074c0e912f607f40608001009209ac092835506161472074c0c1002a000c487890d03fa0124092832b01b70e6c0cb40c186c2036c08383c5020e03040ed836304a2012402a8021017204440fa81cd03a2074c11b89ff02b605c44fc40c186c2030406dc0db020d030608384010182041c08a8055004210144fa80e913b50306060810706c60a72060c361020e05840ed80e3051a0f4c2008523125e03044fb41db880a041a095c05100aa1f42083c2c9020e0d8c1b081db009204ac078833a860302e4004825f00b5059e12381a302cd0b261b0815e841f0b141ab8278822308e4024410786c2041c095882d020f041c00f81db07fa0d8c4534107820e0c040ed41078592083c0ed83d10222045408342c983b6015407483fd135504461fe89af02222432156c3fd11f9083e1b0894507fa076a0dcc30300ed03c618780f0819b083c066408f8372023a13ac31d0591099e05882ac83b7099c13a836312d204541b081da84eb0d8c4168977068209d44d041db83b60d06416801f1141076e4168909114226940ed89a281d303a41dd4267927e02e41a7834d03ea0124133882c867f015c024431b93f61fe2188c40105f727ec3f942518802094216fc00d0f25013e02787ee856f006c113428b880221aa144c40712fd099e11c88a084ab029c3eb4251880a22fa0f9c4010f7d03161cb824c813b027419882bd05d203120f7c9fd047d06ee09982b68307101c4c04151802a05420a4c01b068103de1198188809323544628049067e060c144887b04ce237c1ac80f7072a0d9c0bb836f04a20524402801f1492004400687dd10a21e7c17d81f3051503de1b088d6811302d4069405f83de034a024c33f06da099a022c2d706220b1201dc0b9069a0d5c05382d7141203dc1628045009206ec044803b00bd060e468818304a90b3e03180d284ab234c46a8289067e095446242b78ab205ea12ac01506da21ec0bb8149100a007c12a82ed11b50a5600b8055149100160ec800d000909d6176837884cf060c469425f8172079408d80d501e6027a0edc1d903fa015416740a581620d440f482ad014a076c22641df817208c4206822f0875022e1a3825901160b7a0e5c2ed042d033650980f5015e016410680eb06d603320bec20b02d2077415c8189052a08b411a817d0395034e105813680db03d450980af06a20af411180d304be01b20abc2d706de0d9c0ab41af84ce28220bec1df08bd04561b0835d06ae0d1c04582b704a103ce128827901e50186030804480db0efc0368114814b02c405282750399029605881ce808702940be8042825b06bc096431186060fea169c23d038508c61a482bc82ff258c12788d2814f0d24189408b84620ef4190403b86ae0d8c1ae82d704c609440bf80a7069200ec04542638686098a15bc2d3056e0c6c1884135801a04d21ebc3d712f50f761ee87d487bf277c1fe89dc87bb0044005878c878f101441b42ff802a0bfa158c2b111210e061c08401078d0e061c0895887b71f4c008884a87af0ff44bb43cf87fa27521e6c015001e1e9a1c1c383136d0f2e4a683c188022752156c1e9039d090e20087e681fb090c15680fc877712dc099850d0a8a0f720bfc2f9056d04de09b81cc811f0a3c047416782fe059a1dbc40111010ec649883fd1265023e0dd808e874b271c1fe89ca874300340088780846708cc2184393872627141cd89ba87270e5c1cc89c0800b005c002438985ae0a9a131c2fb056d03e613180f8867f0cfc46c410787fa25ea002c005097a141c0834383880225221bdc40112ed04de09b81d086eb1f743f4823d0fed0b261e78a4285730b5c1b782c905890a0616b82b884e7015c1c4412d84e604b2080c0b1020106ce05881b2827f05ac140813e812b001c0d38094829b0ffc0a6436985e201441ca8a0a825b0f2c0964327876e0f3412840ff81fe082c19341e7879a0dd41f583a283c7078c0f3824681470164051808e86a708940044267800e099a168c00d05a1043e0878466869f02dc104834d864e07321a0c0210f1103c60788327826e0e8212cc347065d04de12c813700660c9a199c32f06530d741a1825085cb1eec1fe87b881030bb404082e4864f) (ReplayFast.packedGroup 6 0x225c0188108809f015c027401d822204344fd897d1316237c4cb896f0fee0e5c02b801102b222a420a81f514920cb4508801d0ada0a640d6806d00c104360868048822b06c448d411182ee0444432411386fa247a088c869015a0124069841503ea21c405e8860821b243c47f841503ea02f2083c40307fe22fa048c027012103e600c809c81ef006c04e40f38036006444040f187360932076c0f70289038e0f181cc813f02c407c80c303ca027a070c3991491035e19f804902ee035c006808306da00fc1cb82951492006440040d782ee020c01f804901ce06a41cb836d037e00ec3c4879705320642041c0d70756020a06bc4050107020c06b89448107020c0bb812e81af057c070803f01ae0ff407140eb813a0122074c0510fa9038e0bb882c80730b1c01c40e187fa06fc01d87b881b70e5414a4083810600fc06bc055002e0034045c13301ce0122041c1bf00760b9203ec01707a100fe0008907000206fc01d8049007e06fc49e87b702de00dc4cf8245073608f40358674807f00044838001037e00ec3db803f0092015c4cd807d000226640ba82d10a1621a41fe823f06de26743f8836703ed00fe0df81610076020c00083cd009224f43db8001007e01f60bb882a807f00041bb81131335004e00981ba805f0144177802e8077012401f81570076037201fc03f00762592020c147038500fe01d803f12e600ac44e836d01b900fe01d8001131900ee15c80410076097401f82c700fa0e0c03189fb072e022c121831a80fb010401f807d0077010401d803f01b6000411289fb0356159c286803f072e05ec18887e480770104000825d007e0b1c1e58001044a27ec17f80d701c200ec1cd899e81c327ec000831481b70dec49b40d7800224f206ac001129a00041e04083800225d203ec001129600041664041800201041c980d500ae01f4041836d01b62034442801f01ae292206dc36d00ae00541538a49058e0204418801f1159020e06a804100fa00041c98057054e0b1c0838081074901f6000896680830354020807d0056020c06d823d054e039c16381ad038a0db40768057072e0db40158015010204cc0b1889281b700ac06d836d1119036e015801500ae039c09980db0042100442440db86da2252041c0d5008201f406d80df01c6005411e839700ae039c0d4846d0106043206dc041023e094203ec07d0002241a03ec07d01e60db411e801500ae000406d881d05b6200a06dc0150002056c158407d80020e02020c0d501b601f41cb8001044a015c487823d054e039c0d481ad021a071409181f502d2010407580e880fb00ac1cb816100ae005415180e108a20db4454823d054e039c16381a9035a020401d810b021a0b4c0e281d703aa09b403e81ff082614b419a811881c3005401583970002089402b82cb047a0a9c0738a49035206b408681c5024607d40b48041010603ac400408380ae020c1fd4085810a230a06dc00101b62044422818d002a08f4078836d01c103c6000814281b7000401b80db01f624b411e811106da05040788886822300041a540db8222036c1b6801501e608f400080e082230e6c079c001133d0356000818b006e03541eb882506da039c44c81a904d6064206ac00113b220cc4da823d01aa0db40a088af01e30494122865481db0edc44440e98056220a070c82b011a227a06fc3c50671010e1068043048d036e000899d0002081206bc01511fd035600083cf13ad034602b80da8197006c14c400186c20002063c0510fc9030602887ea8137114c23e408b802600ea000c001075a057a000c177000101864d882eb121d011e0bd85550ab2061c290809a80770bbc500817a800300ec00080d0807700ec1b08001071500ee000808b0076031c47b403b80c2022c00082bf008e0d844ab834f00760abc3e3800d01e20122023c04700020ea2023c08b00c20d3c01d8001008e077c02482df01e1022e045800106c22652045c061011602dc02481150002032c4cb408b80c20124060845101160d8c065c24508a200044b2898f1326227411e8461024a0d5c0a080d70cb103060008996810b0ff44604061810a0004060806106c22492030c061018f03fc49140c1810a030400080c7000203fc06540c18002030406a836102b903560608001074d0306000808506c602e407f813703ea030445c89d1002a0442060c001010a02e409b81f506c6030400a8111008d0216000808506c20f544df408580020214068c361107a00041ec40cb87b220f2053c9ef07fa27b2042c08500020d8c44e408580022414024808500020d8411e8053003e032c25e80a70831032e00a89d101830ff44e74085800202141b08239014f07f44ca4085802a274a034c0531051018620288f6808f0ff445b400180c2000402d8a088003000403080b906de0d5c19982a5064e0af2000c001018208c41b08069018200040538085002a011a042c0c1000203a2034c00100c20d8c03480b9026e083c1ab835d040e080413a825f037a091a023c40503b5000613180c10002000e0cb886280030304030836301720d84024816706ae0d74079833d068a0ee406a838f01a207840768001111e101445880151115000603083610182032c05c835706ba03cc1f683610002049406f84e3144213c40c8823703a20384147827b000600040c082550606))) (q (q (ReplayFast.packedGroup 6 0x18c00280d3132900fe201800500460134031801500b6226c4c58209032600cc0b580e3130e0cdc01f804880b70014011804d05aa012402a8063072e04dc10482a700c2228a026c015009a007c4bf83b31315013600f801505aa01541da813d1359012e4548089136501064528089135d00fe0258145002e01c43d94023804600fc00281bf008207b40694041804609dc01fc005007e048408087fe807f001401f8101033d00fe0248139019d008e0118005037e02a413780d28047008c002803f00820404001404187ae00fe15c8023000a05f400682e48047008c4138023104a00140be812e8047008c01f8005041606fc06981dd02d605a40d28049038e109422f8235048e0e1c17e8237011a039201fc023015100e600f809c804700140df8039041605f406981dd02d605a40d28425084e01240c2845f058a08d4032824705fa08dc046802280730c6401c80dd07ae0dbc1da8005007e229c12080b50412068c0b482b903120d6c119822d011e0c24437403f872a0a541fe82b90f7100e605383df000a00e40428241016a08240d18169057203b201cc055003e022a011c03f012d002602a8022800b00140a98039000a00240208005009a00b40cf404d800a0554002804d02720122020c0150335002600280090209008e1828023026603f404940098082016c0028009012a01dc01181310a16148c08b886d13220c1425f838f007a26a203bc077012a008c09985590396084203bc095004604c4285852307fe045c4e78305097e218c1c7803d12f1016e002800900b601dc02a898c80ef263401181330ab20ffc10b897505da27c202dc05b00aa084202dc0230266156402d8211060a03f410b405b80460ffc4e78305097e0e544be4009808200e40048005009a0154011804908da156402d832105d2085a02dc1310a16148c08b81b48013002401c404d84220012021c04d0fdd01060e08004807304140024009800a008c024846d0ab215b4004898d0332265a004c009018a267a004c30500ed001600289030012001447f4009800a202c0028049048a002411e8001006e03ec01c836d075d00e602481410caa04944414009921e00160028963000a209c048807d000a25fc01c8865001205fc024805b0082005403f4041873602cc0ad889b06ca03d40218989023601ec1548223130e074c1988103008216bc04d407f805a25c203ec0050122262c432897f02fe012403e802d00fd01f61cd815b0f6601f429185ad038a11f422a898906ca226a048c00513020014048803912fe21941ca809900221fb44c1803702fe012412280a300aa03640b8812503ea04fc32a4099800a25fc1ca8865130602640bf8049011a028e44d80cd04c102664bf88650fda026400f889b00b6284a04cc369130902460028981007200144bf8091001a1eca048c0db0f65020602980e080e303d44324039800a262a004c0b30011001600280391045012e02980be807300040188005007200ec3d78965001a036a01cc005138200ec3e18001138a02044714005800a035c4144005800200c4002800100720054038801701220d4c024804b01c1024606b899680e300ec038403981ae25ca002c03b01ae01c44c7800501221fba002c04d000a00e4433409580a60122048c36f10ce0ff40fb83671329023e13c82c0810300341ce407f802a00343e2407181ae1ed201cc0110f6a264c4c78017013201c40ba803880f707ac154404381ea04740214073800201fa02cc00700e602cc02c886080e7016403989fb0fd101ce003806d06ca016444b802700e625940288011050605b40f7896a80e723fc02cc00700e602cc024887100b2219a039c07300da054c20a81f5000e0d940048049009608f40e283ff0a46228417d8011027501ce00389fb050605b4036836502a6265c45487f7004e004402884bd0a1608fc4d64059882a07d402c406d800e000405680a880c30b1c040404f87fe27ca00ec0e910cd001e0bb8007003a1054105804e803b001c4b3801d000e012420a81f5133e263402cc23d038a034429181230aae06e404a400782ee001a01fc1bf00c6092a003c007007e105410580a8807f007400380b1082a082c15a4007803a10540fa800712fe258c4c5839511a6015c12780d1038a048c29180950aae084a003c10d0382012420a81f5017a10540fa81a7003a001c4cb8397007e02bc454815901222844008800d02460a640558374807f087c0394035801a03e200ec177003900c64b3803f13190076018801d009200d4069804f84ee260201ac037048a27ec20a81f5034e01ec0b0804f133e259c4c087f1131a08f406880110736071434c85230a3e09c409d84b3034211f409685168063045400ec177003a044401880d3034e1054141814b00920824103803500b201844c5897f005e1fb2030c04f002a01841cc8203020d018600a899702b222a202cc0590146023c12381e5060d00c600e841503ea00c40e3817f13f625fc4b187ed038a08540bd4031803a0434024841503ea00c4030846b13f60e6400a804f0406225c11e81c50a460b8444e406180c2100c1708523072225b2030c0bd12c900c600e810d009201cc2358997006200ac4544031802a056444b401d82ee0074069841504120dca00ec177003a04344fd81a7082a01240fa80bd12c625943f4801102b2) (ReplayFast.packedGroup 6 0x25f409387b1072a006c004802511a202044124009803601a452440058012007401c893905020012004c2bf003a0042002c001000e004401c893b001a002400287df0f42037c1b6800b009203cc077401180720282006c03902be001400680390fc900360028039127e02843d58175009e003400c807c801b00e400884bd0a1608fc4a04005800a002401c80050092009c0128033102e24ec3d5800d002e0272013c00500720ae40504023872a269a00ac01d04ae00041bf8023002a007e02a80a0802b012400a8401121225dc13282ed134100560008049126e057c03f836d0fca223c012801f01de005403b4023803a00240148001007201dc024893b072e02944a18037128e057c49f81b307fe24e44a0836d0902223c011802504ba07240ca82d7013e1a3a011c947102e050409280230cd608dc06181e5004d00a6145885c803b00040034009800221a401c893c800b009400240038542233a000c0290002011407f83650096258c02080290012000401f87ed0022000c4b8801d130e076401a816d036e032201ac0510051000e0008865000200a401f8035037e1fb44bf82ef009201440b68003071e05fc0234003800200f40018987066210b2028c283001100fe0148025001100a60a68028806b07c4000889a805b1fbc0c789908053016400089388007000c19740278006073a012c9fb000700a41928003005a01ec028802d004a000c01f8057005a000c479802d000624ec0128157005a000c0148027009200d43d5405780ae23f2028c3fd005a014202bc08312750146001893e804b01440148325000e24e4001c00300520c9401380d9004a00fc01381fb0052018c20089dd017a23a2028c02d029900fe01f800312d100fe0018401126a00b60148325000d00a601f8407005a00a201fc2b30052000c025802d800202cc4324029800e24f40148039045605e401f81828053009c06c80030175009e0168051004e02dc02b8407004e02dc01480511301015e0398029804e0db401380b700520146001805100ae00b401380af10bd014602b802d00a2016c01388fb06da0ab202dc05100ae00b449d808306da009a02bc05700a2000c01d805b00c2012447f800300be07ca030c05b00060a1202fc00d01ed016e016802700a2015c001803b00d602bc05b8049048a00dc1c6839700b61e8c195890902e619d202dc39700e209a404e80cb0ce9015e0288063004e016c024805f00ae25ca02fc0af000600ec11880630092017c48b82b70f49017e03180af016e0614001803b02a2018c524801b0f21016e016807880a30144016893f07fe01d2028c40700e900b601380b7000d00a616c8220804f08ec14e8007111d009601c80ba8007000c05c80068007000c058885c800702e41148049000602d4200838d02522282001c1bf043209f40df80b1049201c4001838900a9000e01380b900c6267c02f80b10172018c46b80b500b60094001805703f20bb44cd4027816a02e402d80250162000c468897501de25ca00ec08506420ba40d78067068e000400e8049004e0184028804b12fd0076000806d0039009e1cd8086803b019c19082e9005a0f74044808b003a0004013808d1416219a013c029004e24e2046c049073608f449d82db1139022e19080b706be096411783a2804f00a40134089835e00b4000804b10c9021e13980870aa9021601681af10c1009e013830c80cf00b40008067010a022412c81e7000203fc02588748113019c00080b90096262a042c06706ca0112033c0850002019c4a940858002101c4c5407f927623cc49f832505de0aac02e81c902ca1eac01d807f128201ec49b893d05da233402b8253072e15442aa853d030e217413381e9046e01dc085810f053501fe4a08937127a250c49d821d119901f61b6888e80a3086c15c894e803f007c012881680270144009407b927a01e6031893680ef001c479407392a20ffc4ac4071801a1e3a037c2f308b901b6190834705f201b415d402980520f8202dc05b113101b61c282dc80d303044b9406580a20bbc1e4406180020a2202fc40113d1016e031889e807300e402cc00100a900e602a8039052600c401d8401071a1ee400d800d01d500e6149803905ce0294200838d1342269c4d187f300a20e5424082f1031e0c8a01cc0b113f60afc2008405071a20b401c89a4808704ac021882880ab101c14f4031800200c2027c0c71275013602b806880970164002404580da001201fc0010449001e0038004807300cc02a89a71332260c1b688a1007201143dc4039801a00e41434033852600144794023824a28940464005800a00cc011817d0012054c48140338096002401f80330695012e025803f00120004089404b801200fc03c40418002240a01fc0050066002450f80d2806700240028023059e2402011c3af0013001400480ff015a0014004802301fe00044c4402380e60026004882b0012008c00281bf007e00cc020804f011222d445e805f002a03c2020c03f0012008c00a8005131a01041058049033a01ba020c00904ee00fe0048981001200cc0118005133a0a5c0694033840a00260118063000a034c0978023002a00cc004804c8067013402a803f0046018c002805b01a6018c00a804b114e262410481930066038c0a7804080b7005403180d3076a26ca026c03f0046)) (q (ReplayFast.packedGroup 3 0x1004001886a800b2174001c001000e00540058009003e00ec0188003000a1ed401787bc800b006c00280651209001602e8005001a010c12e82c7005a01bc4c8400d805a04d2002c01b0802008c0094003800a002c00f803b024e00c400689650f5e006c4b7800305c50036024801f001600c4002803b024e1014004802b001a003c008802506da1fd2008c82902920134113400f900200943ed400d803e002c01880050076049c0108053062e0384073899680170004004801f127a24ec03f801500761f943d58025001e23341ce8816801300240028936801300144b98005001200544b04009800a007c06a81bf0076) (ReplayFast.packedGroup 0 0x8007000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15874 : (runProg 6 (evenMask 217) (s15874,get4 s15874 0) p15874).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h9 h10 h21 h50 h51 h57 h66 h67 h77 h82 h85 h107 h116 h117 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u43 := (R u107 Z2189 107)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u118 := (R u119 (R u117 (R u113 Z2708 113) 117) 119)
  have u125 := (R u119 (R u117 (R u113 Z2718 113) 117) 119)
  have u101 := (R u119 (R u117 (R u113 Z2719 113) 117) 119)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s15874 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z7056 u21 21) u85 85),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1388,(R u51 (R u49 Z2579 49) 51),Z5071⟩,⟨⟨Z310,(R Z7307 u82 82),Z310,Z310⟩,(R u96 Z1606 96),Z3163,Z5414⟩,⟨⟨Z626,(R (R (R Z7502 u21 21) u82 82) u85 85),Z626,Z626⟩,(R Z1976 u118 118),Z3456,Z5872⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R (R Z7653 u21 21) u85 85),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,(R u48 Z2261 48),Z3763,Z6720⟩⟩,⟨⟨⟨(R u1 Z100 1),Z7105,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u32 Z1430 32),(R u119 Z2822 119),Z5147⟩,⟨⟨Z379,(R (R (R Z7337 u21 21) u85 85) u116 116),Z379,Z379⟩,(R u96 Z1654 96),(R u48 (R u32 Z3274 32) 48),Z5624⟩,⟨⟨(R Z721 u77 77),(R (R Z7539 u82 82) u101 101),(R Z721 u77 77),(R Z721 u77 77)⟩,(R u112 Z2067 112),Z3559,(R (R Z6176 u10 10) u77 77)⟩,⟨⟨(R (R Z1174 u21 21) u55 55),(R (R (R (R Z7673 u21 21) u85 85) u116 116) u118 118),(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,(R (R Z2344 u77 77) u125 125),Z3863,(R Z6793 u82 82)⟩⟩,⟨⟨⟨Z187,(R Z7152 u116 116),Z187,Z187⟩,(R (R Z1515 u77 77) u125 125),(R (R Z2970 u50 50) u57 57),Z5230⟩,⟨⟨Z489,(R (R Z7387 u116 116) u125 125),Z489,Z489⟩,(R (R Z1787 u33 33) u43 43),Z3327,Z5743⟩,⟨⟨(R Z772 u77 77),(R (R (R Z7573 u21 21) u85 85) u118 118),(R Z772 u77 77),(R Z772 u77 77)⟩,Z2164,Z3637,(R (R Z6328 u77 77) u116 116)⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z7711 u101 101) u125 125),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u112 Z2390 112),Z3886,Z6837⟩⟩,⟨⟨⟨Z262,(R (R (R Z7227 u10 10) u21 21) u85 85),Z262,Z262⟩,(R u96 Z1558 96),Z3054,Z5280⟩,⟨⟨(R (R Z538 u9 9) u43 43),(R Z7437 u77 77),(R (R Z538 u9 9) u43 43),(R (R Z538 u9 9) u43 43)⟩,(R (R Z1892 u33 33) u53 53),Z3424,Z5810⟩,⟨⟨Z936,(R (R Z7633 u21 21) u85 85),Z936,Z936⟩,(R u107 Z2229 107),Z3679,(R Z6516 u118 118)⟩,⟨⟨Z1336,(R Z7769 u101 101),Z1336,Z1336⟩,(R u48 Z2471 48),Z4932,(R (R (R Z6947 u21 21) u82 82) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R Z7082 u82 82),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,Z1400,(R u51 Z2633 51),Z5101⟩,⟨⟨Z330,(R (R Z7314 u82 82) u116 116),Z330,Z330⟩,(R u32 Z1631 32),Z3180,Z5463⟩,⟨⟨(R Z641 u9 9),(R (R (R (R Z7506 u21 21) u82 82) u85 85) u116 116),(R Z641 u9 9),(R Z641 u9 9)⟩,(R u119 Z2022 119),Z3493,(R Z6008 u116 116)⟩,⟨⟨(R (R Z1041 u82 82) u116 116),(R (R Z7658 u21 21) u85 85),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,(R u112 (R u107 Z2275 107) 112),Z3827,(R (R Z6736 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z7110 u21 21) u85 85) u101 101),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u96 Z1444 96),(R u119 Z2833 119),Z5173⟩,⟨⟨Z403,(R (R (R Z7342 u21 21) u85 85) u125 125),Z403,Z403⟩,(R u96 Z1658 96),(R u112 (R u96 Z3300 96) 112),Z5671⟩,⟨⟨Z737,(R (R Z7546 u82 82) u116 116),Z737,Z737⟩,(R (R (R (R Z2107 u9 9) u33 33) u43 43) u57 57),Z3564,(R Z6208 u10 10)⟩,⟨⟨(R Z1195 u85 85),(R (R (R Z7679 u21 21) u85 85) u118 118),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u48 Z2351 48),Z3869,(R Z6804 u82 82)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z7162 u116 116) u125 125),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u32 Z1520 32),(R (R Z2993 u114 114) u121 121),Z5253⟩,⟨⟨Z498,(R (R Z7404 u77 77) u82 82),Z498,Z498⟩,Z1819,Z3335,Z5748⟩,⟨⟨Z777,Z7578,Z777,Z777⟩,Z2171,Z3654,(R (R (R Z6356 u21 21) u82 82) u85 85)⟩,⟨⟨Z1283,(R Z7721 u116 116),Z1283,Z1283⟩,(R u48 Z2410 48),Z4767,(R (R Z6862 u101 101) u125 125)⟩⟩,⟨⟨⟨Z277,(R (R (R Z7231 u10 10) u21 21) u85 85),Z277,Z277⟩,(R u32 Z1575 32),Z3078,Z5304⟩,⟨⟨(R u107 Z557 107),(R (R Z7447 u77 77) u116 116),(R u107 Z557 107),(R u107 Z557 107)⟩,Z1924,Z3434,Z5837⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z7637 u21 21) u85 85) u116 116),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,(R u107 Z2233 107),Z3703,(R (R Z6628 u101 101) u125 125)⟩,⟨⟨Z1343,(R (R Z7797 u101 101) u116 116),Z1343,Z1343⟩,(R u112 Z2476 112),Z5053,(R (R Z6971 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z7088 u82 82),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1407,Z2646,Z5127⟩,⟨⟨(R Z349 u67 67),Z7325,(R Z349 u67 67),(R Z349 u67 67)⟩,(R u96 Z1646 96),(R (R Z3208 u118 118) u125 125),Z5502⟩,⟨⟨Z680,(R Z7515 u82 82),Z680,Z680⟩,(R u48 Z2044 48),Z3515,(R Z6104 u10 10)⟩,⟨⟨(R Z1120 u21 21),(R (R (R (R Z7662 u21 21) u85 85) u101 101) u118 118),(R Z1120 u21 21),(R Z1120 u21 21)⟩,Z2305,Z3831,(R Z6754 u10 10)⟩⟩,⟨⟨⟨Z158,(R Z7123 u118 118),Z158,Z158⟩,(R u96 Z1452 96),(R Z2865 u55 55),Z5186⟩,⟨⟨(R u65 Z440 65),Z7360,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1736 u33 33) u50 50),Z3317,Z5704⟩,⟨⟨Z741,(R (R (R Z7556 u82 82) u116 116) u125 125),Z741,Z741⟩,Z2136,Z3615,(R Z6240 u82 82)⟩,⟨⟨(R u32 Z1218 32),(R (R (R Z7686 u21 21) u85 85) u125 125),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2362 48),Z3874,(R (R Z6819 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R (R Z7190 u10 10) u21 21) u77 77) u85 85),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u32 Z1532 32),Z2999,Z5260⟩,⟨⟨(R Z507 u66 66),(R (R (R Z7424 u21 21) u77 77) u85 85),(R Z507 u66 66),(R Z507 u66 66)⟩,Z1844,Z3352,Z5752⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7598,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2182,Z3661,(R (R Z6460 u21 21) u85 85)⟩,⟨⟨(R (R Z1306 u81 81) u121 121),(R Z7746 u101 101),(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,(R u112 (R u107 Z2433 107) 112),Z4854,(R (R Z6889 u21 21) u85 85)⟩⟩,⟨⟨⟨Z288,(R (R (R (R Z7237 u10 10) u21 21) u85 85) u125 125),Z288,Z288⟩,(R u32 Z1580 32),(R Z3104 u116 116),Z5312⟩,⟨⟨Z590,(R (R Z7460 u77 77) u125 125),Z590,Z590⟩,Z1934,Z3445,Z5864⟩,⟨⟨Z993,(R (R Z7643 u21 21) u85 85),Z993,Z993⟩,(R u107 Z2238 107),Z3710,(R Z6664 u116 116)⟩,⟨⟨Z1356,(R (R Z7818 u116 116) u118 118),Z1356,Z1356⟩,(R u112 Z2480 112),Z5059,(R (R Z6975 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z7097,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u32 Z1419 32),Z2750,Z5143⟩,⟨⟨Z354,(R (R Z7333 u21 21) u85 85),Z354,Z354⟩,(R u96 Z1650 96),(R Z3235 u55 55),Z5537⟩,⟨⟨(R Z697 u10 10),(R Z7529 u82 82),(R Z697 u10 10),(R Z697 u10 10)⟩,(R u48 Z2050 48),Z3551,(R Z6152 u118 118)⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z7667 u21 21) u85 85) u116 116),(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,Z2314,Z3859,Z6770⟩⟩,⟨⟨⟨Z164,(R Z7145 u101 101),Z164,Z164⟩,Z1476,Z2958,Z5203⟩,⟨⟨(R u65 Z452 65),(R Z7375 u101 101),(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R (R Z1761 u66 66) u97 97) u114 114),Z3323,Z5720⟩,⟨⟨Z747,(R (R Z7569 u21 21) u85 85),Z747,Z747⟩,Z2153,Z3619,(R Z6276 u118 118)⟩,⟨⟨(R u96 Z1232 96),Z7695,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2378 112),Z3880,(R (R (R Z6823 u21 21) u85 85) u116 116)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z7208 u10 10) u82 82),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u96 Z1546 96),Z3032,Z5265⟩,⟨⟨Z512,(R (R (R (R Z7428 u21 21) u77 77) u85 85) u116 116),Z512,Z512⟩,Z1851,Z3394,Z5785⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7612 u116 116),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u107 Z2223 107),Z3670,(R (R (R Z6476 u21 21) u85 85) u118 118)⟩,⟨⟨Z1316,(R Z7753 u125 125),Z1316,Z1316⟩,(R u48 Z2461 48),Z4904,(R (R Z6916 u10 10) u125 125)⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R Z7281 u10 10) u116 116),(R Z299 u66 66),(R Z299 u66 66)⟩,(R u96 Z1602 96),Z3121,Z5372⟩,⟨⟨Z616,(R Z7494 u82 82),Z616,Z616⟩,Z1963,Z3451,Z5868⟩,⟨⟨Z1010,(R (R Z7649 u21 21) u85 85),Z1010,Z1010⟩,(R u48 Z2254 48),Z3759,(R Z6684 u118 118)⟩,⟨⟨Z1372,(R (R Z7842 u116 116) u125 125),Z1372,Z1372⟩,(R u112 Z2485 112),Z5065,(R Z6986 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z7061,(R u1 Z4 1),(R u1 Z4 1)⟩,Z1390,(R u51 (R u49 Z2589 49) 51),Z5072⟩,⟨⟨Z318,(R (R (R Z7308 u21 21) u82 82) u85 85),Z318,Z318⟩,(R u32 Z1627 32),Z3164,Z5417⟩,⟨⟨Z627,(R (R (R Z7503 u21 21) u82 82) u85 85),Z627,Z627⟩,Z1977,Z3460,Z5883⟩,⟨⟨(R (R Z1038 u82 82) u116 116),(R (R (R Z7654 u21 21) u85 85) u116 116),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,(R u112 (R u107 Z2269 107) 112),Z3764,(R Z6730 u125 125)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z7107 u21 21) u85 85),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u32 Z1431 32),(R u119 (R u117 Z2827 117) 119),Z5156⟩,⟨⟨Z380,(R (R (R Z7338 u21 21) u85 85) u118 118),Z380,Z380⟩,(R u96 Z1655 96),(R u48 (R u32 Z3280 32) 48),Z5649⟩,⟨⟨Z724,(R (R (R Z7540 u82 82) u101 101) u116 116),Z724,Z724⟩,(R u112 Z2073 112),Z3560,(R (R Z6180 u10 10) u82 82)⟩,⟨⟨(R u119 Z1181 119),(R (R (R Z7675 u21 21) u85 85) u116 116),(R u119 Z1181 119),(R u119 Z1181 119)⟩,(R (R (R Z2345 u77 77) u101 101) u125 125),Z3864,(R (R (R Z6794 u21 21) u82 82) u85 85)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z7156,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R (R (R Z1516 u77 77) u85 85) u125 125),Z2984,Z5236⟩,⟨⟨Z491,(R Z7397 u125 125),Z491,Z491⟩,(R u107 Z1796 107),Z3328,Z5744⟩,⟨⟨(R Z773 u77 77),(R (R Z7575 u21 21) u85 85),(R Z773 u77 77),(R Z773 u77 77)⟩,Z2167,Z3639,(R (R Z6332 u77 77) u118 118)⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z7712 u116 116),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u48 Z2403 48),Z4751,(R Z6838 u125 125)⟩⟩,⟨⟨⟨Z267,(R (R (R Z7228 u10 10) u21 21) u85 85),Z267,Z267⟩,(R u96 Z1561 96),Z3055,Z5287⟩,⟨⟨(R u107 Z542 107),(R (R Z7443 u77 77) u125 125),(R u107 Z542 107),(R u107 Z542 107)⟩,(R (R Z1894 u33 33) u53 53),Z3425,Z5813⟩,⟨⟨(R u51 Z956 51),(R (R Z7634 u21 21) u85 85),(R u51 Z956 51),(R u51 Z956 51)⟩,(R u107 Z2230 107),Z3697,(R Z6552 u118 118)⟩,⟨⟨Z1337,(R Z7774 u101 101),Z1337,Z1337⟩,(R u112 Z2472 112),Z5001,(R Z6952 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z7083 u21 21) u82 82) u85 85),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1401,(R u51 Z2634 51),Z5104⟩,⟨⟨Z334,(R Z7318 u82 82),Z334,Z334⟩,(R u32 Z1642 32),Z3181,Z5480⟩,⟨⟨(R Z643 u9 9),(R (R (R (R Z7507 u21 21) u82 82) u85 85) u118 118),(R Z643 u9 9),(R Z643 u9 9)⟩,(R Z2025 u101 101),Z3495,(R (R Z6056 u21 21) u85 85)⟩,⟨⟨Z1095,(R (R (R Z7659 u21 21) u85 85) u125 125),Z1095,Z1095⟩,(R u112 Z2281 112),Z3828,Z6738⟩⟩,⟨⟨⟨Z141,(R (R Z7111 u21 21) u85 85),Z141,Z141⟩,(R u96 Z1445 96),(R u119 (R Z2838 u115 115) 119),Z5183⟩,⟨⟨Z404,Z7343,Z404,Z404⟩,Z1712,(R u112 (R u96 Z3306 96) 112),Z5679⟩,⟨⟨Z738,(R Z7550 u82 82),Z738,Z738⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3569,(R (R Z6212 u10 10) u116 116)⟩,⟨⟨(R u32 Z1212 32),(R (R (R Z7680 u21 21) u85 85) u118 118),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u48 Z2352 48),Z3870,(R (R Z6806 u21 21) u85 85)⟩⟩,⟨⟨⟨Z194,(R (R Z7174 u10 10) u82 82),Z194,Z194⟩,(R u32 Z1522 32),(R (R Z2994 u114 114) u121 121),Z5257⟩,⟨⟨Z501,(R (R (R Z7410 u77 77) u82 82) u125 125),Z501,Z501⟩,Z1822,Z3337,Z5749⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7581,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2172,Z3656,(R (R Z6380 u82 82) u116 116)⟩,⟨⟨(R (R Z1302 u81 81) u121 121),(R Z7725 u118 118),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,(R u48 Z2411 48),Z4773,(R (R Z6873 u116 116) u125 125)⟩⟩,⟨⟨⟨Z281,(R (R (R (R Z7232 u10 10) u21 21) u85 85) u116 116),Z281,Z281⟩,(R u32 Z1576 32),(R Z3099 u116 116),Z5305⟩,⟨⟨(R Z559 u67 67),(R (R Z7452 u77 77) u125 125),(R Z559 u67 67),(R Z559 u67 67)⟩,Z1929,Z3436,Z5849⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z7638 u21 21) u85 85) u118 118),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,(R u107 Z2234 107),Z3704,(R Z6636 u118 118)⟩,⟨⟨Z1352,(R (R Z7806 u101 101) u116 116),Z1352,Z1352⟩,(R u112 Z2477 112),Z5056,(R (R Z6972 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z7089 u82 82) u116 116),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1408,Z2648,Z5137⟩,⟨⟨(R Z351 u67 67),(R Z7327 u118 118),(R Z351 u67 67),(R Z351 u67 67)⟩,(R u96 Z1647 96),(R Z3210 u118 118),Z5505⟩,⟨⟨(R Z692 u10 10),(R (R Z7516 u82 82) u116 116),(R Z692 u10 10),(R Z692 u10 10)⟩,(R u48 Z2045 48),Z3534,Z6132⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z7664 u21 21) u85 85) u101 101),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,Z2311,Z3832,(R (R Z6756 u10 10) u101 101)⟩⟩,⟨⟨⟨Z159,Z7130,Z159,Z159⟩,(R u96 Z1456 96),Z2866,Z5189⟩,⟨⟨(R u65 Z441 65),(R Z7362 u101 101),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1737 u33 33) u50 50),Z3318,Z5706⟩,⟨⟨Z742,(R (R Z7566 u82 82) u125 125),Z742,Z742⟩,Z2138,Z3616,(R (R Z6248 u21 21) u85 85)⟩,⟨⟨(R u32 Z1219 32),(R (R (R Z7687 u21 21) u85 85) u125 125),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2363 48),Z3875,(R (R Z6820 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R (R (R Z7203 u10 10) u21 21) u82 82) u85 85),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u32 Z1533 32),(R u51 Z3004 51),Z5261⟩,⟨⟨(R Z509 u66 66),(R (R (R Z7425 u21 21) u77 77) u85 85),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1845,Z3385,Z5760⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7604 u125 125),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2183,Z3665,(R (R (R Z6464 u21 21) u85 85) u101 101)⟩,⟨⟨Z1307,(R (R Z7747 u101 101) u125 125),Z1307,Z1307⟩,(R u112 (R u107 Z2434 107) 112),Z4875,(R Z6901 u10 10)⟩⟩,⟨⟨⟨Z289,(R Z7238 u10 10),Z289,Z289⟩,(R u32 Z1582 32),Z3108,Z5362⟩,⟨⟨(R Z591 u10 10),(R (R (R Z7489 u21 21) u82 82) u85 85),(R Z591 u10 10),(R Z591 u10 10)⟩,Z1943,Z3446,Z5865⟩,⟨⟨Z999,(R (R (R Z7644 u21 21) u85 85) u101 101),Z999,Z999⟩,(R u107 Z2239 107),Z3715,(R Z6668 u116 116)⟩,⟨⟨(R Z1359 u82 82),(R Z7821 u116 116),(R Z1359 u82 82),(R Z1359 u82 82)⟩,(R u112 Z2482 112),Z5060,(R (R (R Z6976 u21 21) u85 85) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z7099 u101 101),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u32 Z1420 32),Z2754,Z5144⟩,⟨⟨Z375,(R (R Z7334 u21 21) u85 85),Z375,Z375⟩,(R u96 Z1651 96),(R Z3236 u55 55),Z5583⟩,⟨⟨Z714,(R Z7532 u82 82),Z714,Z714⟩,(R u112 Z2058 112),Z3553,Z6160⟩,⟨⟨(R (R Z1147 u82 82) u118 118),(R (R (R Z7668 u21 21) u85 85) u118 118),(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,Z2315,Z3860,(R Z6773 u116 116)⟩⟩,⟨⟨⟨Z184,(R (R Z7146 u101 101) u116 116),Z184,Z184⟩,Z1482,Z2959,Z5211⟩,⟨⟨(R Z455 u77 77),(R Z7377 u116 116),(R Z455 u77 77),(R Z455 u77 77)⟩,(R (R (R Z1762 u66 66) u97 97) u114 114),Z3324,Z5723⟩,⟨⟨Z748,(R (R (R Z7570 u21 21) u85 85) u101 101),Z748,Z748⟩,(R Z2158 u10 10),Z3620,Z6284⟩,⟨⟨(R u96 Z1244 96),(R Z7705 u101 101),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 Z2385 112),Z3881,(R (R Z6827 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R (R Z244 u77 77) u85 85) u101 101),(R (R Z7213 u10 10) u82 82),(R (R (R Z244 u77 77) u85 85) u101 101),(R (R (R Z244 u77 77) u85 85) u101 101)⟩,(R u96 Z1549 96),(R u107 Z3035 107),Z5266⟩,⟨⟨Z518,(R (R (R (R Z7429 u21 21) u77 77) u85 85) u118 118),Z518,Z518⟩,(R Z1865 u116 116),Z3395,Z5788⟩,⟨⟨Z894,Z7616,Z894,Z894⟩,(R u107 Z2224 107),Z3671,(R (R Z6488 u21 21) u85 85)⟩,⟨⟨Z1325,(R Z7757 u116 116),Z1325,Z1325⟩,(R u48 Z2462 48),Z4910,(R (R Z6920 u21 21) u85 85)⟩⟩,⟨⟨⟨Z300,(R (R (R Z7295 u21 21) u77 77) u85 85),Z300,Z300⟩,(R u96 Z1603 96),(R (R Z3130 u53 53) u57 57),Z5389⟩,⟨⟨Z617,(R (R Z7495 u82 82) u116 116),Z617,Z617⟩,Z1968,Z3452,Z5869⟩,⟨⟨Z1013,(R (R Z7650 u21 21) u85 85),Z1013,Z1013⟩,(R u48 Z2255 48),Z3760,(R (R Z6686 u118 118) u125 125)⟩,⟨Z1374,(R u112 Z2487 112),Z5068,(R Z7016 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R Z7070 u21 21) u77 77) u85 85),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,Z1394,(R u51 (R u49 Z2590 49) 51),Z5077⟩,⟨⟨Z322,(R Z7309 u82 82),Z322,Z322⟩,(R u32 Z1628 32),Z3165,Z5453⟩,⟨⟨Z628,(R (R (R (R Z7504 u21 21) u82 82) u85 85) u101 101),Z628,Z628⟩,Z1990,Z3465,(R Z5930 u116 116)⟩,⟨⟨(R (R Z1039 u82 82) u116 116),(R (R (R Z7655 u21 21) u85 85) u118 118),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,(R u112 (R u107 Z2273 107) 112),Z3810,(R Z6731 u10 10)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z7108 u21 21) u85 85),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1432 32),(R u119 (R u117 Z2828 117) 119),Z5160⟩,⟨⟨Z391,(R (R Z7340 u21 21) u85 85),Z391,Z391⟩,(R u96 Z1656 96),(R u48 (R u32 Z3283 32) 48),Z5652⟩,⟨⟨Z735,(R (R Z7544 u82 82) u101 101),Z735,Z735⟩,Z2083,Z3561,(R Z6192 u10 10)⟩,⟨⟨(R u119 Z1192 119),(R (R (R Z7676 u21 21) u85 85) u116 116),(R u119 Z1192 119),(R u119 Z1192 119)⟩,(R (R (R Z2346 u77 77) u101 101) u125 125),Z3866,(R Z6796 u82 82)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z7157 u125 125),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R (R (R Z1517 u77 77) u85 85) u125 125),Z2985,Z5242⟩,⟨⟨Z492,(R (R (R (R Z7399 u21 21) u77 77) u82 82) u85 85),Z492,Z492⟩,(R (R (R Z1814 u67 67) u97 97) u115 115),Z3331,Z5745⟩,⟨⟨(R Z774 u77 77),(R (R Z7576 u21 21) u85 85),(R Z774 u77 77),(R Z774 u77 77)⟩,Z2169,Z3641,(R Z6340 u77 77)⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z7717 u125 125),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u48 Z2404 48),Z4757,Z6839⟩⟩,⟨⟨⟨Z275,(R (R (R Z7229 u10 10) u21 21) u85 85),Z275,Z275⟩,(R u32 Z1573 32),Z3075,Z5293⟩,⟨⟨(R u107 Z548 107),(R (R Z7445 u77 77) u101 101),(R u107 Z548 107),(R u107 Z548 107)⟩,(R (R Z1896 u33 33) u53 53),Z3427,Z5815⟩,⟨⟨Z967,(R (R (R Z7635 u21 21) u85 85) u101 101),Z967,Z967⟩,(R u107 Z2231 107),Z3699,(R Z6600 u125 125)⟩,⟨⟨Z1339,(R (R Z7775 u101 101) u125 125),Z1339,Z1339⟩,(R u112 Z2473 112),Z5007,(R (R Z6959 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z7084 u82 82),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1403,(R u51 Z2636 51),Z5116⟩,⟨⟨Z336,(R (R Z7319 u82 82) u125 125),Z336,Z336⟩,(R u96 Z1643 96),Z3184,Z5493⟩,⟨⟨(R Z644 u9 9),(R (R (R Z7510 u21 21) u82 82) u85 85),(R Z644 u9 9),(R Z644 u9 9)⟩,(R u48 Z2038 48),Z3496,(R Z6080 u116 116)⟩,⟨⟨Z1108,(R (R (R Z7660 u21 21) u85 85) u101 101),Z1108,Z1108⟩,(R u112 Z2285 112),Z3829,(R (R Z6750 u10 10) u82 82)⟩⟩,⟨⟨⟨Z146,(R (R (R Z7112 u21 21) u85 85) u116 116),Z146,Z146⟩,(R u96 Z1450 96),(R Z2861 u55 55),Z5184⟩,⟨⟨Z405,(R Z7348 u118 118),Z405,Z405⟩,Z1723,(R u112 (R u96 Z3309 96) 112),Z5686⟩,⟨⟨Z739,(R (R Z7551 u82 82) u125 125),Z739,Z739⟩,(R (R (R (R Z2109 u9 9) u33 33) u43 43) u57 57),Z3578,(R Z6224 u10 10)⟩,⟨⟨(R u32 Z1215 32),(R (R (R (R Z7681 u21 21) u85 85) u118 118) u125 125),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2360 48),Z3871,Z6808⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z7176 u10 10) u21 21) u85 85),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u32 Z1523 32),(R (R Z2997 u114 114) u121 121),Z5258⟩,⟨⟨Z504,(R (R (R Z7411 u21 21) u77 77) u85 85),Z504,Z504⟩,Z1834,Z3339,Z5750⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7590,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2177,Z3658,(R Z6428 u116 116)⟩,⟨⟨(R (R Z1304 u81 81) u121 121),(R Z7741 u101 101),(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,(R u112 (R u107 Z2428 107) 112),Z4779,(R Z6883 u125 125)⟩⟩,⟨⟨⟨Z282,(R (R (R (R Z7233 u10 10) u21 21) u85 85) u118 118),Z282,Z282⟩,(R u32 Z1578 32),Z3101,Z5306⟩,⟨⟨Z565,(R (R Z7453 u77 77) u101 101),Z565,Z565⟩,Z1930,Z3437,Z5852⟩,⟨⟨Z989,(R (R Z7641 u21 21) u85 85),Z989,Z989⟩,(R u107 Z2235 107),Z3706,(R Z6652 u125 125)⟩,⟨⟨(R Z1354 u82 82),(R (R (R Z7807 u101 101) u116 116) u125 125),(R Z1354 u82 82),(R Z1354 u82 82)⟩,(R u112 Z2478 112),Z5057,(R (R Z6973 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z7093 u82 82),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1409,Z2748,Z5140⟩,⟨⟨(R Z352 u67 67),(R Z7331 u125 125),(R Z352 u67 67),(R Z352 u67 67)⟩,(R u96 Z1648 96),(R Z3233 u55 55),Z5507⟩,⟨⟨(R Z693 u10 10),(R Z7520 u82 82),(R Z693 u10 10),(R Z693 u10 10)⟩,(R u48 Z2047 48),Z3536,Z6144⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z7665 u21 21) u85 85) u101 101),(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,Z2312,Z3842,Z6766⟩⟩,⟨⟨⟨Z160,(R Z7131 u116 116),Z160,Z160⟩,(R u96 Z1457 96),(R (R Z2892 u116 116) u118 118),Z5191⟩,⟨⟨(R u65 Z446 65),(R Z7370 u101 101),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1749,Z3319,Z5707⟩,⟨⟨Z743,(R (R Z7567 u21 21) u85 85),Z743,Z743⟩,Z2141,Z3617,Z6256⟩,⟨⟨(R u32 Z1221 32),Z7690,(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2364 48),Z3878,(R (R (R Z6821 u21 21) u85 85) u101 101)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z7205 u10 10) u82 82),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u32 Z1534 32),(R u51 Z3017 51),Z5263⟩,⟨⟨(R Z510 u66 66),(R (R (R (R Z7426 u21 21) u77 77) u85 85) u101 101),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1846,Z3392,Z5781⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z7606 u101 101) u116 116),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2188,Z3666,(R (R Z6468 u21 21) u85 85)⟩,⟨⟨Z1309,(R Z7748 u116 116),Z1309,Z1309⟩,(R u112 Z2436 112),Z4900,(R (R (R Z6905 u10 10) u21 21) u85 85)⟩⟩,⟨⟨⟨Z293,(R (R Z7264 u10 10) u125 125),Z293,Z293⟩,(R u96 Z1599 96),Z3109,Z5368⟩,⟨⟨Z593,(R Z7491 u82 82),Z593,Z593⟩,Z1948,Z3447,Z5866⟩,⟨⟨Z1005,(R (R Z7645 u21 21) u85 85),Z1005,Z1005⟩,(R u107 Z2240 107),Z3756,(R (R Z6672 u116 116) u125 125)⟩,⟨⟨Z1360,(R (R Z7835 u116 116) u118 118),Z1360,Z1360⟩,(R u112 Z2483 112),Z5061,(R (R Z6980 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z7100,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u32 Z1425 32),(R (R Z2759 u50 50) u53 53),Z5145⟩,⟨⟨Z377,(R (R (R Z7335 u21 21) u85 85) u101 101),Z377,Z377⟩,(R u96 Z1652 96),(R Z3260 u125 125),Z5597⟩,⟨⟨Z715,(R (R Z7533 u82 82) u116 116),Z715,Z715⟩,(R u112 Z2061 112),Z3555,Z6164⟩,⟨⟨Z1148,(R (R Z7671 u21 21) u85 85),Z1148,Z1148⟩,(R (R Z2342 u101 101) u125 125),Z3861,Z6777⟩⟩,⟨⟨⟨Z185,(R Z7150 u101 101),Z185,Z185⟩,Z1485,Z2962,Z5217⟩,⟨⟨Z486,(R Z7382 u125 125),Z486,Z486⟩,(R (R (R Z1763 u66 66) u97 97) u114 114),Z3325,Z5724⟩,⟨⟨Z749,(R (R Z7571 u21 21) u85 85),Z749,Z749⟩,(R Z2159 u10 10),Z3632,(R (R (R Z6302 u21 21) u77 77) u85 85)⟩,⟨⟨(R u96 Z1245 96),(R (R Z7706 u101 101) u116 116),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 Z2388 112),Z3882,(R (R (R Z6828 u21 21) u85 85) u125 125)⟩⟩,⟨⟨⟨Z247,(R (R (R Z7215 u10 10) u21 21) u85 85),Z247,Z247⟩,(R u96 Z1556 96),(R u107 Z3044 107),Z5267⟩,⟨⟨Z529,(R (R (R Z7432 u21 21) u77 77) u85 85),Z529,Z529⟩,(R Z1869 u116 116),Z3397,Z5801⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R (R Z7622 u116 116) u125 125),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,(R u107 Z2226 107),Z3672,(R (R (R Z6492 u21 21) u85 85) u125 125)⟩,⟨⟨(R Z1330 u10 10),(R (R Z7758 u116 116) u125 125),(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u48 Z2465 48),Z4916,(R (R (R Z6934 u21 21) u77 77) u85 85)⟩⟩,⟨⟨⟨Z308,(R Z7296 u77 77),Z308,Z308⟩,(R u96 Z1604 96),(R (R Z3131 u53 53) u57 57),Z5410⟩,⟨⟨Z621,(R Z7499 u82 82),Z621,Z621⟩,(R (R Z1971 u101 101) u118 118),Z3454,Z5870⟩,⟨⟨Z1021,(R (R (R Z7651 u21 21) u85 85) u125 125),Z1021,Z1021⟩,(R u48 Z2259 48),Z3761,(R Z6712 u125 125)⟩,⟨Z1376,(R u51 (R u49 Z2577 49) 51),Z5069,(R (R Z7039 u10 10) u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z7075 u77 77),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1397,(R u51 (R u49 Z2591 49) 51),Z5087⟩,⟨⟨Z326,(R Z7313 u82 82),Z326,Z326⟩,(R u32 Z1629 32),Z3166,Z5459⟩,⟨⟨Z634,(R (R (R Z7505 u21 21) u82 82) u85 85),Z634,Z634⟩,(R u119 Z2009 119),Z3488,(R Z5934 u118 118)⟩,⟨⟨(R Z1040 u116 116),(R (R Z7657 u21 21) u85 85),(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u112 (R u107 Z2274 107) 112),Z3823,(R Z6734 u82 82)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z7109 u21 21) u85 85),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u96 Z1440 96),(R u119 (R u117 Z2829 117) 119),Z5164⟩,⟨⟨Z392,(R (R Z7341 u21 21) u85 85),Z392,Z392⟩,(R u96 Z1657 96),(R u48 (R u32 Z3284 32) 48),Z5658⟩,⟨⟨Z736,(R (R (R Z7545 u82 82) u101 101) u125 125),Z736,Z736⟩,(R (R (R Z2105 u9 9) u33 33) u43 43),Z3563,(R Z6196 u10 10)⟩,⟨⟨(R u119 Z1193 119),(R (R (R (R Z7677 u21 21) u85 85) u116 116) u125 125),(R u119 Z1193 119),(R u119 Z1193 119)⟩,(R (R (R Z2347 u77 77) u101 101) u125 125),Z3868,(R Z6799 u82 82)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z7161 u116 116),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R (R (R Z1518 u77 77) u85 85) u125 125),Z2988,Z5247⟩,⟨⟨Z497,(R (R (R Z7403 u77 77) u82 82) u101 101),Z497,Z497⟩,Z1818,Z3333,Z5746⟩,⟨⟨Z775,(R (R (R Z7577 u21 21) u85 85) u125 125),Z775,Z775⟩,Z2170,Z3651,(R (R Z6348 u77 77) u125 125)⟩,⟨⟨Z1281,(R (R Z7718 u116 116) u118 118),Z1281,Z1281⟩,(R u48 Z2405 48),Z4763,(R Z6861 u101 101)⟩⟩,⟨⟨⟨Z276,(R (R (R (R Z7230 u10 10) u21 21) u85 85) u101 101),Z276,Z276⟩,(R u32 Z1574 32),Z3077,Z5303⟩,⟨⟨(R u107 Z551 107),(R Z7446 u77 77),(R u107 Z551 107),(R u107 Z551 107)⟩,(R (R Z1897 u33 33) u53 53),Z3433,Z5816⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z7636 u21 21) u85 85),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,(R u107 Z2232 107),Z3701,(R (R Z6608 u101 101) u116 116)⟩,⟨⟨Z1340,(R Z7781 u125 125),Z1340,Z1340⟩,(R u112 Z2475 112),Z5028,Z6960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z7085 u82 82),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1406,Z2645,Z5122⟩,⟨⟨(R Z347 u67 67),(R (R Z7320 u21 21) u85 85),(R Z347 u67 67),(R Z347 u67 67)⟩,(R u96 Z1645 96),(R (R Z3206 u118 118) u125 125),Z5501⟩,⟨⟨Z671,(R (R (R (R Z7511 u21 21) u82 82) u85 85) u125 125),Z671,Z671⟩,(R u48 Z2039 48),Z3509,(R Z6084 u118 118)⟩,⟨⟨Z1114,(R (R (R (R Z7661 u21 21) u85 85) u101 101) u116 116),Z1114,Z1114⟩,Z2295,Z3830,(R (R (R Z6752 u10 10) u21 21) u85 85)⟩⟩,⟨⟨⟨Z152,(R (R Z7116 u21 21) u85 85),Z152,Z152⟩,(R u96 Z1451 96),(R Z2864 u55 55),Z5185⟩,⟨⟨(R u65 Z434 65),Z7355,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1735 u33 33) u50 50),(R u112 (R u96 Z3310 96) 112),Z5692⟩,⟨⟨Z740,(R (R Z7555 u82 82) u116 116),Z740,Z740⟩,(R (R Z2134 u97 97) u121 121),Z3613,(R Z6228 u10 10)⟩,⟨⟨(R u32 Z1216 32),(R (R Z7685 u21 21) u85 85),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u48 Z2361 48),Z3872,(R (R Z6818 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z7178 u10 10),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u32 Z1531 32),(R Z2998 u114 114),Z5259⟩,⟨⟨(R Z506 u66 66),(R (R (R Z7423 u21 21) u77 77) u85 85),(R Z506 u66 66),(R Z506 u66 66)⟩,Z1843,Z3341,Z5751⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7597 u101 101),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2180,Z3660,(R (R Z6452 u21 21) u85 85)⟩,⟨⟨(R (R Z1305 u81 81) u121 121),(R (R Z7742 u101 101) u116 116),(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,(R u112 (R u107 Z2432 107) 112),Z4848,(R Z6887 u82 82)⟩⟩,⟨⟨⟨Z283,(R (R (R Z7236 u10 10) u21 21) u85 85),Z283,Z283⟩,(R u32 Z1579 32),(R Z3103 u116 116),Z5309⟩,⟨⟨(R Z588 u10 10),(R Z7454 u77 77),(R Z588 u10 10),(R Z588 u10 10)⟩,Z1931,Z3439,Z5863⟩,⟨⟨Z992,(R (R (R Z7642 u21 21) u85 85) u125 125),Z992,Z992⟩,(R u107 Z2237 107),Z3708,(R (R Z6656 u116 116) u118 118)⟩,⟨⟨(R Z1355 u82 82),(R (R Z7817 u101 101) u125 125),(R Z1355 u82 82),(R Z1355 u82 82)⟩,(R u112 Z2479 112),Z5058,(R (R (R Z6974 u21 21) u85 85) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z7095 u21 21) u85 85),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1411,Z2749,Z5141⟩,⟨⟨Z353,(R (R Z7332 u21 21) u85 85),Z353,Z353⟩,(R u96 Z1649 96),Z3234,Z5508⟩,⟨⟨Z695,(R (R Z7523 u82 82) u101 101),Z695,Z695⟩,(R u48 Z2048 48),Z3542,(R Z6148 u116 116)⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R (R (R (R Z7666 u21 21) u85 85) u101 101) u125 125),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,Z2313,Z3854,(R (R Z6767 u21 21) u85 85)⟩⟩,⟨⟨⟨Z161,Z7135,Z161,Z161⟩,Z1466,Z2946,Z5192⟩,⟨⟨(R u65 Z447 65),(R (R Z7371 u101 101) u116 116),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1760 u66 66) u97 97),Z3321,Z5712⟩,⟨⟨Z744,(R (R Z7568 u21 21) u85 85),Z744,Z744⟩,Z2144,Z3618,(R Z6272 u116 116)⟩,⟨⟨Z1224,(R Z7691 u116 116),Z1224,Z1224⟩,(R u112 Z2376 112),Z3879,(R (R Z6822 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R (R Z7207 u10 10) u82 82) u101 101),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u32 Z1535 32),(R u107 Z3031 107),Z5264⟩,⟨⟨(R Z511 u66 66),(R (R (R Z7427 u21 21) u77 77) u85 85),(R Z511 u66 66),(R Z511 u66 66)⟩,Z1848,Z3393,Z5782⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7610 u101 101),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u107 Z2217 107),Z3668,(R (R (R Z6472 u21 21) u85 85) u116 116)⟩,⟨⟨Z1312,Z7752,Z1312,Z1312⟩,(R u48 Z2457 48),Z4903,(R Z6906 u10 10)⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z7272 u10 10) u116 116),(R Z294 u66 66),(R Z294 u66 66)⟩,(R u96 Z1600 96),Z3115,Z5371⟩,⟨⟨Z614,(R (R Z7493 u82 82) u101 101),Z614,Z614⟩,Z1950,Z3449,Z5867⟩,⟨⟨Z1008,(R (R (R Z7646 u21 21) u85 85) u116 116),Z1008,Z1008⟩,(R u107 Z2241 107),Z3758,(R Z6680 u118 118)⟩,⟨⟨Z1363,(R Z7840 u116 116),Z1363,Z1363⟩,(R u112 Z2484 112),Z5062,(R (R (R Z6981 u21 21) u85 85) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z7101 u116 116),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u32 Z1426 32),(R u119 Z2821 119),Z5146⟩,⟨⟨Z378,(R (R Z7336 u21 21) u85 85),Z378,Z378⟩,(R u96 Z1653 96),Z3264,Z5603⟩,⟨⟨(R Z720 u77 77),(R Z7537 u82 82),(R Z720 u77 77),(R Z720 u77 77)⟩,(R u112 Z2065 112),Z3557,(R Z6168 u125 125)⟩,⟨⟨(R Z1173 u55 55),(R (R (R Z7672 u21 21) u85 85) u125 125),(R Z1173 u55 55),(R Z1173 u55 55)⟩,(R (R Z2343 u77 77) u101 101),Z3862,(R (R (R Z6781 u21 21) u77 77) u85 85)⟩⟩,⟨⟨⟨Z186,(R (R Z7151 u101 101) u125 125),Z186,Z186⟩,(R (R Z1513 u77 77) u85 85),Z2965,Z5221⟩,⟨⟨Z488,(R Z7386 u116 116),Z488,Z488⟩,Z1765,Z3326,Z5733⟩,⟨⟨(R Z771 u77 77),(R (R (R Z7572 u21 21) u85 85) u116 116),(R Z771 u77 77),(R Z771 u77 77)⟩,(R Z2162 u10 10),Z3635,(R (R (R Z6304 u21 21) u77 77) u85 85)⟩,⟨⟨Z1254,(R Z7710 u101 101),Z1254,Z1254⟩,(R u112 Z2389 112),Z3885,(R Z6833 u116 116)⟩⟩,⟨⟨⟨Z261,(R Z7216 u10 10),Z261,Z261⟩,(R u96 Z1557 96),(R (R Z3047 u115 115) u121 121),Z5272⟩,⟨⟨(R (R Z534 u9 9) u43 43),(R (R (R (R Z7433 u21 21) u77 77) u85 85) u125 125),(R (R Z534 u9 9) u43 43),(R (R Z534 u9 9) u43 43)⟩,(R Z1870 u116 116),Z3399,Z5809⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z7632 u125 125),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,(R u107 Z2228 107),Z3677,(R Z6512 u116 116)⟩,⟨⟨(R Z1333 u10 10),(R Z7768 u125 125),(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u48 Z2466 48),Z4926,(R Z6946 u82 82)⟩⟩,⟨⟨⟨Z309,(R Z7300 u77 77),Z309,Z309⟩,(R u96 Z1605 96),Z3158,Z5411⟩,⟨⟨Z622,(R (R (R Z7501 u21 21) u82 82) u85 85),Z622,Z622⟩,(R (R Z1974 u101 101) u118 118),Z3455,Z5871⟩,⟨⟨Z1023,(R (R (R Z7652 u21 21) u85 85) u101 101),Z1023,Z1023⟩,(R u48 Z2260 48),Z3762,Z6713⟩,⟨Z1385,(R u51 (R u49 Z2578 49) 51),Z5070,(R (R (R Z7041 u10 10) u21 21) u85 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15874 ok15874)
