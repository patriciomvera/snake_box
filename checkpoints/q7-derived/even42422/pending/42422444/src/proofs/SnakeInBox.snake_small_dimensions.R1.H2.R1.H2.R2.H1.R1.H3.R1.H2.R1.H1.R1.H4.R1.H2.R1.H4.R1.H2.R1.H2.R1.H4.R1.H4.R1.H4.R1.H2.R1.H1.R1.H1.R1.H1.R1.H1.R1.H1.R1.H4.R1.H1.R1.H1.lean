import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s28948 : Store4 := (node (node (node (node (node (node (lf 141841429446666) (lf 3293509) (lf 141841429446666) (lf 141841429446666)) (node (lf 7583703057) (lf 6862999529118679597084) (lf 7583703057) (lf 7583703057)) (node (lf 8117504253868195217548) (lf 1157559256599134258) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943819) (lf 15570862148) (lf 16040943819) (lf 16040943819))) (node (node (lf 927837191354318991) (lf 3277173) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 9076653869361651925158) (lf 8043744273325080887326) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135158341) (lf 1071967771116290122) (lf 64327135158341) (lf 64327135158341)) (lf 139104664461525)) (node (node (lf 119859250954395) (lf 927836086473351212) (lf 119859250954395) (lf 119859250954395)) (node (lf 8523341879) (lf 9371900864724097204300) (lf 8523341879) (lf 8523341879)) (node (lf 14564368585) (lf 9224263827654508593166) (lf 14564368585) (lf 14564368585)) (lf 68727732084797)) (node (node (lf 1324087980348203042) (lf 7527055287578597376016) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 44535120453701) (lf 141297310679060) (lf 44535120453701) (lf 44535120453701)) (node (lf 14967070927) (lf 9076545766473557393434) (lf 14967070927) (lf 14967070927)) (lf 3195157))) (node (node (node (lf 13490135177) (lf 3293515) (lf 13490135177) (lf 13490135177)) (node (lf 102816619602099) (lf 9371864809538799108124) (lf 102816619602099) (lf 102816619602099)) (node (lf 122609439695047) (lf 1071972168693039186) (lf 122609439695047) (lf 122609439695047)) (node (lf 16980222125) (lf 135253487173706) (lf 16980222125) (lf 16980222125))) (node (node (lf 46732801155093) (lf 3244411) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622761) (lf 9371765739143089799212) (lf 12416622761) (lf 12416622761)) (node (lf 1098999269854716114) (lf 108861046964236) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 140204444672215)) (node (node (lf 990895282853224588) (lf 1144014369366499382) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 516145) (lf 9372026973210245202010) (lf 516145) (lf 516145)) (node (lf 104576584825608357357961242) (lf 1125984577425457172) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 115457138711701987074490430)) (node (node (lf 128104447402149) (lf 9372080975723843518480) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906121) (lf 1157560354231730198) (lf 128107668906121) (lf 128107668906121)) (node (lf 106390194915959185433296928) (lf 7453376403172240179226) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3277083))) (node (node (node (lf 24740957921293) (lf 3424599) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702859460787) (lf 9371720695450234617886) (lf 134702859460787) (lf 134702859460787)) (node (lf 5436465225) (lf 1114132) (lf 5436465225) (lf 5436465225)) (node (lf 13503521126143666798638) (lf 137455463252086) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 12282224791) (lf 3539327) (lf 12282224791) (lf 12282224791)) (node (lf 138001260109979) (lf 9298140893534214635566) (lf 138001260109979) (lf 138001260109979)) (node (lf 103367511432038939215052822) (lf 82472901722126) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 136905775456473)) (node (node (lf 8191210140627843104918) (lf 6346364587667236257808) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1515681) (lf 1319048) (lf 1515681) (lf 1515681)) (node (lf 8191345281055680184474) (lf 16778215444) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2105597)) (node (node (lf 33538124849165) (lf 7896125281440327368728) (lf 33538124849165) (lf 33538124849165)) (node (lf 99740291233317385788735498) (lf 17248337958) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 194620672196642) (lf 7305793448880598712356) (lf 194620672196642) (lf 194620672196642)) (lf 3326247))) (node (node (node (lf 43432789811215) (lf 3260771) (lf 43432789811215) (lf 43432789811215)) (node (lf 65424633258007) (lf 7822257243650597011486) (lf 65424633258007) (lf 65424633258007)) (node (lf 14027399313) (lf 909818393321357350) (lf 14027399313) (lf 14027399313)) (lf 16175194345)) (node (node (lf 50031738724379) (lf 981870486714081308) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107381) (lf 9372026953419035902006) (lf 12685107381) (lf 12685107381)) (node (lf 9076798002144061571222) (lf 108861181181966) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 13946306041455445753914)) (node (node (lf 29140078370853) (lf 9371648630159615164432) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026937276964864197) (lf 10805673996) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 14832804045) (lf 115458787917846) (lf 14832804045) (lf 14832804045)) (lf 3449251)) (node (node (lf 855780697969049742) (lf 8855148809891132719132) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912724082885) (lf 14093533217) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789159081) (lf 7453376409769309945894) (lf 132506789159081) (lf 132506789159081)) (lf 3359031)))) (node (node (node (node (lf 1630345) (lf 3227975) (lf 1630345) (lf 1630345)) (node (lf 16174686383) (lf 9371765730346996776988) (lf 16174686383) (lf 16174686383)) (node (lf 52232104534031) (lf 909835987185123398) (lf 52232104534031) (lf 52232104534031)) (node (lf 16980467917) (lf 137452107808836) (lf 16980467917) (lf 16980467917))) (node (node (lf 10035389090458612408334) (lf 3252619) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 9076653868811560468630) (lf 9371927861033094037534) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327672045589) (lf 78074720927756) (lf 64327672045589) (lf 64327672045589)) (lf 1135043461982748852)) (node (node (lf 51129237069845) (lf 927837185984806947) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819325111) (lf 9372081008709192351820) (lf 12819325111) (lf 12819325111)) (node (lf 1794139) (lf 9224281842053018107918) (lf 1794139) (lf 1794139)) (lf 114852675792889672658288700)) (node (node (lf 12282355879) (lf 9371729694952907980816) (lf 12282355879) (lf 12282355879)) (node (lf 1477229061658452036) (lf 1056788) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 17114587351) (lf 111061009776666) (lf 17114587351) (lf 17114587351)) (lf 3162391))) (node (node (node (lf 110512261243017) (lf 3490125) (lf 110512261243017) (lf 110512261243017)) (node (lf 12483739827) (lf 8855419025868775440412) (lf 12483739827) (lf 12483739827)) (node (lf 122609439694991) (lf 141304023285882) (lf 122609439694991) (lf 122609439694991)) (node (lf 1135039063197843628) (lf 134154512400466) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 1243039680132513813) (lf 3375485) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1531963) (lf 9372080991117006307372) (lf 1531963) (lf 1531963)) (node (lf 1761367) (lf 130851279847436) (lf 1761367) (lf 1761367)) (lf 139654621749462)) (node (node (lf 52228882915351) (lf 1144016568389754938) (lf 52228882915351) (lf 52228882915351)) (node (lf 1056825) (lf 9372081032898448162936) (lf 1056825) (lf 1056825)) (node (lf 121510733439131) (lf 1098968476816801812) (lf 121510733439131) (lf 121510733439131)) (lf 140204310257855)) (node (node (lf 97318121808009) (lf 7526974227183351070744) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443753096) (lf 17248239642) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 2105567) (lf 91270471270436) (lf 2105567) (lf 2105567)) (lf 3490077))) (node (node (node (lf 9887652997286160605194) (lf 3391835) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 846777897163571364) (lf 8855220868584682405918) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 7583965261) (lf 134149546344468) (lf 7583965261) (lf 7583965261)) (node (lf 132507191861423) (lf 9224281871739832057924) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 31337759301653) (lf 783705504496336912) (lf 31337759301653) (lf 31337759301653)) (node (lf 1126003273486450842) (lf 9371765743541136310324) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 119311441748119) (lf 9224047654872394416142) (lf 119311441748119) (lf 119311441748119)) (lf 9445854497302006923448)) (node (node (lf 270367) (lf 6198808649475800924176) (lf 270367) (lf 270367)) (node (lf 2105505) (lf 111059802267722) (lf 2105505) (lf 2105505)) (node (lf 6241869901) (lf 1126034055449444372) (lf 6241869901) (lf 6241869901)) (lf 3187075)) (node (node (lf 97318390243469) (lf 6198817663272125448220) (lf 97318390243469) (lf 97318390243469)) (node (lf 119860593524939) (lf 11946696754) (lf 119860593524939) (lf 119860593524939)) (node (lf 16443580645) (lf 9002956954059747770404) (lf 16443580645) (lf 16443580645)) (lf 3506473))) (node (node (node (lf 43433863536651) (lf 3244399) (lf 43433863536651) (lf 43433863536651)) (node (lf 135802102669491) (lf 9297996769550045495326) (lf 135802102669491) (lf 135802102669491)) (node (lf 1522263958689046594) (lf 13557104714) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 9445818464106941382832)) (node (node (lf 50031738707979) (lf 819741997224189982) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685058221) (lf 8043699252721969889338) (lf 12685058221) (lf 12685058221)) (node (lf 1777753) (lf 130851414065166) (lf 1777753) (lf 1777753)) (lf 139105067163867)) (node (node (lf 99517413531813) (lf 7895918111459421437968) (lf 99517413531813) (lf 99517413531813)) (node (lf 125358554316997) (lf 9529729038) (lf 125358554316997) (lf 125358554316997)) (node (lf 14832738461) (lf 135249997512726) (lf 14832738461) (lf 14832738461)) (lf 3383707)) (node (node (lf 8781505959783715618958) (lf 6862945485923151052828) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13758980293) (lf 1900673) (lf 13758980293) (lf 13758980293)) (node (lf 1080992018976014504) (lf 107764085456946) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3522875)))) (node (node (node (node (lf 1368215) (lf 3375433) (lf 1368215) (lf 1368215)) (node (lf 11879653521) (lf 7822257242551085383708) (lf 11879653521) (lf 11879653521)) (node (lf 61029271330831) (lf 1157555959406379078) (lf 61029271330831) (lf 61029271330831)) (node (lf 16175112397) (lf 130855172161606) (lf 16175112397) (lf 16175112397))) (node (node (lf 114908697059469) (lf 3408249) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825639449) (lf 9371729708147047514152) (lf 3825639449) (lf 3825639449)) (node (lf 119311307530437) (lf 9395404812) (lf 119311307530437) (lf 119311307530437)) (lf 69827109511255)) (node (node (lf 85837127663781805736280084) (lf 1135002771931029550) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819292335) (lf 9372062995410194464846) (lf 12819292335) (lf 12819292335)) (node (lf 67626341195859) (lf 9224480000436622770190) (lf 67626341195859) (lf 67626341195859)) (lf 16980599005)) (node (node (lf 31338833174565) (lf 8043618164838932889616) (lf 31338833174565) (lf 31338833174565)) (node (lf 110514274869385) (lf 141303619682324) (lf 110514274869385) (lf 110514274869385)) (node (lf 778333) (lf 134150754304026) (lf 778333) (lf 778333)) (lf 3326231))) (node (node (node (lf 5033271307) (lf 3195219) (lf 5033271307) (lf 5033271307)) (node (lf 29140480991253) (lf 9372026939125384740892) (lf 29140480991253) (lf 29140480991253)) (node (lf 131405532684431) (lf 909804099670196236) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826572574827) (lf 16376463476) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 47832447000599) (lf 3473789) (lf 47832447000599) (lf 47832447000599)) (node (lf 67624193450035) (lf 8043618181331607306286) (lf 67624193450035) (lf 67624193450035)) (node (lf 65426781003847) (lf 7453376395475658784780) (lf 65426781003847) (lf 65426781003847)) (lf 139654554370230)) (node (node (lf 34636696838159) (lf 963886874261880867) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564849) (lf 134151224172660) (lf 1564849) (lf 1564849)) (node (lf 138003676356819) (lf 13153894420) (lf 138003676356819) (lf 138003676356819)) (lf 9445881521099197104318)) (node (node (lf 128104447385737) (lf 9371648634557661675544) (lf 128104447385737) (lf 128104447385737)) (node (lf 58829040082955) (lf 1157516374705487908) (lf 58829040082955) (lf 58829040082955)) (node (lf 2105565) (lf 108862657576996) (lf 2105565) (lf 2105565)) (lf 3195173))) (node (node (node (lf 112711552868493) (lf 3440993) (lf 112711552868493) (lf 112711552868493)) (node (lf 1098981675520925860) (lf 8043591150937750011934) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 7583965201) (lf 1107967980832997398) (lf 7583965201) (lf 7583965201)) (node (lf 1144046262788374702) (lf 8781560015069509140550) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10330573028833030774804) (lf 711652306357305368) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 4094124077) (lf 9372080995515052818484) (lf 4094124077) (lf 4094124077)) (node (lf 135804653068499) (lf 90169483231246) (lf 135804653068499) (lf 135804653068499)) (lf 69827377979451)) (node (node (lf 1319071) (lf 6715317483540607893520) (lf 1319071) (lf 1319071)) (node (lf 614467) (lf 130852689346670) (lf 614467) (lf 614467)) (node (lf 6241820701) (lf 9076491721079005593622) (lf 6241820701) (lf 6241820701)) (lf 3252619)) (node (node (lf 11611185293) (lf 6715326497336932417564) (lf 11611185293) (lf 11611185293)) (node (lf 1679437) (lf 17248583748) (lf 1679437) (lf 1679437)) (node (lf 1876165) (lf 111061815083046) (lf 1876165) (lf 1876165)) (lf 3506477))) (node (node (node (lf 10671497359) (lf 3375473) (lf 10671497359) (lf 10671497359)) (node (lf 135802505322675) (lf 7896125284738862252062) (lf 135802505322675) (lf 135802505322675)) (node (lf 119861130461395) (lf 16375677044) (lf 119861130461395) (lf 119861130461395)) (lf 66528305913909)) (node (node (lf 10404369013426501148682) (lf 927828389891956766) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 16980091053) (lf 8855419042361449857082) (lf 16980091053) (lf 16980091053)) (node (lf 5973385241) (lf 9224173755661961019406) (lf 5973385241) (lf 5973385241)) (lf 138004481663163)) (node (node (lf 1026919682631073957) (lf 9371702673355143708688) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1468216364308684866) (lf 891801246435426318) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 6376087583) (lf 1044946174291296278) (lf 6376087583) (lf 6376087583)) (lf 3244303)) (node (node (lf 3288719401) (lf 7822194192156302082076) (lf 3288719401) (lf 3288719401)) (node (lf 13758980237) (lf 16375513121) (lf 13758980237) (lf 13758980237)) (node (lf 1925227) (lf 15570714674) (lf 1925227) (lf 1925227)) (lf 3440961)))) (node (node (node (node (lf 10268844169) (lf 3490121) (lf 10268844169) (lf 10268844169)) (node (lf 32439284441139) (lf 9297996768450533867548) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405666967755) (lf 1157555959674814538) (lf 131405666967755) (lf 131405666967755)) (node (lf 16174915757) (lf 115462277578826) (lf 16174915757) (lf 16174915757))) (node (node (lf 7674638256168252850312) (lf 3506553) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639157) (lf 9372026945722454507560) (lf 12416639157) (lf 12416639157)) (node (lf 134704738771141) (lf 91268860657676) (lf 134704738771141) (lf 134704738771141)) (lf 1684415537923154006)) (node (node (lf 121506572230797) (lf 954863182198259747) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325151) (lf 9372026971011221946454) (lf 17114325151) (lf 17114325151)) (node (lf 50033349713947) (lf 945838390622994452) (lf 50033349713947) (lf 50033349713947)) (lf 69827243729007)) (node (node (lf 1333096279248805924) (lf 9371864802941729341456) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 128107668906181) (lf 10067386390) (lf 128107668906181) (lf 128107668906181)) (node (lf 761937) (lf 7453367395972985421850) (lf 761937) (lf 761937)) (lf 3490073))) (node (node (node (lf 9814001127880497659915) (lf 3342675) (lf 9814001127880497659915) (lf 9814001127880497659915)) (node (lf 64324987297813) (lf 9371702681051725103134) (lf 64324987297813) (lf 64324987297813)) (node (lf 8781650092566125297806) (lf 9530572814) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438324303) (lf 135255903092846) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10256777044239291973655) (lf 3383707) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 103916399648923) (lf 8043708253324154880046) (lf 103916399648923) (lf 103916399648923)) (node (lf 52232641372183) (lf 9529622542) (lf 52232641372183) (lf 52232641372183)) (lf 13872528070710259286072)) (node (node (lf 87421577519247) (lf 1144050653250650147) (lf 87421577519247) (lf 87421577519247)) (node (lf 1548465) (lf 141296774742030) (lf 1548465) (lf 1548465)) (node (lf 120410684874907) (lf 1900564) (lf 120410684874907) (lf 120410684874907)) (lf 1056893)) (node (node (lf 8560118009301034123400) (lf 7600842268271616311320) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 58829979607051) (lf 1157533966891794468) (lf 58829979607051) (lf 58829979607051)) (node (lf 1777825) (lf 130852890460196) (lf 1777825) (lf 1777825)) (lf 3211559))) (node (node (node (lf 112161730035853) (lf 3539297) (lf 112161730035853) (lf 112161730035853)) (node (lf 34638307680295) (lf 9371765731446508404766) (lf 34638307680295) (lf 34638307680295)) (node (lf 14027448465) (lf 882790198487318554) (lf 14027448465) (lf 14027448465)) (node (lf 1974385) (lf 9076743951245441122378) (lf 1974385) (lf 1974385))) (node (node (lf 972878685320454280) (lf 711654507528044572) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107765) (lf 9150512902146787754038) (lf 8389107765) (lf 8389107765)) (node (lf 135804116164759) (lf 9002758783581515202574) (lf 135804116164759) (lf 135804116164759)) (lf 69827243630651)) (node (node (lf 303139) (lf 7822122127965194256400) (lf 303139) (lf 303139)) (node (lf 1459208065542299714) (lf 135250735857782) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 14832853205) (lf 97866601611286) (lf 14832853205) (lf 14832853205)) (lf 3318163)) (node (node (lf 61026049777679) (lf 7600770212876601507868) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388872717) (lf 13556596769) (lf 44535388872717) (lf 44535388872717)) (node (lf 15369543845) (lf 134151559610406) (lf 15369543845) (lf 15369543845)) (lf 3195187))) (node (node (node (lf 113810124972175) (lf 3482023) (lf 113810124972175) (lf 113810124972175)) (node (lf 135802505322663) (lf 9150512888952648220702) (lf 135802505322663) (lf 135802505322663)) (node (lf 14631485651) (lf 891820487486259268) (lf 14631485651) (lf 14631485651)) (lf 139104933028053)) (node (node (lf 120409073901723) (lf 1080950779504255006) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341791) (lf 9372026955618059157562) (lf 4228341791) (lf 4228341791)) (node (lf 14564384981) (lf 9076680867865308987406) (lf 14564384981) (lf 14564384981)) (lf 1135045110511911098)) (node (node (lf 1368103) (lf 7600833256674315042832) (lf 1368103) (lf 1368103)) (node (lf 13893181639) (lf 1157536164438687758) (lf 13893181639) (lf 13893181639)) (node (lf 8523604047) (lf 9224443976037650251798) (lf 8523604047) (lf 8523604047)) (lf 3457297)) (node (node (lf 3288702993) (lf 6862972507520915324956) (lf 3288702993) (lf 3288702993)) (node (lf 14832738501) (lf 16778215457) (lf 14832738501) (lf 14832738501)) (node (lf 1958123) (lf 137450899849266) (lf 1958123) (lf 1958123)) (lf 3547567))))) (node (node (node (node (node (lf 1171593) (lf 3342661) (lf 1171593) (lf 1171593)) (node (lf 11879702701) (lf 8043591149838238384156) (lf 11879702701) (lf 11879702701)) (node (lf 1695823) (lf 1157533969039278148) (lf 1695823) (lf 1695823)) (node (lf 16846250187) (lf 130855037943876) (lf 16846250187) (lf 16846250187))) (node (node (lf 1187857) (lf 3309941) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 8855419026968287068190) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 46734814781461) (lf 1098989368880562250) (lf 46734814781461) (lf 46734814781461)) (lf 139104664330421)) (node (node (lf 119859250970779) (lf 837765192699297838) (lf 119859250970779) (lf 119859250970779)) (node (lf 4228243487) (lf 9371927886321861476428) (lf 4228243487) (lf 4228243487)) (node (lf 16711885013) (lf 7748542316153569624078) (lf 16711885013) (lf 16711885013)) (lf 68727329235005)) (node (node (lf 100617059377319) (lf 7600842263873569800208) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933166964805) (lf 141297579147284) (lf 48933166964805) (lf 48933166964805)) (node (lf 17114587355) (lf 97866870046746) (lf 17114587355) (lf 17114587355)) (lf 3277077))) (node (node (node (lf 13490266249) (lf 3342667) (lf 13490266249) (lf 13490266249)) (node (lf 102266796671155) (lf 8043708243428550230044) (lf 102266796671155) (lf 102266796671155)) (node (lf 131405532717255) (lf 141303217979502) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135039063198040268) (lf 137452510462026) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 1243022086335823893) (lf 3277179) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12416622745) (lf 8043618180232095678508) (lf 12416622745) (lf 12416622745)) (node (lf 1098997070630109380) (lf 111060070252556) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 140204444672183)) (node (node (lf 1302559) (lf 927843783054745658) (lf 1302559) (lf 1302559)) (node (lf 499769) (lf 9372063002007264231514) (lf 499769) (lf 499769)) (node (lf 104576584825608357357895706) (lf 11006148628) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 140204578889967)) (node (node (lf 128104984289447) (lf 5829873772398985314328) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443769540) (lf 1125988427595989014) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1827037) (lf 9224281848650087874586) (lf 1827037) (lf 1827037)) (lf 3293467))) (node (node (node (lf 42333143965709) (lf 3490135) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702322573477) (lf 6862972508620426952734) (lf 134702322573477) (lf 134702322573477)) (node (lf 7583965263) (lf 107761266884628) (lf 7583965263) (lf 7583965263)) (node (lf 13503584176538449985582) (lf 7453376416366379712562) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 118209782210711) (lf 711647908310794256) (lf 118209782210711) (lf 118209782210711)) (node (lf 1126004373065261234) (lf 9372026949020989390894) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 103367511432038389123694614) (lf 7231799294908138962958) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 136905775456441)) (node (node (lf 8191210140627843104910) (lf 7526956208386795044880) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105529) (lf 1114241) (lf 2105529) (lf 2105529)) (node (lf 9224371956933029675162) (lf 1126007667169984532) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105593)) (node (node (lf 11068316686594672459788) (lf 9371864807339775852568) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 120410416455883) (lf 1157532867514368038) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925349) (lf 7748515306650433257508) (lf 1925349) (lf 1925349)) (lf 3375401))) (node (node (node (lf 43433863553039) (lf 3309923) (lf 43433863553039) (lf 43433863553039)) (node (lf 65424633159703) (lf 8043618172535514284062) (lf 65424633159703) (lf 65424633159703)) (node (lf 16174948497) (lf 11946491954) (lf 16174948497) (lf 16174948497)) (lf 132507192074417)) (node (node (lf 32437673615371) (lf 756691601501478942) (lf 32437673615371) (lf 32437673615371)) (node (lf 12685107373) (lf 9372062982216054931510) (lf 12685107373) (lf 12685107373)) (node (lf 9076770979996205891734) (lf 111060204470286) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 13946297033705294348346)) (node (node (lf 1315075283132653602) (lf 6346391609265000529936) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 116561924391109) (lf 17248124940) (lf 116561924391109) (lf 116561924391109)) (node (lf 16980353237) (lf 15570485270) (lf 16980353237) (lf 16980353237)) (lf 3482023)) (node (node (lf 1071961176731410598) (lf 9150296715071022415900) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027432139) (lf 14094180434) (lf 14027432139) (lf 14027432139)) (node (lf 136904835670185) (lf 9002902911963730853926) (lf 136904835670185) (lf 136904835670185)) (lf 3359035)))) (node (node (node (node (lf 1237135) (lf 3260743) (lf 1237135) (lf 1237135)) (node (lf 11879686313) (lf 7379535384781250838556) (lf 11879686313) (lf 11879686313)) (node (lf 61028197556239) (lf 1157536168196784198) (lf 61028197556239) (lf 61028197556239)) (node (lf 16980467885) (lf 111063962566726) (lf 16980467885) (lf 16980467885))) (node (node (lf 10035389090458612408332) (lf 3277175) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 3825655849) (lf 9372026940224896368670) (lf 3825655849) (lf 3825655849)) (node (lf 64327135043605) (lf 7231763265011608305676) (lf 64327135043605) (lf 64327135043605)) (lf 1117027413064843444)) (node (node (lf 33537051025421) (lf 927837185984978990) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819325103) (lf 9150548944137946316878) (lf 12819325103) (lf 12819325103)) (node (lf 67626206978131) (lf 9002956941965119864846) (lf 67626206978131) (lf 67626206978131)) (lf 14020102025499227422780)) (node (node (lf 100067236446375) (lf 9371756716550672252944) (lf 100067236446375) (lf 100067236446375)) (node (lf 114912455614661) (lf 2105364) (lf 114912455614661) (lf 114912455614661)) (node (lf 14967038111) (lf 115459056353306) (lf 14967038111) (lf 14967038111)) (lf 3211543))) (node (node (node (lf 900812294652559497) (lf 3440975) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1482805) (lf 9150566931048665137180) (lf 1482805) (lf 1482805)) (node (lf 131405532717199) (lf 1126035157578367094) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135035764260307116) (lf 135254024044626) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 1237015) (lf 3391869) (lf 1237015) (lf 1237015)) (node (lf 33539064487963) (lf 9371756733043346669614) (lf 33539064487963) (lf 33539064487963)) (node (lf 48934106587159) (lf 134149814779916) (lf 48934106587159) (lf 48934106587159)) (lf 139654621749430)) (node (node (lf 34636696870927) (lf 927851479636181059) (lf 34636696870927) (lf 34636696870927)) (node (lf 96718788214909369626001440) (lf 10805641345) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003542139083) (lf 11140382740) (lf 138003542139083) (lf 138003542139083)) (lf 9445881521099734106334)) (node (node (lf 128104984289445) (lf 7895909108658213191704) (lf 128104984289445) (lf 128104984289445)) (node (lf 1663051) (lf 909815645750247450) (lf 1663051) (lf 1663051)) (node (lf 1826977) (lf 7748380198661611896868) (lf 1826977) (lf 1826977)) (lf 3359007))) (node (node (node (lf 9887797121271134789642) (lf 3318163) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 1098981675520925874) (lf 9371729702649489375262) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 5436448785) (lf 693636815114158102) (lf 5436448785) (lf 5436448785)) (node (lf 140203773485263) (lf 9224317900536851087428) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10330428900450345598996) (lf 837748700024881168) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1126004372998078618) (lf 8043618184630142189620) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 135804250415303) (lf 84671925010446) (lf 135804250415303) (lf 135804250415303)) (lf 9445854496202495295672)) (node (node (lf 270365) (lf 6346382602065745772560) (lf 270365) (lf 270365)) (node (lf 9445588753034933305504) (lf 115459526557778) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8389369947) (lf 84672461881366) (lf 8389369947) (lf 8389369947)) (lf 3195139)) (node (node (lf 11879686309) (lf 6346391615862070296604) (lf 11879686309) (lf 11879686309)) (node (lf 128656686547147) (lf 17248436274) (lf 128656686547147) (lf 128656686547147)) (node (lf 15638241477) (lf 97867675353126) (lf 15638241477) (lf 15638241477)) (lf 3522857))) (node (node (node (lf 43433863667727) (lf 3260783) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802102669479) (lf 9371783745845017919518) (lf 135802102669479) (lf 135802102669479)) (node (lf 1522266157712302146) (lf 14093975634) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 2007157)) (node (node (lf 10404224882845128286218) (lf 837756396606275614) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12685058205) (lf 9371864826031473524794) (lf 12685058205) (lf 12685058205)) (node (lf 5973401673) (lf 134149948997646) (lf 5973401673) (lf 5973401673)) (lf 140204578791643)) (node (node (lf 125906229469349) (lf 8043492064049366286352) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 10805690382) (lf 1630279) (lf 1630279)) (node (lf 6376087639) (lf 137449020801046) (lf 6376087639) (lf 6376087639)) (lf 3358987)) (node (node (lf 1071961176664227982) (lf 8043537106642709839900) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 112713566560397) (lf 2105576) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117020815994978472) (lf 108863597101106) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3350935)))) (node (node (node (node (lf 1630359) (lf 3408201) (lf 1630359) (lf 1630359)) (node (lf 16174686377) (lf 8043618171436002656284) (lf 16174686377) (lf 16174686377)) (node (lf 100949364644900102929465414) (lf 945866983227408458) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175112365) (lf 134153707094086) (lf 16175112365) (lf 16175112365))) (node (node (lf 114908697059465) (lf 3424633) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825541145) (lf 9371765736944066543656) (lf 3825541145) (lf 3825541145)) (node (lf 121510330785989) (lf 82472767504396) (lf 121510330785989) (lf 121510330785989)) (lf 69827109511223)) (node (node (lf 85837127663781805736280076) (lf 1144009971319988270) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819292319) (lf 9372081009808703979598) (lf 12819292319) (lf 12819292319)) (node (lf 52232909840411) (lf 693636807732150292) (lf 52232909840411) (lf 52232909840411)) (lf 16980598973)) (node (node (lf 10920724719606218145828) (lf 7600977371862391160848) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 128106595147913) (lf 137449758998548) (lf 128106595147913) (lf 128106595147913)) (node (lf 778329) (lf 135250265948186) (lf 778329) (lf 778329)) (lf 3408153))) (node (node (node (lf 1812062219) (lf 3227987) (lf 1812062219) (lf 1812062219)) (node (lf 64324987412517) (lf 9372080982320913285148) (lf 64324987412517) (lf 64324987412517)) (node (lf 8781650092566125297862) (lf 945832896689225740) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574799) (lf 16510681206) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 47832447049751) (lf 3506557) (lf 47832447049751) (lf 47832447049751)) (node (lf 67624193450011) (lf 7600977388355065577518) (lf 67624193450011) (lf 67624193450011)) (node (lf 47834326425623) (lf 9224281840953506480140) (lf 47834326425623) (lf 47834326425623)) (lf 2039929)) (node (node (lf 52228882882575) (lf 1117009263874179107) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564833) (lf 137449759055994) (lf 1564833) (lf 1564833)) (node (lf 122610245066907) (lf 13288128532) (lf 122610245066907) (lf 122610245066907)) (lf 9445881518900173848766)) (node (node (lf 128104984289417) (lf 6862900447727854010392) (lf 128104984289417) (lf 128104984289417)) (node (lf 58829979639883) (lf 11006148641) (lf 58829979639883) (lf 58829979639883)) (node (lf 1810593) (lf 111061680865316) (lf 1810593) (lf 1810593)) (lf 3260709))) (node (node (node (lf 94568470151309) (lf 3473761) (lf 94568470151309) (lf 94568470151309)) (node (lf 1499191) (lf 9371756724247253647390) (lf 1499191) (lf 1499191)) (node (lf 14027448525) (lf 747682209665957914) (lf 14027448525) (lf 14027448525)) (node (lf 1080995317913600174) (lf 9002920943954426413126) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 972865490711134344) (lf 783709902542848024) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094124061) (lf 8043618185729653817398) (lf 4094124061) (lf 4094124061)) (node (lf 122609976631447) (lf 91268994875406) (lf 122609976631447) (lf 122609976631447)) (lf 68727732002907)) (node (node (lf 1319069) (lf 6862891436130552741904) (lf 1319069) (lf 1319069)) (node (lf 680003) (lf 141303217193070) (lf 680003) (lf 680003)) (node (lf 8389369933) (lf 90170020102166) (lf 8389369933) (lf 8389369933)) (lf 3260675)) (node (node (lf 846773498580074636) (lf 6862900449926877265948) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535388921925) (lf 13288128545) (lf 44535388921925) (lf 44535388921925)) (node (lf 1876133) (lf 115459861659686) (lf 1876133) (lf 1876133)) (lf 3522861))) (node (node (node (lf 11745239183) (lf 3408241) (lf 11745239183) (lf 11745239183)) (node (lf 100617327796375) (lf 8043699237328807100446) (lf 100617327796375) (lf 100617327796375)) (node (lf 119861130461395) (lf 16509894774) (lf 119861130461395) (lf 119861130461395)) (lf 1675405039931916340)) (node (node (lf 102815008792731) (lf 963857187447529502) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564735) (lf 9150566947541339553850) (lf 1564735) (lf 1564735)) (node (lf 8120901705) (lf 7305793436785970806798) (lf 8120901705) (lf 8120901705)) (lf 1144052860663447770)) (node (node (lf 125355869667493) (lf 6420241635954756255760) (lf 125355869667493) (lf 125355869667493)) (node (lf 1468220762355195970) (lf 1157533965415399438) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 6376054863) (lf 8781559988681230073878) (lf 6376054863) (lf 6376054863)) (lf 3375377)) (node (node (lf 3288719377) (lf 8043555121041219354652) (lf 3288719377) (lf 3288719377)) (node (lf 14027432133) (lf 16375881844) (lf 14027432133) (lf 14027432133)) (node (lf 8255299691) (lf 130853829984306) (lf 8255299691) (lf 8255299691)) (lf 3473729)))) (node (node (node (node (lf 11342585993) (lf 3539273) (lf 11342585993) (lf 11342585993)) (node (lf 1378131176279400482) (lf 9371783744745506291740) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 114912858300559) (lf 1098989370558283850) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980418765) (lf 15570911306) (lf 16980418765) (lf 16980418765))) (node (node (lf 7674638256168252833928) (lf 3539321) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639145) (lf 9372080988917983051816) (lf 12416639145) (lf 12416639145)) (node (lf 134705007206597) (lf 7453232280287582666764) (lf 134705007206597) (lf 134705007206597)) (lf 1684415537923153974)) (node (node (lf 990879889489084556) (lf 963870381587218467) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 9371806279240076607646) (lf 9372062999808240975958) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 67626072694811) (lf 1098960780235292692) (lf 67626072694811) (lf 67626072694811)) (lf 69826975227999)) (node (node (lf 97318121824421) (lf 8043708236831480463376) (lf 97318121824421) (lf 97318121824421)) (node (lf 119310502109321) (lf 17248206870) (lf 119310502109321) (lf 119310502109321)) (node (lf 729169) (lf 7748515301152875118618) (lf 729169) (lf 729169)) (lf 3522841))) (node (node (node (lf 1155085) (lf 3424597) (lf 1155085) (lf 1155085)) (node (lf 101716973740197) (lf 6862963501421172195358) (lf 101716973740197) (lf 101716973740197)) (node (lf 8781650092566125265038) (lf 909805199181824014) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826438324271) (lf 137454926381166) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1252047979033067543) (lf 3441023) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 138001394393267) (lf 9371873826633658515502) (lf 138001394393267) (lf 138001394393267)) (node (lf 65426780905495) (lf 945833992576466958) (lf 65426780905495) (lf 65426780905495)) (lf 13872528070710125068344)) (node (node (lf 122606218076311) (lf 1144052852273938467) (lf 122606218076311) (lf 122606218076311)) (node (lf 1548449) (lf 17248092180) (lf 1548449) (lf 1548449)) (node (lf 138003407855771) (lf 15972810772) (lf 138003407855771) (lf 138003407855771)) (lf 1056889)) (node (node (lf 8560118009301034107016) (lf 9371729699350954491928) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 99739700883462732043010058) (lf 1157559255659610148) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2105553) (lf 134151425392676) (lf 2105553) (lf 2105553)) (lf 3227943))) (node (node (node (lf 918828892453732493) (lf 3162467) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 34638307680279) (lf 7379535385880762466334) (lf 34638307680279) (lf 34638307680279)) (node (lf 14027432137) (lf 945840593270620186) (lf 14027432137) (lf 14027432137)) (node (lf 13577380161132323012656) (lf 9224444004624952574026) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 1269787) (lf 783712101566103580) (lf 1269787) (lf 1269787)) (node (lf 4094009373) (lf 9371873831031705026614) (lf 4094009373) (lf 4094009373)) (node (lf 135804653068439) (lf 9076545759876487626766) (lf 135804653068439) (lf 135804653068439)) (lf 69827243499579)) (node (node (lf 319523) (lf 7895909104260166680592) (lf 319523) (lf 319523)) (node (lf 1459212463588810818) (lf 141303754063990) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 14832853197) (lf 107762206408726) (lf 14832853197) (lf 14832853197)) (lf 3326211)) (node (node (lf 11142328850567662002190) (lf 7822131141761518780444) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 51132458639373) (lf 13557309514) (lf 51132458639373) (lf 51132458639373)) (node (lf 136904835899561) (lf 135251071254566) (lf 136904835899561) (lf 136904835899561)) (lf 3277107))) (node (node (node (lf 11745353871) (lf 3506545) (lf 11745353871) (lf 11745353871)) (node (lf 135802505322647) (lf 9371873817837565493278) (lf 135802505322647) (lf 135802505322647)) (node (lf 1744981) (lf 945863683014803524) (lf 1744981) (lf 1744981)) (lf 139104933028021)) (node (node (lf 102265185861787) (lf 1116979577059827742) (lf 102265185861787) (lf 102265185861787)) (node (lf 8523341883) (lf 9372026963314640552008) (lf 8523341883) (lf 8523341883)) (node (lf 14564384969) (lf 9224254820455253835790) (lf 14564384969) (lf 14564384969)) (lf 1144052309766652090)) (node (node (lf 30239724216359) (lf 7895981161854204739600) (lf 30239724216359) (lf 30239724216359)) (node (lf 14430101703) (lf 945844441963970574) (lf 14430101703) (lf 14430101703)) (node (lf 6375989279) (lf 90170288537626) (lf 6375989279) (lf 6375989279)) (lf 3490065)) (node (node (lf 7583703085) (lf 7527055294175667142684) (lf 7583703085) (lf 7583703085)) (node (lf 121509793800333) (lf 16778535034) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056427) (lf 108864805060676) (lf 2056427) (lf 2056427)) (lf 3178821))))) (node (node (node (node (node (lf 1237129) (lf 3162439) (lf 1237129) (lf 1237129)) (node (lf 11879702697) (lf 6863008536317934354460) (lf 11879702697) (lf 11879702697)) (node (lf 61028197556295) (lf 909834887673495620) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175161549) (lf 134153572876356) (lf 16175161549) (lf 16175161549))) (node (node (lf 10035244966473436872716) (lf 3342709) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 9076626847213796245654) (lf 9150566932148176764958) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64327135158293) (lf 137454523842682) (lf 64327135158293) (lf 64327135158293)) (lf 134705544077493)) (node (node (lf 1286173) (lf 900815587818102830) (lf 1286173) (lf 1286173)) (node (lf 8523341871) (lf 9372026965513663807564) (lf 8523341871) (lf 8523341871)) (node (lf 14564368537) (lf 8781559984283183562766) (lf 14564368537) (lf 14564368537)) (lf 14020102025499227619420)) (node (node (lf 11745435815) (lf 8043564121643404345360) (lf 11745435815) (lf 11745435815)) (node (lf 12101460473106039095364) (lf 270356) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 14967070879) (lf 107762474844186) (lf 14967070879) (lf 14967070879)) (lf 3293461))) (node (node (node (lf 110511187435657) (lf 3391821) (lf 110511187435657) (lf 110511187435657)) (node (lf 12215287987) (lf 8043735265026314502172) (lf 12215287987) (lf 12215287987)) (node (lf 113813078204559) (lf 141303620632692) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135039063198040236) (lf 15570976850) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 1243039678521868309) (lf 3309947) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 16711622837) (lf 7600977387255553949740) (lf 16711622837) (lf 16711622837)) (node (lf 1098999269653364932) (lf 115458116829196) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 136905775308983)) (node (node (lf 17044242358287) (lf 963872580610580538) (lf 17044242358287) (lf 17044242358287)) (node (lf 499761) (lf 9372063014101892137072) (lf 499761) (lf 499761)) (node (lf 121510733439179) (lf 882795691481792532) (lf 121510733439179) (lf 121510733439179)) (lf 140204578889919)) (node (node (lf 128105521160359) (lf 6346382606463792283672) (lf 128105521160359) (lf 128105521160359)) (node (lf 7969930299079227113608) (lf 10335035418) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1827033) (lf 9224443978236673507354) (lf 1827033) (lf 1827033)) (lf 3391773))) (node (node (node (lf 42334217707533) (lf 3539287) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702591025317) (lf 7600842271570151194654) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436465169) (lf 111059801817108) (lf 5436465169) (lf 5436465169)) (node (lf 140203907735759) (lf 7453376426261984362564) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 963870386419859607) (lf 711647910458277904) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 9224227824150620029082) (lf 9372062977818008420398) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 119311441748167) (lf 7748308128972945932302) (lf 119311441748167) (lf 119311441748167)) (lf 136905641238745)) (node (node (lf 8191210140627843072142) (lf 7895891089861657165840) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1450145) (lf 141299190661170) (lf 1450145) (lf 1450145)) (node (lf 9224371956933029609626) (lf 909835981346619412) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105585)) (node (node (lf 1351112876781576204) (lf 9372026936926361485336) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 129207314800843) (lf 909818394999078950) (lf 129207314800843) (lf 129207314800843)) (node (lf 1917156) (lf 9002893903664964468772) (lf 1917156) (lf 1917156)) (lf 3424553))) (node (node (node (lf 25840603750411) (lf 3342691) (lf 25840603750411) (lf 25840603750411)) (node (lf 93696104730989123407855654) (lf 8855274911780210950174) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728595) (lf 13154451524) (lf 1728595) (lf 1728595)) (lf 16175145169)) (node (node (lf 50029859659787) (lf 783713199668355102) (lf 50029859659787) (lf 50029859659787)) (node (lf 12685107357) (lf 9372080996614564446262) (lf 12685107357) (lf 12685107357)) (node (lf 9076798002144061472918) (lf 115458251046926) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 13946306040904549089338)) (node (node (lf 1315079681179164706) (lf 6862900443329807499280) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 125358017413317) (lf 1125988426924900364) (lf 125358017413317) (lf 125358017413317)) (node (lf 14832803997) (lf 130851950936086) (lf 14832803997) (lf 14832803997)) (lf 3514795)) (node (node (lf 1071953480082833550) (lf 9297870667660967264284) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 114912724082829) (lf 17248698450) (lf 114912724082829) (lf 114912724082829)) (node (lf 1117024664621449416) (lf 9002920926362240368678) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3473723)))) (node (node (node (node (lf 1368207) (lf 3293511) (lf 1368207) (lf 1368207)) (node (lf 11879686289) (lf 7527109337371195686940) (lf 11879686289) (lf 11879686289)) (node (lf 61029271330887) (lf 141302815047750) (lf 61029271330887) (lf 61029271330887)) (node (lf 15772262573) (lf 115462009143366) (lf 15772262573) (lf 15772262573))) (node (node (lf 79724190736521) (lf 3309943) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655833) (lf 9372062969021915398174) (lf 3825655833) (lf 3825655833)) (node (lf 102762974726248130400632852) (lf 9002650696090946486284) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1135041811574325428)) (node (node (lf 51129237069837) (lf 963865983540813870) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819325087) (lf 9371909873022863589454) (lf 12819325087) (lf 12819325087)) (node (lf 51133398212635) (lf 9224317870850037137422) (lf 51133398212635) (lf 51133398212635)) (lf 14020102025498824769596)) (node (node (lf 1384489) (lf 7527091316375616405520) (lf 1384489) (lf 1384489)) (node (lf 119310502125765) (lf 111061479538708) (lf 119310502125765) (lf 119310502125765)) (node (lf 17114587343) (lf 15570518042) (lf 17114587343) (lf 17114587343)) (lf 3277079))) (node (node (node (lf 1006739467) (lf 3490127) (lf 1006739467) (lf 1006739467)) (node (lf 31339638579237) (lf 9298140883638609985564) (lf 31339638579237) (lf 31339638579237)) (node (lf 131406606491847) (lf 693631317556019212) (lf 131406606491847) (lf 131406606491847)) (node (lf 1135039062795190444) (lf 137453047332946) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 30238650343447) (lf 3416479) (lf 30238650343447) (lf 30238650343447)) (node (lf 67624059232307) (lf 7600878309163263246382) (lf 67624059232307) (lf 67624059232307)) (node (lf 48934106488855) (lf 135249326424076) (lf 48934106488855) (lf 48934106488855)) (lf 136356019486902)) (node (node (lf 52228882915343) (lf 963883575726948419) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564861) (lf 88520082333708) (lf 1564861) (lf 1564861)) (node (lf 121510733373595) (lf 1125991174495322132) (lf 121510733373595) (lf 121510733373595)) (lf 9445881521099734106302)) (node (node (lf 101716168319113) (lf 8043483061248158040088) (lf 101716168319113) (lf 101716168319113)) (node (lf 58829979623499) (lf 141302814687258) (lf 58829979623499) (lf 58829979623499)) (node (lf 1810649) (lf 97867541135396) (lf 1810649) (lf 1810649)) (lf 3490079))) (node (node (node (lf 95118293082253) (lf 3375457) (lf 95118293082253) (lf 95118293082253)) (node (lf 1098979476296319140) (lf 6862999530218191224862) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 7583965257) (lf 10067443734) (lf 7583965257) (lf 7583965257)) (node (lf 140203773255855) (lf 9224444001326417690692) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 84628054252200188107210772) (lf 927820693310300176) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1548349) (lf 9371864822732938641460) (lf 1548349) (lf 1548349)) (node (lf 135804250415255) (lf 7231817309306648477710) (lf 135804250415255) (lf 135804250415255)) (lf 2056315)) (node (node (lf 270361) (lf 6420169578360718196752) (lf 270361) (lf 270361)) (node (lf 565315) (lf 141301338144850) (lf 565315) (lf 565315)) (node (lf 6241869853) (lf 7231817313704694988822) (lf 6241869853) (lf 6241869853)) (lf 3219847)) (node (node (lf 103915460010125) (lf 6420178592157042720796) (lf 103915460010125) (lf 103915460010125)) (node (lf 128657491853515) (lf 13153894433) (lf 128657491853515) (lf 128657491853515)) (node (lf 15638241445) (lf 107763280150566) (lf 15638241445) (lf 15638241445)) (lf 3391789))) (node (node (node (lf 9961593097067841052682) (lf 3285391) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 105015642841255) (lf 8043681222930297585694) (lf 105015642841255) (lf 105015642841255)) (node (lf 1522266157846519874) (lf 1900680) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 68727597867093)) (node (node (lf 10404368998033204142090) (lf 900806791725080606) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 16980091061) (lf 8043708259921224646714) (lf 16980091061) (lf 16980091061)) (node (lf 5973401625) (lf 135249460641806) (lf 5973401625) (lf 5973401625)) (lf 140204578791611)) (node (node (lf 125906229502117) (lf 9371657637358869921808) (lf 125906229502117) (lf 125906229502117)) (node (lf 47834058006599) (lf 9530515470) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376087631) (lf 9002893895968383074326) (lf 6376087631) (lf 6376087631)) (lf 3244301)) (node (node (lf 1450033) (lf 6862963500321660567580) (lf 1450033) (lf 1450033)) (node (lf 14832738507) (lf 15973228654) (lf 14832738507) (lf 14832738507)) (node (lf 1117024664621220008) (lf 111062620389426) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3375425)))) (node (node (node (node (lf 1630375) (lf 3424585) (lf 1630375) (lf 1630375)) (node (lf 16174686353) (lf 8855274910680699322396) (lf 16174686353) (lf 16174686353)) (node (lf 100949364644899552838074382) (lf 141302815080522) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980517069) (lf 135253218738246) (lf 16980517069) (lf 16980517069))) (node (node (lf 97316510998665) (lf 3449251) (lf 97316510998665) (lf 97316510998665)) (node (lf 8120639529) (lf 8043618178033072422952) (lf 8120639529) (lf 8120639529)) (node (lf 134705007206611) (lf 84671790792716) (lf 134705007206611) (lf 134705007206611)) (lf 66528440148023)) (node (node (lf 85837127663781805736230924) (lf 819754092724666420) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 17114325175) (lf 9372026969911710318676) (lf 17114325175) (lf 17114325175)) (node (lf 67626341195803) (lf 10066509844) (lf 67626341195803) (lf 67626341195803)) (lf 9445872513900345000124)) (node (node (lf 1333091880732508196) (lf 7896125277042280857616) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 128107132035269) (lf 10066599958) (lf 128107132035269) (lf 128107132035269)) (node (lf 778321) (lf 137449289236506) (lf 778321) (lf 778321)) (lf 3424537))) (node (node (node (lf 5033287691) (lf 3277139) (lf 5033287691) (lf 5033287691)) (node (lf 64324987412501) (lf 6862945487022662680606) (lf 64324987412501) (lf 64324987412501)) (node (lf 8191291231262545068174) (lf 675618018558132238) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826572574767) (lf 16779116666) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1252030385236410391) (lf 3539325) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 67623924949019) (lf 9371864819434403758126) (lf 67623924949019) (lf 67623924949019)) (node (lf 65426781003799) (lf 675618010907705358) (lf 65426781003799) (lf 65426781003799)) (lf 13872528070710259515448)) (node (node (lf 86441664369572614550798350) (lf 1117010363385823267) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105535) (lf 88520082391052) (lf 2105535) (lf 2105535)) (node (lf 138003676356811) (lf 13556596756) (lf 138003676356811) (lf 138003676356811)) (lf 2105473)) (node (node (lf 6789194545579406164104) (lf 8043492068447412797464) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 50033081278475) (lf 11006910500) (lf 50033081278475) (lf 50033081278475)) (node (lf 1777873) (lf 115459727441956) (lf 1777873) (lf 1777873)) (lf 3309861))) (node (node (node (lf 112160656195725) (lf 3490145) (lf 112160656195725) (lf 112160656195725)) (node (lf 31339772796967) (lf 6863008537417445982238) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027448521) (lf 10335879194) (lf 14027448521) (lf 14027448521)) (node (lf 1144046262788145326) (lf 9076707920249398837318) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 972878685320454294) (lf 927825091357073432) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8389107771) (lf 9371864823832450269238) (lf 8389107771) (lf 8389107771)) (node (lf 135804116164807) (lf 7453232281387094294542) (lf 135804116164807) (lf 135804116164807)) (lf 68727732002875)) (node (node (lf 1319065) (lf 7526974222785304559632) (lf 1319065) (lf 1319065)) (node (lf 1613893) (lf 134151224230004) (lf 1613893) (lf 1613893)) (node (lf 6241755165) (lf 91269531746326) (lf 6241755165) (lf 6241755165)) (lf 3285391)) (node (node (lf 1433647) (lf 7379409283991684235292) (lf 1433647) (lf 1433647)) (node (lf 51132458688581) (lf 13288874054) (lf 51132458688581) (lf 51132458688581)) (node (lf 16443547845) (lf 15570616358) (lf 16443547845) (lf 16443547845)) (lf 3359023))) (node (node (node (lf 13892722831) (lf 3441009) (lf 13892722831) (lf 13892722831)) (node (lf 135801968418983) (lf 7896134291938117009438) (lf 135801968418983) (lf 135801968418983)) (node (lf 14363033811) (lf 16778330234) (lf 14363033811) (lf 14363033811)) (lf 1675407238955171892)) (node (node (lf 120407194837147) (lf 963857187447791646) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341815) (lf 9298140900131284402234) (lf 4228341815) (lf 4228341815)) (node (lf 5973286937) (lf 8781532962685419290638) (lf 5973286937) (lf 5973286937)) (lf 1144052860663447738)) (node (node (lf 125356406538405) (lf 6715389541134645952528) (lf 125356406538405) (lf 125356406538405)) (node (lf 1468220762757849154) (lf 909805195020738574) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 8523604055) (lf 9224281846451064619030) (lf 8523604055) (lf 8523604055)) (lf 3408145)) (node (node (lf 7583703087) (lf 9297933718055750565916) (lf 7583703087) (lf 7583703087)) (node (lf 114912724033677) (lf 17248977012) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960523) (lf 134152364916786) (lf 7449960523) (lf 7449960523)) (lf 3506497)))) (node (node (node (node (lf 13490069641) (lf 3195211) (lf 13490069641) (lf 13490069641)) (node (lf 1378133375302656034) (lf 7600977378459460927516) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 131405666967751) (lf 1107996569813041226) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980418733) (lf 130855440597066) (lf 16980418733) (lf 16980418733))) (node (node (lf 29139004497941) (lf 3187075) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639129) (lf 7527055302971760164908) (lf 12416639129) (lf 12416639129)) (node (lf 9003002018649834406084) (lf 97865930522636) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1684412239320891446)) (node (node (lf 990895282853224602) (lf 1116992771199516707) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 516157) (lf 9372081014206750490710) (lf 516157) (lf 516157)) (node (lf 67626072629275) (lf 10334978068) (lf 67626072629275) (lf 67626072629275)) (lf 115457138711704186634616894)) (node (node (lf 101716168335525) (lf 9372026932528314974224) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595131529) (lf 909815645481811990) (lf 128106595131529) (lf 128106595131529)) (node (lf 1056857) (lf 9002893898167406329882) (lf 1056857) (lf 1056857)) (lf 3162395))) (node (node (node (lf 24740957888523) (lf 3539285) (lf 24740957888523) (lf 24740957888523)) (node (lf 134702591025331) (lf 7527046288075924013086) (lf 134702591025331) (lf 134702591025331)) (node (lf 8781650092016033906830) (lf 945833996200853518) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826438094895) (lf 135256305746036) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1252047979033116695) (lf 3473791) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 105015911276699) (lf 8855392014166615818286) (lf 105015911276699) (lf 105015911276699)) (node (lf 103366625961301253300994070) (lf 1098956382188765198) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 136905775554793)) (node (node (lf 7010483411371519295630) (lf 1144052852273938499) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 2105533) (lf 141298385354790) (lf 2105533) (lf 2105533)) (node (lf 138003407790235) (lf 16375513108) (lf 138003407790235) (lf 138003407790235)) (lf 1056881)) (node (node (lf 1417261) (lf 9371765728147973521432) (lf 1417261) (lf 1417261)) (node (lf 99740291179273090748661770) (lf 11140382753) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1712289) (lf 135250937036836) (lf 1712289) (lf 1712289)) (lf 3260711))) (node (node (node (lf 1171471) (lf 3195235) (lf 1171471) (lf 1171471)) (node (lf 30239992635415) (lf 7527109338470707314718) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027432081) (lf 11006967844) (lf 14027432081) (lf 14027432081)) (node (lf 13577380161132323012656) (lf 9224480053213180903534) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 32437673631771) (lf 837755297094647836) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107757) (lf 9371900852629469298742) (lf 8389107757) (lf 8389107757)) (node (lf 9076798002144061571270) (lf 97866064740366) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 13946306041455445885018)) (node (node (lf 417827) (lf 8043483056850111528976) (lf 417827) (lf 417827)) (node (lf 1459212463857246274) (lf 137449759113338) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 16980353243) (lf 108861718052886) (lf 16980353243) (lf 16980353243)) (lf 3350935)) (node (node (lf 131403519221927) (lf 7895918118056491204636) (lf 131403519221927) (lf 131403519221927)) (node (lf 12249052440094493458444) (lf 13557047370) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 136905372803273) (lf 137450094542886) (lf 136905372803273) (lf 136905372803273)) (lf 3309875))) (node (node (node (lf 13892837519) (lf 3539313) (lf 13892837519) (lf 13892837519)) (node (lf 135801968320663) (lf 8043735266125826129950) (lf 135801968320663) (lf 135801968320663)) (node (lf 48933972369477) (lf 909835985507401798) (lf 48933972369477) (lf 48933972369477)) (lf 136905641205941)) (node (node (lf 119857371906203) (lf 1144001175226703902) (lf 119857371906203) (lf 119857371906203)) (node (lf 4228309039) (lf 9372081006510169096264) (lf 4228309039) (lf 4228309039)) (node (lf 16711885015) (lf 7453376396575170412558) (lf 16711885015) (lf 16711885015)) (lf 2072701)) (node (node (lf 1324083581899038754) (lf 9150359758868735950864) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 117661570236615) (lf 141302814588942) (lf 117661570236615) (lf 117661570236615)) (node (lf 8523603999) (lf 91269800181786) (lf 8523603999) (lf 8523603999)) (lf 3522833)) (node (node (lf 3288670225) (lf 7600842270470639566876) (lf 3288670225) (lf 3288670225)) (node (lf 13758931085) (lf 16778272890) (lf 13758931085) (lf 13758931085)) (node (lf 1925323) (lf 111063828348996) (lf 1925323) (lf 1925323)) (lf 3227973))))) (node (node (node (node (node (lf 1368201) (lf 3211591) (lf 1368201) (lf 1368201)) (node (lf 11879702673) (lf 8043600157037493141532) (lf 11879702673) (lf 11879702673)) (node (lf 43435743043599) (lf 141302815031364) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175161517) (lf 135253084520516) (lf 16175161517) (lf 16175161517))) (node (node (lf 82209907429036952849072140) (lf 3211639) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9076653869361651826838) (lf 9298140884738121613342) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51132995510293) (lf 639588114242846732) (lf 51132995510293) (lf 51132995510293)) (lf 1135043461982748884)) (node (node (lf 15944730714125) (lf 918829986596020270) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341855) (lf 9372062994310682837068) (lf 8523341855) (lf 8523341855)) (node (lf 16711885001) (lf 9002920913168100835342) (lf 16711885001) (lf 16711885001)) (lf 14020102025499227619388)) (node (node (lf 12282306727) (lf 8855220860888101011472) (lf 12282306727) (lf 12282306727)) (node (lf 1477229061658452038) (lf 1318932) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 14967038159) (lf 108861986488346) (lf 14967038159) (lf 14967038159)) (lf 3326229))) (node (node (node (lf 110512261177481) (lf 3457357) (lf 110512261177481) (lf 110512261177481)) (node (lf 12483723443) (lf 8043744272225569259548) (lf 12483723443) (lf 12483723443)) (node (lf 131406606491851) (lf 141303754850422) (lf 131406606491851) (lf 131406606491851)) (node (lf 1080992568731861164) (lf 130855977467986) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 1243039680132481045) (lf 3342715) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16711622825) (lf 9372026947921477763116) (lf 16711622825) (lf 16711622825)) (node (lf 1098999269854716100) (lf 15570403340) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 140204310192311)) (node (node (lf 34636696870935) (lf 1116994970222878778) (lf 34636696870935) (lf 34636696870935)) (node (lf 466993) (lf 9372081028500401651824) (lf 466993) (lf 466993)) (node (lf 138003542139091) (lf 945846087204503572) (lf 138003542139091) (lf 138003542139091)) (lf 140204310388927)) (node (node (lf 128104447402121) (lf 6862891440528599253016) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443769480) (lf 10805788698) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1827025) (lf 9224470999834437779482) (lf 1827025) (lf 1827025)) (lf 3473693))) (node (node (node (lf 42334217805837) (lf 3359067) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702859460773) (lf 8043564129339985739806) (lf 134702859460773) (lf 134702859460773)) (node (lf 5436448841) (lf 115457848393748) (lf 5436448841) (lf 5436448841)) (node (lf 140203907735727) (lf 7748542345840383574084) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1253401) (lf 783705503086960656) (lf 1253401) (lf 1253401)) (node (lf 1126004373065261210) (lf 9372080992216517935150) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804250415315) (lf 9076473702282449567758) (lf 135804250415315) (lf 135804250415315)) (lf 9445854497302812229816)) (node (node (lf 1318945) (lf 5829873768000938803216) (lf 1318945) (lf 1318945)) (node (lf 2105521) (lf 141300532838470) (lf 2105521) (lf 2105521)) (node (lf 6241869909) (lf 1098989367538040852) (lf 6241869909) (lf 6241869909)) (lf 3162371)) (node (node (lf 11068316686594672459788) (lf 9372080980121890029592) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1053962173398221003) (lf 11945787425) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1908965) (lf 7453376408669798318116) (lf 1908965) (lf 1908965)) (lf 3457321))) (node (node (node (lf 43432789794827) (lf 3211631) (lf 43432789794827) (lf 43432789794827)) (node (lf 101717107957927) (lf 9150422816960100646942) (lf 101717107957927) (lf 101717107957927)) (node (lf 50033618231379) (lf 13288669254) (lf 50033618231379) (lf 50033618231379)) (lf 16175145137)) (node (node (lf 50031738740763) (lf 783713201077731358) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091067) (lf 8043681238323460374586) (lf 16980091067) (lf 16980091067)) (node (lf 9076798001593970114710) (lf 15570419726) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140204713140411)) (node (node (lf 1315079681447600162) (lf 7526983229984559317008) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 125358554284229) (lf 1157507577135939598) (lf 125358554284229) (lf 125358554284229)) (node (lf 16980353229) (lf 134150485868566) (lf 16980353229) (lf 16980353229)) (lf 3547567)) (node (node (lf 1071961176731410574) (lf 9371657643955939688476) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 121509793849541) (lf 1900705) (lf 121509793849541) (lf 121509793849541)) (node (lf 1117024664621449384) (lf 9224281855247157641254) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3506491)))) (node (node (node (node (lf 1630351) (lf 3342663) (lf 1630351) (lf 1630351)) (node (lf 16174686381) (lf 7600896313666168111132) (lf 16174686381) (lf 16174686381)) (node (lf 61028197523471) (lf 1071965573770756166) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980517093) (lf 15570878534) (lf 16980517093) (lf 16980517093))) (node (node (lf 97316511015053) (lf 3375481) (lf 97316511015053) (lf 97316511015053)) (node (lf 3825639465) (lf 9372080983420424912926) (lf 3825639465) (lf 3825639465)) (node (lf 102762974726248130400518164) (lf 693631310173995020) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2023543)) (node (node (lf 51129237020685) (lf 1116988373153112110) (lf 51129237020685) (lf 51129237020685)) (node (lf 17114325179) (lf 9372026966613175435342) (lf 17114325179) (lf 17114325179)) (node (lf 67626206978075) (lf 1071984264193359886) (lf 67626206978075) (lf 67626206978075)) (lf 16980599029)) (node (node (lf 26940786663461) (lf 9371765723749927010320) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595147973) (lf 17248878612) (lf 128106595147973) (lf 128106595147973)) (node (lf 17114587295) (lf 130852219371546) (lf 17114587295) (lf 17114587295)) (lf 3293463))) (node (node (node (lf 1812045835) (lf 3162451) (lf 1812045835) (lf 1812045835)) (node (lf 33538661834789) (lf 9371927859933582409756) (lf 33538661834789) (lf 33538661834789)) (node (lf 122609439662223) (lf 9396355084) (lf 122609439662223) (lf 122609439662223)) (node (lf 1957999) (lf 15973810286) (lf 1957999) (lf 1957999))) (node (node (lf 47830836387863) (lf 3441021) (lf 47830836387863) (lf 47830836387863)) (node (lf 67624059232283) (lf 9371765740242601426990) (lf 67624059232283) (lf 67624059232283)) (node (lf 52232641470487) (lf 137448349712396) (lf 52232641470487) (lf 52232641470487)) (lf 1144050661371592886)) (node (node (lf 52231030431771) (lf 1117005965339246659) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564857) (lf 111061479989322) (lf 1564857) (lf 1564857)) (node (lf 122610245066955) (lf 11945787412) (lf 122610245066955) (lf 122610245066955)) (lf 9445881521099733975230)) (node (node (lf 128105521160357) (lf 9297861658262689251352) (lf 128105521160357) (lf 128105521160357)) (node (lf 50032947060747) (lf 1157562553523453978) (lf 50032947060747) (lf 50032947060747)) (node (lf 1810641) (lf 107763145932836) (lf 1810641) (lf 1810641)) (lf 3178789))) (node (node (node (lf 112710479126669) (lf 3408225) (lf 112710479126669) (lf 112710479126669)) (node (lf 1098981675319574692) (lf 7822230222052832739358) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 5436416017) (lf 882787999464062998) (lf 5436416017) (lf 5436416017)) (node (lf 1144046262788374734) (lf 1044946177512521798) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10330573028833030774806) (lf 927820693310562320) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4094124085) (lf 9372026952319524274228) (lf 4094124085) (lf 4094124085)) (node (lf 122609976631495) (lf 1044919785474965518) (lf 122609976631495) (lf 122609976631495)) (lf 69827377979483)) (node (node (lf 270353) (lf 6641530507245635469328) (lf 270353) (lf 270353)) (node (lf 581699) (lf 17248878728) (lf 581699) (lf 581699)) (node (lf 8389369941) (lf 7748326147769501958166) (lf 8389369941) (lf 8389369941)) (lf 3227907)) (node (node (lf 12684992677) (lf 6641539521041959993372) (lf 12684992677) (lf 12684992677)) (node (lf 128657491869899) (lf 13154656324) (lf 128657491869899) (lf 128657491869899)) (node (lf 2007269) (lf 108862791794726) (lf 2007269) (lf 2007269)) (lf 3457325))) (node (node (node (lf 9961593105864873598986) (lf 3342703) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 105015642841239) (lf 7600977379558972555294) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410953392339) (lf 15973023854) (lf 120410953392339) (lf 120410953392339)) (lf 68727597867061)) (node (node (lf 10404369013426366930954) (lf 927828389891694622) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12684992669) (lf 8043735281518988918842) (lf 12684992669) (lf 12684992669)) (node (lf 8120901717) (lf 137448483930126) (lf 8120901717) (lf 8120901717)) (lf 140204578660539)) (node (node (lf 98967590600869) (lf 7527028265980833103888) (lf 98967590600869) (lf 98967590600869)) (node (lf 12027664488512367419458) (lf 17248141326) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 8523604059) (lf 7453376400973216923670) (lf 8523604059) (lf 8523604059)) (lf 3211535)) (node (node (lf 3288719405) (lf 7600833263271384809500) (lf 3288719405) (lf 3288719405)) (node (lf 121509793849485) (lf 17248927854) (lf 121509793849485) (lf 121509793849485)) (node (lf 9150666052578913616040) (lf 115460666966066) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3408193)))) (node (node (node (node (lf 891803995751956616) (lf 3457353) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 1466419) (lf 9150422815860589019164) (lf 1466419) (lf 1466419)) (node (lf 114912858300615) (lf 1071967772794011722) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980517037) (lf 137452242026566) (lf 16980517037) (lf 16980517037))) (node (node (lf 7674638256168252850316) (lf 3473785) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639513) (lf 9371864816135868874792) (lf 8120639513) (lf 8120639513)) (node (lf 134704470319301) (lf 90169349013516) (lf 134704470319301) (lf 134704470319301)) (lf 69826975031351)) (node (node (lf 103914386186381) (lf 837769590745808950) (lf 103914386186381) (lf 103914386186381)) (node (lf 17114325167) (lf 9372081013107238862932) (lf 17114325167) (lf 17114325167)) (node (lf 67626072694859) (lf 882787994900283412) (lf 67626072694859) (lf 67626072694859)) (lf 2089087)) (node (node (lf 1333096279248805926) (lf 9150503874056812068880) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 114912455598217) (lf 10805755926) (lf 114912455598217) (lf 114912455598217)) (node (lf 761945) (lf 7305793443383040573466) (lf 761945) (lf 761945)) (lf 3473689))) (node (node (node (lf 5033385995) (lf 3293523) (lf 5033385995) (lf 5033385995)) (node (lf 33538661720085) (lf 8043537107742221467678) (lf 33538661720085) (lf 33538661720085)) (node (lf 8781587041621250719886) (lf 693632417067646990) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 62129856700463) (lf 134156391448686) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1252047977422454807) (lf 3359103) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 11585104751533025091610) (lf 7822347324439237607470) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 65427317907527) (lf 693632409685622798) (lf 65427317907527) (lf 65427317907527)) (lf 113643749955258445950812216)) (node (node (lf 86441664369572614550765582) (lf 1144031961552699427) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548473) (lf 141296640524300) (lf 1548473) (lf 1548473)) (node (lf 138003407855819) (lf 14093533204) (lf 138003407855819) (lf 138003407855819)) (lf 1056895)) (node (node (lf 8560118009301034123428) (lf 7527046284777389129752) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 58829174300683) (lf 17248321572) (lf 58829174300683) (lf 58829174300683)) (node (lf 2105561) (lf 15570599972) (lf 2105561) (lf 2105561)) (lf 3326245))) (node (node (node (lf 112161729937549) (lf 3514795) (lf 112161729937549) (lf 112161729937549)) (node (lf 31339772796951) (lf 8043600158137004769310) (lf 31339772796951) (lf 31339772796951)) (node (lf 16174948559) (lf 801725405194502170) (lf 16174948559) (lf 16174948559)) (node (lf 1144045712696787118) (lf 9224471024023693590598) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 7969822190145161576584) (lf 963853888912646168) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4094074925) (lf 7896134305132256542774) (lf 4094074925) (lf 4094074925)) (node (lf 118211661586583) (lf 7748380186566983991310) (lf 118211661586583) (lf 118211661586583)) (lf 68727731871803)) (node (node (lf 1319057) (lf 7600761199080276983824) (lf 1319057) (lf 1319057)) (node (lf 46734412161093) (lf 141303619846260) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369885) (lf 7231871356900223533078) (lf 8389369885) (lf 8389369885)) (lf 3293443)) (node (node (lf 61027123585063) (lf 7526983236581629083676) (lf 61027123585063) (lf 61027123585063)) (node (lf 42336231399437) (lf 17248600134) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443547813) (lf 130853024677926) (lf 16443547813) (lf 16443547813)) (lf 3162419))) (node (node (node (lf 96217938927759) (lf 3457393) (lf 96217938927759) (lf 96217938927759)) (node (lf 135801968418967) (lf 8043708244528061857822) (lf 135801968418967) (lf 135801968418967)) (node (lf 14631469267) (lf 909824990391124018) (lf 14631469267) (lf 14631469267)) (lf 139104933028069)) (node (node (lf 120409073885339) (lf 981871586225709086) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228341807) (lf 9371927876426256826426) (lf 4228341807) (lf 4228341807)) (node (lf 8120901657) (lf 9002893891570336563214) (lf 8120901657) (lf 8120901657)) (lf 1144052860663316666)) (node (node (lf 125356406571173) (lf 7527046280379342618640) (lf 125356406571173) (lf 125356406571173)) (node (lf 118211393167559) (lf 909805198712061966) (lf 118211393167559) (lf 118211393167559)) (node (lf 6376054815) (lf 9002956946363166375958) (lf 6376054815) (lf 6376054815)) (lf 3440913)) (node (node (lf 3288703017) (lf 9371720694350722990108) (lf 3288703017) (lf 3288703017)) (node (lf 14027432077) (lf 17248993398) (lf 14027432077) (lf 14027432077)) (node (lf 8255266891) (lf 135251876560946) (lf 8255266891) (lf 8255266891)) (lf 3522881)))) (node (node (node (node (lf 11342651529) (lf 3244363) (lf 11342651529) (lf 11342651529)) (node (lf 1378133375436873762) (lf 8043699236229295472668) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 114912858267791) (lf 141302815146066) (lf 114912858267791) (lf 114912858267791)) (node (lf 15369609389) (lf 134153975529546) (lf 15369609389) (lf 15369609389))) (node (node (lf 46731190542357) (lf 3219847) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622839) (lf 9371729710346070769708) (lf 16711622839) (lf 16711622839)) (node (lf 990910679573217476) (lf 107761535320076) (lf 990910679573217476) (lf 990910679573217476)) (lf 1684415537855774774)) (node (node (lf 8117414157133615939724) (lf 1144014369366392867) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516153) (lf 9298239996915272777818) (lf 516153) (lf 516153)) (node (lf 104576584825608357357961290) (lf 882790193923571732) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 115457138711704186097745982)) (node (node (lf 92919941079177) (lf 9372062961325334003728) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035209) (lf 141302814654486) (lf 128107132035209) (lf 128107132035209)) (node (lf 1056849) (lf 9224254827052323602458) (lf 1056849) (lf 1056849)) (lf 3244315))) (node (node (node (lf 42333143932939) (lf 3359063) (lf 42333143932939) (lf 42333143932939)) (node (lf 103915996995749) (lf 8043555122140730982430) (lf 103915996995749) (lf 103915996995749)) (node (lf 5436465229) (lf 127552879394830) (lf 5436465229) (lf 5436465229)) (node (lf 13503584177088541573198) (lf 137455329034356) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 118209782161559) (lf 3506559) (lf 118209782161559) (lf 118209782161559)) (node (lf 138001528610995) (lf 9371900848231422787630) (lf 138001528610995) (lf 138001528610995)) (node (lf 103367511432038939215151126) (lf 6124994650483552600078) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 136905775554777)) (node (node (lf 8191075032088930599054) (lf 5756068777307456864272) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1515697) (lf 1114145) (lf 1515697) (lf 1515697)) (node (lf 9224371956933029675210) (lf 16509747220) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105599)) (node (node (lf 26941055082509) (lf 8043618169236979400728) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291233316286277107722) (lf 11141390374) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 9445732885817342951584) (lf 137449960325156) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3309863))) (node (node (node (lf 25840603766799) (lf 3228003) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424633258023) (lf 7600896314765679738910) (lf 65424633258023) (lf 65424633258023)) (node (lf 16174948553) (lf 11141185574) (lf 16174948553) (lf 16174948553)) (lf 1657395039200477232)) (node (node (lf 50029859676187) (lf 927827290380328988) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107741) (lf 9371927874227233570870) (lf 8389107741) (lf 8389107741)) (node (lf 8191327264458147414166) (lf 107761669537806) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 13946306041455445884986)) (node (node (lf 1351717) (lf 9150287701274697891856) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 9395511308) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832853149) (lf 111060741341206) (lf 14832853149) (lf 14832853149)) (lf 3416479)) (node (node (lf 131404458746023) (lf 8043492070646436053020) (lf 131404458746023) (lf 131404458746023)) (node (lf 12249052440094493409292) (lf 17248632906) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 136905372803241) (lf 7231925408891845099558) (lf 136905372803241) (lf 136905372803241)) (lf 3326259))) (node (node (node (lf 13892968591) (lf 3178869) (lf 13892968591) (lf 13892968591)) (node (lf 7010591510958326464662) (lf 9371900839435329765406) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51132995625029) (lf 127556905926730) (lf 51132995625029) (lf 51132995625029)) (lf 136905641074869)) (node (node (lf 981886983952629915) (lf 954855485616750627) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228309023) (lf 9371873843126332932172) (lf 4228309023) (lf 4228309023)) (node (lf 14564384921) (lf 9002902898769591320590) (lf 14564384921) (lf 14564384921)) (lf 68727732084829)) (node (node (lf 1324087979945549858) (lf 9371720687753653223440) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1646665) (lf 1157555955648282638) (lf 1646665) (lf 1646665)) (node (lf 14967070935) (lf 6567788572444494970906) (lf 14967070935) (lf 14967070935)) (lf 3178773)) (node (node (lf 7583703081) (lf 8043564128240474112028) (lf 7583703081) (lf 7583703081)) (node (lf 14832738445) (lf 17249026170) (lf 14832738445) (lf 14832738445)) (node (lf 16846282987) (lf 115461874925636) (lf 16846282987) (lf 16846282987)) (lf 3260741))))))
set_option maxRecDepth 524288 in
private def p28948 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d0c0b681690bdd2b561aa84a68f971d9c3e54ac9836205ca550c35f094d201673d880481e71cfc3a18ae30e822b942db85b101e617442e385cf184a19b42538adc94b30804228865e85b30b643864a0985be155c35d870d137b22444c7c8ad115524863da880190962002079c0f30b891e6e0b482508e9b1d9c3cd454f8b9e1712079c74d067a153c1a185c30e861d042fd898f0d120924343866b0e7e17f42fc87450b6e16c449085e70bca26f424f83fd0c5a03cc56a49bd807619ac19e8335092e08a4163802301b61cfc3a18ae30e822b9439a85bb0b6e0d241a180d9074a26f40a6829709ee1aec44888930ebe1d843d288ab10ea296407b8a090aae0b7c0894a598e7e1d14570874115ca1cd456f84790a960ddc3868adb064a110c32f492198463c6c42ec003169d1d362e187430e8217ec2a7898f0d0e17f439f87450b7616c42d48347067a074c78e862d0802125c29f8adf1852305428b8c1e8a9f1cfc3a186ab0bfa17e42f8891f15c61d04572892115922964335866d0a9e2b745498c271846170478d885d0e9a221c005800f0d3e2e7c25d8c0c952717f42e187450e861d042dd85e70bca05a4781862c94b329640af873f0e8a2b843a08ae50e6a00ec0e88aa103f60b740e387cd0f9e1d7c3b1887311621c342cc865e94b32b242fe85c30e7e1d0c3a28ae10e822b9439a85bb0b620d2419e81211412155c16f870d11561d7c4398bf50d0e2964781862d15aa05a42248a9303fe197a564c5c30e7e1d0c571874115ca2b243448bbb8cde2fd252cc7430e8a17945f5454f8b8600ec39f874315c61d14570874115ca1cd42db85b1131e057c0e88aa10c5a07ec16e81c707fa1f3c253876315ba22c4336854f0e19263e39f874315c61d045728343067a0944564866f17762e441188225180103ce39f874515c211243a08ae50aa600ec3a18ae30e6a16c41a48343067a1a241248f231412013408e898f029e080411480f701e63c6456f8a59137a15c427b85a110a61d8c3bc8877010e196c02e8f1a9e47154c39a833d066a052c16f870d11661d943d4811301b60b1c1144f2186b21fee2e087fb1e3f227442d4f1d8e7e1d0c571874115ca1d142dd85b1068e0cf40e986250c5a17f42f2840106be1a1c56e866d17e93c6e39f874515c216ec2d48347066a18bc0f38439155e18dc56d4f198b6e0d241a180d5000a036278bc2c104513c561a8803507793c4e3a287410bf2188a41ac46d0ea7000441a886d0ea53ad616080fa83031ee40c04ba98e821cfc379853b17511f063e08eb506e53c461a383350022002c0f04f0f8bbe1b2a786c20b02d206d24facf0d05aa0b444fa4f0d93da0b7450c4f0988b63c2277ec5a90e7e3bf2785c15302393bb677685789e130d7c1d24eff88aa16047808eff0b7e0f0c783c50106d13c160c281b49e070d7c2b084009e0315642ad83688fdf1fbc1954eff88aa3bfc2df4eed9dda0caa77fc38d08693bf621a843b0c02194277dc76710b13be63b088929def1fbc77ac8ad0f993bce0c281e090ab1d9442a85a09de30b742a981c707be1f44414c85710513bbe3e7887911613bb63f688b7917222da3c5c89f0f153bae0dc8015074d3ba60788ee790661e7e444879e9dcb172c1b34ee38bf618aa770c2bf1dbf09b41144edd8bc61b2a76dc5fb0c4d3b6610582e902d2074a769c1551da616dc1a54ed78b8e171209ec15102792f2e5e58bc906953b565df8bc106952e2e5c38b8b06953b4e0aa80d6914b0544186813c8f471e8c42588a49da322243b847218e6e15d43904ecf895e12ac2d04ecd8e461ac23f1c8b90fc53b2e2ff85c48af31cdc2bc87209d931cdc3904ec7915a1e92762c32b10ee21e43f94ec39112228241fc8b9107d3b063dc817c9d7f21742e04ebd8f7a1e36436878c96df07645b7480d9096203275dc74f0f3d3ae600181b88ebb1d743e04eb78f820dd475ac75d101d201e3a6834f100e0dd2756c3531d591dbe44f876e9d670d3c0ad87450e8617942f3837f031a0dc40be87db901a212c3df47558fb61d54758c75300013abe1a984b11d5b0dd42368eab900e227c418481f9112207a754c35d0e931fec3a487478e8e0002749c15b1d251ede3ae87b69d4f17442e24e9d8e8a1d0474e4ea587d60da2235c35308d53a8e73d882e9ceb000473a81668eff22743bf40ef805e041c0774e8582b63a1241bc84b106d218643085c09d431704235886190c23a7e43688348f7317043dc889f10b93a761f486229d370d4c236821f1d3320dc42587dc9d0b07640c04ba997523a1274bc15b04be3a2e2e08e8b043d3a5608380a88437086c3ec874d0f7205fa749c25f043d3a4643085c09d1f22743d74e8d84660872745c8611d1321b43ed474f91121d3a743c01d01312c4634a8b109cff39fc1e04e859d061712410c84b10413a0e2e38bea8ea30efc40f87511d031d3c0004e7f9cd6207a73ece6d103939ee44e87fa9cf31d0c39f84d50d5139de0c08e719ce21ee25d4c60317be39dc5d447598b82218c3abc7590eae000273bc03706a217c40ad85c110c61d643ab815b000139d63d7889d0e8d39ce1ba88071ce31d343a5c74b000139be42e8e6d913e201a735c75110bf217c2e044d789ae11e2734c88910bd399e44f87b89ccb0d3c1a88c0a9cc7056c5e04e6182b6060272fc15d0435) (q (ReplayFast.packedGroup 6 0x540a281b9036a2a2c2e68b5b0bca2c641bc80af161e01845b34c278e7e1d144ce8f19138a053401d8a9903fa309c5488eb90ec21ddc0458085088a01745878379160d3ae60fe873f0e861d14592829709ee053439a87950f8a224c06780ab1852065c35c81790d1e2eea614c7450e7e16a41a4833506f2003c5878b39028a01845454c278e7e1d144ce8a9903fa3c644e28b810e862c9414b84f7029a00ec39a8003000a0024003802b1852022c3bb87610f2a224c61380ce98531cfc3a28f19138a1d0c2dd85b70b6216a41a1833d089611140b68b0f086a0fac1d185e70b921734611c251094e2b3c0508b1497031cfc3a2899d0e862c9478c89c5052e13dc0a687351852308c222844f161e2bec1bc80d116761e6400280070eca2e0444c8c27984e2eea614c73f0e8a0d1c19a81f303fa2b0c54c81851676000c0f04c278d1e1ae2611c73f0e8a26743a18b251e32271414b84f7007630560a680d1011630063ca88950eed2eee3a2873f0b6e16a41a1833509ca0a1c58c80b101e52d6e3a2873f0b760d241a3837b00122c3c04c899d168b018459c4b1b8b9a1792583c73f0e8a16ec1a38349013226742db85a9088a113c2258b0f15f605b421a83eb07491f8645c87e0960b0d241a185b701a92c0e2598b189603215c3cc4aff85be0452575c7450e7e112421f8b0e85b319bc16c4ac5958a2132571c5a115c31e5444a885095bb1d8c3bc4acd8f5604d2562c8b90f5525b6068896d0229221e44f8886956b067c555421b82b6086a555c5d702e92a7e3a187410e7e2ca434a8b1c952f1d0439f85a9066a0d240a28a8f0e862ca439a85bb0b6e0e8c5be8c07181a2e7c57e81330706168435d8ef910a12a4e1a38343067a0cd400380111da52a463a287430bda2d3a546c7450e8616ec2db83a50bc929fe1a1833d049129061ce836494730d74490816494431d143a181a70bcd267e23781028ecf1d9c3be48118e861d0434445ef8b760d241a380270135166e3a187450bcd0a062e687450e8606842f341ff8502097c07941fb90b617020b6c7430e8a1d0431481fb0b3605b42e78ed90bce2faa0b6c1fb0e821d143148347067a07fc0e9873f0e862c1c3a08b090cda2c042cd81fb0e8a18a40b6862315262faa0ffc59b03f61d043a286290e8607fc0b4816d0bce30922cdc7410e7e1d0c5838b09159a20445dd41ff8e821d142f7862883f71d043a2862903a2267c0fd881117e907ee01d87410e8a18a40e881ff133e1cfc58287350b7616a41a3833503f6173c3118f130bf617f42cd8a21009a26640a7820108a2022c001877b03ce10e43b28ab515fe21ec32dc6370cb507ee3a087450c5207440fd499f8e861cfc583874116120d0c19e866b0cde0944566496d8f4a22b43c941ff8e861cfc5838741161207fc337896d159907fe3a087450c52074439f83470686267c0dd81ff152d267e3a087450c5200ec39f8b050e6a16ec2d48347066a171c3118f130bf617f42cd8a21009a26640a7820108a2197c43d87650ef6021c02e81e708722ad40318afe8b371cfc3a08b090e6a16c42d4833d066a052c2ab82df0e1a22cc3b287a90226036c163854515d6038458141ff8e821d1431487430e7e2c1c5848b050e6a0a540ff899f009a28842ab82df14121c342cd88b10cbe270e3b18876933f1d0c39f8b070e8a2c140ff82950e6a16dc1a483431332114432f88750ec2224c35d84f701b2270a4b6c74106861d1431481d1067a18b633582508c5318b42e186288bdf0d1c19e81d283f70d0c19e825080ef02ac07980ad00f20a343a287430e821cfc39a85b106920cf403b866b0bde2a3c5458a8d14121aec4f3889302421d8443a865f03f60804520804d12d917be03b866b015603cc056807901620a342db85a906920cd40a281410bde28e411480f914a6267c381847894a71d0c39f86aa947303cc3a1873f0d56000c0068b45167a097c5ad499f8e861cfc39a85b70b6216a424f84e106aa2c6c4c5c6bb0712225c4b8c879102d20463a187410e03173c34445ef8e861d042e7868680ef02ac07980ad00f202c42d48349066a01dc2f78701028917be1bf87450e861d0439f8343067a2a3c5468a7f0cda02845ab8c2514a6171c2f781b104a11c0607987430e7e000c0068b3d04c61aac5ad45218b8e179203cc7450e7e16a41a48335089a113c2208a8b133a2c3c03c814480ef16dc2d884a709420a343a2873f0b7616a41a48347066a148403b8145151607fc1008a3912da006c04c40778e8a1cfc03b8a8b03ea0804525807312d901de2db85b1094e0d543a287430e7e0e2440b8763112e1c0459281f504022b1403b899e8e0316dc2d487450e7e1cd435d86b90d1e1c0458c8703801e1392380c7410e7e07d40fd81ff04021c0433789a100ee2b1a380c73f06860cf43808077131625fc3cd89708e031cfc1a1833d15562a7c3cd8a908a430d542d48349066a1c0429081448e031d1439f873515160e2432f8815112a21d2290c05d08ca0d54146814d0e8a1d0c3a0873f0e6a16a41a483350282036c1c48811102a205c3b487610ec6211c3bb8875112e022432f899d164e2c9458c8add00f21aec23787010e062c3c590856d0a412b7e1a383431d712b7602e828d029a1d1439f87350eee1fc4044832b133a0bf403b8ac295ab2b541c44adb8e8a) (ReplayFast.packedGroup 6 0x119438488af0ec220ec246809f0f99044639f87430e8a2c943a08b2702d202ac16f85570b6e0d241a187cd09de052c14b809f02210b162f782c50e8a1cfc2478b210a7205a405587450e7e16dc2d4834906860cd40018009028a137c5458b19015e1f322f7c7450e7e0b140b4848f164214e438187450e7e17bc3c98b148bdf1cfc3a18745164a0d1c19a833d068605a40558ed3138a0a5c27b814b013e17bc56f47938e7e1d142dd8347069201c404d899d02d202ac2db8b371852010c784816c8e071cfc3a28347066a0cf41a180ab1da627142dd834900e2026c4ce85b70b522a445ad8b4d09be2c0c5a3448f8a120b1408281010a120b1406d8169015604143a2873f0b6e16a41a48343066a123c53f80fd028a03543c989c5013a2b3c11080f301622c643a1873f0b6e16a4355870294ff0cf419a82c28f2705a405587450e7e16dc1a4834301aa1e4c4e2448f8a121d0439f8a7e858b05a405587450e821cfc2d48349066a0504545848f1642037c54c89c5015a03cc3c9809d159e0b145d78a7f8c061bca162c7410e7e1d14593833d066a1b3436b8af904420b123c9c73f0e861d14592829709ee1d0459382df0aae18b60a5811182221e942f7c75f0f260342247c16901561cfc3a285b706920d0c3e6848f0e7e1d1419a85a902d202ac1a4814115161d042d880af163217bc53f8b1508de150c30186f48bdf1cfc3a2848f0c5a17bc58a8a7f813e2e0a247c73f0e8a0cd42d4816901560d240a08a8b067a04a406e8af914fe2c5454c89c5013e123c36682c6953305a40558b0494ff1cfc3a283350b5205a4055834902822a2c06e8af90c5a16dc1a189bd8bde1f3606a89c48bdf1cfc3a283350b5205a4055834902822a2c3a08b270e862c9439a85b70b6213dc14b80af015a2c64079846f09c2150c34786cd0b8a17bc335866f093a2b3c2ec822114fd17be16f85570e1226f435b448f8e821cfc3a28b2705be155c0a580710e862c9439a85bb06920d1c33684ef0e1222ac45788b30ebe1d843b28793109e20ec3d485a1091e2bfc1ec816d07862c3c2228441133a2bec04d85ef004a2a644e2829501a118b619e83350c060b1a0b4c7410e7e1d1459382df0aae1d0c592873506860cf4561875f115605a416c870d0c5a2b3a0b4cac30ebe22ac41287410e7e1d1459382df0aae1d0c59287350b7616dc2d885a9159a05a42e9870d0cd619b458a87cd02da188c78985fd094e0d541c8843315d60f7c4b6c043003a26723e6c7450e7e1d045938743164a0b7c561875f1156155c39a870d0cda2c5433581690b6e16c455041c38bb20d9a0b4c73f0e8a2d4c0e18169159e02744b641c3959a1d143a185ed000a2e7a0b4cacd02be2b0c3af87cd0e7e1d140b48aa700061d0439f8745164e0b7c03885bb06920d1c04b899d008207e40e14b53868e0d0c19e833517152c6e3a2873f0106010455381691e3200aa566cac30ebe2c6c3358b3b0e8a1cfc56f8b150b760d1c1a48071013626744128741164e155c2db85b1159a129c1aa835f02da010c22583de96371d1439f8ac30ebe22ac583c741164e0b7c2ab87350e192b3639f874506920d0c2db80d9138a027456785bb068e01c404d899d15222b340b48041154d2b7e39f874511561d0459382df0aae1d0c59287350cda1c32566c071166d2b0e39f874502961d0c59287931e32271427b8297019d25b678c89c4911f05342ab809d15fd1f1e43c87c68f5705344b647958e861d0424b86868ef30cac06787f10ed322543ca42fd8fe20caa03fc5cb0bc901ee77b832a80e301ec03f800b17361cfc3a2807b1e32271403f8071151601d4587857b00e62b0c181800f001a002c02e8743164a0a5c27b814d00761d0459387350b620d241a1833d066a2eec056868f01e61ae413f888f11221da43af87ab0f4a04d406d811d1462155c06e8aff15f202741108ace80ff1d0c3a285bb06920d1c04c801d003617b45f5407b8e7e1d1478c89c50e8616dc2d88343067a2e04613807b00462fac0d885e50b92172c611407b984e1cfc3a2899d1e3227145ad807b00fe0bf45a7840d8e8a1d0c39f8347068617942e185cd1e0a194217ecb39168e1d1439f85bb0b5210ec5a9840f161d01fe3a28743068e0d0c0068adf163606d203dcc2717021cfc3a2899d0e862c9478c89c5052e13dc0a68741164e1cd42d8834906860cf4206805d0016003403f8b0f088a0bf4561807b151615ec3bc832103f22a9c7868acf0cde027435d8a31111e04743b480db15991de639f87430e8a2c9478c89c5052e13dc0a6803b0e6a0d0c19a80870eee1de43b082ff160d0bf639f87430e8a2c9478c89c5052e13dc0a6803b0e6a0d0c19a81f3010e1ddc3bc876105fa2c1e44980f30d721a3c143407f881a003402e8c270e7e1d1478c89c5133a053401d807d00fe2a2c561830303e602143bcc73f0e861d14592829709ee05343a08b270e6a0d0c3bb87790ec21d8c44987f30d760cac33782dd159e3c34553440d8e7e1d1478c89c5133a309c5ad85b70b760e941a38335160e10347798efc881b309c39f8745133a1d0c5928f19138a13dc0a6803b0e822c9c39a8b0f16ce2b0c32a806303e62dfc5b98087081a10143bc8b790ec60fac429816d0aa616825b3c347066a3bca5adc7450e7e1d0c2d48349068e0d0c19a8013001e))) (q (q (ReplayFast.packedGroup 6 0x2d3c39f87410b760d1c1a48099134200843a287430b520cd42f68023087600a40c281e880531d0439f8b1300e22b1c31b85ee80471d143a1840d0bd900863a285bb00520de401084431df9008601481f50c5e0de4038873f0e8201cc4d084510402053c3a18b290e6a0d242db85a9066a00140118021028a2a6c4e38a8f052a13dc32e887710f2225c3cb86b9019e1a3c22444438e8a1d0c2dd85b7068e0cd41d383a50b963bcc2f340298e7e1d0403989a1162600a42218f110bdf1d0439f8b130e8a2b1c32a806316fd110e3a0873f1626110c03989a1069216a419a8145168a2a3a221c02900e2110c39f874100e62684100814f0e6a0d242d48335000a051454780610cba13be044887b021f215c3bd4073869216ec1a38e8680531d0439f80710e8616dc2d48347066a18bc31b8ac703d22a4c0c48011002a271c57286ab005100963a0873f0e862ca403887350cd6009478c89c7029a0a5c27b86bb112622543bb810f007601cc00e89a10402114404541f58b7616a41bc843a803b1d143a183490b760d1c04c801d003617b2039c10f00761d0439f8743165219ac78c89c7052e1cd427b86bb1126225443a8777029a01c402e8487134201cc03a8ac7162607d4221865a890f08042288086821f1d0439f8743165219ac78c89c7052e1cd427b86bb112622543bb814d00e2121c4d0820108a2043c02e8088821f1cfc3a08487134213bc0388451067a16c41a4812114661d0c594866b1e32271c14b873509ee1aec44c88570f32224c44a8851029a16a419a8b39166e2cec067810f015616840a28133151d13be03882010e6a1d0439f8743165219ac78c89c7052e13dc35d8893112a21d4228865d0c5e1ddc0a683490b7616a41a383350012001c00280030112051421d81e9151e2c4c0358ac6890f0d242dd834709de026a224c0af02db139458e411d8e861cfc354402989ca05b2012c33d0b620d24012811d0b9e19ac3a0873f0e862ca403887350b520d0c19a8f19138e053414b8b4f0012001c0028003028a2a3c2248afd089a1d945c78b9f06aa02bc0568811152e00a458e8ae5090e09fc58b8221133d11265a7800500121d0439f85bb0b6e16a41d185ef09be1d7a012cb4f0e821cfc3a18b291e32271c14b8a330cd601c439a83490b520cd4004800500060514547802515fa1d945c78b9f16fa0d5404f80af024a00a458b8b1d175a11bc07e40258b7616dc01283a280531d0439f85b70b62127c3b08b16804b1d0439f87431652009414a8297153600a44e340258e821cfc3a18b29004a271c27b83910bde052c33580710e6a16dc2d48b8f183e1aec04f889311322c5c44a885706be21443cc8b09019e11242aa80ab1d9e137c58e4025872217bc0a585cf0cd61d0439f8743165201c439a8025134208042288c1f181a1e4c35a88930d0e22541af87771612010c04547938e821cfc2db85a90d1e12c426e8b1c8ecb1134279898a8ec706f402c4761971e301c2418c1e8ebf303460f8b9f09662c72381c6af02d91ade2e485c48c5b155c57f848f0e1917be2ea879482db1d0439f8a9f02da2c72247c8b3058b215c3d4416d81622e820b4c5d50b8901e603c8a2f1436039c4f3407980f229ac06f8af682233b1432f407981c20374544407780ee2584023897e80ef010c02289f680e31d1439f85b106920cf40388077024228c203bc0710e7e1d142dd8349068e01dc04d899d00f205b40218b3680f31cfc3a18745164a0d1c19e834300ee16ec1a48071013626741628741164e01e4088866d0cde2c545678f0315222cdc020879b154d044603c807716ad01e62dd8071058a16c420085d10e7e1d0c3a28b25068e0cd419e834302d202ac03b8ed3138a0a5c27b8741164e0b7c2ab87350b6e16a433587950e1a22ac3af88910d6e1a3c2708b19096a2d3203bc2c502d202ac3a0873f0e8a2c9c16f855700e21d0c59287350b760d0c19a8111162a123c54c89c509ee0a5c31687030cd601e40b68f0315f601dc38688ab0ebe224435b868f000e0a1a03cc5bb068e0d24038873f0e8a052c3a08b270aae0b7c0888b15091e01e408980430bdd1c0e0a587410e7e1d14593855705be044458a848f00f2044c54c89c50e862c9427b82970c5a027456785b70b620d0c19e84a704a21764381816d12da0d92381c7410e7e1d14593855705be044458a848f153227143a18b2509ee0a5c31685b70b6202745678343067a129c128814b00f2044c03885bb06920d1c1af8b1b0bdf2674277c003012d01e639f874502222c5454c89c50e822c9c2ab82df091e1d0c59284f7052e18b404e8acf02d202ac39a85b70b620d0c19e87a50f521d7c3b28813116613bc33584a1094e092c1aa85ef02da0d7c57d80770e16088457c86d7164211bc58c80af00f20e222f7c7410e7e1d14593855705be044458a848f153227143a18b2509ee0a5c31685b70b6213bc335809d159e0d0c19e8251094e17641aa87a70ec6209c16283d106ca0e444b683d10b7616a41ef8aeb1e2610ca277c7a90eca22cc39f8745160d123e162816901561d1439f85b70b6216a41a48343066a036c0a08a8b01ba037c57c8b210a8a1bc44de4111858a05a405587410e7e1d1459382df0aae1d0c59287350b6e16c42d4834906860cd433684ef0222036c0a08a8b01be2c842a285410d9a) (ReplayFast.packedGroup 6 0x1ce420642d98e760b62421c7431e1d1fe63a18edc86bb0d341ae46bb8e761aea35cc73b0d71044e0a581128e3b1cdc38e471f8e6e1c7a042c14f01090d6e1a6835a86b30d341ac47078e721c1a0b1c15902c50dbe1a7836e86e70d3c1b9416582b20592045c14f0115021e0a780868cbf1cf432f40d1829a0342066c14d0199032e0a680ca819f053406747098e721c22386c7390e191c1639c87048e171ce438543bd86a20ef21dfc351077d0eee1a883ba87830d441e047e98ff21fa23e9c7f90fa520b642b88429033215c41647eb90ae20623d6c8570f5900063f580008fbf1fac3ef47918fd61e423c3c7eb0f0d1e3e425878e8f0b212c3c2482790f2209a3e7c8790f9d210644a8840902b225440a4849915a2122412c8ad104900e645c8038908f22e4423485190da22023d0c86d0f411e0e43687828edb22243b6484f913a21fa2e0c8630b81168642c85a0909b214c2d047f590a216823f9c84f0b411dae42685a086571fd4195475b8fe60caa01cc76b007100063ad800088d30d4c234446d86a611b209ac149026902260a7808891270574746421d82ba08720bfc15b02fd05f60ad817c86eb0d3c1ba4137829204da279c73f09e511263a084488aa3055c2a8401f82aa007a243c14f090d216e39e8a588133055c04c409782ae025a08dc1530235047e0a9811e828b05440a2414182a20502334c7450cd103660aa80d881a7055406940d582aa03523f8c5fd1d391b2e3a186ca8e671cfc39946c98e861b22363c7430d8d04fe0a8813e828705440a147318e7e1cc2397c73f0e5d1cb639f872c8e571cfc39547158e821c52277c15709dd02fe0aa80be8f8b065c19587f1112a1f123fbc32b0b423bec3fb47a98b821ea442d47ed8fda0caa434c32b0ff21fda21ec08d00ad10de2e08e6910d107ae21e85a7086d07960f2833103d522460ec840f0cb5222e5108a8c8ec317cc3b047d591721f523bec15d1d3503ce07987430e7e1df240bc817080a2de23ccc5f30e321e6243bc5f30bee30623d7c1590f5d21d62e6825090cf12ec1ba465b8066196a079c7430e7e219c58880f290cf1a4434b8ad890cb2ea45e048618a720f3a42ec34f06ea1a74405883b90da222a0b3c15902cd206e43688a28efb1df458648179036205c608481b8816103c6054817880e306210fc15d043d0dc61a783708f5f059c2e08f1f0f5d204e0ac8a3880e31d143a08071163e1b4457848098f822022408c0370ea51f361a78eb71cc11f0644488688f5322743d781628f4b1c6437247998dca1e5673588a08f2705747454181869e056c0c0477d95ae1a4c585477b869e39ca3b8c86108d91d963dc817e83ff2fdc1a3833506860cf476a81ff17951d8638c86428ebf227c433474f90ca170239ac633130e018452447039302264c03589668d6b056c76046818ce225ac03589848ce301840318a468cbb170473783708cb7049403780010e9e1dc232ac14b013e0a4c06845ef8d0217122a8c20d012d13ce2c1873289df118c10a80988913116c2ad85be889b1cf432e44498d06158c38a44438e820a9433d86c68243054c090440d85be1c2a1a4c5cb148102fe05f829d003d04762e88364822b17441b440d789f6161c22a85be8137168456281368053052c16d8041022900960008ebb01d5008614b84f70b422b84066401f89fe035200ec09b003a000c3a0873f004a16dc06b85b1094e2c5c1a4834301b2271c00f8a33013e2cea00fc0250e7e1d042db80d70b62129c58b8743165204743388ad1003e007401d85bb001e2d3c1d28afd15b6008455489a1009e00a208ec02516ad026e00e800300e21cfc3a085bb068e0d2404d89a108a208040a7801d00ba1cd42778a5881af1cfc3a08343003a002c001800d081a01fc2e5893b127a1d143a1833501ae094c14385e70bca04740c6837f09522d1c59e87c102fd035e39f874106920d0c00e800b0b6e000c06b89c7081a01fc3a18ae50e061d0c39f85b70b521aac272440d90ba00720fac5d106cd01fe3a2874300e70e3c03f401f804a1d0439f83490b6e16c41a1833d04a2036400f84a715a2271c5c880a1162d008639f874106920d0c2db80d9138e00943a18b2900e201cc5ab8021167505b61f5805480e713dc2288201029e022c1c4877d0ff2206a014c7410e8a06f43144023813e15443d54021804a1d0439f85b70b620d542458028803f00943a0873f0e862ca42db85b106860cf412884a715a219c458b401d804a1d0439f8743165201c439a83490b7616dc2d4833500422bf422684f3004600240028145151e00746128b7d181a2e7c099816d138e006400f89a1153608040308295162610ec317865d10ee21e444b80730d7105b60a487410e7e1d0c59484f300e2113401287350b6e16c42d48297015e2c74272868f0d72224c44b8899112a21e442b8851102e1e642d0838901a212241aa8029894e2c5a00ec7410e7e16a419a8349004600140a28a8f0292001c00480710e86008457e844d0e8a1cd42dd8347003a17b44d0801f0402271c0b6865d0c5e10ec0f4802882db1d0439f874316520a5c2798071089a1cd42db85a910ee21ec43c8857112e1e5c40c86b9019e0e1c039c68f097605b2011c7410e7e00841a485bb0b520d1c19a8099134201cc00a8013028a2a3c59c8b4f00be008c0f48ac680e7)) (q (ReplayFast.packedGroup 6 0x1d960ad8764902f0d4475047a985aa1fda3a2c25d1cbd1d0e1a6874e8e832bd406e8a2c8e7f3be43fa4437886e1d822ddce911d12397a2dbc3d100b116c677781c48b53056c3dc8e848a4314e41e643478d9e29aa19ec3eb07950cd623d835a8503098444f41638d1e1c7203fc19f02e500765f5801d06fe1d143a18520803b00740ea87450e820d1c19e833502c617445f5807f0b52189431183fd03a60a040f1873f0806205c5eb4431847205920b1cbeb003a07543a287430e8216ec2db8347066a171c2f385e5031a10c444583a503c606c42fc873f1e26189420183d1037a16c40b18bb11d662ee22d8c88b18063acc5e144318f520f4421882810b8e1d143a185e7031a1d042d885f10c4a06f45298bd08b631ea41e88bd108620a041a685b1176d294e0b18bb68f531d0c3a285c70bce10c4140818d0e8218a431181bd0be22f441a68bb702b21ea22d4c01d068e0cd42fc85a88fe31fc410e473f8e8a1cfc593475186a21d424c4c2530456089245ec18d15ed10c600e87450e7e0d1c19a81e303c217e4218864e90ef173c432c5f90b8903ce0ac80f28e0322f4226463393420dd22d8c1591e4116a60f3859b801a078a1acc3d106b10076741801d0bfa171224ec1d902f90d0e019875681e71fec1ad401d965216ec2db85b10b520d1c1a18b63167a1c0400e85fb157e219443b81b50b3617142e7849d01e610e45a78633156e301a079c00f01e521de00480f290cb2afc00e85fb10c9007600e8bfe8e0300742e98b6e8c6b174c2e2401d96522fbc00e8b2910ee1b3407987430e7e18d473c8b5b14a518d6591833501e62ca439f85bb0b520d1c00780130012005421c814501322d3c55d8a4b168a26220ffc98f0fe501c600984e0803b1b34079801d166e00540ff401d866a0cf41a1834717962f7c36682c301e61d0c3a0873f0b6216a473c8a530d5214fc5f282530952145c038877d08da20e43ef8e5f045618d400e870117e918d631a8abc96df17142fd8bfe96cf05742e04b6381e601fc5f54b5b8d5209d42548bdf17fe0d447318e911d3e2f94560c51708d92afe00a80f2957b1b445604ab7983e120461246338e8a1cfc55f8abd0c662ada5abc5f316a709743c94b4f868e0d0c19e833516de3b5259bcbff16471c645fb401d8e861cfc00e8b230cde19b472f87f19d3211aa3d8c7b11cce05fa079cb2901e62fba32ece7102fd03ce5f585c70e8a1d0c2f2837f0fe239945a980f305022f5c20285f5176e056432e40f397d6171c3a287430bca1fc40798b5306fe39947318b4f17ae0dc45b1880f0062000240bc34706860cf419a8eb31da903ce3a1874517d6171c2f385e50fe203cc5ab81b100062cdc5b7881717ad2cde0798b3696af1d143a085bb0b6e0d1c1a183a5036a0ff40e8862881e72d4c3a1874517d6171c2f38b290fe22f5c2dd85a908661d0c39f85b7080a061c00886ab09ca03cc5fb4b538fe22f7a40bc7430e8a179c1a3834302f23acc0da8003102d22f64e188bc969f10145eb4b4d8ba22d1e2fd85c4967b2ca45f74b3b8bfa0fc41e547f197d61fc42fe87450e861d042dd85b7068e0cf42e385e50c4a188c2f383a507e206c40e947f18ba21fc259cc80506e12cde1a38343067a0cd476a4b298e8a1cfc2fc8650836f06ec00381b6964f17e43274b258bfa0f2a2cdc5c70b352c8614f86c8963f15642a24b1d802a079258dc50109f20df258cc53b08ed2c5e1bf85e8877b10141de4b15931e1fba589c4b508d12c4623d850908ed2c3e12f817e961b098c0bf4b0b88f611d2238c47b08e12c2629d8478960f0ce419f824a960b098410f4b0389160d7257fc2e904060d2a57ec6830df12bee12f8e5e931708fc4c54af98a0a035257bc22b02e92bae12f8a9982fe063454c4ae590761ef254cca9902e92b8609180bc94ff12d453f4adf89620dca56dc81f077d2b6615081b895af090c11241af835e09145554ad18a1211aa2a8c45d0aa12b3e23d8476959b151c1ae4879853e1b1a0b1c3591242058a144c40710f10a16144832f050921e643c8370958f175424b8368958b1424254847895870a9c36345318a4e14c42df4aa98b960e3c1b24aa7892e11d2550c08f00a51d263a48358953f101c54dc80d06e92a661158e5e952f0dfc1b04a93901a0dca548c5ff02d12a3e2428468951b09844e34a8b8d66179a53fc2630179296614b87f69493114c1b24a41880a0dd251cc00f0026330a519c2631cc128c63c580bc8f5b1eb41954a2f9cfa0f023f3c7ad0fcd28861e8847b06d1286e2e58ee506ca13e42b085be941313f436349f78a1211b24f3c5cb0b89271e1198e5e938b0dfc23d836690ff21fc2e049bd880e0ef473e837493433aac234499f8eae26763ee8e5e93170aec113497192e20e1a4c3ce5f014211a24c2c2351cbd26062ec817692ff0fec1b4496d862605124b0c4070ef524f6115868a927712042428d24917337142418d28915b20dc3da48ab890a08d4451c4691d32397a450c48310d9227e75f889d910e1a7244cc855117d22562ec836891130d4c00048818582089a43fc83708d121e61de837f07a20d92436c46910c73a8c1ae46998e2e1a6242cc51908d9215e203837490a7270c42647358c7a1cd2010c14d004118b60a5862c90971ce450448178c5e205a011c4f1004519562788654881b) (ReplayFast.packedGroup 6 0x4bc09681290656043c5808a2a80430b7c2ab8451040213dc14b87f70b4204ac0938767090e041c01042ff82a2298c0a9830705fe01e43518ad29e7f2c0408784f51e7d3cee2dc815105260a4451b8a510cfe1fe2791c5b90682054446088b50e3a1a3c363866b0cf23d0275cc5b90b560d0419986a10d923c8c3634c2b82a2054c17a82fb14ae300635180788e370a4c0fe832b1d72043c79d470982a2054c06e86a300f2055c4b5845105a616e40a3844310f226d454386f70cd630ac38488b11166270c42a871b18011a8e2dc85ab06820ccc35186c91e4621e27a0c709150d3cfe2278f3d81a23cee083808a9d7307f475c80d09e7308a435384789e6f19fc5124f358fea210425f4f3382a2054c07380e10dae2792798c15702a225941008a649d3705440a98a6701be285a43ac15102a621d2516c15702a22594228844514ca191452f49a782a2054c0aa89a701be26ca515c487020e0332157c157028e054c0aa8a13145a28ac4ae89ad14520abc1598739052e0804228886910fa1132542ca2b01ba2a124dac0dd0aae2a1a3d6c15102a605544da80dd13591cfe39d829709ee1cfc35c4137815a0a343d6813694d305440a986db0da21d0250cc15102a61b3c43aca1914d1088e13a822504ea17fc39182230d563b3415284fd0b8a19f443a86ca84470aec74d82ed04453cbe1148227062a0a641434a8f89622a3a796cf1d101e0dc249dc55f1e1522e649d88b896fb157c5be4f2b8ea611aa794c2b9044d3c9e1a9834d18f53c963cf80ec81b30a8c28280d89e471cbc5b187328187030c2c581409e430a9433f86ca893700cc00044998932126c1654f1f87d20f3278ec15b00013c6e2fa80351cfd3c662fd86fa9e270f3422983ce9e2317ec38786f89e1f115c3344bad83a2174c74583fd0c4e2eb43154e7f86a2102c73f4f0d90460f02784c53908f13c161f583c897a30c240bb8bd115553c0e01b8405148239f45c14b9b88a62c8c23c8b9b08ed3bde241846a9deb18041e74ef3857e09c411447fb869a1fea750cb3d0b020f323f3c3531d4104d617c82b70fce04d276ec5090b6616ac76e84651dea150429f8ef702a6054475a8ef29dfb0e3c2e585e89de72f240a9800b172e054407d82a9001a003c5df8ef317a93bde77a8ed8900f201c4184ef59dee0f0c77f8ef500163bf477b84031dba142475684b3172d3bfe0ab815300a93bf677e8ef5001e2f5277ec15702a63bdc1e180549def3aec77b4efb8e46193a77cc24315553bde59d8ef48b37055c0a883450666166c0404ef596c200b45b54ef3896609743be4edd9dba055c0a98be30a722e9c0178b6107e20152777c15702a6014a76ecebb1db32f6c01a8b6a9da708c410e4ecf8d7a1a22762cb611d8300c45ed4ebb80062d020dbc341068a06da75cc76905f93ade2e486bd0bd53ace0de81669d4702b45cb47558eaa087a59ac15702aa06340158b349d3b027c04e89209d370aec37a4e8d869a1d5a745c1d102ed2f1607d855f02412e765e2826317390ef62fa83bc98030804228844c89cf0a5c27b80cf18020222271c4e70b4a138a741c58f0289050e7458229114a0c340a184d31d053a2e1898bcb1d0f050c741c58508f139e628d846a9ce71ac435584cb0d95073e0e781cb059107360e481cd059139be18a85890d4e1cca735c2ed089139a621283ca9ccb1c3c37a4e638c0617126e2c60108560f2a694c601079534962598468998708340b94c2988b2309e2c0843a983305744668c2692130fc40e8805691df07440b948cd800e318a3f0c5d902e91f0e3f087c2918f0c642c781429187231c4778c191185231e48488c700d62332484c05f18322422613c15d02b6372a612c4811761308e2c186ef0e5d307e2838503038522562ec8895079a0d9428085810ab21154165434b8afe0d2a60cc06300c22392608c569024130362b28120981705dc1508172980f13e42724c0388be19a25ffc17305d205d25fbc1a102e51f963e787e497eb1aac35884fd0d9524e62c68730923b247449a869712712fbe2c0858708f12fae29b8478869713ec1a54be588160f025efc29f0a9e1b2a5ebc2e501ee3c2a5e8c29b17852f2e18980c30b1605125e1c20b05c60b225e0c48b06b52eee0d085ea97730d140ad833306820cec76a8bb7800e2d025d8c35d1d4611aa5d7c4b31d592eb61768615089222522b3c6250c4e0bb42b387149753115c32482090cd12e862c5813e973f02f41ba8791101d2e6e27c8b918b0e0b2a5c7c7230d512e0e2fb851d07812e061a88e7e8cbb056c12e865c96ff01545bec2ef1e152de614f85bf0d952dce352887896df13f43644b638bfe1ada5adc4d908e91fe615387f8969f3bd40e24b458b120c54353872e967b0fa45924b378a6e0f32594c3fd06c92c8e2ad856108ed2bfe02c8055041a026250dc6610c4d16fe2fd8ed6803b007457f4531803a286a244c01d0a610d2e00e848881af007406b4337803a3bfa165c01d0b7d0b2600e834a849f0b2419682ca849b093c19b824c957f0f4420183ca8e831d045434a1981be286255ec02d0ead2aee40088828f2b1e54371492186b624840b24ab787d60d22535c18d02e9294e21283ce947f0d343ac4a3b860e1c7a3fdc7fb06b9287e50f8a7301ba2ba244fc53b01f9222e4e58a3f01c228ea3fdc1590ff5)))) (q (q (q (ReplayFast.packedGroup 6 0x54c014828d052e0a4452b8a5514a21a8c03c80cd0e8226d437b8a69081a22cc45488b7021215d454086a516ba1c24514410982ae054479e802101ba25ac0a3885508a21c74514868f16b9033619d85b30cf6027e78c87148053055c0a88f3d004203744b582d30f5a051c3ad88690fde0cac3e78827138622d47638b011e7e033438d809f00521fdc08480d080533cf401080dd02a228dc536815712d60b4c2de83450b22042c2268a290bc219a401487410e160d1c32286470ce229da014c15702a23cf401080dd12d60b4c3d681530c2e18544458a730082071c0148e9d07bd042e2c8805d02a23cf401080dd02ae25ac2d581530b7a0ccc317841114ee10e421d83ab0bfa0ddc540857500f21cc437c8f4d14e6010c1ee409f828e008416987ef019a21a445a875b13862b740ab81511e7a03744b585ab02a60ccc04f80870b220104021888b143e188430c874114521c2c7a386cd068e18bc39840cd82ae054479e802101ba25ac16981530896114450f8a290c32222c0208b4e813f1d6c3fb8add021a021a010c155137e027c52a84f70e7600840858157132205445318f3d028e0b14578820108a20334095812709cd0b160a88a631e7a16ac0a985bd068a0ccc1628307060601e455886470cd20bfe2df8730858b05544df809f14aa13dc01082c50216055c4c881470e76212c35d8af51136185c43481f91545027e01082c50216055c4c881551e7a16e41a0814705fe027c59886cb02222bc442185dd00562d5204fcf3d05fe0084162810b02ae26440aa89bf02a2298c0a381530b9e3c445ac80790e6e027c5788201019a21a42cb84f1116a2bbc386867915e9027e0a881531e7a173c7888b591ea201e2010c2c50216055c4c88155137e05445318f3d028e054c194828d052e0a445028a5515961a8c03c857d004219ec33f874115de155c278809f0e1a18b44598041008621545518a1f08a21864578402182aa26fc14b8a55051a28141498a95064e16e41a0833b0b66210c5bc8af10e2a00843a042c582aa26fc2dc833b0b6619ac3368af50e2a0b141468297140a2de452a42c5867616cc335866d15ea1c542fd8155137e16e4162809f15de3a9c25342c582ae26443d38aa303f2042c0aa89bf1e7a051c337859d0b2e13dc0148a55058a0bfc195466f82ae26443d38aa3008207e40aa89bf0cde166460a466f82ae26440aa89bf0f4e2a8c020810b0f5519b65748a550cda2bbc3378acb02aa26fc14b888f02ae26443d38aa3008207e4335810b1e7a16e41a0833b0b660944253815f06be071c5738f3f0fa12ba6335815713221e9c55181f900422bc439c810b02aa26fc79e85b90682051c36582ff1086177454a8ae705263cfc195488f8cd6055c4c887a7154607e40108af1008216e41a0815315d2016c4478a550d96210c2ee8b351529223e0ab899108961e9c551804103f219ac2dc8341067616cc337866d15962bbc12884a702be0d5477847a78cd6055c4c885b906820cec7aa87410f4e07f41008a9515e2210c52a866f0f362b2a3d3cf550e82155c0ab899102a2298c2d585bd00422bc430c8ae90896010c3d38add104e021c1ee805d00be01841d58ab115da192421c47a782ae26447aa874100422bc430c8ae9008605544df834106761e9c4478acb04a207445b040218aae1ce40858157132205544df815114c63cf42dc814702a600842288a5505fe216c43d887d1386043c4348f53051a2a5450287f90d462b9c03c84f50afa21327aac60b0c3a1712085cf3d064a0b6c08582df15462bd430b8af102ae2644228808b021e21ec32f41ff8e1a112c0ff4111840211440884b598b560ccc432873090a7185450c483d88a2214c42d48258896010c3f9882507b912360a88f3d1e222a0c05080df0a9a269c33586790cf6298452684f1013e0a4424640a19e7a2a0c4d38f110cd605440a98af300f22d6433c867b142228042a384f105220284246cb930a36123441e874d01a12d660a8815313a60c1c2b8815712a616e41a0815510ea28642a58705115222c445b89c30e3a1c7c347862f0d92216c5ac8a1495073c443358f3d0b720d040ab815102a6055407080e7128e2bcc03c86db0ade0bec54189e505aa1c1c45488b1116e270c38e871f0d1e18bc364885b16b22782541c15102aa054c4d186790cf6276c4e780a1172528a60a88153145203745414b5d82a2054c79e85ab06661cbc5ae80789ea33d445ae4f538526022c085886896bb16e41a086c902ae05543308b598bbe17740158b5d16b21c645a84f518b7a0d1435e88650cd12bce2d5833310ee1cc252acf3d14aa2bca3a0cf3d02a2054c3a04ad385f61c72542ce950efe1d1a52ac15102a62a12502cf3d02a2054c5698a5501be28127a7c5fb0df23d362fd861b0b892ae60ea80808fd31fa445a499b82ae054453b899b00be2ae2328c5f90cc219427a5c4d508f13d262fc8ed69e8f08042264a5989ee29627a2c7190d3d3d0e2fe83f107991126113844908ed3d062e486bd0bc92a262e486bd0bcd0d1e1a386d70da22a221a3c34714c53cf60a8815301fe2e9a51dc15302a205544d184ed09ee277475c89e2945717c43ac44878e9a1d9c79e412f8afa28ea066c12f08a208043fb832b021204340878b01090e0494066412f840204ba010c20109ee0a5c16f8021025f) (ReplayFast.packedGroup 6 0x43c3b3881510f6197c50a85dd0056282c59584f5071216841aa8547094e2842025c3410b72008405086cb019a1a3c79e815702a2054c19d815501ce251c4d1810913920a4c0fe804b13c21774330802b13aa2d445aa84f5089e04343e48199032e057c09680890eee1da4068823904a2273a096c17902a2054c1a2833300ba07640f489cc821b054c0ab8151128e113c0aa89a309ea16ac2de810f0fd602241c3805d06d6103c21d89d8809705440aa81531e7a008407389a302ae251c0fe829311b203a45dc81470e7a114442d887110f621f445b810f0f96022c0cc8eb11d021e0c3b6804b147601e436d8ad280972c04149885501a215242a38e9502c2012a042cf3d004203742dc80a1010a1fe40868bb902ae05440a38153134e254c46e89d3142a282c07285710e7a114442d84f510f61fac42a83890a92151c754410d80423cf45dc815702a2051c0a9815501d2039c4a388d9134627844ea873d08a2216c27a887b13861fac1c48001100604244268549159904260108f3d02a2054c2b7856b00f23ae44ee40dd82a2054c74d80e713c5033601085b9068202843634085804216e41a08153010a285c0508842810b008479e85b9068205440a980e713c62a0c42140218042021479e81531426055c4ae8201145207e44f986130c0e1712043c125025a2b8c067408582a2054c01089df02aa26b40ab895d14263cf4042810900ba049402f806113fe288c09480dd06460b3c50180cd14aa13dc06781530042021450980dd1e7a0b444f986171452021c3cb89c30cbd03760a881531e7a0084042810900ba277c0ab895d00be27fc0308a23025201e439b810d025a049450982f902aa26b42dc8341028e04bc52a80dd0fda0bf445b87690e3a033c34784f10d8e19e4512412f89ee0a5c3bc4129868a0ccc32681e6821b054c010815113be3cf40428a1301c623845dc833b0b660432084c08502a600845098f3d02a2277c07188e117720cec2d98109021b1b3438a85cf16b201e436c87588213021404381530042284c0a889df05f2055c4ae85b90682051c044810f0212043452a86c701ba110c7888a0316660b3c195410d82a6055c010895d010e02240878085142605444ef82f902aa26b40a3873b052e0432084c15302ae00844ae808701121dcc45b810f142605444ef82f902aa26b479e868f0212295427380ad015e04a45038a270e3a1a9c03c4109810a054c0108a1302a2277c17c814701ba0424086c32b05a23d544f9410982a600845098f3d0e7a2ccc51485fb0c1e171206ec15502a600844d6828d0522281c50186a30199021604381530042284c79e815113be0be40ab895d010a164406e810900f204340448773025e22dc0b1412f810a03740a9802114261d0416a873902a2277c17c8155135a16e41a081470eea043c4c7832b0e0e0a5c33586c714a9043608486f702a2054c79e808501ba00844ef815712ba16ac2de805d024a01845d18a23021a004c21d410d8042054c0a889df02ae25740308a2300be27fc79e810900f2021406e8087142618bc324812f0e0228a2084c15302a23cf43a080850aa6287c01089df02ae25742d58333021a288c084805f13fe19347a78730821300840a98741010a05442c88a1305aa1ce404389df05f205544d6815712ba051c084410d82a600843a0808502a2164450982d50e72021c4ef82f902aa26b40ab895d028e0184084c137140e1a8c52a82970eb62b7404440dd8e8205440a9802114263cf42d583330d9a1b4437f80790e6217e42a78bf2810b054c0108a130e820b5439c808702a2277c17c8155135a055c4ae8f3d028e03743688079010a288c030857b026e296450386a314a9021636685ab066605440a98f3d0e82008450986d100f21cc431785b906820214325854f055e3b5c36540dd82a6008450982d50e72021c0a889df05f205544d68f3d0b720d040a3870b115222cc45a88b710d20a3414b8291140e295450186a300f215f438e88550d1e13c479b86c6810f054c0108a1302a2277c17c8155135a055c4ae8f3d0b72051c2cf8599089611442228a1f1452288c30c86050c2a1d044fa80850e1622d44348293051a0a5c4f58a0714aa177c5ef40859e7a16ac0a8815306661b34368802980f2191439840219e7a2ee40ab815100421eb406e896b11ee04240868029063e0acc17b8c2b14aa13dc0438741136a103445788b1116a1da456e80d1090e033c08384450cb60212043cf3d00421eb406e8109021a00a46158a5509ee05440a982fb00f20bdc523815712d60b4c2d581470b7a071c5148451058a222c3108a7300861554194887b021e20a442a808707ba102402e83ab14ee193421c432982ae05444b584510cbd0c9e0c181e2858b114402081c50fa2043c04541c782a2055c4b581530c2a185c539805b00862d82086c15702a23cf401080dd12d6054c39e873914522a1c30a861714e6016c0218b2c8213055c0a88f3d004203744b585ab02a60ccc0fc81f30402222c5238a290c0e185c084810b8c8e1be4398410982ae054479e802101ba25ac1008a2902a607e444586170e821bdc1a38bfa8053054479e802101ba0b4c3d6814702a60cec2d980290b26165c27684f109ee13d45408a7d14aa29b475c8f3b00f221a479186cd14d219e438a402982a23cf401080dd0f5a)) (q (ReplayFast.packedGroup 6 0x16e42d584dd06ee276431c8758810b054c0ab8151128e112c22889d70c2a2782014c02305f600842b786db0e2e012c79e80e102a205540a980e713460a5c27b8157128e1cec2dc85ab0682051c19d8333089e1dac2d088b70e9a1c74067868f0d261a4405589d113ba13841418f190891008e010815102a63cf401185cf1e2200a406f8b5900f215bc0ab89650a9a19ac02589a709ee1cec0a3808507a2112c021882510aa14744598b650e0a016c43a860b0b8902160108f3d0052037c0a881530046173c7888b5900f215bc2a6804b134e0a5c27b873b14ba021430285c4810b05440ab8965028e299479880cc805305440a98f3d0046173c7888b5900f200844e9857102ae254c335804b134e0a5c27b873b028e00a40448a15010a0c940fc89ed0c32185c50681ff10e902160a98147134e055c4a9815113a615c40448a15060e021c225808510a62832044c20108a2021a014cf3d00463c44010850f17f5008e79e80210046037c0a9815712a600a450a845104022374072804b134e0a5c27b8bb902a2022402e812500be018406789f9141e1e5c09489c300f2113431887588113055c0a9895308a20804044810f10f6216a014c15702a6008479e802301be254c2b8804b134e0a5c27b873b0b5605440a38333013e00a44f4809d0b4221543b388b301a227b40fc80cb141a1854050887513ea1b3436787f700f20c0c398864713f1034604f815306820cec30b887505b21e6c50040cb82ae054c4a981f9008a022a050c09f02a6186430a89f50e1621d204ec0211e7a008c06f8153005227a40ab89530096269c14b873b02a2112c222844f141a283c50586190bc227b405081f900f20c1c06e808480533cf401080df013e055c0a989530ae2012c4d3829709ee1cec2d58151028e0ccc04e844b088a2834507861510ea032c36686cf0051032e06f815302ae254c0a389a70ae2027c04e844b141a185443a861913ea07f4042870b024e22bc3b480ce813f054c2a5854910ea1854506409d83fa021e04385a10ece0222042c15702a6254c0a385990896283430c861513ea21d443488b50e15008e0258f3d0042269c14b85b902ae05440a985b312ca274c0428079013e0374225845114ba299430c861511161bdc16d804116ca008c1fe84a714c102160a88085146a055c4b2804b00423cf42d58333013a112c2288a2d14ba299439886050c2a1be204ec9a702a2055c4b281fd02a6274c2a6829709ee1cec0a3833b0b66121c45a887d0b4214542b6840d14be21d438a885b14ca16fc050408582a2055c4b28f3d02a616f41a280851e6207e40f9888b1486186452e844b013e02743238668810b00840a8815313a615340ab896500963cf44d3829709ee1cec0a3808500f215bc0658a5b01a2037404f844b08a2111452e8a6514be186430a8ba9111621d452182db0e160c1458a409f9e7a00840a8815300f203742b789d30a9a012c4d384f70e76051c19d85b310aa22cc206809f10e9037619d85b30d9a1c5450c40d182a2055c4b281470bc20372065c44f01950216010815102a6274c2a6815712ca012c79e89a7052e13dc39d8147010a034404e80dd907a299204ec5ab06660272068c15102a6274c0ab8965028e16f41a280d114ca19a451680ca81a3051c066c4510197121c2d0408582a23cf401089a7009616ac19985950ada297c04280a114ca032c39885fb0c6a06da065c15102a6274c0ab8965052e13dc3178f47090e21f2050c5bd068a1914334408582a216542d58333010a197c532809d8cc20bfa042c1510a2a054c4e9854d067616cc439898f081a21d42df87148097008479e85b90682055c0a8814702a6055402580df0a9a03844b289b314ce027405087f90d96210c52d808514ca3cc427a873d10b621ec79f8855051a15bc6008a04814302740108f3d0096037c0a880e114ce15340a985bd068a19ac2e78f1116b2123403c88750ade286416f870d115222dc05083211e621c7c2ef862f0cd10286335804b1e7a008407080df02a2299c246887505be153438688b1138622a445b81530b9e3c445ac8079143215bc04e815712ca16e41a080a1063e1c7434786c90bbe021432f8a64814319ac0258f3d0042038406f815114ce123443a82df0a9a1c3445a81530b9e3c445ac80790e6e02740a3886901420c0450240a18e6e173c0a88147068a0ccc43483051486060c43281e2813b008479e804b01be05440708a6702aa26cc2a68153146a028433585cf1e222d64246807910ea286416f870d115e1da432a8a610cfe293404e8b9281433cf4010804b01c2054406f815712ca07f453385b90682054c36580850142022c0208043111629743068ed6814305440ab8965068216e4365808502aa26cc0fe85b30eee043c3b4881510f6195432f8a6114ca177452d84f515a90216228844f14ca177452d404b80423cf42dc834102ae054c06e80a10d96021402589a712a6032c0668451089e28542ee8a0a819b055c0a9895313d207f406680888197055c0a9895313d207f4149815113a60d042dc86cb028e0cec02e812500be018409589f9141e034450a873d10b6044443d887d16021f2c065819902be08dc1288a0081a316ac2de8345066619840f48015087503360ab815312a627a40fe815113a615c41a085b90d96051c2d981550eee) (ReplayFast.packedGroup 6 0x5741a7864c8eef19147558d248eeb1dfc3eb4773890634e23b8cea900020f4441c8ad107991d9e2428d248ec708cc1188d3c8ea700bc3ab47498ede01b23a2c7dd04391d062e38d8c8e7f171c712471f837205ba38dc34f11211c2625d80bc8e0f1efc73047058a7a0f3a380c23102c91bfe3d881648deb00cc3ac4343869e0d0a36dca310fb11b661a7849a811b023402944dd901e20e426e46d190621df43c586c981c602f20fcc483046207e2273c7df114d07fe0ff84e68d7722b421846a38a3200dc7954679840e0b2233bc51b0be61f9a338c4831a6519be13a86ac8cdb12cc1ba465f8966201c69246558902120c69e44a38806128a326c7531a49192e56d87fc8c930d6c402864589660dca31cc6770de918c627c849e8c5b014c02b85691e150ffe1ff82ca8c43160458f461d806e332a30bcd070902340a30acabb0ce5184e66c848119ad183e15286ca8823104467143e585c208a2174c2eb05d20f9419c82eb05d20264029460b89f2129a304c2750315177e0c681648bbb3a6423445bb869a1dc22d0c80f06e5167e18b86aa87cb016422e805286570f94195459d85ca3c2a2cccce30b2f17d46744595879e3c4c5c845939cbe02c405345918b461694253457d8b5e16d425345718b0a04fa14ec29d01a915be23a84790ab2129a2b6c4c70595153607d85448a8f161c21d451f8e2e1aaa28ac7230d55143e13a822489eb0f341e585210a4a14bc21d845916fe015a278c2a9044d13b625882f6875f17043a78801102e0d741d7888889cf1ed40b2407b80f60712191c5590ac20f32183c323060e342a191c4810645138620c83e5079513761ba84a5880627dc1e744a396720d6a246c35b100a0dca243c537025a2e6c1e7445197be140c23a444f801230ea226c823077d112e1198744889312942d684a2888b08cc0b2440d881a19d2221c1e90e9d10462fb8cee87630eb41d88f2a881b21443d944098a2e17dc3f343ef801230e21efc5c719cd0f7612986ac871312a412986b30d590e1e38b86b0868f0ad428d877c86570fbc165432984660c9615a851b0fe10c8e2458cba86430f2c1e783d10a122ec218fc509063b0f441e64105820a1d8a183c481090632f217fc48108d220c44178e6d1cf60d7455f8374851300d414442fd829e209217dc5f51cfd0be60ae85ba8503057414042f786a621fa16cc34d0e910b4e39e883c858b057441a42b3806a2582157c14d0e7d0a460ae849a851b175c5e84237912a0f2a100c34d1d0107fe0ac875683fb00d44de41f9869a204a065c453019507a61a78f1c838f0fa475041b7869e219a0cbc5fd1e3d058e2ff8efa82c317345fb4137806e2e0a097c5cd177504b63018b368257155c20641298ba623ba025c30f0095030e18980c2824f140c79041118ba63a2a087c3191d05043628387f8821713f45b941098ba22ca2070c30f1845037e2ec836481bb2b7c25889a081a319842f340cd85c20942065c5af0b6a11541b283630baa1282050c40f03b21f3204fc4850fcd027625d837281131f043dd408784ee0892042c55d0e2901e610181e080971bbc014c5830e61008e2dc83410b7a0d1477540218b5605440a983331e7a008401180e101ce00a403c8087009616442ca856d13b202144f282d50e1622c44e180890e6217ec37c408982a6055c0a889470c5e19147a389e0810b05440a98f3d005201e4010802301ce03840ab8947010a17ec7a685c513ae1874445805b008a2d82042c33b0b660212043c33b0b661b34799808595e61c52025c15102a63cf401480790096008401180e102aa039c4d184f702ae251c39d85ab028e0ccc043831d05ee273404f808513ca1c2c4598855089611444eb89e10c0a042a042c04b0e763cf4010802301c2039c0a8815502a6268c27b8087063a027c04e87d30642055c4a38147010a21344e1808913ae0284445861710b62782050c045038902260a881530c2a02244f0409f82a2054c19d85b30a9615242a389e513ae276c3048f4d0bde1c52044c15302ae054442d8946810f05440a98f3d005201e40258021004603840aa80e7134613dc0ab89470e7616ac199808710fa022444582d103f202742cc854b0a9227944eb861513c211343178f4d0e61027645a8151028e054c2d0870b010a2792044c15302ae05444a3814701121684225845113ae18644f0408982a2054c04e408780963cf4010802301c205440aa815301ce268c14b8157128e1cec0a380891116021c04ec54b0a92279431089d6810f3cf40a981510042008c073814700961cec0708157128e05544d182970112222c0438f5513c9022616881f910d1021e0258f3d0042008c070815102aa054c07389a3052e13dc0ab89470e76051c16a870b10d222cc10081f910aa2784445844b0c32275a014c04b1e7a008401180e102a205540a980e713460a5c27b8157128e1cec0a386db0ade0bec01489e50a960b5438588b3116a2154434844b08a207e44eb89e10c32222a014c02305f600840258f3d01c205440aa815301ce268c14b8157128e1cec0a380290a92275c30a862113c2222c168811080533cf4010802301c2039c04282fb0ade1b6c025815102aa054c4d184f711b203a439d8bb9028e00a44ea876b116e211c38f871d0d1e1a444ee808708ca147c2fa8758810f05440a988d91772))) (q (q (ReplayFast.packedGroup 6 0x1adc70b8617090238fa30bc00f02ba0d3430b8a351071185e211846b0a123bd2192c5c70649184e2408804864b0ad428d827f140e184c192847b0dc5147e2f885c4864b1af415a851b1cf20c94419883904563b0c3ef8ecf043e1bf4129851f0dc1184e3ca86170cee184c0068ce28c2f0ad40ae8465105212046f2825d043e1f74007861700663a32414c2b51cf2184c41c87df043e09740078cd48f2b394c2408325046a351213fc5c704fd19de24184811a8d09fe13f8e3b04fe19dc00a8e108cef0ad428d867708f6120471b86e389ce17c435b4677856a39e441c87df043e09746eb4613856a146c019882884ff19dc241827f1a8116ee055815d1d623a2446e427f84fe19da273c8a10d0e08ac37e821d09ce1b8a13fc27f002a09fc15a851b090211ec0ae834d001a1e842f9879519fd09fe1a682b50be62d4c28d847b0156085c2dd84a90c261af445086ad0d520a6413f4613890211946f1800f0c2600cc4b045bb8be6146c0ae85ba8cef28dc33b8e2302ba0d3470b800f107e20e4401874f1dee0d742f8831e946f350433bc15d0ced28d624d8cee94632bdc19249cd880a0dc2446c9cd111928b63878ee2944b12c45128862945319842f244a38946218a513c6a31c41127e301849e944b100c31949d59016203c744875d15d508662588218911b39b4733837113aa05f21dbc8391006120440b43b389660ecc1db83b9175d0ece0ae877b07660b12423c603108d1c163018704826b09740ae84b31d2217043ac879305f21e3440682cf017a19b42bd806702690ebe1a683ae81cf1e3407380bc8db712cc13089cf0da203a407286db16091b4625986d108d918ee1158e948bbb1efc4468e110c76398210cc5dd08d220c441c8e670fbe086457d4a238fc60ada50fc69d06fe286635985ea911f097454c40a58296029210cc22b0432223a052c14d0149177625885dd1d25285e33081b10bd1285627c86ac930b05d40bb819d03991f5e2fe8e0a8b2700c465044af8292053405a42af890608d44558593130a12bc3ee87d70f0a200442780a9014e0d6c3398555088e0aba45ac7910eba22d2509c4b108d128462848f42941f08ac0544a0d806e14641624a0b8886097474887930f1a1b22503c6010b8928162fe86b6940710ac43147958f2a1a1e35e86869403385c2fb8e0a93ff385c2f98e1093f312cc28b84051d591e3e3c7875693ef1c6436e495d92ba17dc6d249f59d0a332a4f9c031192927b622c89eb842202624f4c5890e5514b62fe852c93cb056c6aa49e38bea35924f0c5f51be5277e2fb8d6a93b719842f4449f8e1e127a4eac18d162d1d4e1a6875293a70444094821b8456063410d48078bea389a3c7c4b50f1e20dc403463b8c761a7a4e8c4b509021774546449f8d1a1a24191849e939f12d4130815d1d620b143c68e89017a039c58247a58be61e92451c261096a228a457c5f3115d273632c8640850312d4130815d0501272677380ee90c7120c1e583cf07a2142443149c38e1e1a324dfc25f1d0926f67388e84936b00b464949b3890634d2431c8631ded269e41b8ac0934337742f98dd6933f17cc63a47758eea397a4c8ce190bee38b24c7c55d0c4525ae240887382ba21ca4b2ce230be638723aac15d0ea925860ae834d04023ac416280b38f3e3a24059495d8bea17cc6d1452d882e108416583ed0a5a0f3241fc29119dd130641f84c086531204194495389060c9249ec4810fcd24e62f98d6a91ef23dc2fb85f31ae523de6ba85f51af1127e281849e8de71ccc37948ef8b121cc2470cd5504c2376a46ec21d1cbe0ad46b5825d1bb921fe130887e91671af445086890ac6127a403c80714fd2096019812511623ac2140c82505f20a0423d88b28f2b1bf43ca48d98a360ad43d0c033024a1e8475847fd8ffa1aa245bc4b504c2057474887930f1a3a7c53f80e708d922d653f8a3300ca0002459c6b3127922c63c680bc915f3a4441d8f44915b180c1e748a9896a177458248a7806a334a2c9c4830b25228635e868a9137309464648958d7a1aa22c9c2350b25223e535817e84ff0c5413f47b982ba1ee44474891806a3392447c25d05f222f40bf488b854a2dba37ac15b0de9222601b8a3e90ff354412e8d8086b30dfc1ac487d856a36fa43dc25d1ced21d62e38e0e90e70d3435148718552087a433c34d02b63aa242dc25d133d1d5612e8754866b0dfc19a4859846a0be21ffc3f707fd21562458e94885f17d43a7441f885e107c16548538a7a3d0a325c64b06b9212e0ac8a3e908f14f41e648438a361f9a21bc5f3086d0bf62aa82fc907b0c7c77b48358f7e05fa078c34d1d5102ce07880b3043d1e863d080f08b2722841ae88030f0e1f7c2c94829824a3ba423548278f722042412c4b505ed205e1ae8813863e11aa408c25d1d09201e072846c900b384c2e48e0e8ffb1ab418a89388f9f20443e747f9890a11aa3f8c037080e1b6478647ef853e1b2a3f5c407145e215a3e9c4b30fa51fa66f885c91be91f4e1a785c1101a20dc336846d076a1d623e8c6db043d1f3e25988588cb70d3c203865a8f9b172c71847cb89020bda3e4c14b029a028a3d9c5c70b9e38c23d8c7e9056d1eb641183bc8f5712cc6af47a78902122c69b4709824a1c223cdc02f1b091e5e2e38ca68efb12046924779805e056411c8a848c9b) (ReplayFast.packedGroup 6 0xa0417c82f71b7a08ac23d88a0826b12cc12e834d02b61d3c17c8ebf026a1e4c17b87910eba08bc11682311cda0ac423f847d017a12bc730817f06ea0dcc0f884410af62e243fb40a182f20bec0cc84b3069a028431786a309ba09740ad87910eba1f7c00080bb017a12bc730817f1cbe0a4c181806503e208bc0ed87d516da1fb2351c0a10856218c10fc00318810666259825d09ba1e443ae87df017602f42578e6102fe397c10f8293060607c41678bb50eb61f1c0cc40a1869a1a8c05084b304ba056c26e87910eba000405e8e6100ca33a2050c4b304ba028426e87df1cbe08c465c46a38966097400184dd0fbe397c1188c40885f0d442174687806a1faa326c15b0e3518e61a78756858b0d4c16242d3829e0b4a30ec34f1e5917761d5895c890f180c24345bb8b921a1a28ac0350c3903462e380d0838f17f40e344e18c02138217dc2fb09cf373c0048c5e85f70bec1c4cdb1064b002462e42fb85f6002419284230c020ca64318c40864b003c004815d069a0c942f88c39104e31ba192c009064a31b435b8c7085f70bec300832885f70bec1a3c00318cd0bee0ae834d19c20bec194c325100a171217dc5f1104e3842155c5090205095e0048c6e81cf00cc67340b38166039c10dc00718d902ce07380b304ae37520b1c177043605ca059c1630556005405940e38bf6153a059c34d065200dc0598389065202cc1a680e701c638ca059c34d01660ad41548519006e05741a38ddd10e612046ec839305f6375c2ff87231cc90e4e0078cd2868f0d3405982b5006e039c0ae87950d4608ac23d84811c6a38c43d989c28653039c70d42af82ba21ea059c519006e05745068e8101663ac20b1c163002a0abc194803319c10ca61a6815d145619c40ae834d0ee10abe006816382c60abc1a3800f06520d341c4c9cf1bb50d1e6e782af82c60d340718e15001231ca0b1c15d069a0abc1c48163068e170c0078da90bae334c01982911072376424088131d510d1e0b18389069a398c0078cd3068e37720b1c389055e039c1a684e7001e0e4c0b1851502ba1d2c73385d319a220446dc45158066174c66844e79cc60d34157838909ce00cc503834d001e33bc67482b516ad139e3aa87950cba22f443e439399ce0d1c71a438987120abc2e98db08713373c157834d1b620e4c017838887271e5445e865c871303a465042af869a0abc1c9800f09ce334c1488839110a00cc0ae834d1d623a241c485cf1bb1058e2e1800f02c5139e2e183250f65058e211872302c6195c10481e1065e0c441858e730c7214521c9cdcf055e170c1928804855f398c15743298066334a157c2ab069a039c71a8347001e339a155c0e71c1d09fe0d883930bd503a612e89d281cf0d3413f815d0f9e039c074825b800e31a2074c0e701d2173400381a11cc6096c5028c7084b712045188c7481d3171c13f8e6304b6281462e8c71065203a212dc00701cd03a612b84b309021df432688391b7e08cc5fc8bfd01d1039e073827f04ae0d3436d8dda84af0d3407240e784fe05741a687cf01ca37441a6827f01ca317c1a6827f055e039c07280330bb903a63c887b70fbe05940b384e7043a07dc12b825b05561f12073c5c90c9a11ec450822b1cc616ea072c4b304ba039c36880e901ca1f42073c25d0966057475882c501ce1d52157c27f09660abc3c784810efa193441888390d92317a3c7c817069a3764259815d141617c43c74817869a05743e784b3102e12043be864d106220e43648c60902f0d340ae87cf19051e3e259815d04ba13743c887df09ce0002157c2af04fd1b263c587df04ba139a157c2af096612043be864d106220e4019878b0fbe139c12e85dd8006334a273c6c9043d0abe259834d1bb2000c0ae825d104a33aa13fc2af002a09fa1a3c15d11b109fe1a6815d04fe12d41308825055e0034670427f84fe3852157c2af04fe0d3427385dd096a038c1a38a0d1ba10d1e33b80e3096a09841a38ddc81c712d40ae878f139e1f7458280e301d21e2c418846c8bbb376c2e4834d0bba3884414803708f61e543aa822b056a270c72045dd8bba390433bc6030d6d17760ae851b056a1e840078cec89cf0abc13f834d1c2a12d413083471c2e2d8c70a8dcf04c212d40ae878f0bba22da157c8170cee1204273827f069a21cc1578829096a09844558d34855f12040ae834d0c060abc25a8261115211a4436882510620f443c58e6901c6334a414c15d144d0abe6ed825d055e34fa192c4810649205e33b848104fe0d3470a84b5115211a44188dcf0f16038e53f80e3139d19de13f8e13069a38f40ae84b504c220940078cea89cf09fc33b84e7090225ac40b85cd0b8a17c42fe8e2302ba210a40bc87d115236f233bc27f09ce0ca44e88e4089cf09fc71e84b504c20d1c71f427f8b7e20a400a827f0a3200dc1a6896b102e172433b847b09062284273822b0f2a34b240bc34d0cee205c2418d48902f146401b881689cf17dc273482984fe146401b83ab069a25ac4148a010cee11ec70b84e78b920ad427348299cae205e15a89608f2b057442d467782ba1a8a13fc27f0c2e1b8433b46e3836205d2370c00918d119de13f86171c150e2624082330ce611a41c48e5e87bb12a41ee46178b8e398a225c8391006205a192c44b0fba200441b881684ff0c9413f8e230c02)) (q (ReplayFast.packedGroup 6 0x1e3e0ad8159034e36a400f846503861e3c06f47d1834e056c6ea47c3802627923dec15b02b2069c6d48ad71831034e28280d28f1f13e434ac56109411a2e11d82248cc7089460c4657803e12d43c7464b802a35722bdc0151c2915be0ad8d2b000e3102257c6951141123612185d70d150bce62f85d90352330c01542cf87ae192a132c9e5041b001462f4203861a0b3a00fc15b034e007c6ea40c9857a1f4200fc15b034e317c60c87bd003e08a4129815b02b2069c6d48227047e08ec2e68bb903621dd400480050006373c4f280d519a60324015820d095e0b2418a82711bb612ec1018a1910b9080e0ad8403081e101c6eb8dd10c02195a064c1a702b600246e78c1902b236a43de801f044e090c6ec8d2b0b9a0dfc1d0839d0ade373425480c90919035642180d4803f069c00f89e5000a03820cac37f0bd505762bd8dd681c3056c0d38c5e8193069c3de8bb902b611ec245834b1b99007e3de801f095211e406480e102ba1aa2070cc190f7a056c0ac81a71b52032440e801f095211d423c8bb90d821af407082250d6208fc187804b10523b542b7886d0cc620ca070c0c90d7a1b0460c87bd02b605640d38da9103a007c25485cd177209c4110856f0fe61f82064cc190f7a007c254847508f2056c0ac81a71b52376c07081950476090c11082030d29007e0ad8159034e36a460c87bd01921a3c0ca823b0486088400f847908ea038445082038a061b1a00fc15b034e30640ac8da9032a088411f824304761a3c05585cd0f7a2ee4504801f04ca317c13f820305920af41868d7d104e21e2101c15b02b236a43ba81ab041a080c01583a10006139466985870b16230a132c30f09e61624765872e832b1a3c055815b02b2069c6d485cd183208941848287053605d2064c15b02b2069c6d485cd1832032411086e318bd03260ad81a70f7a376c06484790d6205767a4804a8193069c0ad8c1902b236a46ed881d0156007c43680c9034e056c60c81591b52376c40e8c5f034e056c0ac8da91772073c3ba40c982b6069c60c81591a56057417982bd061a0c2c6be8879024a234447488e511c603240f881950f86099243cc15b034e334c0018c5e90db056c0d381591b5221ae0d88c5e834f056410d886b0342069c62e486b90d621b21f2c27507ca143a435cc1910f621ac5dc85cd051a05cc5ff8175059200741078609031617a443c85e690f709b443d822890f3141c43c48a98b0611e2450c93512361a4c49b487d89ca15ba43dc30b031521ce207864289e71ccc279858908f121ae60c826710d60892436c15910b521ae0ac8c190476216e0038c5c90930a8c112484389fe141423a48358d561fac27ec4fd0c1d1fce5e181768f7b31ac0ad879d800e374a3c4cc1917720a323c0c11507451dd62e68ac88d9f13e42b182ca8cf30c44185832f065a08a412445238fe62124291459d8ba605ca257c3110cf1047e2ec8172809f013c08f421588c6085200cc019018503de55e8834803300645f08253170a12bc3c4878d0efe202c052847b090612145e68bf10baa0d9c1bf83910c8a2f4a00cc25300322f1c2ce80f7000a2e545c2823504622fc45d98ab515562ef40c684af0f1a1ef40bf40f784a6006407b8bc68b3b00645e38253045603de5c2814d02961dd405140eb89b22c2205ac2eb024100665c28253003208ac3e487810f1605340a48005016a2e52061c005172902fe1758c0c81270bac2b440198296052411382a900322e9405f80eb0f3a1dfc049859d0abe210a05fc0330173000c5b44093970a006405c80c3012502e65c2814d029605244d180bf012711d423d80a48033089c0a6814b029e05244408bf90172024c07c89a30032251a049c14d0296051c0a7814908f211dc5a280bf09f224fc4d186cf1796162c2b18093059502e65c28227000a2e540a6814904a603dc23c8477095211ec05c87890efe0292421c56508ed1b3e0a6814b135a26bc36789b0907f0d4c3ab47f78ec21c643fb48338b960e542f448298ab2160c16541a383ba068c0c5451d9052147428c851b1c911476725851d1c8d20a66cf8d9b0a2e3662413c12511d223ec34988fc8c1711e430584768dbb0c8c36e481d847609a4112481b8ba6189240bc2430bae05c2409cb5b09b209dc0438805800a036406247f78dca206c4354695923a1a4434a891e8fd709d435847d5903a1d7c3b047d181f60b3e1898228851f0b3c14745698aca3c2a08fc569023d0a3e14787ec8f9f0ce47854215842a025a3c7c8d7123602b4479428d8486089414682268c8f11d42ea834a83131af40068189030a1aac5448647062e08240f346a18c0e0582097c6c5025d01c62e680710d4209fc62f40718b121c5c2548ddb08d220c444380710e661a7c18780131e5e23846e540718b12119403884fb09fa1dc62e38a288eb7189c31182f10e37158c38a46dd89f21652318c55908de18c236dc55909f215fc165434b86960d9a368c03107ae0efa364c5170bee1b721a5c369069611da351c2b51bb915ee2028dd0893f0fac1b2447f9c0607646e6447d82b600b44de434783b237ca17dc5cd0b890a061a38ce0845b10946d841998b9e127a050c1990142170c2f8834d0f71076e03e8102833318d4050413589522b82050c25d01660d340bc815b05f612cc05085f10b861f2c09a8db71b76) (ReplayFast.packedGroup 6 0x253403589468eaf05440a9804500c2010c4e545e38ea6010c2f1475382ae054c4bc804712ad008e5db80228403207c10047358976069a375c1a103151a063408c090eae303a340c407081e305a303c0af034d008e75d80228bc705440a989fd00be276203cc37100e300044074023804616ac2de8435066601e476c80710ea60d0419d834517b63b545ea8b6b0c0e07445ea840702ae05445b085d30bc61c0c1eb8bcf0c3b0d941bf861c8bc717e42f146078c0e101c0a8815300be27640e88b610bf2010c2f18a6e8c0f101c0e881571306054c4fe8b610bf2010c55985e38c32194a038c0230ea616ac1a0815702a60cec2de8345066610cc0f1859b03a22f6c5f68ed516d62d843ab81d913fa260c02183450666078c2d585bd08662f6c038854d800a2d02110c5ab067616cc199822080471d4c0118bed0a8317e431a4221858e15140104023804604360078b6a80470d14199862f03c616ac2de805d0872181c2a6822100460434010868105821d62086c5ab02a2054c2d9873501f61502011c7530b7216f426a837d08f200242df877b00460ea43758ef9021a1aa2110c6070a9a16ac2de862f00ba10e43a9815102a616cc19987310eee13541be86b10d5211e400485450ef603ec2e1822102ea178c0114777866616ac31785bd00ba10e41a281e30b6614fc3408bdb17c6145c5fd454d8eee15323bdc6350ea51dde3a987338bf618d2303c75300261ccc30386348a9b16ac0a88153067616cc19982c30a9a00823accbdb17c614645d347358b5616cc2a082c10a7d1cce19985ab0c5e1ccc3ac85bd00ba10e41a281e3068205440aa82870e6a26e45228ea315591d661a0833b068a0ccc3ac473586820ccc143815702a2102c39a8c1d173a2aba3acc1d91da91a060ab81510d02266a3abc40508162dc23a9c0b1068a0cec77f81d281ef0d34245860c803f007c07b4751803e2af23a7c01f107d13b600f84ec8e97007c3e543af803e0eba3a3c01f11691d0e00f88ae8dc7007c3a94443803e110a36cc01f147d1ae600f87428813007c204469d803e2222217c01f085d1a5600f893c8cc7007c412465b803e1fc232bc01f0fa5126e00f849a8c73007c73a461f803e196a1a1c01f0685183e00f86d88c1b007c75445c1803e18e204fc01f013d0ec600f83b08adf007c3ac42b3803e0aca2a1c01f1e35139e00f87e689c7007c5c042f7803e0bda21bc01f086d12be00f8750891b007c3cc4201803e0802179c01f0e950b6600f8746854f007c7404295803e3ac213fc01f0e9d099600f8e9083f7007c0fd420b803e217a0fec01f0b8107b600f8ebe8003007c00041a7803e1dea012c01f0049064e207837482bb007c3d0415b803e0b620acc0fb0a8503c600f875681c3007c07840b18c1a187c2e2407197aa0d040a8833b068a0ccc0aa8bed1daa2dac5cb85f5081607640fe89b9015e291200fc15b02b230640d38da900e2007c11d829b04d20a7c3f0827e803f056c0ac81a71b52007c0588ddb01c207b423d81931b9e12c42348633106239b41b9837f01be37547a483e902b9064e0ad8159034e36a40708c191772064c146860e8327056c0ac81a71b5203840c98dd5071e037c2e286050bc907b607081a702b602c46ed81591b52070c1bf81ed095e373a0f6c07104a6056c0ac81a71b5215bc00f8c1909620dcc4058e9f10762a3c34e8dd90d661232070c0b101c2138a0c9c1a702b605646d485cd1ba902c6058819281c30024070419382b605640d38da918be3754087c5cd0dc502c60d38c1900e209dc138815b02b236a411f8ed50162139c00f856f034e056c60c81591b52090c6ec848513ca1ddc1bf81c315f20bca058c0b1034e056c0388c1904e205646d4823f1daa07b400f856f04863764242827713ca1a3c2328dcd089224cc07081a911fe0a540c987c70012225c6e7877707061ae2058c01f0ade069c0ad8c1902b236a41218dd9090a08ac038827713ca1acc3398883106e1d9c273407182b6069c2b7801f00e21acc0588dcf0cae37642428663021e220c41b876704c902c6038815b02b2069c6d4856f003e3064058847b090612146e68dd90bb2070c1218ef902ee0e441c782a7041606e2058c15b02b2069c6d48c1917720a343de80710d66069c2b7801f08ca30643078449123224c4112822b021e220c3c280a701621f0a307c15b02b2069c6d4801f08ca307c08681c30d2a037a086cc1f021a0e3c30787e08f7b01c4359801f095211a4417884f0cc6043e0ad8159034e36a460c822b048619cc6ec407182b605640d38da90ade007c08787bd1bb212143e886ad0d5601c46ea47d1834e056c6e7801f0ade069c0ad87bd1bb2121408781591b521ab42548469106239b41b9837f1baa317c2e681b10bd51e3e35586ed0f130c3c163410f82b6069c087827f89c6317c0ad81a702b236a46ea85cd04fd195e0ad8159034e1e246d444e38ade007c0ad81a71b9a120c6ed81591b52119460c8dcf0962317c6ea85cd0dc6090c224800509c624c2087c15b02b2069c6d485d91bb615bc00f8c190cc6090c6ec810f1b9e12c454788311cda0dcc1bf8dd510d617aa087c1a702b630640ac8da90cc6090c087878f095f0e3c6ea410f834e056c3318ddb095e043c1c787d0821f00240ad8159034e36a40e180d90026003c4f2810f0cad))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd2a19bc0210d9d0cce01086dc865700842ca42d78042191a165c0210db50b260108984852700841ff4249804214b211bc021083d0886010848683c3008419541d3804212620e6c0210399073e01081ce839700845cd418380422f0a0b6c021046d0076010801c82b3008429841578042122206bc02101ad0556010833682a70084165415180420b220a3c035000104ce01083cf1e2611e4213856c82630f841e5410d87d2174459e837906c903b61f481148163083c60140ad884a2cf203bc277045101c608f85cd01be18642f440478396084c08f4045869a0d7473d81fa8087146425740238bea138a010c02102a6055c0b680210ba22d1c01183d90f4220cc1a7800110460f441b7850901622f6a020c4071e29008e0ac8b6b16c210040ac8221004215342dc85ab02ae05440a9833b068a008c41f84df0f4201040e98b3d080601140388a7113ba010c4b440458042037c1bf815702aa01140388047128901c643c8828808f054c0aa89ab00862702022c34f106620a4057807080831e8441988290eae03b403086070089008e414854d0b7216ac0ab814702a616f41a28333004610d43ab87530bc604cc098868100c207843178041015a03b4272868f0a82011c4bb894b12ea10fc2aa86a50d4e25f403b873b09ee22642bc40478d1e03b43ab8829008202b40ab814702a6011c4aa898d05b6060c35286a712de265c4cc829303ee1cec77640478d1e0d040ab814702a60cec023895103061a9435382751292257c03b8249052607dc39d8579129e230416b886881db20a43ab8041015e055c0a987028083055c0aa8041021a03b20acc59b02ae05443bb8403010207545b0802302ae05543ab815910521e841a7883301e21efc00680ad1cc22efa3bbc02302ae05545b087570f3e0562022c041008a1dda3cfc7a1105220cc303475382a61e7c3a98045008627ba2cdc82904421e846e2859b080620fc42e887989662f8a42ec7a1034e20ce76e836e82db05b441947c781e21f74582436f86de08823d0c40117a9173e3e8866c8b67101409b44ab87d217f431142218442174401042218b8a17f42e285fb044110060048b40804300841eccbe7077f17f476b40b1877e17dc5fd40218b7a16cc01080b10801056602080ed00860436023894081db055c0a9815500822694022893e80432f3c076810d02b220a41ec81250eae00841a2833b0076074c1edc5d31cc50f6601080ed108e2e9a086c02101da211c5d3802101da04b40868b7b00062d2a086c10d10520f642598bd487b303b40108603079a14240ac802f0f8d0b1625981a681db03b42e78ec1069a008436688290b72051c2d982c507ae0f641ed8b2f17562e340118757040200042538c1b10722c642458c1308d23bdc2bb84ab0a450b162e780211052008c0208757015e02b45d3834d02a2054c44f8eb517c60b145e447578eae21e2020c15302aa26a40ab8155136e01044a1475782ae05440a9875713ae01044b3475782ae05440a98047008a251a2e7c0210046080401180ed005e173c1eb8bf301ee2e1a2e7c5b90b66129c017815702a62e3460d8757020e122c42e89588403173c5164021804205660588b6081db055c0a987a116c1008601d802101da2f6c5e783d71d8a0564284802117b62f3c1eb8bfb0bee00ec7628201077d21ee1a6800082b311dc23d80e081db2f6c7628bfb17c6145c0ac4021979e20a40a88153004220fc5f180fd0a123b7407686010796108c43d8bd481db2fec5f685f30db1008675d8ba7179e0d34076882906760ccc1638b6b004214240ae4889896a1f1a43cc15702a2054c51e89cb0086258a3cfc15702a6264c552804114391dde0a98155134a010c4db444d8b8e17aa0acc777179e2fec2268b6081db2f3c0a9815700aa0aa443c815102a603ec0768bbf069a2e9c1548159045209d4010822704563b74284882906820cec1a2833317162d84083879f001e2dac3f8c1251e4a0a9a3cfc54d0b7216ac272847508f61fc2076ceff055200840a8815301f616ac2d985450452094c15480211dba0d34153879f01da3aec5b08b6b08fa2fb2076c2a900423b74284882906820cec1a283330c020f2c2158ba717162d845b58107024a03b20acc0210b5605440a985b302b1220e00083b690f712cc3e3487986760ccc161815102a603ec43c444d97b60f5c2fb844c90f30cec19982c31792008476e850910520d0419d834506662f3c5fd8ba7069a0ad40ae875516d6003476a48718bfa18aa436c46b06e211ec54b486b8f6e09fa42fc37f1241217602289f0907f14e41b7483b895211d20e1c37f038520ce0118052905315345cb482788062ae2412c02f01e11fce0198f1c8fe33a543bf82d88fcf03c43df47c786a61f1a381c95b12f6011c4ca45e382ae05440a985e30e061f9c54e804113f51f9e02f806314dd1c1e07887068fa70aa411447d19cda07b23e5c5d10c5502c60ab81531dde02c402a47c78ef611b23e1c0ef0f3e0a9a3dec0f113391e86011805a86df05440a980fc80e301c41b745a1869e16823ccc3e902390b1616280f10a121f7443880208f0b0e3c772477b800220e2378c6f10d6d168600085a08eef0d341a88c04889b0004226475987ae03da3abcc1b171a03dc60245e382ae05442f187570eb2011c4b1806b12e51d660ab815102a6) (ReplayFast.packedGroup 6 0x19f635e85c9151217ac22f83a489fb19f427e4079869e01e23f8c0330fe121fe2e488b2906b17d4450405b8e5e016a3e8c34f0fa1078e14d81e286df00d41b745858bee1612379c275106903961a780e48c5302ac43f40df81be2602209c573082516e62f989f683bb0cbc0ee411f8bb2047a180c3010b7112ae2e884aa8b7b14042de401980322f4a1d8c3510761110e1a78442831306240c545e18d5a1624355411f82120ff40e881290222178476d80de804f118401389ea81bf047c2ec811501be39ac314862b0bf2178216fc2df0de51d5e1a9875690832104165466f8e462fd2231c4630cdd22ee24184ec9173288c3f6474f86a61d3c5b3476b82ae11e2260c4c10ed50076185801c916f083c334455b8ab615fc0a947d1881e17cc3e88374916b13541be48af95261f52396c72d0a66054a455c27700ee136402586b0914310145178a408b5b1c8c3c442418afe13942d68544847b08f412081508d0714ec58c888105823c5c3418afd0dee0c542ff8f3909e5227e3018537078d22661f485d11e0e1e623fbc5f30fed225e210841702a6140c38e40938a36272473c405b82120ff408881d102520e5c1cd8781004e024c02d487985462be2021c0370085006e094801b121121c60bf898902c90c9e1028311064d01c60d8839d00e11e9e29c83c90842105c23b8479061a13e42b281528c470e3c2e585e50a061e12100c7a70ec102c638785d506ca0804058862290bb0d3c2b747218d2e1c82427c3f1012d104e1b684410825212604e880d0fa9107e0ec8cc08817107c2058e288e430c0439048418b4e16d426f44af806212ba41fc0d706c920ce617882f80621222414c603078d206e1f0815282172e3c43b886502163b32404c6bd0b863d042f582130369173e1a985ce8fc31c6463947db892e11da3eac34f03f904c620b81308fa7071c0e9841b16791f0e2fe8c6888a3267c637410b8b8e170c08584508e931ab4355830f11dd1cb623c84770ddb133c336c49302a511c601787c280ab01545be8056829b07441fb8200829709d478b40c38a12139a05cc41b0795029600c872d17a5006659f80b9003202945f0802d006a00cc5af8bd9174a02de29c8f42804b12a4238401981862cfc00c80b717b100661a787d5172a0064254814c80332cfc00c834f014a2f840a581491e122fac5d28bf90cda2f1c3e980248dcf100c59d414d829a0524373466d8296052415a802488db3a941f583b58b860f2a061c34f029e0524061874916d1030e0018b3e816f101c05c40a5829a1f545ca80c302921cb45e980b70f1a202c322837f0cda1bb43c588310f2202945e68d2508da11ec1da836717b2170c26e47d5800a2cfa1a0c5f706811dfe0c687e081872cfc3968bd30966030a396c009167d1076216841c875b17dc2038340814b2e1424180a50f061ffc1ae83d1014a1dfc417878709061ae423585f1075a14241e68bd88ddb0d4c0a6814909661b9e179878b016d029624180a48d170fc4438427d84fa3b32337c45d0c4d13be2fc84ee8b3b20740e644ef8ba62cec1f881d1121210ac2778626862f05440e68287835605ca0f1c287033605420eec33104da06e20b7c1e30b3a0c5c13381dd02a20b8c2ca818502dd078e345831704ce078c39888ef0e5a169413a866f02c22b5c36541e38d160c5c2ce81e304121bb4373881a8f4f20241ba459d862e099c3458227047e0544102859c880300b4200468b862e099c0e741e3857605440f1826784ce1a2a3d0c0350b811e7e01a85f517c91d263a482f28ef717cc0fe46c78a0e1b1a11bc38f0b9613541be8785046e11e20c1c30902ee05d414d81828eef140c50a47578ef611a23a9c51908d600dc1a9877a853b0354282829d10911cbe1fe8348838711ec0e1471d88ee11d429284c702a50b962c58f0881fb040c07e82e5182116067a18b3b0b020fc43cc85d1019604542808f0102a509e6135827903991c3642088ba861b03f418681008e0712a4585835a8dbb17dc71f46818a721a0423c46738ce6213c0fd46818b8614e434046db8a6e11da367c353005e0a52353c4750a4a035a352c4790d030ccc23b41338c020f3459181328b1f0c642c745b98aea16e22abc005028910fe301843e85bf0afc37d83150451044e2ab82df0225191e196833903cd081e10380968873160421c4621862e1cba30cc037005e328a306c49308ed181e27d81528bc700c430645e184261784601430d861a05122c7c58f028116f62b0845b02a516e634b871c8b57134423c45a98a961c322cdc1d919dd1656170830b02a1161628b84ae8af31984593456d967a17440cb81550f311566248815286f30de422a83a68aab0d3c3e88ade85af125c16b454d8b8e276a298c50708aa054a296c2b518e914ae3078cec883b10740a944f787fa0da224cc509020112261a8856e890f22e46e18dc90916349a21fc52b079910d66f48e09056a361220fc7a71bfe1214698440b8caa381211bc5810ab2124411b815302aa2922200c1070fe103e640984d900ee03e423c42c381fa0b9416143ff8b0a162c23c43d99cc23af405e43cf8be616a21e0c7d91062261a1b7c5f308161f541e0434b872a0d921a2c4750c4211e20acc5cb06ca0fd40ac43418a2e138a19dc33b08e905f60be87db06e90a362e38db680430084146433b8042)) (q (ReplayFast.packedGroup 6 0xd3c2c7824f086a240c4948923124a0c1431e8573082a206445f8ec90e421a3c3488917124e0c4c14f82828f4f0d341a9888308021e9a40ac8151055220e1f486208f4f005400781e48dff0d341f488828787124434642858786071c14283c38f4e1882142c7a706a60d3c06983c3050a1bfc70647a787861e9c0698478912f225c3fe481b880211fa3d3c3e900123c9a37fc49108e50e8e22d83a28df30fac07e466d89f219b2327c5c306c918461a78e1086ef1314267828506ee162c2e1861086ef133c2628285082e0ddc37683628c23133c26282850c220e2c1b24611899e1314142868d0791162e098868d078d127e06b849e8b1310943d343fb82a6161c1fd85cb074d0fee24983fa8b0f124c4bf455b854a28222aac34f1c150e5e1cb815289bf0d3c1a88e0a86930d341a7815b1bf50a161f3881a83eb0cdc37c40d383ea034c1a48285099e0f8e36785fd0852137c1e5424987c617f412483ca87c717f41f683e30ab60caa142c353050a193a26fc4170d190fe6127890286930a14199c351069a37f2142c0d303ea0ccc1f983f902a6133c14243338ba20da42e880d303ea0d941c586ed01a60a16142829d86a20d4c70c42858bfa03b409882cb032d034e069811b869e230a069c0d302361882126c60d02a5046e1f485d10bfa0da4237833281a70d441a6834f1c8a034c103834f06a231f2069c11b069a0d3c1a88e4503ea0d4c1428493092e054c268855509a60a74069824d1c850a161a78351069a39142e883690236137c23b411b82360d341a783511c8a17440fa8349050a054c1fc8368850b0d341a78351050a39121a4c351069e046c1a68e4503ea124c0a9828598fa081e1f983970239046e1a6834f06a239141a985a30b4e13442bf85870b12162c2aa84d31ade11dc24b8e5318fa046c13180071bc1046e1a783511c9e0d341a783511c8a35141ce83490e5e15e40038071196239446f08dc704721bfc0c6802b000603f467e82071b42046c0ec810711b509361a783511a8a394c6b7834d1c8a085c13082351c9e001c0388285049a24520fac4fb09f207d4308862091070d4c6ff464f869a37fa310c34d069e37ea308c34d06a613146ff45559cb2133c72a452785ee27142aa44238926149c23b415782a6055c269847886530ef473e8a4082b7108c004860107520ca40ad44cb987200b461743a98c02108c1e583e906470024632415b8846056c77a419d84520b84112415b884618041e5840106aa00247a483e3060e1b3c0ce84cb06fa0dfc59d83d10646003c61e815b18650c1e2d2857f07520df20cec4230c020f2c0ce861110c9067618384230c02194c327819d0c411a36297868c88030c8c200886787d237fa367c3ed0d9d0c8e191860108463bd41e5852f0a4a0f8c0a987f3898a11d2191c4230c022c6c77a83cb064614bc367c3e302a510062118d28860f108c300800904420f2c183840107d231ea200c307084618041e583d10442004c382800f080234646a78cc510ee00cc07b8d7688030d341838423115a142411080090e0a003c61e8c5b188e100459d8c32860f0c1c36784830012108c38288ad0c020f2c1e88509001e005459d88770fe6219c01988fe90cf30b4629802d10cd1fce61b88ff005e226a367c3070fe6108c38288ad0c020f2c2848009001e2cec43b83e91106333467b8c8b0d9e3a7c3fc488398b20d4c20087971d950c1e08683070012310a183c4230e0a088430083cb07a2003c4418cb7167621dc6438307005e0382441c4230e0a0d4c59d88fb000200243008877076e31223f9c4230e0a004c1a986010796003c3f98cb51a2621dc1f480331a36220c68b47f3802600240078c3508461c1400980091896108c38288ad0c020f2c1e88509006623fc08687f291ff120c07047f386a6004c3f9887710721fe46b647f3802600546a68a390fe6355a47ec26314662b9434f48fb805a00cc64747d389160112247cce501423302143c28702a1067621185831de9066e0cd819d02a1091e123815082570fa444c819706d23c043e984a0822704ac247811291e719144e28d2491d312c442b46a78b862fbc21988e50d4e11da472c3230a02054a0d9c29b0365185611c8615178121c61a681fb04fe3a3c3ae887091c717dc13f4373901a2004381837291c30a9412847b186a21ec203cc035080e01e246ec007185d1c1e2fb8ca28def08a437c86f70bfe39ba05fc477044e02fc08046a18d02281a233c4b109b90eee23383ba8aa3120c22544ff810e09dc46e44df89fe156a028c0510aa10a6e14d82a1044906962e18011034a1b0c35685e10bd613ec26f43d9834a170c36186a10bcd01a62fc85c7143501961a7806507b202f45cf878d00d20a52032c34f00ca203c1ba806b00ce1c1a032c75d03d2019473048dd8e463b3476584fd0d55236620281b688533c4c1e683ed02a50f062148152836706cc0a840bb878202ea46bc3eb1b8923462138152885f17dc2b74147828e10ba1fdc3fb06c51f362ea87cc91870d4c70648c1805a0a52459c519013d21ae43587008d771aec3fc46418ebe1902244c03709111ec601a80f088ff11fc66f468d8a4a054a18ac0e3081500a635e88950d5a0c54014415b805a056a344c6890d1a140c590470b81ee34da36bc6d70f621c2a450c55f17ad060e11381830449) (ReplayFast.packedGroup 6 0xdf222fc04f0b8e094c2208d9511c607b43ae875f110e10546c3817f08be06346c78719080a18fc34d8659151510de21b8d7c88bf39840bf81d5031a194406887170d661a6a22ec22504520b84163832f04a110de6c48415086e11062fb8d94886f35ec21b8f49009e07b473383b198aa000c1d8443784be360c0278225033a08a411582c70f1219e432885dd04fe013c3db816502f636546c78d87080a10da21cc3d7095e2c443fd4435845613c21dcc481075d0ec64fa8d8e875f0ebc1d880e107722ec2217c5bf1b1910b662a80030a29106e13183f888330f5c070441580123152209c11f0bf22eb2200c267039e205a1ffc4b10a4d070e2ec89d50bb208640e18ade82fb103c0ec817c87f3013c3b243c788f211d411486b10b06012c3918b1e861311e423a88ab04ee204c766830885f3013c17c401d8dd600740b043c1878217121e2c04f0ce50f060ce878f04510b9e2dd84770aba1ba42a24273809e1f9c74241e38b222c7a0eec2430bae2b5c34481dd04e6078c1738226876b1dc42bc86b30d310e6e027842e872f0e6c1cb43a18e462e3c281806087231b041d085e4871b17dc28b84ae870b098c032437b8afe181a161c2c302050dde02786b486bf2f14081435395361f521a8c2311a390d3e15a8cca81e70dfc02780f2869b176c27e4349809e15ba199cd5d001e330202fc03710f5013e1a8834d00be013c6fe430987fe2c7a177c1d100d1013e02f8351009e1552030c6a90fde1ac2027c04f1552002402f8060850717f43e540d385de303202fc05f069e0d4c0698e0c82630e2c327813081a704341a9834d1bfe017e02780d3001e04b41998353069a034c200805f0ac60a0c32387150bfa17ba141c3331cd6013c069829d027e0ddc113822505ce0c24163405f809e034c14e813f06920ddc02f834901a60d4c1a68401009e0a74199891106be105c210837b121a241c2a9873908f2050c29283c50d1a239c44b88e509d2140c28281490aee1cac482890f11a60a0c489437780be0d3421a83f886bf013c592434981a60d4c1a6840116390cce2fe804f079611dc06984170fe61a32195c71d0a5e11da048c09100a90c1e1878730852f18041e3841911a1034e1a6834f01a637ea141c691015e111c79a40d3809e034c1418aa708ea11e41e1831303df115c59e411b856a0872056c5d10bfa12ac0cb81ef0c4d017e0278297015a017c08d8283158e0c1c189c5d106050c1e08d80d308e9035e249830701ae0f0c02a846108b20ed41b240d78922124c23c832b1e0a035c32743078a721a0423c883f1e090c161b1836908aa1a9a02fc05f09bd0c0e2fe875a85e3106c1e0411b80be046a0f7c2f10109017e00a805f001e0d440f7829f99c607646e841ef801e0a5c02f804f06a60b2c09fc21503dd04567878b3c815b0a5c027811d027e0a5c0278115053e0a5c2808391071e018414b805f009e0d4c0f780ad0597374c0ec8ce4853f0d441a78e0b009e0a5c08a845f038e140414b8353069e054c2498e0c827f0a5c02f862f009e04fc00a830308be0454165800d053e151c1e44303802a0a5c3cc829e827f0a5c02783030f32045422f8015027e046a181c015053f0d441a7800718f90a7629c83c909ae162214bc333053e0a74310405f86a20d3402f82971bf90b6e2d38306853b0d241a6801508fd0a5e02f8349069a380a09ec50109f611d202fc04f00be04f414b829d03aa046c142860106c611dc23a852f09f6035c0a9845f0ca50b362d185a509410a761a9834f1c1a013c2488062852f017c30842858a4a1832141c04f0259093e34683cc80c718041e583cd08321a3202fc063009e017c10a81ef06a2386a126c4930dda1dac396834506f90856248838d06c507be0f781310b161a34210824c83df0ddc23a864f071604fe1e18478827b0d4470e806b8ba22192031c29d06a60d342008e2680bf2aa4027c063009e137c069805e80c30d4463f405f827a114c027806100be01ac21c847880d7114c216806b08e904f61be805f06be11d2035c5610ab1018e027829c80c3003c1a8804f0aa9017e1a8834d009e37f2028c47908ea14cc2ac404f87d20a7c1f4834d06a60d3c030813f00c204f406982850dfe3c240a184790a5e11d42de8353069e018c49688f1125615dc0a4830300be13ac467845d00a21a3448088430a0607bc46a892f015e1cec14b84bd108a21a416682db009e237a031c061027a034c14286ff1e12050c23c852f08ea16f4031806b11ea23b412788f916760852127c44109d60d441a6834f0c6e104c40a838480c304f406982850dfe3c240a184790a5e11d42de87a717d60fa41a9834f1216243447389050aee13ac12780611192117434688430a06234c48780af052e12f4422874d019d093e1a68353069e33cc67d8401116a33d43958cf90e32244a09ec7a7050a034c37f8beb1e120fa41a68305027a10d4127828280c701ac03188c485070d341a9834f11d6240c491806b027f33cc00a881a827b0c143d3828501a61bfc5f58f0907d20d3409e824f086a02ac463813f122e0c4c743413f86a60d3c49489031246249431e86970ae61c8438684c2827b0c1406982850dfe3c243d38beb07d20d3409f813d114a0a0c2d38331086a240c4918063109e232a182c3e9053f0d341a7800f000631e2141c351069a))) (q (q (ReplayFast.packedGroup 6 0xcf42018417175e133430181990576055420b833d08060fac1e685091d5e05a46f8819909e200cc67681e1198113c600088390ff238c2266c19905760fac30183cd0a120cf42018417175e105c1b581990c060aec19e83eb079a14d423280cb0876055420185091d5e133469f42bb8576137630b808288cf002c6ad44598006319215dc199082e180c15d845908ce137466f84b300661b9c0d344dd8966120c07381a7157e0382233c60309661a4426e44598576180c20b819908ce13fc7008603090614ac22c8ce71d96180c30784f1076e12a47668d6304ee1fa222ccce706d6180c06d84cf07a20f341e585350876116402a452b8a56112a27fc2bb1a71133669784ff1a290aee3018417057612cc26685c50d6e194466f8e05093620e43b3465189060f7c278c033099e2afc0d344cd89e2105a15dc4170c06194c35b82bb1ab606640f08de88577180c2e286b7082e0aec6b383b70c1e0f7a15dc6030d6e066400281e10c063374019865083c3180c043807704ee0aec12882a50bc21aac35686ef099a07841e6465389e2180c2338e070a56180c2a844f18c061a443298d3088cf119c34884670c1e13c466f46918c1e32e20cbc5d107d2065c59e8509080621b2344c25f0ae519760018c6a8c73038c7144199833218e432e80828cf3002c6b44199833219ce30186658f2e1712278c4831449066620b84f1033214de1108dfe833300bc29b819889e3105c278863b8b7e3802278c02f03d2119430183150895066601782950f0634dc18a819909e238a20ccc199062a18ea063c5bf0107000c6364049818e0124041802a8ca70edc35b8d3c8c73194c31c4663800a358a31cc5bf0c72380232ec60313cd189e25d86268c7316fc31c8647082e389429bc53708ee11ec23c84a9034e038420183d1113d193e18a80e08c7316fc31c8e630f2e1ecc2788d388c7312040718e30882f18e4007864f082e15b47004417882e18e4004800f1872180c01980e30ca1193e31c800f0c9e180c0aa800918ca105c31c800f0c06002435b865100660f7c731465180020edc638464f8c9e194463286538ba2398a328c4170c72003c323864f0002180c1db80e318e1193e00486388c8f00bc0198c888c7316fc707415587d60cf41e685cb02aa0d9231bc0010c060edc0718e128c3700cc13944cf8066038220bc2211c1a0cde0048c6a85bf398c5f584cf0a6e3d2c36d860305be0cdc30d8417113d189e13185048c47212c6fd429789260a5a310c2d11171178e2fa85e28c2307643b045e3880a169a22dc4750bc611da1b3c36706d2116c28383a68c0f00d44444605901a208414445ef84c20be22f2c3fd0879130e25984c28bc712a428488348bbb098421645db953e1f52034c4bd00d10e3e1c786088b7b00d420384e28a87145c2a145bb8d7a09422d3c1a70b1f2b14271458b882a290228ec035069112f60038c54892b22740f6445f8f421f52222c5f50db110de2f886d8885f08e427d406980d235f220ace6d03d90f7616b84d51e9611d424883b9163d0f060ec83768773160c03043ad87ea0d921c7c18d03fd0816078874480d301a45a68d89071e08121cfc749045101a66c6842f00d2119421b8d89073e14746cf85f7075a0ee46ce43ad875a367a1dcc09f1a3d0ec6254858a873f10bc03484371b120ec41cf8d890a2e17dc22f43b1897a0eb62fb81fd041620dc7618409158211ec25485bb112a1bf438b86c8873f0ee46d34373806a0eb2034c0691b090d160f487ac85cf39ec0fd42db80ee09dc3a4406980d236320bdc37303f9050626a8f4b068a11d458f800905b501a621b842f1af6171c20a806910ca362422081fb1d1e07b40a08d831b2205ec22241418d7a11040f68e6d1cce361c6c783b107ba2902034c437085e35ec20a85c71b1211040a082e70cc217e40fd8e8f1cf60e7c112822704a609c41fc82c7031a0b8c034439f84563acc2b342e79b1211040f6887102f7399c6c38d8f076210140bd81b4828310547a4842f086e362c35e85c70b8a00a426884c707820b9c1348271092a05040a9839f0cca3d02014c02908f1162e13b86ac809f013c46041ff809e07fa2c4c04f10d5051e027814688e3013c2384585809e1dea2bcc04f0f8d15de02785e2879f013c1e74573809e1ef22b7c04f0fe115860278824803f013c00f455d809e1d420aec04f02b90abe02782ae8767013c1d94559809e1e522aac04f16a511f6027847c8aa7013c3a34547809e1d0a2a2c04f0ea9149e02787b88a0b013c3314501809e1bd227ec04f10b1126e027849a89f7013c31c44f1809e1de2148c04f05211236027865c88c3013c24642f3809e0bca16cc04f05b10a9e02782a6852b013c14a427f809e09fa132c04f04c907ee02781fa8417013c10541fd809e07f20f6c04f03d90006027800088ab013c3d7442d809e1e4a1d2c04f1d2d0c2626c8308840b013c216856e836b1d7c44641418b921af4404813d0cfa0e940da85a708aa118410283c104ee0504040801689d316145108408871f01ac2ee424d831a286210ac9e7071e172c3028665042a09341b040739dfa01cc3118ac289bf17ec4f344c3934e1f5225ecd21095f120c1d7445f8d2a364221bc4371b250d660de80698a9a0d640344437886e3632078c04f01e110de6c4842f086e117c6be40f381e6) (ReplayFast.packedGroup 6 0x1b5a2bbc5a30b150c4e018875884d70fa418940ad87d202b20d2c26b034904ae2e8812a85bf056c16f43e187c20da2277c5390df110a62fe8428861300dc4f940f981f20c22141c3e90505052623788408277006c27740c182760302098c3e10261031e0af80c68137052404d40b18bf602c210ac3d70aed01ce16b821500e5162e294858b08ed16360a9852908e6162e2b2830c8b0b03c42c241198b460464294830c8a6f01546d940bb901639b43c680ba8a6b36d4063c0c700c914ae6b0800518d5148e00583c08a33002c6264043808628843a944ff8bea380a26fc519006e138a26ec76305f113362fa858a81c300c407044a38062324a24ecaa102a111ae7a48c6e86b3000440184fb06b207fa070c00110460f5c3688b1101c10c8e1918dfa88d3002c6af44238006318a1e0c00318990eee115885e862b00d470c4273805a328a0e2c4b30565032e0028c3880cb2d340328ce7019601941398cb9046230e40028cc104ba0be47a485968197108c032c63b062a09cc02a80cb00d2019401a803b0d9a1ec43ee83bb046207121ddc0350002203c1dd835710ae12a45848d36877701e41abcd33001231020e2c4fb03fe15cc10e818f04b20b440e287e5056d019602a80cb00d209cc1e086cd17b22f741ab8e19161212a46348009000a382c0328d5e86af08c424183570f6a1f7438081670322063c1dd43c180aa34d21abc801106e0d741ad846906ae11aa1ddce5f043a09643104315878200d402a80cb00d216fc700831509390aae09182aa862b0f5c070847b16320c521abc56b0a9213ac223852280f3101c01a83af000201e4159882306ae0eea24ecca3006a0d242f8866486530ca469d427384e616fc6f842738b7e0f046738055019601a414c8e25019609cc24e806b1c0112762578d3884e701540348f1704a600d41398e2e85332c2429d868311023c5c16086f705321c4c12844539abe01dc710443f801231da217c6e11c15008e20280228847015467140cb819616fc67341578ba2081c211833b0922055a065c5bf019631b20bec49d02fa1efc254882108f214243cf41cb8a061aa2085cf491be1032e0e580cb006616fc1e084070b4e0acc2fa84a91c5e042c71986270cc50f062df83c08197002470784df00aa108400480330b8e032c2fa86228843002470544178c0a07f21acc18d06b10d862e883608783015470d43a98a32196a1b1c40f03b206d2116cc6903f300146af41cb839616fc71241db8026357a0e5cb4d00aa16fc70d83150ea503962fd816881973b2c70840998bea0f02037c3d7090615da02ac22100aa01bc6da4055813214f4382884703960154037865c80ab088403780550196214c6c540cb80de032c04c853d0e0a211c0e58866819701bc04c8705108e14f40e583d119ca3294712802d0cee1c2c714409980aa01bc1108d8a80df01bc42983a880cb0974032407d9b0e056c6c7406f8196211c1f4806f0132032c09d8dad108e14f46d780a100fa354a04cc06f192e01bc04c80cb19a200b43828403034e12cc07240998132105c065409980de0264065822d0e09032e065806f1af50266037846519a2325c6d7802d013104ee29e87050582076a03ec13901f901be1d4884700de1c1429e807d01f901be33983a9108e0fa41d4884707a21c14229853d084201bc1b58603085e00b466f80a11982339c07e8cb902760d8c0fc843b06fe06342a6442f87a2119430b80011006380418a835c867b000419e44218752105c21040c18a7a1c1430180c088430ea403780cb0a7a1c143018421005a3374060c0c1087d108638284030a7a180c00081a70966108421f8d588843180c060842f076e1fa42e243a98196180c3a085c480df01bc1d4841787d2211a1d4c06f0196180c4f38d8c80df01bc21084171bf60ea46ad8e0319be327c243c25d08f9105e20b842100de02846608487192510860378417084214f438286031bd210fe16084a30b1a1bea210c7050a7a10fc21084a3193a121c66e44a39e2e0b044b68102890f211c1e88486887f3384650802d0c6d105e0658d85019632540658ccb0c0600b400083b70c06364435b8d8c80df032c20b843f0e0a211c29e840302f2337c64f8dfb005a056c153847f1da201bc09180fc887f004c6cb4417882e211c1e8843f0026319a21fc009087d121e232802d0c9d10fe6708ca11a6600b447f44178196105a217cd851bd2030629e8f170582030408144178026361a1d0c02d00010d8e24184a2867b20e44078196857736c40ad8db883c3004c6a940998002180c04c844a8333000c62e40e59aa6001462e40cb8b7e01546db409981c6121a02ac2210132015432e409980aa02641108e248133066402a84170132180c0aa8536813302645b1860302aa08846728033052a1e0c69b8e29081608e407b842f01520f44082409981320884672864d1c4d026604c82211ac10266002822118d5015620b81e101ca13742328199082e0dac30180db05760fac19e80cb02aa0f3421f80550806142429a8eaf1d5a10ec254836315fe1f3c04c43638c060fac1e6853502d210fc1cb8363000a0e846b442bb882e13343018c6518820aec61c44cd8c061334278c0051ab513360028d1519820aee241860f089507860cc860301b60aec1f5833d079a015403a819905760fac30183cd0a12)) (q (ReplayFast.packedGroup 6 0x15e601a858f056515c61bd8570849b12ec12645358a6a36aa2b8cb3d038e02b40f7843a8a8f00b42e045458066149229ec02f000106d66dc81b50b7e36da0dac43f033206d2146c4bb0fa106d6668840f1b6e216c6d481d903da0a340da4089937e022424a452f88ee301c23c43c986ba0dd41e88403079108f611e82248a4b103c0d344d78bfa153a26ac8470a7a03f224bc3950cd90b6e26c8478825b0fa409642c5881e00b416240cd8d7a1d2203bc2db010e01dc36186bd0199080620781d9040112562078610890f04ac2b6447d91c21ab2236c02f05290dee24b85d5154e1f6c142837a80c71b3c031424f87d21744103824f06d110fe6df85f31b710f8641b880d032d0dee1f483e106f60d821a9c48305cd0c161e4840306a5035e1f580d7060a11b21bccb3d11320de43cc441d85b2168473d870287df00c464843e38a2e181a1d2c031185d0e2e4c88348869f145c36843358a2e0cd21a3c4830811007e00f88bd0ae5024e24182b501250cd61eb8bb08073003c01c41e586fe079215dc54112c90abe0188c98853b22c414a42578062327a126c2630a8d09263838cae83cb09fc3ae8263161a093424a41438b4e37b209fc5a31c3502be31b8db280fb1b7470f4073835205ca01cc013007204fc157836b049201f201cc13f0492332c00a8249027e352c01c8073068e04fc157815b028636542bc8d7d015e364a09fc013055e056c1a3825707de04fc01980390b0a35aa09fc015001204fc30d826318e504fe01c82af027e0a746e6407380260abc15d815b19d20aec66e82bb066a09240f28cc1055e01cc677834f19a50cd619a82bb0492332a19ac3350576337219ac2bb066a0abc0ad8ce8866b0aec0f28335056a17cc1c58cc7074a32fa1c5c2b501b610fc1a78cda866b0aec01c8cee83cb0aec0bc81e485770aec19a801307150aee00a83350072004c157815b1aaa359415d8d6a871709246a54335866a0d1e26a82af00723d2c23a85250a5e162c58d83e2866b092419a8d930072005419a8df700660abc0ad80f10f7e376c23e88111cb90cd6157815b0072005412483351afa365420e8d8e866b00541248039055e056c01980f10f7e0cd46e5834714650cd61308487066a3772124c2af1e12092415741e1805a3252039c4d517d501960168c9880731ccc01c4061805a0d2201cc039027e0e2c01c813f00ca00e409f81e1007201cc06380610a8901ce0f080c700720184039803900d619340f080131ae2031c70e841d1c45078601c81e1027f0fa409f403980720fba0f2c01519a502be2f980ae8287050c10182e50a72135c0a240af84c602ac0bc81d90e323a1447e87bb09523b0c23c84750a121b94154822710f207944dd80af149500e615783bf007113160048c4c866b365430d8e3a849313141244039855e00e47008571066a14e47a58e32866b38cc26a8f4b001214942c583351006126c62a4571855e00e400a8e010ae2194a2bcc9e911521caa2b8c15b1c6a0a7420e8e2e85bf14e4352429d82b6268413f849b1afa14e414e847707a211ec0224039855e0b7c01c41e18c9a07822a2c64d1c410e2e3268ce2807300e40ad82af8c9a1b820f0c0151ba103ce2f98cee80cb19346d9403981e637cc0798cdd01e636b40798015007201946fc81e11bd217cc15d82af0012315a15dc5f30a0107866fc8ddf0be608dc1578d7e81e7005401c806506d603cc15d8cd11b7e36a41c581e0890f00cc15a857881e703cc12b447d80660ad42a2434f8be60d3c2aa44739d120992079c0f307dd0abe29c829d07a22b3c3fd40f3802a00e4032847d055e03cc29c8f4b002600242398d55079e097c6284473853a0f4429c8f4b071617cc6ed81ed0ff61c64130888708f61a7c254847281e717cc009800901e609fc1488c4a81e717cc24384d51e9611d4292847b0b1603ca243c487006618a41e78d7c890f17cc42542af80260024627847d00720abc29c8f4b002a381c20e8dcc855f00540098009189e11fc6c28dcd00660aba23ec0150072019430284870a723d2c7208ddd04be11f47a18cae890f37746ca825d0c35113e36385e6887f17cc2ee428f846200cc15a8204807310fc147864d00720054032844f0c9a387432684870be609fc1a4875d005a204464d44879bce396c2438cb2807319346d98039087f193421f441d84c60f3a01cc039051f19340ed403980760054032864d083a33545bb8b751a12341412e85f305f210b41a483f9056a0ac401c818f051d107603280150c9a388c6e88e1d071709741e742378be6126c13f40658c9a088400a8db300ca374207fc229179603fa0f1c47903c611d20a0cba10ae211e2030c2370282135416b823700263d2c23a85290a6612442c68061071622d420e87310ffa0cbc365469784be058a2acc48d0d2e1562173c2e706b51a263448b0f0d2f08ac3bf46918bee3822341c5f718e9193632683ee8ce717d42fb8e3a8ccb17dc720464d8c9a193a329c0131ac519460048c748c9f0024636464d8a3a18ee2f88ed687370e6c6b546378bee36fa311c0310ab118860948111047e066a1eec031006a32221bec03519bd0cd623a833506f905061ee81408c2f08ac0c1460f914e0d22302c0131ad5169e2cb83488b4717dc71a45978bee37e20eec1a103b9093e248824e8b17056c44b454b8a96) (ReplayFast.packedGroup 6 0x29ec53a82530d2608941148a791116156c33f86f108ed07ce0a784bb008207cc14583790976006414c806900660e82145c14f008208840df84bb05161f446c7803310960a360038450851712ec6ca85451c7507ce12d814f008208840df84bb03e60a2c1468e028517367c2a28e4c83e700e42b841c584ea08a411183e50a1e1a8450382c70b5a077c3f586ab069a18220e0c2e91e51053e02080390c6d051e01c8e0a818311e423b84f90aee143c13a839f0cfe129a045c67f04a101060e28ce5038203040e28297051e071400c83e3051e0a2c0e280c1028e006470c804100d2052c7154041900e101c01a849b024a187c15384e3104621bc768850d0a26010403683d707a607cc0a781a7095a022c1698add109a1cdc31f8c20851f070414584bb06cd07060e281c085170ea40e2c2c5028e0a4415881c5006a11140608019051e004400382ab13be0a2a155c01104463592147c29105620714155828e86f3388c3e88e1c85230de415580c100320a441f38035002a1a021f3c2230af50de606080151c150aae15584b106cf0acc158c0c104b50aae06082ab05620d9a155c0110c960064060801506f23c5c16082531c1600d4155437980221a3c0a3801506f10ac6055868f002a0ac2148c0c105210f8e1118e2a818303040038c6a8753005470640c181820e2e0088007189903061c580c10c02051c25982ff01821ecc503438b8182056c31b43799c2a361c6ae8033096a19c43ab40c181820b160038c3881830304320800718de001c0088c4d09660b1420787d11d5a284465740c18c8200640038c39000e00446268007018212cc25e803307650d9e00a866c828f051c1b341a3834605421b3c00718c90b4670185f31c11051e0038c6b000e051a145c51d18d1051e03581468413277c6af41a58cca38820a3c28b028e0de41c581a5003200446748ce31982101426f89f900d2052c67741a586f20b4400c8275045208941b589e7034a172c1c5820885a300641c5827500220dac16880690296143c1cf81270ba20d9a168c03307521eac168438b969a162a1bccc3900320e2c13a836b06f2172c4f381a5044a08a4104c22b002209fc0fe87b7101a05940c686090b2a08242f4837f0c8a0dc42078d6487671494637438b8be23a9a0a3c28b0ada0e2c6768e39028e38821c5c38b18710e8615985251c390e2e25882b318d10bd64f18d5e85a314941598c80856f1a0c634428b85160054670428b802a0a2c0358dfa8563385c70a8e0b07c6357214bc31507150a2e14b80150516383470b8e110a86382a14bc0150ada37ea148c0150c9a382a141c4ab03de0a0a145cb4d002a37ea00cc00700310516300853910c2148421384ef07ce0c340a2832d0241006600c8c5c8317328c2fa8ca882cf081c0b340f381e633a20b3c18b02cd09f61a489e11bd9062e3cc889907d21e04346829682cf04b41bd879911320fa414187810ac61c541358339022902ce3238cca8033001c6318c39003219040c58167016507de203857882cf038c01a8407056612a423c850909c617c42fb86b7190902ce00c818b0166190413e887702f2059c70e86a118dd059e2f987d104ca07ec25487831d123a3c23c8539188a08c43e48ed30e02059c72f82f5055a07dc1458b490f8909f663a822118d1062e320801903160eac3d8827d0cee00d41a485f100f205a4348427d8cd618e401a8349006a0bcc73688e907660acc03c84a905222a44703827d1ab50a462f8816909fd062e63480190c821a7c0c5428f802235a20c5cc6b031631bc20785cf002231320e0c0111ac1062e2f8854e82b332bc2f98ca88033006461c407b8b96056200cc64100f602cc06d836b18d200d43d887dd18e208cc28e8893138e13ec0ff85f700320bd40fb82d105160adc3f18b430fd901ee059864100f6062c61c41bf8bfa0b7a0c5c53918e23d0c110823306d605e463a8019185e2d0c01684fb03fe15cc2e081bf03820a2c3ee889305621f1203dcc3918e20a3c2b6864103160a4401d8c6b06d6006463a8b4300f61a6c1db407b84661edc3ef816702ca224c4e381f705a20ac4145807a852315b4632418b98ca30bc0c5802d086d0a3e2b680b318e2214c301818b98ca31ac61783a1076d04de0c6818a8167318c61c8641016601a414888230d4a0a3c09b8c74851f0a3c352c5bf18d919de4c887d4851f388c1478d348a5b00446b240b398aa190405983430fba19dc296469f8c021adc636467798da19dc620828f18e914b66388893044214b2059cc550ada31ac0088c4d0166319234dc5f104fd04de203813682ab18040aa4699898e19f2340ca010691009e01380568cdb00446ae460d85ca0c3224fc5390d023c24306849f1e0910ee330843a8ca7174427b464d828e3842320c0150c6f001c6334629805a329230dca4118dd1846018885c8c0f000c63a45e7880a1d822c6c58d1be5177671f85f31c6d169e047862c8b471a7c44381ec87df0fbc69a458f80623272141c283116e12aa2c6c5f31bf1162e33989648ad319040f644a5896609942e78e9f0949027625d8a1f0139113e22785e88abf24e40fe453f8be6365224bc56908ed0aae25a829d05562222058c3e901610fee01c8db081df03bc3d187a487eb157c29f4159867612440ac84790a660fec1a5c3f506950566268849702b1)))) (q (q (q (ReplayFast.packedGroup 6 0x2ee6358c4118ce0c2c0168c39001602ec626430b98d6319c63a8559189a002c61c8373067a31a2166c03103dd04ae09582cc84fb3b2c13e42cd87d222643cc836909420b342d78f010e220e9c414843b095507be20281ef06890c0e2518d5e84af095c6fe41ef87a218720e2c5170ff1053e1f48899029e1e641b483a703de0c0a05dc25d096602ec0e281e085df180431a426b806237b40b6c5fd07d205b2037c5d30e6601ba0eec013189901be0378c67007231ac6208c2f090607740ad85fd08a207f4431855d084a30e20eecc75056e0774634421585560d220b8c4d9005104e66a0834f1a69040669b80a11a2901be617806f1cc631a408085f508d631b2037c06f056e04e44198c3082730adc080c82f18d1034e6a085f71a6901be617806f18c6147c1a4802d005e30e462a85390016313412e855505f20fe4154822b031a040423b80d302e101be635806f18c6147c6208483068630bc0508c4d027209ac62a4139985e135403081391871024e0ff844280df31ac631806f01263102037cc41090601bc15b830b05dd01be6178c41090601bc10a8c6880df01840378c74813731c45028c6c80df0284620848300de313461c813918da0b9c1c18381140a2d0c2418355089231c411a869509fa293c288850b04b2026a049cc75185e024c62a43678f063a52037c06f056e31ac177830b090634bc050834d80163452185c5f1064210ac22842ef988231ac24185f10896132c0f4406f861601bc1778c6c80df08ac0058c6300de329470c86231ac101be2398e5f04ba3454649806f1abd0d0e1d78c6885df318c50285fd05de31aa185c31d0bfa31ac6318c390e9e0c2c177433984fe07b43ae8e6d1cc2209c1ba42e386720b8c38f42e583ee337a161c53905860b942ab43418d2237f2093c4d916b6049c357431d83e60d2207dc31b020603ec39483f4861b16942bf83b884c733241318d10861700b45028ca685df02840fe880105de120434a8509063a0d72177ccab1ace15740058cea85d30f5c1c642d383a20b4c08842d589b60a4c31541dd8a2e0772169c5f90cc2159a09dce1f01c232aa03ac13b167601d448442cf88b2337a159cdfd080a380a158c0370bc50abe66080331a950aae00781f2853326d46604297993e00b466f4291839a05ca09dc13b167624246148f42851f38346fd80a11ab90a2e650855d19c10a1e1498058808f17641fe81d10252302c76d80470371047e143811e8427084c0dc428787fa0bba0e1ce1903863882141c1cf050d09ce2938d5c84d700bc221425b8506300c19c8714849f020c673423799520764644422386e6339a08ec3f3072a04720ffc619061236220f9c3dd04e6338a0f2c1ed04ca3a7c73688f283c31efc3ee888e828b127c0a241678072059a03dc03900f5077601882ce833f067c0ee411585aa152a059c1150165075601c852e837717f41274155855e37420a0c8d702a9045601981e08183003400c407999a201e41c440b582b603b41f4826b1552045414183390e3501e60608019037614d405a81d5028201e46d741d58a6e06ea0e2c83711e506ee0608db503760efc6db41bb9b66101c01a83411b7d068e21386610b8e1804068854d0a0e14c4367898f0851053e33080ac828301ac0da40c1807203046d841378976079442440c1836a3d246db40b5803236a2045c5f703ed006600c885a8083145c04f401980320b12011c03919c1006600c8041011609d411483e50a1e008c05a82bd018212a423a86ad054a068c09340c1829e0064020802301160714159825a816b006402080230116071413a82290a1e08ac11183e5058e01a40ef8033071d022e00c8041004600440a7808b05321a8405a820903ee357a05ac023029e030405a802301160104350814f0bb6096a05ac0190046022c02086a10532001c15b408b8716022c011814f008202d40348137095212ec23c85091c42069432d41378566035e7a48e1a816b022c011814f0032010450380b5095212ec23a84791b26390423d8509093605741a188850552089c11586851c7a19d436a81fc816b006404584bd006602d2045c0410046053c1c5808b018312ec7a48e3281170acc110825a804700440458d650116053c020801901820a6406b88f7026e12a423c85091abe00d401140d78a7211e40088d650952064c406855e818301040a7808b0182035c0344137882a064a06bc52d006600442f18d5e8183022c0088d650116010400882211a9608dc6b540b58a0a094c1128229033a08ac16381ff061604da045c0ab029e00640208141000e02d40dd84a901160d5406b8069053203042c585090d0e31a206bc1bb0952143c1158007006607fc292818d0c12075430f8c808117050405a808b01ad06ee13a822908f2012c3f5408b80320104287827505320e7c15283e5029e07cc01a808b0376380a045c0190a1e09d414c839f054a0f94045845a83e737f40ddc2d704a1035e02080b5003205040038275029e01a41e3803309520eca05ac0190082050405581bb0a1e088401c85390aee16ac060830d01ae02d20ddc50f04ea08841cf82a50452001c1f282c706620c2c30485bb037505060a081eb800e31ca0a0c14f008212ec0f983ab080e215c405878d028212ec33985da828300e40f584bb0156006414c8ee1028201a427981250e12) (ReplayFast.packedGroup 6 0x206024816d009e3624220804d0125016e18685aa809f01245a6804e80af087c65c404f809205b402485d9030608ac19d847b009a013c65780531a81013e02681ff00ae013c69a4057809a07fc02485d9030608ac19d847b00a61c1c1a4405386ce11b2027c5f7088501260248d8d00a601246c2804d0b9a013c6c48003140e02cc6c780810a7e0d22027c0211b2234741898c94809301340298021007201246508d331bf6384c05188550f06013c0018ce0809301340298021009234f4655802f011d012602b804d00a6016c04a80c9010207fc69a80491945025602d804d012a03266538d3908da1e0c42a80a38ba6185a04ac057009a014c01c85cd012a00bc0248d411a6a281c2c28d3a812b328c0018a070166056407e405b809a014c64f80f11a6211b4001878319be016c25485250a82380a02bc04d00a6008418480571a7a32ac047c0491c61015e047804d0612014c04a80a300ae032402485e31a7503262f18ca8812b023c02683090756014c01081e309520254051cca707ae03dc69c4095809a0c247a4809507ae01241944095995e3c0c654408f809a0c240298c9f1a6211b40f48783101e016c25488570006337a024c10f03621dd411580488103180c17d407382a2073c0394049837a041c2368081054e1e0c1bf876d0092028a040c02f08da16843c184a900b7041c23a847908f61424054843508e1015e2e68eca80a7008402685d3030608ac632805318aa00bc6174053852a1e0c6208c5518e22154617404d82f2015c02685d90676161c0c18491047e08ec023816904060af40818533072e0eb40a9404d8042015c040805b000a014c0ea85390a66062c09e8843009a174c0948111031a06b411f8169057a08a4129813f07f102061608b190a762c242fd857d0b2207d202dc05702f2016c00581c102560a24636405b80ae00e40bc801700ea04a40c6808100b628046ae841b1c29016e010805702f200e400b808103aa14cc0c58075056e016a040c111047e04a414d81d1007201d42e9812110ca055c0ee811702a214cc19383f7011e2a84219808080b705e401c801718da173402d823f0305016e02b82890406032415e822904a6081202bc0570072016c02b8179008f104c08f804680af015c01c807480af015c0028057004202543998234812b044411f8129035a06a40a881b100423bcc07a405780ae262c09481d10536035404a8151042218b206ac03902f2005c094829b031a0744088803900ae262c12081791542078402c8ad9057e0f447a4822904a605fc3df880d10023194633835d08f620ec30d8c68812b09bc15f822880af015c01081e3046a134c264811103a20a4c11f824100b1015e02b817901f200e44c5881d1de6025202bc0f9103a00e40bc80570452089c13880d480af046440e817900ae0cc40dc8128823300842e68183047e09041448ef303c6131c268828681ab08fc04ac1e1002d015e163823f05c5013608781b10eea08ec01581cd009a0322029c021000a000c08c860b0072207406a8121039a1dd40298227047e05a40a8816b012a015c145802a80a70ae44508151012a014a090c27102410a2e09e83a2851317340c1823b062d0a1e0e88286848324ec24b423583aa00e412081e283ab11dc2c881d4840b04f42e683f9031a05cc0268339095211d428185ea822f016402b8117011e05420eec229033a228424e41cb8c62072c253418b807221f20abc00b004211dc3058591164615940ea859d00b103d60f18039065e03d4120827102ae131c0c540f5865e11dc2c884f903ba0752040c0f5010107860e685a702a10776138815703171b2c1cf412b80720af4095801682d305440e6807282af09c43938bf4825709bc1144121857a08a208dc48b0ce9045620c8e1a803f174c00f40fd825607f200fc01f01d7002403740e5869a32e200fc51f003e01bc07280eb088503c63cd8c9e81d7000c05940e580de000c14581fc81633b2c6c7401f803e05b405840db8c523392058c06f003e00140ee85f10162088429c852100060b0c1f680fd065a048430640b1800a17c41478003016207a407881e11ab634542a88d6081630a5c14c848f014218a200fc0b103ba01bc00181f30ab2007c432858b02ae0bd200fc0db000607cc2ac80051abe0a240f981e9110a20e42fb81ef022a062c2c58599100e34ec072801f01d638da08ac1f30be23b2c0b48991082201f46a08249003e03ae11a87f9090a19d412c8115040902c60ee811b03e603c43df87dd03c22bac05882091ac638cc075813e841317c417d40b1841201bc0ee811b03e603c40f0800501610a2670585f510ca3842104ce1b1c0234e42578e248163357c10480b113c50776037800503fa149c649855d00063302095c4430515046e001806e816301bc07180b08177000c0f940b18362043c5ff824b054a0342037cc6300de02c42ec8c64816301bc05d8c65016200e4633812d18d20e940f78ecb18dd02c60588e6318d102c661780b1074a0772058cc671d9631bc1668c690c06279c058812a817701bc63280bb02360e940b68c68823700e46338c4118ea15640f480f1189a203c41187bf0fba1a2416b8c7318e20b6c11a811b18aa2194005853908a230e41448c68817730bc0378c6501760c2c016800f18710c2e0378c65185e02ec0eec55903b9)) (q (ReplayFast.packedGroup 6 0x37e188859e81b3006c6f64071807e038c03840b3835e175c0e6829102ee06ac123408d8bae17ec3878111025207440468625048a084a046c5d70bf61c3c09481d1029a18940d4866880e302340388a0103fa1ec4670408d80c201c4500800b007e175c1394071803e01c404680b301be0262059c071003e037c01f808d003e175c094818d10ca38bc0be8ce6811b000c038c061003e01c404680e90a31026671a82231c49023663a8c3906e631aa038c06100e20adc0fb8c3880e3002c01f85d7056e149c6264061803e018406f801b18c5018600d8df0803f0234059801b003e006c6f6801b003e006c04c806100e200c41eb83451be5026600d810a80c3018404c801b003e37b204cc01b003e0264059c01b1bd5026601f85d701320b34059801b003e37ca059c877007d026600d801f1939024601f85d70d2d023600d801e80e3006c64e406f8cfe17b201fc03f00e6006c075803f003601bc0388d2e80df00fc00d806f00e301cc00f406f807e01cc01f83db003615046fa803f0b1a01bc6f7808d090a02cc6f4406f8036327403780711bd2122c02281fd0bfa0f442b085211b05023664e8def1bd609ac19e407180e2059a030c01b1bd101667528491093e0a141f582f11e0a02441e1403f8192044400d81290542092c175803f1c3e34d406c8dfd0916174c28f808c807f036402c840b007e34c41d78d36807f036402c840b0036032401d85d3022204a40e8822b0542092c17680610be217dc31583d1013200fc1d78e28807f0d74401878701521ffc4288675007e044a04cc0c90222006c09482a104960bb40e885d300c217c431280d901c213fc1a0866102c61a5c129866f1c0d018606480d900b2006c08881290542092c175840b00c202360e880f280c3032406c80590036044409482a104960bac1708dff1c0a027c24c806080b3038406480590ba604a4074818d1a2a002c65c809910ca34ea02cc5d300b200e406c80c90076006c088812903a208ac150824b05da02342f885f70c560f4407a80f70e6601f207bc48b06ba200c3ff878710a202a408d8113006e133c0f48ce081eb13fc7658340811b016401c808d19d607dc709408d8192044400d81290542092c17581d100b20364046848b01e716dc022408d80720b946fd40598192038406c801b02f2044409481d1160e0a8412582eb011a016456c83d118e2082407481fd10022c0c23340e1803603246318df101bf06c409440d982f20324023c047004f04a40e883fd004e0422023c1d10bca011a06ac00519910326064801b003e37b464e80310ba609f2064c01b003e37b464e803100de165c00484431bd5031600d806e817f32840178d8680371ccc00d40959b0a140466f4081894a358a03ac5cd035605cc107844e80c3381469888b31b09012605d8348807f00dc07b401b804200fc024801b009200fc03a890902522cec00789ec809300fc0248081012a05b420585fd017e031403080c3801227fa030c04f193e37ec061806119bd031604a803f009202040b6840b0bfa02fc06282d102b2000c079802d03d2112a062c5fd009e0dac001829701f9030e0618a52817f114463280b38bfa013a058c0051ad5028e0028d6680e7174c00d8075121204a40e885fd001e01ca04ac049007e024e1df8e24811f31040028d1481030bbc01f407388c627aa027c04500830c7c273403f80420104039842100e600fc02780411a6a012470c80810b16174c1698e1a8103120c17b84b303f100fe03980411946012470c85d31c3e013c69a803f0b1602ec24182d91cf62f0408a837f142d00fe24183490d721f4c3c3803f141e060a039cc690083008402780730092010420583ae80e7012402789911c5201cc6528d371c52074463587d303fa0f443d8843d19c901ce02480951a6d013e0208e09004201246ff840b081237f2026c51b1b11010601084130082013470582ab05760d22020c0410012104c020804f0bb20aac2748c748083013c0268a011a66385c0208e12809f104c024804d1c1a264410a404d8826008402685d918d2000c0f9844310ca162a026c5d9009a000c0f9844310ca19ca026c04d009e350406984c3069a0dcc65c404f809e01f43088caa809f1764026804f006207bc14a8e9f038a219471d404f84920104657404d98d601260268049009e0b0429d80be809f01240df8039009e02045008dfb1c1601340708ca0809f17640c1823b0092013c026833b181a124c0398092810302042ec818304760124027804d0676303424980b100e7081c02880a300e6023a058c08101270124027804d0bb20cec60681830476124c06c8093016231b2039c2bd00e502c6141811d057a023c02840938bb2060c11d833b0926028c02883f301be024c0e740a3801617640c1823b06761244249846f09a603fc0a982bd07e6073c06f4093840609bc062408f8072052405f4081809206fc0268081004201f409d8e04810301243358093011e01342a0858b010234e46538e1b012b0f5c3e9409385be14e42f884790c1612a45918304811f01242e6804f009a060c11d828304060af41af40819c0637f412b85e2809f08fc7944049809e00e46c3804f009217640c1822b067611ec02680391942014c699404f811e01340248081025a07fc0278d890bc6363a047c0490bb20204027862f0161) (ReplayFast.packedGroup 6 0x33a42f388d9000a107a068cce301a233a41ef8a0681a3016c61c800719a6008c01c81ed1cda399c00280d11a0234441318cc91cc212ec0db863d0b45034661c800719a6001401c8ce119da093466040c38072338416b8021003201e46698ce719be30e40028cc100b61724438817b031a0dfc75b813719d902d60108018812b02d41f48b3d015a115c04a40b182de0c3c0cd8608815f016c01c8ce119be07f42fc85fd015e20346748ce308f620ec52040af80b6006c03c81fb1d1e05940c681fd10020d6c1e2837f0d66113467340a380b6115202fc05b10b9008e02f80228127016c244405f814633a4049801900be02bc02d84050bb207f4266880d104212a41b88b0906fe0d941e885150779017e2df80a31a1e016c13f80af099a12a458480b100be333a058c2b11999007613382750a1e1824010822902de007437940af8442338a051c093003217fc17d8ce68127016c1a480870442229c66a40878036031c03c407b80b60d22036c0df1b9d00ce6ca803319dd01ae1cc825a80c70fa4248836080c312ec1c240558036015202dc07b01d6016c09f8f490b15016e31d80870be2018403580ed05be0eac01c8c6d1c1e2fa46c6887700b600146b180030266018c67380e70a1216d420e832b024a11ec3bb84cf00da094c1b6829c810f31b4030807b0be20b7c33180391c1e000c03ecd8d1c66189c673406180c2024c4c8406180d601ec00d807d00c210fc03c80b11a45018603e806b00c2021c05180af0be2120c43184030cbe030c0ad88771c25028e06188770145030e2f8854f0bb902be69e887701a1021e228887718e1018603e806b015e034c1198c63045611440ad8c6700d612040618c6d010e018463940d388a201ac24085f118da0edc19087b70bbe068a057c0af000a030e2f882ff09660efc6b140af815e030a068cd3b0be63502057c15b01ad01f6035807b056e01f40048a0080fb006c05780e91c46034c0d28d35027e120c2c583550b8e19841c880d1031a03d403e887f07763d02068c58b0cc2171c06885e915121acc1bf861500f9034e069858b0906018409f40e9895e034a035c0e900d6162a074c0f3090e0b440748e0081eb08e435d84310da61032079c0f30b1611440dd82d081e703cc035c06b068103ce01c80f318ca17441bd814e81e706ec7a48e0081e30014001814481d3171c503407b80f603a406040ed9c5e17cc71a40e980f603b414685d3140e03a2076c5d31cc603a603d8007056e039639980c0816317c4501406d80da12b40d3406d824a0bcc2b781a70ede12e417e806c80f701ec7a48dd480f72684024c5bf1ba900de07483ab006e01240748832806f02c405980e90756006c0728349006e01a416b84dd04be31b403d8c7281cb02c407481f70166000c00282d71982097426e40b181d202c41a4865d112102c607483ab01620d2432b8303000a0e92058c0eb01d2039463a86570161039607482651d3e0dcc56084b301ca145c074809f0f9a102423d84f681d303a4075c0c7016503a607486730bee0eac00d80af1c6a350411880eb06b103a62fb80e901d700d43038cee81d317dc0748e0905b23a3c33985f70756006c05787011c6a063463a839d0a9903a62f885f71d4e350a071c2ad045e087206fc01b1b62031c70b40c9806a374204ac3cd184e0f2a040c481009d013609880b5038e074c076403f819202cc04a80df007e382c5038601009a37ec309804e809b0504707403f80d6013430080e3007e31b4002808081c7119425280e301c313c4632404d818e388c6fe81fd106e386c02686bd136607f441b8d2505ee0ec46af404d8d1e006c70f86950e961df402684a908a6357c15c827708fa021a06fc0df194207f42ae828081bf01ac06f860101c200fc7008773009d03862328443094a0384071c40b009d0386233829681bf01ac0638ca31bfa07f42218821106e07cc70d80df1c3e1af4070848302710386173837f0ee1037e3be8468812b032404a80de81af21d4503409580d6035c503873f140e1384350832b08f602543a080450a020f446e283de812b116404a40df819201ac06f80d7140e03840fe86e30f2d0386503873f140e1a843a040df9bfa37fc35080f1069103761a38d3281b3000c67740c99e9231b40018349006a339a062c00300f102ce00d8091833201e2046c3eb155100a634c802880e32004406853908f211dc254847b079101862588a1301ba18cc418837f0806221c1da404d8a2e013201fc5c9140d007e0da8dc08037006c26b803e8037006c06481d1003e1dd4620401f9a72006e03880610036007c07481da80e3036400dc01b003e00241b58071006a01840098c6301d20cca038c01f002600fc030812901c60634038848d073501c600d814280c3007c00480c4803f01c47058061011a03840758179003e011c03880f3007e02cc0468061022208ac0e885d70d7a09ec06f80910d5617843928307063203d46c48dfd1c46254c70c40f584f603ea079c0711c3502462fc87270d561ac435f867b05a9023600f81d100c202440388e21007e02347a4873302e203aa046c01f03a2018404880711c42018400f81d1022205e401f85d710ca023407584d905b62d6c0b18253024e20142c183190e6103ae00f806100e203a46af40e180e200fc2eb8e191c42070c10c84831bf9))) (q (q (ReplayFast.packedGroup 6 0x6c024802b08ba0b5c0668c9f1c12380c6988d851c0e014c58880ee805700ac0df8f49006731a41d28c6f0bc600b2015c025045206fc7a4802d009200ac16b80cd0566382470182571bfa381c39a81991ab6002c00c402b804a08a415e819d036606fc00d822504a20cfc1518003005a009400c802b02a637f2015c207012e0e74015402d804a00e40168c67000600640958d87037e02c4705402d807200cc01681bf1c1500b608b80c1005a009408b801d0092039c039841300a900ce08b802d004a007402483ab00ae039c310841300660156008805480af030408b402d807205bc0164055809208d2019c2bd1dbd007613a850f003a0302016c02d037e051a016c039017e01ea012c02d02ce009401c80330b8e01042e287d70f62002c67040338072383a016c02d0066015a016c057005a01540be80250306002c00d80ae80ab015403c801b00e601540bb4057805a05cc4668dca805b015c016806b1be637c42e380d1027e108c66e4089800a318a035c10b005b00b40128f49000a31b202bc15f0182015c6e540678e62072a016c0250016015c00d81b5005a0094033800518dd019e05280250156119403381d9081e0104083811b01e603d40a7880d0fbe1f0412f825904aa063c39e819306e2056c1c18575097e21144168869117e038c18040678196009202bc033041a0092016c05500ae30e402b806718ca03ec0ac812b005a31a462a849f185d019e019806b006605a202bc00500490156005802480670044012c2170066030402b802500aa17340d081610b8a0f645ff81c904f20a44375818903be05c202ac21b00650096012803300aa030402b808904c212ec033814d04560b240ba8187030a041c0a480950f221c5c15480bd02460c6a044c1eb0065019e0198055000e00340128c730182173425d826100f60344736878b036e02f40338c3e80bf098406085cd034205d41158e5f0fb239b444382610139015e02b805f006600b4072405f91ba00ca02bc05f00ab00e431b8033804a02cc12e803300aa00e4044405580360fea019c0b301f602cc02b8025006614e412e8131023a0aa43c68103026a11e2019c0b300ae00940198055016e000c06a40b7803602dc6df40d580aa09740bd8d4101b63152019c0b300ae0154012825d003601e401980db024902de00d80db1af502ce02b80b31932041c29e81bf1af902ce62f800300ae02cc05b406b80d6373205bc079044234ac08886a3016e35f2059c07300af015c01c8dcf0072006c6d8802504ba02260bd8d3280af015c62f800319a6054c6e84057804a006c05980eb03360224059825d02f6015a044cc7501aa036202bc08b00ad009662680391aba02240d38d5f1aca06a43008d5301e2356c076802500060aba078c0f100060abc03d4089807235740d480c11aaa03ac6b5811b0f820f04660841f01120f3c3e8815b1ad2094c25483868353006c0038d54834f02c40cf41a583fe01ea06fc15301be317a0d1c0390d8a19fc23a84770a6613920cfc3c11981066e6d98d5f0182374412e817b1a6905f60598da8804b034473688610a4214e420183d106ea009402240df8006006206ac0c702a6388a038c0c71c5a00e406f817d018e388c06a80410256031c0388d9481ab000c06380d482fb000c063819b01ab343400c8cf1046205f406a419b806a002407d80de833307641b78ac50401062e13486c3073d012e025830f11de11e2043c0870b35016602c85808307006c6e841818cb2053a092c351024902e625483870171036e15a81308003041c06d800082ff09740bd417d84ba0492088c231022105ee1188124810b39ac042847681cb0034162404981d60394024417799a60196032807a82e7006c6d64171801a05d40f3832f049505a60b48dd082df164c03d416d803609420b5c4b3023d05a60ac8cd282cf00e46f5412d8b1e37b200fc12d008a007a096c12718c90446088821c80d704b403540ff801e03fa0b2c4830151016e02d88ba8103016c040404f80b6013a0b1c05b0b79056e02d887282b3016c22f415780b6105a0a9c05b03ed053e02d8568829b016c2f7414980b6168a0a2c05b0949050e02d817a827f016c1b1404380b6010a09ec05b087104ee02d88708273016c1ff413780b61622022c05b008904ce02d874a8263016c2aa412b80b61402094c05b0cad027e02d809e824f016c3fd412580b60be2090c05b09cd047e02d82f6823b016c132411b80b6082a08cc05b0dbd02e602d8642815b016c31f409580b610b2035c11900c717f41bd809506f617f41f482850172071c056815300d6018a02cc5d100b215b208cc1bb06f6174401c814e822f00e46e7411580b60d4a089c05b03c9044602d8472820f016c13f40ff99a603f6016807a81f7016c22140f980b622ba07bc05b07f103d602d837681e7016c0c040ed80b6212a074c05b0d3902c602d851c807f016c01f401d847e090c00e86f3016208a2073cad7033e09b420040d780b61b62069c05b0639034602d81ec8187016c27640af80b6183a020c05b03f9008e02d80410ff5006600c80c319d5006667380230032334c00d8079007233847a483bf0b8e33a467185c51872178c0f9872f197208e40574019803200760d0801c8047016c068802319ce30e40038cd3007207b4736820b0f8233846768cef1e92) (ReplayFast.packedGroup 6 0x26327801302be030401280c70ca20234004878508f610246344013807600cc00981070f0e010c01a8483024e0f4401880890462028c08280a88063057c0608025023a3a7c77b8483024e152408a8447023e15ac27581070f0e02945cc8d590fea04dc11887690322033c0534013808600d401980310d1e057c0608025014a00ec241801d00262e6408a80d1024e048408f804f09d60f0422385490ad6170c3008cc10982359409f8d62802700c40af80c1004a031c0098005007e01dc6364043811e00d6021803500660114024801d00970efc69c404982be030401280ab003234d40808d2e808b00d4019812906ad010e6988035806a00ee0198039805601ec6fe845906f900d6019848302d6007c0528127022a048408f84470a9213ac2b58009168625c44264033806200640af80c1004a031c716811b0f8231ac0018009000a339400f8d611a6e00cc6f7803f1c4e0f3c16587d1081e094c05c403382be03040bf8024806300640af80c1004a00c47158c6b0032000c004800519ca007c0308d608063057c0608025018e00c47048e4102be0304012811d1d3e031c6a0848300b62c4c302801e806300c40198d3f090631cc0048005003e05ac6b44033823a3a7c019848300b62c4c00f8013098900ce0af80c1004a041c6208003000a32e42a98d1480633194167802b1bfa0dcc004801e805f00640af80c1004a031c04c8e1a803b0d540178483003a00c46af816b085d00c6009848302be030401280c7003a007c0618e211c3600fc03b401d86aa12bc00e402f803a34d2015c3230bfa0514070402580f600ac08e8e9f009237740128dd102aa145c204847b1a56194c77b8dcc804b00ac0208049004a373402683e1003d00962fe8025005500b608e80d11d3e39b40cb402b8032374a014c1130b860512012c0251a55007e00f8029006a0a02014c0190056383400f8029018201b428b8d33013e384c2ea84e88057006400f80290182383403680dd1bf5009e0068026805300a400d8dcf1c1600340588ce080530eac00f4025823a3a7c241883d0089007e6338e0f003e382c6fd8d330032383424187d7009d007e0018e0b156e338407e8ca0803b007c00d801d1a46031c6a08c410a2e000c1ab81631971007e698801d004a34ac060801f0caa00a46a08335192207442e9807f188100a600f80c104ce3b840a5898b02a201d469c40258032009401480c10bb234d469b80431a3900a601480931a6900a66be801b00d1009669a8d3101d2347200ecd3700330064012801d1ba9009600e802d003200941df80df1ba1007e00680b4803b001c00e8f4918d90076636802d004a007c00e80d11cda31cc63785c7002231342e288d90f85007e62f80198056007c016802518da00a4041801902a6386c0df800500fa358a014c02b003e00940248e3504a600a471783cf00ad00a60128039007d007e129802d004a3d240688e670062007c00c81531d0a01e200fc253005a03cc017801b1e9206d407b8191031a07c408d8ec3103e02940248039000611646378b4318ea050c1c1838103ae0efc63484cd0b6612a462a847508f211ec28485290a66007c1ea802918e612dc23087a90b7100a60128f49009200e4138802900cd00c61298f4900620efc0018032806300b4079802f01a2399c02080251e9205e400c847f046e054c7428e1d037e0152017c02d020e3d240248063006231bc397802e806300b40688e6d004a076400c80310212000c1bf89cd18d100c60168107005e00b46178c690062178a017c0bb03d100ae00d802d004a0124015802f05ae17442c3810908ba0dfc01d834b00a212a407c403b805600bc02c802d00d60092017c02b004a08a4154802d005e31b4041801902a6386c7a181bf000a14246c6815d1ac500be01685c71e9200bc068803b0096380c09f82ce809700b408d87c1004a006c7a481b5009208940ce80850452012c2e3822b0276028c0c681bd00a61a2c32c806f000631bc63484cd080a12a405686b10fc101be0168179004a00640a98e1d053e103c0a7403b805a009400d8f49036a012471d8e0918ea04ec001818d0032021c029840f030100be00d802d1e9206d40248465005e38246a0807118e900be024802504523d24066801b005a06d41548225045601bc09d80a3031e00ec6398003003200bc0458e208077046c761866b007602540018c6f0e32118408c82dd0b6216a204ac02d02361f040128019092a054c03cc02f1c3901be0128229055205e40168e031c0e116400c847f081e080456287f6805f00e42fe83f109e900ae015806f003600ac6db8ca7004a08a40ce822500923634163802f065e01e40768e0080f30b5c0b6406f805a00940df806b9c36054c02bc083003100ae01583bf034901563718d8e8057006c01680251e9206d4015819d044a012402a805704a2062c0a9813d003232bc6548cad00160934649405780aa009411482bd033a08947a4802b037e00cc0d98049019a08f4333802d004a050c0a9837f003217b400581a280ab009411482bd033a08947a4802b037e00cc0d9802d055201247118e1d00aa033411e8e210cce11840a1850906fe01bc23b4055837e009411482bd033a08947a4802b006606cc00d802d0b8e094415281950285014e01685c7162e050a015c0251e9208a415482250456)) (q (ReplayFast.packedGroup 4 0xc0008db50036374c0138dfe8013006419b80038072000400185d90121000e00180130012006c0058cd28013002400f81130715000e009801b0012007c006800280270004048400980020c94004801500360e4a004c01500360434004400b808e0192004c0c900f5000e00581131aa90006009803b0002005c001800902be030401280c7185e31a41748c74802f004c000802b000600042fe80810135000e03d80030026000400b802b0006005c0258003002e000424185fd0045005e00980010012095c00e812c8007004c000800900f6000c12b81070f0e0fbc25782311946028c01e81648007000c03d800102be0304009802500120a5c05080050531004e00b800300f6004c63480090749005e009800901a5004e009815f01820094063804c8027007c01680018032002400080190cb9002600c80090a560064009800902be03040148ce5015601ec18a8e25011a2adc00b402980321974004c01302be03040128009003e00a42e58113006200bc2918cdd187200dc55b8ce28063057c0608025002600a42e58009003e03440898157045a172c55b8141027e31ba017c01302be03040128009003e00a42e58139022600c401f802e806319e4676402f82be030401280c700ee067a014c24f00ba002400f801318da00bc00280291ac5) (ReplayFast.packedGroup 3 0x4c00180010036317a001c00500020024001811518810016009800500420004005801f00060d541bf8c6d025e00440d08c630cfa313402f8c72800b004c00d80010016007c0048003000a12040b58c4d0022317a002cc7100030004062801b0016007c0048003000e00146aa84b31baa04cc0d8810f1bb208ac1218d2b1b96120c32488a306fe3adc6ed400b802a000c005801b001e334c00680c901ad0036005801b001a01cc64c400d8016006c07f400b80020c92004c01918d600640008db500361e72001c0190006002c65280410012007c00c8003000236d400d8dd30a8e0034672400b8032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28948 : (runProg 6 (evenMask 217) (s28948,get4 s28948 0) p28948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h4 h9 h21 h50 h51 h52 h57 h67 h74 h85 h115 h118 h121
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s28948 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3639,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u32 Z1221 32),Z5116,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1972,Z6524,Z1972,Z1972⟩,⟨(R u113 Z2719 113),(R (R (R Z7646 u21 21) u52 52) u85 85),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z350 u69 69),Z3847,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1408,Z5298,Z1408,Z1408⟩,⟨Z2144,(R Z6859 u4 4),Z2144,Z2144⟩,Z2989⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4339,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1579 32),Z5801,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2279 112),Z7144,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3165⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4817,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1819,(R Z6172 u74 74),Z1819,Z1819⟩,⟨(R u112 Z2429 112),Z7421,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3413⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3668,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨Z1281,Z5164,Z1281,Z1281⟩,⟨Z2014,Z6639,Z2014,Z2014⟩,⟨(R u118 Z2780 118),(R (R Z7665 u21 21) u85 85),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z475,Z3869,Z475,Z475⟩,⟨(R u96 Z1450 96),Z5453,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2185 u74 74),(R (R Z6973 u21 21) u85 85),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3031⟩,⟨⟨(R Z723 u74 74),Z4511,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1629 32),Z5865,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2318,(R Z7201 u74 74),Z2318,Z2318⟩,Z3236⟩,⟨⟨Z1019,Z4903,Z1019,Z1019⟩,⟨Z1864,Z6288,Z1864,Z1864⟩,⟨(R u48 Z2471 48),Z7453,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3446⟩⟩,⟨⟨⟨Z261,Z3719,Z261,Z261⟩,⟨Z1340,Z5221,Z1340,Z1340⟩,⟨(R u48 Z2035 48),(R (R (R (R Z6752 u4 4) u21 21) u74 74) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2810 u51 51),(R (R Z7687 u21 21) u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R u67 Z555 67),Z3886,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨Z1511,Z5579,Z1511,Z1511⟩,⟨Z2214,(R (R Z7056 u21 21) u85 85),Z2214,Z2214⟩,Z3086⟩,⟨⟨Z773,Z4736,Z773,Z773⟩,⟨(R u96 Z1653 96),(R (R (R Z5982 u4 4) u21 21) u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2343,(R (R (R Z7237 u21 21) u74 74) u85 85),Z2343,Z2343⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z1112,Z5023,Z1112,Z1112⟩,⟨Z1897,(R (R Z6404 u21 21) u85 85),Z1897,Z1897⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z7522,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3506⟩⟩,⟨⟨⟨Z309,Z3771,Z309,Z309⟩,⟨Z1376,Z5261,Z1376,Z1376⟩,⟨(R u112 Z2074 112),(R Z6810 u4 4),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u118 Z2867 118)⟩,⟨⟨Z628,Z4171,Z628,Z628⟩,⟨(R u96 Z1546 96),Z5704,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2238,(R (R Z7109 u21 21) u85 85),Z2238,Z2238⟩,(R Z3128 u57 57)⟩,⟨⟨Z894,Z4767,Z894,Z894⟩,⟨(R Z1759 u97 97),(R (R Z6054 u21 21) u85 85),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2385 112),(R (R Z7336 u21 21) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3333⟩,⟨⟨(R Z1195 u85 85),Z5069,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1951,(R (R Z6465 u21 21) u85 85),Z1951,Z1951⟩,⟨Z2673,Z7597,Z2673,Z2673⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3645,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨(R u96 Z1236 96),Z5137,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1992,Z6570,Z1992,Z1992⟩,⟨(R u118 Z2768 118),(R (R Z7651 u21 21) u85 85),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨(R Z378 u4 4),Z3854,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1412,Z5306,Z1412,Z1412⟩,⟨Z2155,(R (R Z6889 u21 21) u85 85),Z2155,Z2155⟩,(R Z2994 u121 121)⟩,⟨⟨Z678,Z4389,Z678,Z678⟩,⟨(R u96 Z1599 96),Z5816,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2295,Z7151,Z2295,Z2295⟩,Z3181⟩,⟨⟨(R u67 Z979 67),Z4825,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R (R Z1844 u4 4) u52 52),(R (R (R Z6187 u21 21) u74 74) u85 85),(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨(R u112 Z2433 112),(R (R Z7426 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3422⟩⟩,⟨⟨⟨Z187,Z3677,Z187,Z187⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5183,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨Z2018,(R Z6672 u52 52),Z2018,Z2018⟩,⟨(R u118 Z2784 118),(R (R Z7670 u21 21) u85 85),(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3873,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1466,Z5508,Z1466,Z1466⟩,⟨Z2189,(R (R Z6978 u21 21) u85 85),Z2189,Z2189⟩,(R (R Z3046 u115 115) u121 121)⟩,⟨⟨Z737,Z4551,Z737,Z737⟩,⟨(R u32 Z1638 32),Z5872,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2328,(R Z7212 u74 74),Z2328,Z2328⟩,Z3256⟩,⟨⟨Z1027,Z4912,Z1027,Z1027⟩,⟨Z1870,(R (R Z6304 u21 21) u85 85),Z1870,Z1870⟩,⟨(R u112 Z2475 112),(R (R Z7489 u21 21) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3456⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3735,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R Z1354 u74 74),Z5231,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u48 Z2044 48),(R (R Z6761 u4 4) u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2823,Z7747,Z2823,Z2823⟩⟩,⟨⟨Z568,Z3995,Z568,Z568⟩,⟨(R Z1517 u85 85),Z5597,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2219,Z7067,Z2219,Z2219⟩,Z3103⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4752,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1657 96),(R Z5999 u4 4),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2350 48),(R Z7291 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3318⟩,⟨⟨Z1133,Z5057,Z1133,Z1133⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z6450 u21 21) u85 85),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2550 113),Z7549,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3514⟩⟩,⟨⟨⟨Z316,Z3821,Z316,Z316⟩,⟨Z1390,Z5266,Z1390,Z1390⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R (R Z6821 u4 4) u21 21) u85 85),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z2891⟩,⟨⟨Z638,Z4205,Z638,Z638⟩,⟨(R u96 Z1556 96),Z5720,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2242,(R (R Z7114 u21 21) u85 85),Z2242,Z2242⟩,Z3139⟩,⟨⟨Z920,Z4778,Z920,Z920⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z6121 u21 21) u85 85),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2389 112),(R (R Z7341 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3341⟩,⟨⟨Z1199,Z5077,Z1199,Z1199⟩,⟨(R u118 Z1956 118),(R (R (R Z6471 u21 21) u52 52) u85 85),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R Z2677 u115 115),(R (R Z7633 u21 21) u85 85),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3652,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R u96 Z1244 96),Z5141,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1997,Z6588,Z1997,Z1997⟩,⟨(R u118 Z2772 118),(R (R Z7656 u21 21) u85 85),(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z383,Z3859,Z383,Z383⟩,⟨(R u32 Z1425 32),Z5339,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2164,(R (R (R Z6905 u21 21) u74 74) u85 85),Z2164,Z2164⟩,Z3005⟩,⟨⟨Z694,Z4415,Z694,Z694⟩,⟨(R u96 Z1603 96),Z5836,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2307,Z7172,Z2307,Z2307⟩,(R u118 Z3192 118)⟩,⟨⟨Z991,Z4854,Z991,Z991⟩,⟨Z1848,(R Z6224 u74 74),Z1848,Z1848⟩,⟨(R u48 Z2456 48),(R (R Z7431 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3699,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1315,Z5189,Z1315,Z1315⟩,⟨Z2022,(R Z6723 u4 4),Z2022,Z2022⟩,⟨Z2789,(R (R (R Z7675 u21 21) u52 52) u85 85),Z2789,Z2789⟩⟩,⟨⟨Z522,Z3877,Z522,Z522⟩,⟨Z1479,Z5537,Z1479,Z1479⟩,⟨Z2203,Z7001,Z2203,Z2203⟩,(R (R Z3051 u115 115) u121 121)⟩,⟨⟨Z741,Z4649,Z741,Z741⟩,⟨(R u96 Z1645 96),Z5943,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2333,(R (R (R Z7228 u21 21) u74 74) u85 85),Z2333,Z2333⟩,Z3261⟩,⟨⟨Z1031,Z4920,Z1031,Z1031⟩,⟨Z1881,Z6352,Z1881,Z1881⟩,⟨(R u112 Z2479 112),(R (R Z7503 u21 21) u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3489⟩⟩,⟨⟨⟨Z289,Z3760,Z289,Z289⟩,⟨(R Z1359 u74 74),Z5242,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2050 48),(R Z6777 u4 4),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2835 u115 115),Z7772,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R Z591 u4 4),Z4053,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u32 Z1521 32),Z5652,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2227,(R (R Z7083 u21 21) u85 85),Z2227,Z2227⟩,Z3109⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4756,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6014 u4 4),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2361 48),Z7305,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3322⟩,⟨⟨(R u118 Z1140 118),Z5061,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1924,(R (R Z6456 u21 21) u85 85),Z1924,Z1924⟩,⟨(R u118 (R u113 Z2554 113) 118),(R (R Z7570 u21 21) u85 85),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3533⟩⟩,⟨⟨⟨(R u67 Z331 67),Z3826,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1399,Z5279,Z1399,Z1399⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R (R Z6826 u4 4) u21 21) u85 85),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z2962⟩,⟨⟨(R Z644 u9 9),Z4223,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1560 96),Z5743,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2255 48),Z7127,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3151⟩,⟨⟨(R Z931 u81 81),Z4798,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R Z1788 u3 3) u51 51),Z6134,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2405 48),(R Z7371 u52 52),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3385⟩,⟨⟨(R u32 Z1206 32),Z5095,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u118 Z1960 118),(R (R Z6481 u21 21) u85 85),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2681,(R (R (R Z7637 u21 21) u52 52) u85 85),Z2681,Z2681⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z3658,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨Z1255,Z5146,Z1255,Z1255⟩,⟨Z2006,Z6616,Z2006,Z2006⟩,⟨(R u118 Z2776 118),(R (R Z7660 u21 21) u85 85),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z404,Z3863,Z404,Z404⟩,⟨(R u96 Z1440 96),Z5414,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2176,(R (R Z6959 u21 21) u85 85),Z2176,Z2176⟩,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨Z706,Z4485,Z706,Z706⟩,⟨(R u96 Z1608 96),Z5859,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2313,(R Z7181 u74 74),Z2313,Z2313⟩,Z3222⟩,⟨⟨(R (R Z1015 u4 4) u52 52),Z4875,(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨Z1858,(R (R Z6247 u21 21) u85 85),Z1858,Z1858⟩,⟨(R u48 Z2462 48),Z7445,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3437⟩⟩,⟨⟨⟨(R Z218 u21 21),Z3706,(R Z218 u21 21),(R Z218 u21 21)⟩,⟨Z1327,Z5207,Z1327,Z1327⟩,⟨Z2027,(R (R (R Z6736 u4 4) u21 21) u85 85),Z2027,Z2027⟩,⟨Z2801,(R (R Z7683 u21 21) u85 85),Z2801,Z2801⟩⟩,⟨⟨(R Z535 u9 9),Z3881,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨Z1498,Z5561,Z1498,Z1498⟩,⟨Z2207,(R (R (R Z7041 u21 21) u74 74) u85 85),Z2207,Z2207⟩,(R Z3077 u52 52)⟩,⟨⟨Z761,Z4725,Z761,Z761⟩,⟨(R u96 Z1649 96),(R Z5960 u4 4),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2339,(R (R (R (R Z7232 u21 21) u52 52) u74 74) u85 85),Z2339,Z2339⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z1040,Z4971,Z1040,Z1040⟩,⟨Z1891,Z6368,Z1891,Z1891⟩,⟨(R u112 Z2483 112),(R (R Z7508 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3500⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3764,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1371,Z5257,Z1371,Z1371⟩,⟨(R u112 Z2065 112),(R Z6783 u4 4),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2840,Z7801,Z2840,Z2840⟩⟩,⟨⟨(R Z617 u74 74),Z4123,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1532 32),Z5684,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2231,Z7104,Z2231,Z2231⟩,Z3120⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4761,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1735 u2 2) u50 50),(R Z6022 u4 4),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2375 112),(R (R Z7332 u21 21) u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3326⟩,⟨⟨Z1167,Z5065,Z1167,Z1167⟩,⟨Z1937,(R (R Z6461 u21 21) u85 85),Z1937,Z1937⟩,⟨(R u113 Z2558 113),(R (R Z7575 u21 21) u85 85),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3555⟩⟩,⟨⟨⟨Z335,Z3830,Z335,Z335⟩,⟨Z1404,Z5289,Z1404,Z1404⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z6839 u4 4),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z2984⟩,⟨⟨Z660,Z4239,Z660,Z660⟩,⟨(R u32 Z1575 32),Z5749,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2269 112),Z7135,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R Z3156 u121 121)⟩,⟨⟨Z936,Z4805,Z936,Z936⟩,⟨(R u67 Z1798 67),Z6140,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u48 Z2409 48),Z7394,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3395⟩,⟨⟨(R u32 Z1215 32),Z5104,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u118 Z1967 118),(R (R Z6489 u21 21) u85 85),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R Z7642 u21 21) u85 85),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3641,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R u96 Z1229 96),Z5122,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1977,Z6536,Z1977,Z1977⟩,⟨(R u113 Z2724 113),(R (R Z7648 u21 21) u85 85),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z353,Z3848,Z353,Z353⟩,⟨Z1409,Z5303,Z1409,Z1409⟩,⟨Z2145,(R Z6860 u4 4),Z2145,Z2145⟩,Z2991⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4379,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1580 32),Z5810,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2280 112),Z7145,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3177⟩,⟨⟨Z967,Z4818,Z967,Z967⟩,⟨Z1820,(R Z6176 u74 74),Z1820,Z1820⟩,⟨(R u112 Z2430 112),(R (R Z7423 u21 21) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3417⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3670,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨(R (R Z1302 u81 81) u121 121),Z5167,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2015,(R Z6660 u52 52),Z2015,Z2015⟩,⟨(R u118 Z2781 118),(R (R Z7666 u21 21) u85 85),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3870,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1451 96),Z5459,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2186 u74 74),(R (R Z6974 u21 21) u85 85),(R Z2186 u74 74),(R Z2186 u74 74)⟩,Z3032⟩,⟨⟨Z724,Z4523,Z724,Z724⟩,⟨(R u32 Z1632 32),Z5867,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2319,(R (R (R Z7203 u21 21) u74 74) u85 85),Z2319,Z2319⟩,Z3248⟩,⟨⟨Z1022,Z4904,Z1022,Z1022⟩,⟨Z1865,Z6290,Z1865,Z1865⟩,⟨(R u112 Z2472 112),Z7467,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3447⟩⟩,⟨⟨⟨Z262,Z3722,Z262,Z262⟩,⟨Z1342,Z5224,Z1342,Z1342⟩,⟨(R u48 Z2038 48),(R (R Z6754 u4 4) u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2813 u51 51),Z7697,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z557,Z3981,Z557,Z557⟩,⟨(R Z1514 u85 85),Z5583,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2215,Z7058,Z2215,Z2215⟩,Z3087⟩,⟨⟨Z774,Z4742,Z774,Z774⟩,⟨(R u96 Z1654 96),(R (R (R Z5983 u4 4) u21 21) u85 85),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2344,(R Z7256 u74 74),Z2344,Z2344⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z1116 u21 21),Z5028,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1899,Z6412,Z1899,Z1899⟩,⟨(R u113 Z2507 113),Z7524,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3508⟩⟩,⟨⟨⟨Z310,Z3773,Z310,Z310⟩,⟨Z1380,Z5263,Z1380,Z1380⟩,⟨(R u112 Z2076 112),(R (R (R Z6818 u4 4) u21 21) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2873⟩,⟨⟨Z632,Z4189,Z632,Z632⟩,⟨(R u96 Z1547 96),Z5706,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2239,(R (R Z7110 u21 21) u85 85),Z2239,Z2239⟩,(R Z3130 u57 57)⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4769,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z6056 u21 21) u85 85),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2386 112),(R (R (R Z7337 u21 21) u52 52) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3335⟩,⟨⟨(R Z1196 u85 85),Z5070,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u118 Z1953 118),(R (R Z6466 u21 21) u85 85),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2674,Z7602,Z2674,Z2674⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3647,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R u96 Z1238 96),Z5138,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1993,Z6572,Z1993,Z1993⟩,⟨(R u118 Z2769 118),(R (R Z7652 u21 21) u85 85),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨(R Z379 u4 4),Z3855,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u32 Z1418 32),Z5309,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2156,Z6891,Z2156,Z2156⟩,(R Z2996 u121 121)⟩,⟨⟨Z679,Z4391,Z679,Z679⟩,⟨(R u96 Z1600 96),Z5825,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2301,Z7155,Z2301,Z2301⟩,(R Z3182 u54 54)⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4837,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1845,(R (R (R Z6188 u21 21) u74 74) u85 85),Z1845,Z1845⟩,⟨(R u112 Z2434 112),(R (R Z7427 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3424⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3683,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1307,Z5184,Z1307,Z1307⟩,⟨Z2019,Z6710,Z2019,Z2019⟩,⟨(R u118 Z2785 118),(R (R Z7671 u21 21) u85 85),(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨Z512,Z3874,Z512,Z512⟩,⟨Z1472,Z5520,Z1472,Z1472⟩,⟨Z2193,(R (R Z6979 u21 21) u85 85),Z2193,Z2193⟩,(R (R Z3047 u115 115) u121 121)⟩,⟨⟨Z738,Z4559,Z738,Z738⟩,⟨(R u32 Z1642 32),(R Z5875 u4 4),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2329,(R (R (R Z7215 u21 21) u74 74) u85 85),Z2329,Z2329⟩,Z3258⟩,⟨⟨Z1028,Z4915,Z1028,Z1028⟩,⟨Z1871,Z6318,Z1871,Z1871⟩,⟨(R u112 Z2476 112),Z7494,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3460⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3756,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R Z1356 u74 74),Z5234,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u48 Z2045 48),(R Z6764 u4 4),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2827,Z7753,Z2827,Z2827⟩⟩,⟨⟨(R Z586 u4 4),Z4007,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R Z1518 u85 85),Z5603,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2223,(R (R Z7070 u21 21) u85 85),Z2223,Z2223⟩,Z3104⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4753,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1658 96),(R Z6002 u4 4),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2351 48),(R (R Z7295 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3319⟩,⟨⟨(R u118 Z1134 118),Z5058,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z6452 u21 21) u85 85),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2551 113),(R (R Z7567 u21 21) u85 85),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3515⟩⟩,⟨⟨⟨Z320,Z3822,Z320,Z320⟩,⟨Z1395,Z5267,Z1395,Z1395⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R (R Z6822 u4 4) u21 21) u85 85),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z2946⟩,⟨⟨(R Z639 u9 9),Z4211,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1557 96),Z5724,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2247 48),(R (R Z7115 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3145⟩,⟨⟨Z924,Z4779,Z924,Z924⟩,⟨Z1765,(R (R Z6122 u21 21) u85 85),Z1765,Z1765⟩,⟨(R u48 Z2402 48),(R (R Z7342 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3361⟩,⟨⟨(R Z1200 u85 85),Z5083,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z1957,(R (R (R Z6472 u21 21) u52 52) u85 85),Z1957,Z1957⟩,⟨(R Z2678 u115 115),(R (R Z7634 u21 21) u85 85),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3653,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨(R u96 Z1245 96),Z5143,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1998,Z6602,Z1998,Z1998⟩,⟨(R u118 Z2773 118),(R (R Z7657 u21 21) u85 85),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z386,Z3860,Z386,Z386⟩,⟨(R u32 Z1430 32),Z5362,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2167,(R (R Z6920 u21 21) u85 85),Z2167,Z2167⟩,Z3006⟩,⟨⟨Z695,Z4419,Z695,Z695⟩,⟨(R u96 Z1604 96),Z5837,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2310,(R Z7173 u74 74),Z2310,Z2310⟩,(R u118 Z3193 118)⟩,⟨⟨(R Z1010 u4 4),Z4868,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1854,(R Z6230 u74 74),Z1854,Z1854⟩,⟨(R u48 Z2457 48),(R (R Z7432 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3701,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1316,Z5192,Z1316,Z1316⟩,⟨Z2024,(R Z6724 u4 4),Z2024,Z2024⟩,⟨Z2795,(R (R (R Z7676 u21 21) u52 52) u85 85),Z2795,Z2795⟩⟩,⟨⟨Z531,Z3878,Z531,Z531⟩,⟨Z1482,Z5551,Z1482,Z1482⟩,⟨Z2204,Z7015,Z2204,Z2204⟩,Z3052⟩,⟨⟨Z742,Z4661,Z742,Z742⟩,⟨(R u96 Z1646 96),Z5951,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2334,(R (R (R Z7229 u21 21) u74 74) u85 85),Z2334,Z2334⟩,Z3262⟩,⟨⟨Z1034,Z4926,Z1034,Z1034⟩,⟨Z1885,(R (R Z6353 u21 21) u85 85),Z1885,Z1885⟩,⟨(R u112 Z2480 112),(R (R Z7504 u21 21) u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3493⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3761,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1360,Z5246,Z1360,Z1360⟩,⟨(R u112 Z2058 112),(R Z6780 u4 4),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2836 u115 115),Z7773,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R Z613 u74 74),Z4067,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1522 32),Z5658,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2228,(R (R Z7095 u21 21) u85 85),Z2228,Z2228⟩,Z3113⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4757,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6016 u4 4),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2362 48),(R (R Z7308 u21 21) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3323⟩,⟨⟨(R Z1142 u85 85),Z5062,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1925,(R (R Z6457 u21 21) u85 85),Z1925,Z1925⟩,⟨(R u118 (R u113 Z2555 113) 118),(R (R Z7571 u21 21) u85 85),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3534⟩⟩,⟨⟨⟨(R u67 Z332 67),Z3827,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1400,Z5280,Z1400,Z1400⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R (R Z6827 u4 4) u21 21) u85 85),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R (R Z2970 u50 50) u57 57)⟩,⟨⟨Z647,Z4229,Z647,Z647⟩,⟨Z1572,Z5744,Z1572,Z1572⟩,⟨(R u48 Z2259 48),Z7128,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R Z3152 u121 121)⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4799,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R Z1789 u3 3) u51 51),Z6136,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2406 48),Z7373,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3392⟩,⟨⟨(R u32 Z1209 32),Z5097,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u118 Z1962 118),(R (R Z6482 u21 21) u85 85),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u49 Z2692 49),(R (R Z7639 u21 21) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z3660,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5147,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2007,Z6618,Z2007,Z2007⟩,⟨(R u118 Z2777 118),(R (R (R Z7661 u21 21) u52 52) u85 85),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z405,Z3864,Z405,Z405⟩,⟨(R u96 Z1444 96),Z5417,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2179,Z6963,Z2179,Z2179⟩,(R (R Z3021 u51 51) u57 57)⟩,⟨⟨(R Z719 u74 74),Z4489,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1624,Z5861,Z1624,Z1624⟩,⟨Z2314,(R Z7185 u74 74),Z2314,Z2314⟩,Z3228⟩,⟨⟨Z1016,Z4878,Z1016,Z1016⟩,⟨Z1859,(R (R Z6248 u21 21) u85 85),Z1859,Z1859⟩,⟨(R u48 Z2465 48),Z7446,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3439⟩⟩,⟨⟨⟨Z247,Z3710,Z247,Z247⟩,⟨Z1335,Z5211,Z1335,Z1335⟩,⟨Z2028,(R Z6740 u4 4),Z2028,Z2028⟩,⟨Z2802,(R (R Z7684 u21 21) u85 85),Z2802,Z2802⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3883,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1499,Z5565,Z1499,Z1499⟩,⟨Z2209,(R Z7046 u74 74),Z2209,Z2209⟩,(R Z3078 u52 52)⟩,⟨⟨Z763,Z4729,Z763,Z763⟩,⟨(R u96 Z1650 96),(R (R Z5964 u4 4) u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2340,(R (R (R Z7234 u21 21) u74 74) u85 85),Z2340,Z2340⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z1041,Z4978,Z1041,Z1041⟩,⟨Z1893,Z6392,Z1893,Z1893⟩,⟨(R u112 Z2484 112),(R (R Z7509 u21 21) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3501⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3765,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1372,Z5258,Z1372,Z1372⟩,⟨(R u112 Z2067 112),(R Z6786 u4 4),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2864 u54 54),Z7814,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z618,Z4135,Z618,Z618⟩,⟨(R u32 Z1533 32),Z5686,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2234,Z7105,Z2234,Z2234⟩,Z3121⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4762,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1736 u2 2) u50 50),(R Z6024 u4 4),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2376 112),(R (R Z7333 u21 21) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3327⟩,⟨⟨(R Z1172 u21 21),Z5066,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1942,(R (R Z6462 u21 21) u85 85),Z1942,Z1942⟩,⟨Z2669,(R (R Z7576 u21 21) u85 85),Z2669,Z2669⟩,Z3559⟩⟩,⟨⟨⟨(R u67 Z343 67),Z3831,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1405,Z5291,Z1405,Z1405⟩,⟨Z2136,(R Z6841 u4 4),Z2136,Z2136⟩,Z2985⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4241,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1576 32),Z5785,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2273 112),Z7136,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R Z3157 u121 121)⟩,⟨⟨Z941,Z4807,Z941,Z941⟩,⟨(R u67 Z1809 67),Z6142,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u48 Z2410 48),(R (R Z7399 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3397⟩,⟨⟨(R u32 Z1216 32),Z5106,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1968,(R (R Z6490 u21 21) u85 85),Z1968,Z1968⟩,⟨(R u118 (R u113 Z2712 113) 118),(R (R Z7643 u21 21) u85 85),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3642,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨(R u96 Z1232 96),Z5127,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1989,Z6538,Z1989,Z1989⟩,⟨(R u118 Z2763 118),(R (R Z7649 u21 21) u85 85),(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨(R Z374 u4 4),Z3849,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨Z1410,Z5304,Z1410,Z1410⟩,⟨Z2146,(R (R Z6873 u4 4) u52 52),Z2146,Z2146⟩,Z2992⟩,⟨⟨Z671,Z4383,Z671,Z671⟩,⟨(R u32 Z1581 32),Z5813,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2281 112),Z7148,(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R Z3179 u54 54)⟩,⟨⟨(R u67 Z968 67),Z4821,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R Z1839 u52 52),(R (R (R Z6185 u21 21) u74 74) u85 85),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u112 Z2431 112),(R (R Z7424 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3418⟩⟩,⟨⟨⟨Z185,Z3672,Z185,Z185⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5173,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨Z2016,(R Z6664 u52 52),Z2016,Z2016⟩,⟨(R u118 Z2782 118),(R (R (R Z7667 u21 21) u52 52) u85 85),(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3871,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1452 96),Z5473,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2187 u74 74),(R (R Z6975 u21 21) u85 85),(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3035⟩,⟨⟨Z735,Z4531,Z735,Z735⟩,⟨(R u32 Z1633 32),Z5870,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2326,(R Z7205 u74 74),Z2326,Z2326⟩,Z3250⟩,⟨⟨Z1024,Z4906,Z1024,Z1024⟩,⟨Z1866,(R (R Z6301 u21 21) u85 85),Z1866,Z1866⟩,⟨(R u112 Z2473 112),Z7485,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3452⟩⟩,⟨⟨⟨Z263,Z3724,Z263,Z263⟩,⟨Z1348,Z5227,Z1348,Z1348⟩,⟨(R u48 Z2039 48),(R (R Z6756 u4 4) u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2821,Z7733,Z2821,Z2821⟩⟩,⟨⟨(R Z561 u73 73),Z3983,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1515,Z5585,Z1515,Z1515⟩,⟨Z2217,Z7061,Z2217,Z2217⟩,Z3092⟩,⟨⟨Z775,Z4745,Z775,Z775⟩,⟨(R u96 Z1655 96),(R Z5988 u4 4),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2345,(R Z7257 u74 74),Z2345,Z2345⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z5053,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1911,Z6418,Z1911,Z1911⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),Z7528,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121)⟩,Z3510⟩⟩,⟨⟨⟨Z314,Z3774,Z314,Z314⟩,⟨Z1382,Z5264,Z1382,Z1382⟩,⟨Z2083,(R (R (R Z6819 u4 4) u21 21) u85 85),Z2083,Z2083⟩,(R u118 Z2878 118)⟩,⟨⟨Z633,Z4197,Z633,Z633⟩,⟨(R u96 Z1548 96),Z5707,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2240,(R (R Z7111 u21 21) u85 85),Z2240,Z2240⟩,(R Z3131 u57 57)⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4773,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R (R Z1761 u66 66) u97 97),Z6098,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2387 112),(R (R Z7339 u21 21) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3337⟩,⟨⟨(R Z1197 u85 85),Z5071,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1954,(R (R Z6468 u21 21) u85 85),Z1954,Z1954⟩,⟨(R Z2675 u115 115),Z7609,(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3649,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u96 Z1241 96),Z5139,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1994,(R Z6580 u52 52),Z1994,Z1994⟩,⟨(R u118 Z2770 118),(R (R Z7653 u21 21) u85 85),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z380,Z3856,Z380,Z380⟩,⟨(R u32 Z1419 32),Z5311,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2159,Z6898,Z2159,Z2159⟩,(R Z2997 u121 121)⟩,⟨⟨Z680,Z4399,Z680,Z680⟩,⟨(R u96 Z1601 96),Z5827,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2304,Z7157,Z2304,Z2304⟩,(R Z3184 u54 54)⟩,⟨⟨Z989,Z4840,Z989,Z989⟩,⟨Z1846,(R Z6202 u74 74),Z1846,Z1846⟩,⟨(R u112 Z2435 112),(R (R (R Z7428 u21 21) u52 52) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3686,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1309,Z5185,Z1309,Z1309⟩,⟨Z2020,(R Z6716 u4 4),Z2020,Z2020⟩,⟨(R u118 Z2786 118),(R (R Z7672 u21 21) u85 85),(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨Z518,Z3875,Z518,Z518⟩,⟨Z1473,Z5524,Z1473,Z1473⟩,⟨Z2198,(R (R Z6980 u21 21) u85 85),Z2198,Z2198⟩,(R (R Z3049 u115 115) u121 121)⟩,⟨⟨Z739,Z4627,Z739,Z739⟩,⟨(R u96 Z1643 96),Z5879,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2330,(R Z7226 u74 74),Z2330,Z2330⟩,Z3259⟩,⟨⟨Z1029,Z4916,Z1029,Z1029⟩,⟨Z1879,(R Z6328 u52 52),Z1879,Z1879⟩,⟨(R u112 Z2477 112),(R (R Z7501 u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3465⟩⟩,⟨⟨⟨Z287,Z3758,Z287,Z287⟩,⟨(R Z1357 u74 74),Z5236,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u48 Z2047 48),(R (R (R Z6767 u4 4) u21 21) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2833,Z7765,Z2833,Z2833⟩⟩,⟨⟨Z588,Z4017,Z588,Z588⟩,⟨Z1519,Z5624,Z1519,Z1519⟩,⟨Z2225,Z7072,Z2225,Z2225⟩,Z3105⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4754,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6004 u4 4),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2352 48),Z7297,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3320⟩,⟨⟨Z1138,Z5059,Z1138,Z1138⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z6453 u21 21) u85 85),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2552 113),(R (R Z7568 u21 21) u85 85),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3528⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3823,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1397,Z5272,Z1397,Z1397⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R (R (R Z6823 u4 4) u21 21) u52 52) u85 85),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z2958⟩,⟨⟨(R Z640 u9 9),Z4215,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1558 96),Z5727,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2249 48),(R (R Z7116 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3146⟩,⟨⟨Z927,Z4783,Z927,Z927⟩,⟨Z1770,(R (R Z6123 u21 21) u85 85),Z1770,Z1770⟩,⟨(R u48 Z2403 48),Z7359,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3375⟩,⟨⟨Z1201,Z5091,Z1201,Z1201⟩,⟨(R u118 Z1958 118),(R (R Z6478 u21 21) u85 85),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R Z2679 u115 115),(R (R Z7635 u21 21) u85 85),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3654,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨(R u96 Z1247 96),Z5144,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2003,(R Z6608 u52 52),Z2003,Z2003⟩,⟨(R u118 Z2774 118),(R (R Z7658 u21 21) u85 85),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z391,Z3861,Z391,Z391⟩,⟨(R u32 Z1431 32),Z5368,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2168,(R (R Z6934 u21 21) u85 85),Z2168,Z2168⟩,Z3009⟩,⟨⟨Z697,Z4423,Z697,Z697⟩,⟨(R u96 Z1605 96),Z5849,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2311,(R (R (R Z7176 u21 21) u74 74) u85 85),Z2311,Z2311⟩,Z3207⟩,⟨⟨(R (R Z1012 u4 4) u52 52),Z4870,(R (R Z1012 u4 4) u52 52),(R (R Z1012 u4 4) u52 52)⟩,⟨Z1856,(R (R Z6245 u21 21) u85 85),Z1856,Z1856⟩,⟨(R u48 Z2458 48),(R (R Z7433 u21 21) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3703,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1317,Z5197,Z1317,Z1317⟩,⟨Z2025,(R Z6732 u4 4),Z2025,Z2025⟩,⟨Z2796,(R (R (R Z7677 u21 21) u52 52) u85 85),Z2796,Z2796⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3879,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1485,Z5558,Z1485,Z1485⟩,⟨Z2205,(R Z7037 u74 74),Z2205,Z2205⟩,(R Z3074 u52 52)⟩,⟨⟨Z748,Z4681,Z748,Z748⟩,⟨(R u96 Z1647 96),(R Z5954 u4 4),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2335,(R (R (R Z7230 u21 21) u74 74) u85 85),Z2335,Z2335⟩,Z3264⟩,⟨⟨Z1036,Z4932,Z1036,Z1036⟩,⟨Z1886,(R (R Z6355 u21 21) u85 85),Z1886,Z1886⟩,⟨(R u112 Z2481 112),(R (R Z7505 u21 21) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3495⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3762,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1362,Z5247,Z1362,Z1362⟩,⟨(R u112 Z2061 112),(R (R (R Z6781 u4 4) u21 21) u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2838 u115 115),Z7774,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R Z614 u74 74),Z4091,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1523 32),Z5679,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2229,Z7099,Z2229,Z2229⟩,Z3114⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4759,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1712,(R Z6018 u4 4),Z1712,Z1712⟩,⟨(R u48 Z2363 48),(R (R Z7320 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3324⟩,⟨⟨Z1148,Z5063,Z1148,Z1148⟩,⟨Z1929,(R (R Z6458 u21 21) u85 85),Z1929,Z1929⟩,⟨(R u113 Z2556 113),(R (R (R Z7572 u21 21) u52 52) u85 85),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u67 Z333 67),Z3828,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨Z1401,Z5286,Z1401,Z1401⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z6828 u4 4) u21 21) u85 85),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,(R (R Z2971 u50 50) u57 57)⟩,⟨⟨Z648,Z4231,Z648,Z648⟩,⟨(R u32 Z1573 32),Z5745,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2260 48),Z7133,(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R Z3153 u121 121)⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4801,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R Z1791 u3 3) u51 51),Z6137,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u48 Z2407 48),Z7376,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3393⟩,⟨⟨(R u32 Z1210 32),Z5100,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1963,(R (R Z6484 u21 21) u85 85),Z1963,Z1963⟩,⟨(R u49 Z2693 49),(R (R Z7640 u21 21) u85 85),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u67 Z174 67),Z3663,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5157,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2009,Z6622,Z2009,Z2009⟩,⟨(R u118 Z2778 118),(R (R Z7663 u21 21) u85 85),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z471,Z3866,Z471,Z471⟩,⟨(R u96 Z1445 96),Z5422,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2183,(R (R Z6971 u21 21) u85 85),Z2183,Z2183⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨(R Z720 u74 74),Z4501,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1627 32),Z5862,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2315,(R (R (R Z7190 u21 21) u74 74) u85 85),Z2315,Z2315⟩,Z3234⟩,⟨⟨Z1017,Z4900,Z1017,Z1017⟩,⟨Z1860,Z6262,Z1860,Z1860⟩,⟨(R u48 Z2466 48),Z7450,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3441⟩⟩,⟨⟨⟨Z255,Z3715,Z255,Z255⟩,⟨Z1337,Z5213,Z1337,Z1337⟩,⟨Z2029,(R Z6741 u4 4),Z2029,Z2029⟩,⟨Z2807,(R (R Z7685 u21 21) u85 85),Z2807,Z2807⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3884,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1504,Z5568,Z1504,Z1504⟩,⟨Z2211,(R Z7050 u74 74),Z2211,Z2211⟩,Z3080⟩,⟨⟨Z771,Z4731,Z771,Z771⟩,⟨(R u96 Z1651 96),(R Z5980 u4 4),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2341,(R (R (R Z7235 u21 21) u74 74) u85 85),Z2341,Z2341⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z1095,Z5001,Z1095,Z1095⟩,⟨Z1894,(R (R Z6401 u21 21) u85 85),Z1894,Z1894⟩,⟨(R u112 Z2485 112),(R (R Z7510 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3503⟩⟩,⟨⟨⟨Z300,Z3767,Z300,Z300⟩,⟨Z1374,Z5259,Z1374,Z1374⟩,⟨(R u112 Z2071 112),(R (R (R Z6794 u4 4) u21 21) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2865 u52 52),Z7851,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z621,Z4147,Z621,Z621⟩,⟨(R u32 Z1534 32),Z5692,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2236,(R (R Z7107 u21 21) u85 85),Z2236,Z2236⟩,(R Z3126 u57 57)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4763,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1737 u2 2) u50 50),(R Z6026 u4 4),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2377 112),(R (R Z7334 u21 21) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3328⟩,⟨⟨Z1181,Z5067,Z1181,Z1181⟩,⟨(R Z1948 u54 54),(R (R Z6463 u21 21) u85 85),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2671,(R (R Z7577 u21 21) u85 85),Z2671,Z2671⟩,Z3560⟩⟩,⟨⟨⟨(R u67 Z344 67),Z3832,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨Z1406,Z5293,Z1406,Z1406⟩,⟨Z2138,(R Z6848 u4 4),Z2138,Z2138⟩,Z2987⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4249,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1577 32),Z5788,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2274 112),Z7137,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3158⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4810,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6148 u52 52),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u48 Z2411 48),(R (R Z7411 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3399⟩,⟨⟨(R u32 Z1218 32),Z5107,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u118 Z1969 118),(R (R Z6491 u21 21) u85 85),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R (R Z7644 u21 21) u85 85),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3644,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨(R u96 Z1235 96),Z5133,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1990,(R Z6548 u52 52),Z1990,Z1990⟩,⟨(R u118 Z2764 118),(R (R Z7650 u21 21) u85 85),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z377,Z3852,Z377,Z377⟩,⟨Z1411,Z5305,Z1411,Z1411⟩,⟨Z2154,(R Z6884 u74 74),Z2154,Z2154⟩,(R Z2993 u121 121)⟩,⟨⟨Z676,Z4387,Z676,Z676⟩,⟨(R u32 Z1582 32),Z5815,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2285 112),Z7149,(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R Z3180 u54 54)⟩,⟨⟨(R u67 Z970 67),Z4822,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R (R Z1843 u4 4) u52 52),(R (R (R Z6186 u21 21) u74 74) u85 85),(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,⟨(R u112 Z2432 112),(R (R Z7425 u21 21) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3420⟩⟩,⟨⟨⟨Z186,Z3675,Z186,Z186⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5178,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨Z2017,(R Z6668 u52 52),Z2017,Z2017⟩,⟨(R u118 Z2783 118),(R (R Z7669 u21 21) u85 85),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3872,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1457 96),Z5505,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2188 u74 74),(R (R (R Z6976 u21 21) u52 52) u85 85),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3044⟩,⟨⟨Z736,Z4543,Z736,Z736⟩,⟨(R u32 Z1636 32),Z5871,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2327,(R Z7208 u74 74),Z2327,Z2327⟩,Z3255⟩,⟨⟨Z1025,Z4910,Z1025,Z1025⟩,⟨Z1869,(R (R Z6302 u21 21) u85 85),Z1869,Z1869⟩,⟨(R u112 Z2474 112),Z7487,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3455⟩⟩,⟨⟨⟨Z267,Z3733,Z267,Z267⟩,⟨Z1351,Z5230,Z1351,Z1351⟩,⟨(R u48 Z2041 48),(R (R Z6757 u4 4) u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2822,Z7741,Z2822,Z2822⟩⟩,⟨⟨Z565,Z3993,Z565,Z565⟩,⟨(R Z1516 u85 85),Z5586,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2218,Z7066,Z2218,Z2218⟩,Z3101⟩,⟨⟨Z777,Z4751,Z777,Z777⟩,⟨(R u96 Z1656 96),(R Z5996 u4 4),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2349 48),(R Z7269 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3317⟩,⟨⟨(R Z1121 u54 54),Z5056,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z1918 u97 97),(R (R Z6449 u21 21) u85 85),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z7531,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3512⟩⟩,⟨⟨⟨Z315,Z3820,Z315,Z315⟩,⟨Z1388,Z5265,Z1388,Z1388⟩,⟨Z2084,(R (R (R Z6820 u4 4) u21 21) u85 85),Z2084,Z2084⟩,(R u118 Z2879 118)⟩,⟨⟨Z634,Z4199,Z634,Z634⟩,⟨(R u96 Z1549 96),Z5712,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2241,(R (R (R Z7112 u21 21) u52 52) u85 85),Z2241,Z2241⟩,Z3135⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4775,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R (R Z1762 u66 66) u97 97),Z6108,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2388 112),(R (R Z7340 u21 21) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3339⟩,⟨⟨(R Z1198 u85 85),Z5072,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1955,(R (R (R Z6470 u21 21) u52 52) u85 85),Z1955,Z1955⟩,⟨(R Z2676 u115 115),Z7611,(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3651,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u96 Z1242 96),Z5140,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1996,Z6586,Z1996,Z1996⟩,⟨(R u118 Z2771 118),(R (R (R Z7654 u21 21) u52 52) u85 85),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z382,Z3858,Z382,Z382⟩,⟨(R u32 Z1424 32),Z5312,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2162,(R Z6902 u74 74),Z2162,Z2162⟩,Z2999⟩,⟨⟨Z689,Z4411,Z689,Z689⟩,⟨(R u96 Z1602 96),Z5834,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2305,(R Z7159 u52 52),Z2305,Z2305⟩,(R u118 Z3189 118)⟩,⟨⟨Z990,Z4848,Z990,Z990⟩,⟨Z1847,(R (R Z6212 u52 52) u74 74),Z1847,Z1847⟩,⟨(R u112 Z2437 112),(R (R Z7430 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3697,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1312,Z5186,Z1312,Z1312⟩,⟨Z2021,(R (R (R Z6719 u4 4) u21 21) u85 85),Z2021,Z2021⟩,⟨Z2787,(R (R (R Z7674 u21 21) u52 52) u85 85),Z2787,Z2787⟩⟩,⟨⟨Z519,Z3876,Z519,Z519⟩,⟨Z1476,Z5531,Z1476,Z1476⟩,⟨Z2202,(R (R Z6981 u21 21) u85 85),Z2202,Z2202⟩,(R Z3050 u115 115)⟩,⟨⟨Z740,Z4639,Z740,Z740⟩,⟨(R u96 Z1644 96),Z5923,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2332,(R (R (R Z7227 u21 21) u74 74) u85 85),Z2332,Z2332⟩,Z3260⟩,⟨⟨Z1030,Z4919,Z1030,Z1030⟩,⟨Z1880,Z6348,Z1880,Z1880⟩,⟨(R u112 Z2478 112),(R (R Z7502 u21 21) u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3488⟩⟩,⟨⟨⟨Z288,Z3759,Z288,Z288⟩,⟨(R Z1358 u74 74),Z5240,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u48 Z2048 48),(R Z6769 u4 4),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2834 u115 115),(R Z7770 u52 52),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R Z590 u4 4),Z4019,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u32 Z1520 32),Z5649,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2226,(R Z7076 u52 52),Z2226,Z2226⟩,Z3108⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4755,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6008 u4 4) u52 52),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2360 48),Z7300,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3321⟩,⟨⟨(R u118 Z1139 118),Z5060,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z6454 u21 21) u85 85),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R Z7569 u21 21) u85 85),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3531⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3825,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1398,Z5277,Z1398,Z1398⟩,⟨Z2110,(R (R (R Z6825 u4 4) u21 21) u85 85),Z2110,Z2110⟩,Z2959⟩,⟨⟨(R Z643 u9 9),Z4221,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1559 96),Z5733,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2254 48),(R (R Z7117 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3147⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4790,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R Z1787 u3 3),(R (R Z6124 u21 21) u85 85),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2404 48),Z7362,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3384⟩,⟨⟨(R u32 Z1203 32),Z5094,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1959,(R (R Z6480 u21 21) u85 85),Z1959,Z1959⟩,⟨Z2680,(R (R Z7636 u21 21) u85 85),Z2680,Z2680⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z3656,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨Z1254,Z5145,Z1254,Z1254⟩,⟨Z2004,Z6614,Z2004,Z2004⟩,⟨(R u118 Z2775 118),(R (R Z7659 u21 21) u85 85),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z403,Z3862,Z403,Z403⟩,⟨(R u32 Z1432 32),Z5389,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2170,(R (R Z6947 u21 21) u85 85),Z2170,Z2170⟩,Z3018⟩,⟨⟨Z705,Z4471,Z705,Z705⟩,⟨(R u96 Z1607 96),Z5852,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2312,(R Z7178 u74 74),Z2312,Z2312⟩,Z3211⟩,⟨⟨(R (R Z1014 u4 4) u52 52),Z4873,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨Z1857,(R (R Z6246 u21 21) u85 85),Z1857,Z1857⟩,⟨(R u48 Z2461 48),Z7444,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3704,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1324,Z5203,Z1324,Z1324⟩,⟨Z2026,(R Z6733 u4 4),Z2026,Z2026⟩,⟨Z2797,(R (R Z7682 u21 21) u85 85),Z2797,Z2797⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3880,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R Z1490 u21 21),Z5559,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2206,(R Z7038 u74 74),Z2206,Z2206⟩,Z3075⟩,⟨⟨Z749,Z4689,Z749,Z749⟩,⟨(R u96 Z1648 96),(R Z5956 u4 4),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2338,(R (R (R Z7231 u21 21) u74 74) u85 85),Z2338,Z2338⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z1037,Z4957,Z1037,Z1037⟩,⟨Z1887,(R (R Z6356 u21 21) u85 85),Z1887,Z1887⟩,⟨(R u112 Z2482 112),(R (R (R Z7506 u21 21) u52 52) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3496⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3763,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1363,Z5253,Z1363,Z1363⟩,⟨(R u112 Z2064 112),(R Z6782 u4 4),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2839 u115 115),Z7795,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z616,Z4097,Z616,Z616⟩,⟨(R u32 Z1530 32),Z5681,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2230,Z7100,Z2230,Z2230⟩,Z3115⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4760,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1723,(R Z6020 u4 4),Z1723,Z1723⟩,⟨(R u48 Z2364 48),Z7322,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3325⟩,⟨⟨Z1166,Z5064,Z1166,Z1166⟩,⟨Z1931,(R (R Z6460 u21 21) u85 85),Z1931,Z1931⟩,⟨(R u113 Z2557 113),(R (R Z7574 u21 21) u85 85),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3553⟩⟩,⟨⟨⟨Z334,Z3829,Z334,Z334⟩,⟨Z1402,Z5287,Z1402,Z1402⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z6831 u4 4),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z2983⟩,⟨⟨Z654,Z4235,Z654,Z654⟩,⟨(R u32 Z1574 32),Z5746,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2261 48),Z7134,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R Z3154 u121 121)⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4804,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1796,Z6139,Z1796,Z1796⟩,⟨(R u48 Z2408 48),Z7380,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3394⟩,⟨⟨(R u32 Z1212 32),Z5101,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u118 Z1966 118),(R (R Z6488 u21 21) u85 85),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u49 Z2698 49),(R (R Z7641 u21 21) u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u67 Z175 67),Z3665,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5160,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2010,(R Z6632 u52 52),Z2010,Z2010⟩,⟨(R u118 Z2779 118),(R (R Z7664 u21 21) u85 85),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z472,Z3868,Z472,Z472⟩,⟨(R u96 Z1446 96),Z5430,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2184 u74 74),(R (R Z6972 u21 21) u85 85),(R Z2184 u74 74),(R Z2184 u74 74)⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z721,Z4509,Z721,Z721⟩,⟨(R u32 Z1628 32),Z5864,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2316,(R Z7192 u74 74),Z2316,Z2316⟩,Z3235⟩,⟨⟨Z1018,Z4902,Z1018,Z1018⟩,⟨Z1863,(R Z6272 u52 52),Z1863,Z1863⟩,⟨(R u48 Z2468 48),Z7452,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3445⟩⟩,⟨⟨⟨Z256,Z3716,Z256,Z256⟩,⟨Z1338,Z5217,Z1338,Z1338⟩,⟨(R u48 Z2032 48),(R (R Z6742 u4 4) u52 52),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2808 u51 51),(R (R Z7686 u21 21) u85 85),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨Z548,Z3885,Z548,Z548⟩,⟨Z1505,Z5571,Z1505,Z1505⟩,⟨Z2212,Z7055,Z2212,Z2212⟩,Z3081⟩,⟨⟨Z772,Z4733,Z772,Z772⟩,⟨(R u96 Z1652 96),(R (R (R Z5981 u4 4) u21 21) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2342,(R (R (R Z7236 u21 21) u74 74) u85 85),Z2342,Z2342⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z1107,Z5007,Z1107,Z1107⟩,⟨Z1896,(R (R Z6402 u21 21) u85 85),Z1896,Z1896⟩,⟨(R u112 Z2487 112),(R (R Z7511 u21 21) u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3505⟩⟩,⟨⟨⟨Z308,Z3769,Z308,Z308⟩,⟨Z1375,Z5260,Z1375,Z1375⟩,⟨(R u112 Z2073 112),(R (R (R Z6806 u4 4) u21 21) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R (R Z2866 u52 52) u54 54)⟩,⟨⟨Z622,Z4159,Z622,Z622⟩,⟨(R u32 Z1535 32),Z5701,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2237,(R (R Z7108 u21 21) u85 85),Z2237,Z2237⟩,(R Z3127 u57 57)⟩,⟨⟨Z883,Z4765,Z883,Z883⟩,⟨Z1749,(R (R Z6053 u21 21) u85 85),Z1749,Z1749⟩,⟨(R u112 Z2378 112),(R (R Z7335 u21 21) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3331⟩,⟨⟨Z1192,Z5068,Z1192,Z1192⟩,⟨(R Z1950 u54 54),(R (R Z6464 u21 21) u85 85),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2672,Z7578,Z2672,Z2672⟩,Z3561⟩⟩,⟨⟨⟨(R u67 Z345 67),Z3842,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨Z1407,Z5297,Z1407,Z1407⟩,⟨Z2141,(R (R Z6857 u4 4) u52 52),Z2141,Z2141⟩,Z2988⟩,⟨⟨(R Z668 u69 69),Z4285,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1578 32),Z5795,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2275 112),Z7142,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3164⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4812,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1818,Z6156,Z1818,Z1818⟩,⟨(R u112 Z2428 112),Z7412,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3412⟩,⟨⟨(R u32 Z1219 32),Z5110,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u118 Z1970 118),(R (R Z6492 u21 21) u85 85),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u113 Z2718 113),(R (R Z7645 u21 21) u85 85),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3637⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28948 ok28948)
