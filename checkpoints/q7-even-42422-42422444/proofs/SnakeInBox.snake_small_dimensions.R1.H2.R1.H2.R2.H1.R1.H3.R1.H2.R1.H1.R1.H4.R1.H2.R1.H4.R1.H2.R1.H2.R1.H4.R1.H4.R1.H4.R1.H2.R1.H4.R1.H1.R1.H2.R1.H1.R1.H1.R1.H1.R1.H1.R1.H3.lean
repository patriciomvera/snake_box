import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s28735 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 963883580894396494) (lf 2113540) (lf 2113540)) (node (lf 61027123585067) (lf 78073244729358) (lf 61027123585067) (lf 61027123585067)) (node (lf 14430036119) (lf 134151425392676) (lf 14430036119) (lf 14430036119)) (lf 3359035)) (node (node (lf 7527046280383705464964) (lf 7896026217641687826484) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12752191671) (lf 909817289648668692) (lf 12752191671) (lf 12752191671)) (node (lf 23891705892) (lf 16375513130) (lf 23891705892) (lf 23891705892)) (lf 3252619)) (node (node (lf 963857191877664914) (lf 675614718815289352) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1564735) (lf 738672810179985430) (lf 1564735) (lf 1564735)) (node (lf 139104664330421) (lf 137455329034356) (lf 139104664330421) (lf 139104664330421)) (lf 1080953530968047640)) (node (node (lf 3020234789) (lf 1125976880844193804) (lf 3020234789) (lf 3020234789)) (node (lf 44535523139655) (lf 1125984577425555482) (lf 44535523139655) (lf 44535523139655)) (lf 3293443) (lf 1144008874291871788))) (node (node (node (lf 2483134469) (lf 1080981571400237142) (lf 2483134469) (lf 2483134469)) (node (lf 3288702993) (lf 78073244827662) (lf 3288702993) (lf 3288702993)) (node (lf 50033349713947) (lf 9003083054849314373668) (lf 50033349713947) (lf 50033349713947)) (lf 3375433)) (node (node (lf 783713206245908618) (lf 11006148641) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12416639129) (lf 111055640805396) (lf 12416639129) (lf 12416639129)) (node (lf 16846282987) (lf 130849803452458) (lf 16846282987) (lf 16846282987)) (lf 3391869)) (node (node (lf 50029859676187) (lf 74774709846024) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292319) (lf 82471291273238) (lf 12819292319) (lf 12819292319)) (node (lf 16712114361) (lf 8781596046065551425610) (lf 16712114361) (lf 16712114361)) (lf 981891931620196380)) (node (node (lf 161631296618535) (lf 738668406630416398) (lf 161631296618535) (lf 161631296618535)) (node (lf 1071970524325265550) (lf 115459056353306) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3440913) (lf 819754099167117364))) (node (node (node (lf 110510650499205) (lf 6420151563962208682000) (lf 110510650499205) (lf 110510650499205)) (node (lf 32439284441139) (lf 9224281842053018107918) (lf 32439284441139) (lf 32439284441139)) (node (lf 6241869901) (lf 13288128550) (lf 6241869901) (lf 6241869901)) (lf 3391829)) (node (node (lf 96766755192972) (lf 966689) (lf 96766755192972) (lf 96766755192972)) (node (lf 67623924949035) (lf 966676) (lf 67623924949035) (lf 67623924949035)) (node (lf 1648386740367253550) (lf 945866977925742642) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 878294295977984016)) (node (node (lf 1286173) (lf 891787500929466376) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 7453376400973216923670) (lf 1728707) (lf 1728707)) (lf 140204578660539) (lf 963877533244899358)) (node (node (lf 11342749833) (lf 7305586271203111387150) (lf 11342749833) (lf 11342749833)) (node (lf 133605361377491) (lf 1125984577426210842) (lf 133605361377491) (lf 133605361377491)) (lf 3375389) (lf 918834390481076278))) (node (node (node (lf 24740957921293) (lf 7896026202248525037592) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702859460773) (lf 909809593067159572) (lf 134702859460773) (lf 134702859460773)) (node (lf 2089167) (lf 1099009158747635750) (lf 2089167) (lf 2089167)) (lf 3506533)) (node (node (lf 10182981046451145187332) (lf 738665108095533064) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 4094074925) (lf 693636808537489430) (lf 4094074925) (lf 4094074925)) (node (lf 1974449) (lf 134153707094086) (lf 1974449) (lf 1974449)) (lf 734173610880778264)) (node (node (lf 87421577519247) (lf 7453160222693544607756) (lf 87421577519247) (lf 87421577519247)) (node (lf 50033081294923) (lf 738675004102967322) (lf 50033081294923) (lf 50033081294923)) (lf 14093889002893577470014) (lf 963862690173468712)) (node (node (lf 11068316686594672459788) (lf 738668406764765198) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1745106) (lf 1071946878649974820) (lf 1745106) (lf 1745106)) (lf 3522857) (lf 954865386523361338)))) (node (node (node (node (lf 1597573) (lf 1117005968225271886) (lf 1597573) (lf 1597573)) (node (lf 91277957943850287122169870) (lf 909805195020812302) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8120901719) (lf 8781541981979301953572) (lf 8120901719) (lf 8120901719)) (lf 3375425)) (node (node (lf 43432789811215) (lf 9127862280) (lf 43432789811215) (lf 43432789811215)) (node (lf 1515577) (lf 90167872618516) (lf 1515577) (lf 1515577)) (node (lf 16712081639) (lf 1071965570347876394) (lf 16712081639) (lf 16712081639)) (lf 3408249)) (node (node (lf 1253401) (lf 738665108498317320) (lf 1253401) (lf 1253401)) (node (lf 8523341883) (lf 891795194289373206) (lf 8523341883) (lf 8523341883)) (node (lf 1135041812513849524) (lf 909835984299442246) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 1144003925751349272)) (node (node (lf 29140078338053) (lf 76973733199884) (lf 29140078338053) (lf 29140078338053)) (node (lf 61028197523471) (lf 909811792090578970) (lf 61028197523471) (lf 61028197523471)) (lf 3416479) (lf 900815593925050414))) (node (node (node (lf 11074117765) (lf 1144031964036055126) (lf 11074117765) (lf 11074117765)) (node (lf 7583703057) (lf 130851414065166) (lf 7583703057) (lf 7583703057)) (node (lf 14698569931) (lf 1125990074984349732) (lf 14698569931) (lf 14698569931)) (lf 3260747)) (node (node (lf 1187857) (lf 90167872618529) (lf 1187857) (lf 1187857)) (node (lf 16711622837) (lf 409620) (lf 16711622837) (lf 16711622837)) (node (lf 16980517037) (lf 13556596786) (lf 16980517037) (lf 16980517037)) (lf 3359103)) (node (node (lf 1270064576834289691) (lf 891787497708077064) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 17114325151) (lf 909809593067388950) (lf 17114325151) (lf 17114325151)) (node (lf 69827377979451) (lf 1098989367672602698) (lf 69827377979451) (lf 69827377979451)) (lf 878294296917508126)) (node (node (lf 26940786663461) (lf 9529622542) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465169) (lf 137449289236506) (lf 5436465169) (lf 5436465169)) (lf 3277077) (lf 954862087988478004))) (node (node (node (lf 756688309946753156) (lf 6715317487938654404632) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 168229171806259) (lf 9224317870850037137422) (lf 168229171806259) (lf 168229171806259)) (node (lf 8389369941) (lf 16375513126) (lf 8389369941) (lf 8389369941)) (lf 3490135)) (node (node (lf 14161207443) (lf 76974940848136) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550600218) (lf 1126008766681628692) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 132507191861423) (lf 1126010965704917042) (lf 132507191861423) (lf 132507191861423)) (lf 819744752043212816)) (node (node (lf 85837127663781805736230924) (lf 5534662810227242549260) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 179226167279687) (lf 9002920917566147346454) (lf 179226167279687) (lf 179226167279687)) (lf 9372076526007534436538) (lf 1116982328389730334)) (node (node (lf 32438747504683) (lf 9224047654872394416142) (lf 32438747504683) (lf 32438747504683)) (node (lf 8929188018558074372242) (lf 891802890870767652) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3408159) (lf 963870386754863158))) (node (node (node (lf 42334217805837) (lf 7822338307344378200092) (lf 42334217805837) (lf 42334217805837)) (node (lf 134152768102564) (lf 82471291109396) (lf 134152768102564) (lf 134152768102564)) (node (lf 761889) (lf 137447141720102) (lf 761889) (lf 761889)) (lf 3260783)) (node (node (lf 30238650343447) (lf 891787497707831304) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107757) (lf 7453178242589612261398) (lf 8389107757) (lf 8389107757)) (node (lf 137455330025682) (lf 130855440597066) (lf 137455330025682) (lf 137455330025682)) (lf 810737553325326360)) (node (node (lf 12819095707) (lf 693631311784656908) (lf 12819095707) (lf 12819095707)) (node (lf 8043708269824413548682) (lf 7453223280784909303834) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 140204578824383) (lf 1135014319756378152)) (node (node (lf 103915460010125) (lf 7305649321597894688782) (lf 103915460010125) (lf 103915460010125)) (node (lf 1761367) (lf 11006263332) (lf 1761367) (lf 1761367)) (lf 3309867) (lf 981891933633462330)))) (node (node (node (node (lf 1335443) (lf 963886881576763476) (lf 1335443) (lf 1335443)) (node (lf 130853696299150) (lf 78073244762126) (lf 130853696299150) (lf 130853696299150)) (node (lf 5973286937) (lf 8781559996377811468324) (lf 5973286937) (lf 5973286937)) (lf 3506497)) (node (node (lf 1216014782356914191) (lf 78073983025166) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 8120639543) (lf 311316) (lf 8120639543) (lf 8120639543)) (node (lf 16711753897) (lf 945866977925742634) (lf 16711753897) (lf 16711753897)) (lf 3539321)) (node (node (lf 84628054252200188107210760) (lf 8781388844198808289288) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228243487) (lf 1098960780235423766) (lf 4228243487) (lf 4228243487)) (node (lf 69826975031351) (lf 945864781318471750) (lf 69826975031351) (lf 69826975031351)) (lf 810737553593761820)) (node (node (lf 99517413531813) (lf 115458116829196) (lf 99517413531813) (lf 99517413531813)) (node (lf 113813078204559) (lf 10335174682) (lf 113813078204559) (lf 113813078204559)) (lf 3178761) (lf 954858789453594670))) (node (node (node (lf 22541666230281) (lf 1144034163059310682) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174686383) (lf 7748524301755060109326) (lf 16174686383) (lf 16174686383)) (node (lf 14698504347) (lf 115454224187430) (lf 14698504347) (lf 14698504347)) (lf 3457357)) (node (node (lf 26939175837705) (lf 130849265991713) (lf 26939175837705) (lf 26939175837705)) (node (lf 9150418326558640242840) (lf 130849266090004) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 138554573144236) (lf 966706) (lf 138554573144236) (lf 138554573144236)) (lf 3473791)) (node (node (lf 120409073885339) (lf 108860778528776) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564857) (lf 82471291338774) (lf 1564857) (lf 1564857)) (node (lf 1702428837122097210) (lf 1098993765719113810) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 819744752982736926)) (node (node (lf 31338833174537) (lf 1098956382188765198) (lf 31338833174537) (lf 31338833174537)) (node (lf 7583965201) (lf 9224263834251578359834) (lf 7583965201) (lf 7583965201)) (lf 3293463) (lf 981883685752750132))) (node (node (node (lf 9597722763) (lf 7600770210677578252312) (lf 9597722763) (lf 9597722763)) (node (lf 33538661834789) (lf 1098956382323769358) (lf 33538661834789) (lf 33538661834789)) (node (lf 8389369885) (lf 1071965570347876390) (lf 8389369885) (lf 8389369885)) (lf 3408225)) (node (node (lf 46731190542357) (lf 639585916695986184) (lf 46731190542357) (lf 46731190542357)) (node (lf 137451705696443) (lf 1071972167417741332) (lf 137451705696443) (lf 137451705696443)) (node (lf 8855513644349823500462) (lf 1126015363751493682) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 927831143100301328)) (node (node (lf 103364630364300) (lf 8781289767206029213708) (lf 103364630364300) (lf 103364630364300)) (node (lf 1035945575865442498) (lf 945838393039405078) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 114852675792889672658288700) (lf 878297596123529256)) (node (node (lf 163831125213227) (lf 693632411296284686) (lf 163831125213227) (lf 163831125213227)) (node (lf 64327403610195) (lf 1098968476816818212) (lf 64327403610195) (lf 64327403610195)) (lf 3522847) (lf 1080963977066709046))) (node (node (node (lf 86321394720901) (lf 7896017198347805163550) (lf 86321394720901) (lf 86321394720901)) (node (lf 65424767508519) (lf 10334978068) (lf 65424767508519) (lf 65424767508519)) (node (lf 1892547) (lf 115454224252970) (lf 1892547) (lf 1892547)) (lf 3375473)) (node (node (lf 1252030385236410391) (lf 675614713446580232) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12685107357) (lf 738672804811276310) (lf 12685107357) (lf 12685107357)) (node (lf 8121131061) (lf 130855977467986) (lf 8121131061) (lf 8121131061)) (lf 900809545872900120)) (node (node (lf 270367) (lf 738667308058443788) (lf 270367) (lf 270367)) (node (lf 1679437) (lf 9224110711864247484442) (lf 1679437) (lf 1679437)) (lf 1056893) (lf 819749701120606252)) (node (node (lf 846773498580074636) (lf 738668412133474318) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 47834326425623) (lf 1071946878650040356) (lf 47834326425623) (lf 47834326425623)) (lf 3457327) (lf 1144016570873266234)))) (node (node (node (node (lf 872488965) (lf 1144030864524427348) (lf 872488965) (lf 872488965)) (node (lf 3288719401) (lf 909805195020877838) (lf 3288719401) (lf 3288719401)) (node (lf 67626206978131) (lf 8781596025174830497828) (lf 67626206978131) (lf 67626206978131)) (lf 3227975)) (node (node (lf 96217938927759) (lf 82472030093334) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825541145) (lf 130849265991700) (lf 3825541145) (lf 3825541145)) (node (lf 136354878521512) (lf 1126010965704917034) (lf 136354878521512) (lf 136354878521512)) (lf 3277179)) (node (node (lf 101165338640520) (lf 74770146443272) (lf 101165338640520) (lf 101165338640520)) (node (lf 12819325103) (lf 10066673686) (lf 12819325103) (lf 12819325103)) (node (lf 1684415537855774774) (lf 9224444002425929318470) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 918823944650850332)) (node (node (lf 810740302977712260) (lf 137448349712396) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 16040714439) (lf 1071941381091901466) (lf 16040714439) (lf 16040714439)) (lf 3244303) (lf 1080959579020197934))) (node (node (node (lf 9740061028098951421956) (lf 1144050655733727352) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 11879653521) (lf 7748542316153569624078) (lf 11879653521) (lf 11879653521)) (node (lf 138003407855771) (lf 115454224252966) (lf 138003407855771) (lf 138003407855771)) (lf 3227987)) (node (node (lf 79724190736521) (lf 1056818) (lf 79724190736521) (lf 79724190736521)) (node (lf 67624059232299) (lf 13556596756) (lf 67624059232299) (lf 67624059232299)) (node (lf 69826572574799) (lf 1071965570347876402) (lf 69826572574799) (lf 69826572574799)) (lf 878285499884830736)) (node (node (lf 8043618172539944263826) (lf 134149546344456) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1515697) (lf 130851950936086) (lf 1515697) (lf 1515697)) (node (lf 140204713140411) (lf 1126034055449460852) (lf 140204713140411) (lf 140204713140411)) (lf 927831144039825438)) (node (node (lf 97318121808009) (lf 675618011981463566) (lf 97318121808009) (lf 97318121808009)) (node (lf 185823237144659) (lf 945840592062660634) (lf 185823237144659) (lf 185823237144659)) (lf 3522841) (lf 1144013272338382900))) (node (node (node (lf 13624270987) (lf 6715425574329711493144) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412501) (lf 82466190835732) (lf 64324987412501) (lf 64324987412501)) (node (lf 1794207) (lf 1126010965704917030) (lf 1794207) (lf 1794207)) (lf 3539297)) (node (node (lf 46731190509573) (lf 7453124191697502322696) (lf 46731190509573) (lf 46731190509573)) (node (lf 4094124085) (lf 130849803452436) (lf 4094124085) (lf 4094124085)) (node (lf 13577380161132323012656) (lf 137447141720114) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 981891930814890000)) (node (node (lf 86440483642843358226989070) (lf 76973732954124) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1477229061658451976) (lf 1098960780370280470) (lf 1477229061658451976) (lf 1477229061658451976)) (lf 139105000128700) (lf 900812295390167080)) (node (node (lf 26941055131661) (lf 8781343811501069385742) (lf 26941055131661) (lf 26941055131661)) (node (lf 64327135158293) (lf 11006197796) (lf 64327135158293) (lf 64327135158293)) (lf 3309863) (lf 1144014371850010678))) (node (node (node (lf 112710479093893) (lf 9372062974519473537064) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424633258007) (lf 90162772344852) (lf 65424633258007) (lf 65424633258007)) (node (lf 1990851) (lf 13288128554) (lf 1990851) (lf 1990851)) (lf 3482023)) (node (node (lf 100615985504407) (lf 7305586267904576503816) (lf 100615985504407) (lf 100615985504407)) (node (lf 16980091061) (lf 7305649325995941199894) (lf 16980091061) (lf 16980091061)) (node (lf 139104933028083) (lf 134156391448686) (lf 139104933028083) (lf 139104933028083)) (lf 954852741401444376)) (node (node (lf 1351843) (lf 76973733101580) (lf 1351843) (lf 1351843)) (node (lf 1495245659191222284) (lf 909811792090546202) (lf 1495245659191222284) (lf 1495245659191222284)) (lf 3195139) (lf 954870334929666092)) (node (node (lf 34637770743847) (lf 909805195020779534) (lf 34637770743847) (lf 34637770743847)) (node (lf 12618104419557713690646) (lf 108862657576996) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3309875) (lf 1135017068199903304))))) (node (node (node (node (node (lf 1138821) (lf 963883583041880142) (lf 1138821) (lf 1138821)) (node (lf 61026049810447) (lf 1125977980355788814) (lf 61026049810447) (lf 61026049810447)) (node (lf 118211594469526) (lf 11006820388) (lf 118211594469526) (lf 118211594469526)) (lf 3391803)) (node (node (lf 7527046286980775231620) (lf 9371783759039157452854) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 104465954168982) (lf 945846087204503572) (lf 104465954168982) (lf 104465954168982)) (node (lf 1958119) (lf 966698) (lf 1958119) (lf 1958119)) (lf 3277175)) (node (node (lf 963870386017198226) (lf 9224047651573859532808) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4228341815) (lf 9224110709665224228886) (lf 4228341815) (lf 4228341815)) (node (lf 1135043461982863572) (lf 16778215542) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 1116982327987077144)) (node (node (lf 29139809902597) (lf 9395650572) (lf 29139809902597) (lf 29139809902597)) (node (lf 61028197556295) (lf 84665751126042) (lf 61028197556295) (lf 61028197556295)) (lf 3318163) (lf 810743601377476654))) (node (node (node (lf 2483200005) (lf 1117010366271782998) (lf 2483200005) (lf 2483200005)) (node (lf 7583703085) (lf 108861181181966) (lf 7583703085) (lf 7583703085)) (node (lf 67626072694811) (lf 1071946879187402788) (lf 67626072694811) (lf 67626072694811)) (lf 3457353)) (node (node (lf 927828394321764490) (lf 11006910500) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16711622839) (lf 130849266024468) (lf 16711622839) (lf 16711622839)) (node (lf 16040943819) (lf 1126030756914511914) (lf 16040943819) (lf 16040943819)) (lf 3416479)) (node (node (lf 50031738724379) (lf 9127149576) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325175) (lf 1125982378402332694) (lf 17114325175) (lf 17114325175)) (node (lf 16712106168) (lf 945866980341727306) (lf 16712106168) (lf 16712106168)) (lf 1134996726765027356)) (node (node (lf 161631833489447) (lf 78067875872782) (lf 161631833489447) (lf 161631833489447)) (node (lf 5436465229) (lf 130852219371546) (lf 5436465229) (lf 5436465229)) (lf 3457297) (lf 837768497676632116))) (node (node (node (lf 92919001391241) (lf 7600743184681767469072) (lf 92919001391241) (lf 92919001391241)) (node (lf 1378133375436881971) (lf 8781596013080202592270) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 8389369947) (lf 13556596774) (lf 8389369947) (lf 8389369947)) (lf 3424597)) (node (node (lf 96766755192968) (lf 1056886) (lf 96766755192968) (lf 96766755192968)) (node (lf 67623924949019) (lf 16778215444) (lf 67623924949019) (lf 67623924949019)) (node (lf 1648379043718479918) (lf 1071967769371164722) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 774708755769425936)) (node (node (lf 15944730714125) (lf 9224263824355973709832) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 8781541974282720559126) (lf 1630279) (lf 1630279)) (lf 9372081034555501134042) (lf 981874339568369694)) (node (node (lf 11879653513) (lf 7453160223793056235534) (lf 11879653513) (lf 11879653513)) (node (lf 133605361344659) (lf 90162772361252) (lf 133605361344659) (lf 133605361344659)) (lf 3391773) (lf 927841589735833654))) (node (node (node (lf 42333143965709) (lf 9297978751853001097240) (lf 42333143965709) (lf 42333143965709)) (node (lf 103366442524836) (lf 945838390622994452) (lf 103366442524836) (lf 103366442524836)) (node (lf 1695903) (lf 130849803452454) (lf 1695903) (lf 1695903)) (lf 3539301)) (node (node (lf 10182981059645284720644) (lf 74769340989448) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 4094074909) (lf 693636808805924886) (lf 4094074909) (lf 4094074909)) (node (lf 16846332147) (lf 13288521798) (lf 16846332147) (lf 16846332147)) (lf 756694357796782104)) (node (node (lf 10671579287) (lf 8781325796003048243212) (lf 10671579287) (lf 10671579287)) (node (lf 181424653697099) (lf 738675004639838234) (lf 181424653697099) (lf 181424653697099)) (lf 14093889002893577404478) (lf 981877088682983464)) (node (node (lf 97318390243469) (lf 738668407033200654) (lf 97318390243469) (lf 97318390243469)) (node (lf 16376307922) (lf 1098968476816850980) (lf 16376307922) (lf 16376307922)) (lf 3195179) (lf 963872585778118714)))) (node (node (node (node (lf 1204363) (lf 1135020366734786638) (lf 1204363) (lf 1204363)) (node (lf 131403519221903) (lf 945833992576647182) (lf 131403519221903) (lf 131403519221903)) (node (lf 5973401625) (lf 9002902910864219226148) (lf 5973401625) (lf 5973401625)) (lf 3408193)) (node (node (lf 43433863553039) (lf 9395511308) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825655861) (lf 1125990074983677972) (lf 3825655861) (lf 3825655861)) (node (lf 16175128745) (lf 1098987168514752554) (lf 16175128745) (lf 16175128745)) (lf 3424633)) (node (node (lf 13745439023113) (lf 738665109035188232) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228309039) (lf 909809593067290646) (lf 4228309039) (lf 4228309039)) (node (lf 69827109511255) (lf 9224281872839343685702) (lf 69827109511255) (lf 69827109511255)) (lf 756694358065217564)) (node (node (lf 3557138469) (lf 1125976880844259340) (lf 3557138469) (lf 3557138469)) (node (lf 12322920481182758551566) (lf 945840589646413850) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 3449251) (lf 918829992434565166))) (node (node (node (lf 90169349832837) (lf 1144031966183538774) (lf 90169349832837) (lf 90169349832837)) (node (lf 11879702701) (lf 134149948997646) (lf 11879702701) (lf 11879702701)) (node (lf 16846119123) (lf 344102) (lf 16846119123) (lf 16846119123)) (lf 3293515)) (node (node (lf 9346855575561) (lf 90168611487780) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416524441) (lf 108856349179924) (lf 12416524441) (lf 12416524441)) (node (lf 16174915757) (lf 14093533234) (lf 16174915757) (lf 16174915757)) (lf 3383707)) (node (node (lf 102815008792731) (lf 909801896485994504) (lf 102815008792731) (lf 102815008792731)) (node (lf 9371806279240076607646) (lf 945838390623223830) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 68727731871803) (lf 1126010965705277514) (lf 68727731871803) (lf 68727731871803)) (lf 774708756708950046)) (node (node (lf 31338833174565) (lf 891790796242714638) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436448841) (lf 7453376403172240179226) (lf 5436448841) (lf 5436448841)) (lf 3293461) (lf 954870335466537012))) (node (node (node (lf 900803498022609028) (lf 6420178589958019465240) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1482805) (lf 9003083042754686468110) (lf 1482805) (lf 1482805)) (node (lf 6241820701) (lf 966694) (lf 6241820701) (lf 6241820701)) (lf 3391835)) (node (node (lf 14161240211) (lf 5534662808028219293704) (lf 14161240211) (lf 14161240211)) (node (lf 138001394393243) (lf 1071967769371164692) (lf 138001394393243) (lf 138001394393243)) (node (lf 140203773255855) (lf 1071972167417741362) (lf 140203773255855) (lf 140203773255855)) (lf 837759150552727568)) (node (node (lf 103914386186381) (lf 6051171644292049518604) (lf 103914386186381) (lf 103914386186381)) (node (lf 179226167328839) (lf 909809596020375574) (lf 179226167328839) (lf 179226167328839)) (lf 2072701) (lf 1134996726899245086)) (node (node (lf 1342104577880981547) (lf 6051225688587089690638) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 8929206032956583854226) (lf 909817289648685092) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 3440927) (lf 963877534855512118))) (node (node (node (lf 9887652997286160605188) (lf 9298077833243826683932) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 134153036538020) (lf 1125982378402168852) (lf 134153036538020) (lf 134153036538020)) (node (lf 12987084339227268874272) (lf 409642) (lf 12987084339227268874272) (lf 12987084339227268874272)) (lf 3285391)) (node (node (lf 47830836387863) (lf 1098953083653881864) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107741) (lf 7748326147769501958166) (lf 8389107741) (lf 8389107741)) (node (lf 2007157) (lf 134153975529546) (lf 2007157) (lf 2007157)) (lf 819744752580083736)) (node (node (lf 10671546511) (lf 84671790792716) (lf 10671546511) (lf 10671546511)) (node (lf 8634004080183119200394) (lf 7748371185964799000602) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 17114816703) (lf 1144006675268616232)) (node (node (lf 12684992677) (lf 7453223274187839537166) (lf 12684992677) (lf 12684992677)) (node (lf 48934106587207) (lf 891802890870865956) (lf 48934106587207) (lf 48934106587207)) (lf 3326251) (lf 1080966176089964602)))) (node (node (node (node (lf 1597587) (lf 981901277938794580) (lf 1597587) (lf 1597587)) (node (lf 130854635823246) (lf 1125977980355821582) (lf 130854635823246) (lf 130854635823246)) (node (lf 8120901657) (lf 9002920925262728740900) (lf 8120901657) (lf 8120901657)) (lf 3522881)) (node (node (lf 1216014783430656015) (lf 1098956383061966862) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 3825639465) (lf 108856349081620) (lf 3825639465) (lf 3825639465)) (node (lf 136355549855944) (lf 1071967769371164714) (lf 136355549855944) (lf 136355549855944)) (lf 3187075)) (node (node (lf 101715094462601) (lf 9002749773083725561864) (lf 101715094462601) (lf 101715094462601)) (node (lf 8523341871) (lf 82471291240470) (lf 8523341871) (lf 8523341871)) (node (lf 1684415537923154006) (lf 9224317901636362715206) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 819744752848519196)) (node (node (lf 99517413499013) (lf 130851279847436) (lf 99517413499013) (lf 99517413499013)) (node (lf 16040714443) (lf 891797393312727066) (lf 16040714443) (lf 16040714443)) (lf 3211529) (lf 963865988708352046))) (node (node (node (lf 40133852274697) (lf 1144034165206794330) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879686313) (lf 8781541969884674048014) (lf 11879686313) (lf 11879686313)) (node (lf 16846119067) (lf 409638) (lf 16846119067) (lf 16846119067)) (lf 3490125)) (node (node (lf 82209907356971112272592904) (lf 344097) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1531963) (lf 134148203626516) (lf 1531963) (lf 1531963)) (node (lf 131957100478636) (lf 16778215474) (lf 131957100478636) (lf 131957100478636)) (lf 3506559)) (node (node (lf 120409073901723) (lf 111059801817096) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564849) (lf 108861718052886) (lf 1564849) (lf 1564849)) (node (lf 1702429936633724986) (lf 1126015363751788626) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 837759151492251678)) (node (node (lf 10920724719606218145828) (lf 78073244581902) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1728595) (lf 909811795043631130) (lf 1728595) (lf 1728595)) (lf 3326231) (lf 1080962877555081268))) (node (node (node (lf 10403029131) (lf 9297870665461944008728) (lf 10403029131) (lf 10403029131)) (node (lf 33538661834773) (lf 1125977980356444174) (lf 33538661834773) (lf 33538661834773)) (node (lf 1794263) (lf 108859570569254) (lf 1794263) (lf 1794263)) (lf 3440993)) (node (node (lf 29138736029701) (lf 639585917232857096) (lf 29138736029701) (lf 29138736029701)) (node (lf 137451571470490) (lf 1098993765584617492) (lf 137451571470490) (lf 137451571470490)) (node (lf 9372022478413690945710) (lf 1099009158747635762) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 963859940119330832)) (node (node (lf 12617752716) (lf 9002650696090946486284) (lf 12617752716) (lf 12617752716)) (node (lf 1646665) (lf 9224317875248083648534) (lf 1646665) (lf 1646665)) (lf 14020102025499227422780) (lf 810740302842593320)) (node (node (lf 163831125229611) (lf 84671925010446) (lf 163831125229611) (lf 163831125229611)) (node (lf 48933972369429) (lf 90167872634916) (lf 48933972369429) (lf 48933972369429)) (lf 3211559) (lf 1116992774085738550))) (node (node (node (lf 95118293082253) (lf 7379517371482252951582) (lf 95118293082253) (lf 95118293082253)) (node (lf 34638307680295) (lf 891797393312530452) (lf 34638307680295) (lf 34638307680295)) (node (lf 1892515) (lf 130849266090026) (lf 1892515) (lf 1892515)) (lf 3408241)) (node (node (lf 1252047979033067543) (lf 675614713715015688) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16980091067) (lf 738672805079711766) (lf 16980091067) (lf 16980091067)) (node (lf 66528305913909) (lf 134154512400466) (lf 66528305913909) (lf 66528305913909)) (lf 900827138058944536)) (node (node (lf 270365) (lf 90169349013516) (lf 270365) (lf 270365)) (node (lf 44535388921869) (lf 84665751093274) (lf 44535388921869) (lf 44535388921869)) (lf 1056889) (lf 837764099630121004)) (node (node (lf 1433647) (lf 78068681326606) (lf 1433647) (lf 1433647)) (node (lf 65426781003799) (lf 1098968476816916516) (lf 65426781003799) (lf 65426781003799)) (lf 3195187) (lf 954873085252239432)))) (node (node (node (node (lf 1409359877) (lf 981902377450422358) (lf 1409359877) (lf 1409359877)) (node (lf 3288719377) (lf 945833992576712718) (lf 3288719377) (lf 3288719377)) (node (lf 67626206978123) (lf 9002956954059747770404) (lf 67626206978123) (lf 67626206978123)) (lf 3260743)) (node (node (lf 113810124972175) (lf 90168610865188) (lf 113810124972175) (lf 113810124972175)) (node (lf 8120639513) (lf 134148203528212) (lf 8120639513) (lf 8120639513)) (node (lf 1958123) (lf 1071972167417741354) (lf 1958123) (lf 1958123)) (lf 3309947)) (node (node (lf 12349284488) (lf 9127116808) (lf 12349284488) (lf 12349284488)) (node (lf 12819325087) (lf 891795194289405974) (lf 12819325087) (lf 12819325087)) (node (lf 2039929) (lf 1098987168649347142) (lf 2039929) (lf 2039929)) (lf 954852741669879836)) (node (node (lf 810742502000967812) (lf 891789699952721932) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13893165199) (lf 84670314594330) (lf 13893165199) (lf 13893165199)) (lf 3293455) (lf 1116988376039227438))) (node (node (node (lf 9740205143287027277828) (lf 1144052854756982908) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 16174686377) (lf 8781559984283183562766) (lf 16174686377) (lf 16174686377)) (node (lf 138003407790235) (lf 130849266090022) (lf 138003407790235) (lf 138003407790235)) (lf 3277139)) (node (node (lf 97316511015049) (lf 7919255585) (lf 97316511015049) (lf 97316511015049)) (node (lf 34638576115755) (lf 14093533204) (lf 34638576115755) (lf 34638576115755)) (node (lf 69826572574767) (lf 1098987168514752562) (lf 69826572574767) (lf 69826572574767)) (lf 734172510832263184)) (node (node (lf 8043618172539944263818) (lf 9127772168) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 104466222612656) (lf 134150485868566) (lf 104466222612656) (lf 104466222612656)) (lf 139105067229403) (lf 954852741804097566)) (node (node (lf 11879653541) (lf 675618012249899022) (lf 11879653541) (lf 11879653541)) (node (lf 185823505580115) (lf 9224317877447106904090) (lf 185823505580115) (lf 185823505580115)) (lf 3244315) (lf 837769597188259894))) (node (node (node (lf 13624369291) (lf 7896017195049270280216) (lf 13624369291) (lf 13624369291)) (node (lf 64324987297813) (lf 82466727706644) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761487) (lf 1071972167417741350) (lf 1761487) (lf 1761487)) (lf 3391845)) (node (node (lf 46732801187861) (lf 8781289765007005958152) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124077) (lf 134148338384916) (lf 4094124077) (lf 4094124077)) (node (lf 1657395039200477232) (lf 111063962566726) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 1080953530431176720)) (node (node (lf 10551816850933027127318) (lf 675616912469835788) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 13490512009) (lf 9224470997635414523926) (lf 13490512009) (lf 13490512009)) (lf 2089087) (lf 918826693899681832)) (node (node (lf 33538124898341) (lf 9002704740385986658318) (lf 33538124898341) (lf 33538124898341)) (node (lf 12544308438262711230546) (lf 891802890870800420) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 3326247) (lf 900822190994817082))) (node (node (node (lf 112711552966797) (lf 6862999537914772619308) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633159703) (lf 90163309215764) (lf 65424633159703) (lf 65424633159703)) (node (lf 1990819) (lf 13556596778) (lf 1990819) (lf 1990819)) (lf 3506545)) (node (node (lf 118208171548823) (lf 7453160220494521352200) (lf 118208171548823) (lf 118208171548823)) (node (lf 12684992669) (lf 7453223278585886048278) (lf 12684992669) (lf 12684992669)) (node (lf 139104933028053) (lf 15972876398) (lf 139104933028053) (lf 139104933028053)) (lf 963859940656201752)) (node (node (lf 1351717) (lf 76969169731596) (lf 1351717) (lf 1351717)) (node (lf 13758980237) (lf 945840589646381082) (lf 13758980237) (lf 13758980237)) (lf 3219847) (lf 963864889196724268)) (node (node (lf 25841409253391) (lf 945833992576614414) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134471) (lf 111061680865316) (lf 14430134471) (lf 14430134471)) (lf 3326259) (lf 1135017070347386952))))) (node (node (node (node (node (lf 1204357) (lf 981897979403911246) (lf 1204357) (lf 1204357)) (node (lf 61027123585063) (lf 78068681359374) (lf 61027123585063) (lf 61027123585063)) (node (lf 5973401685) (lf 137449960325156) (lf 5973401685) (lf 5973401685)) (lf 3506491)) (node (node (lf 1171471) (lf 9298113888429124780108) (lf 1171471) (lf 1171471)) (node (lf 12349530262) (lf 1071946878649925652) (lf 12349530262) (lf 12349530262)) (node (lf 1892551) (lf 16778215466) (lf 1892551) (lf 1892551)) (lf 3309943)) (node (node (lf 963870386419859607) (lf 84671522357256) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4228341807) (lf 82466727837718) (lf 4228341807) (lf 4228341807)) (node (lf 1135043461982863540) (lf 7748542346939895201862) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 1134996726496591896)) (node (node (lf 3557105701) (lf 909804095509250060) (lf 3557105701) (lf 3557105701)) (node (lf 43435743043599) (lf 10335109146) (lf 43435743043599) (lf 43435743043599)) (lf 3326211) (lf 819750800632234030))) (node (node (node (lf 9463472261) (lf 1135024764781297750) (lf 9463472261) (lf 9463472261)) (node (lf 3288670225) (lf 111060204470286) (lf 3288670225) (lf 3288670225)) (node (lf 67626072629275) (lf 9224443983734231646244) (lf 67626072629275) (lf 67626072629275)) (lf 3195211)) (node (node (lf 927837190414786698) (lf 1098968476816801825) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12416622761) (lf 134148203560980) (lf 12416622761) (lf 12416622761)) (node (lf 16846250187) (lf 134148338384938) (lf 16846250187) (lf 16846250187)) (lf 3441021)) (node (node (lf 50031738740763) (lf 1071931485487185928) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819226783) (lf 10066739222) (lf 12819226783) (lf 12819226783)) (node (lf 2056315) (lf 9003083075740035301450) (lf 2056315) (lf 2056315)) (lf 1144003926019784732)) (node (node (lf 161631833538599) (lf 78068144308238) (lf 161631833538599) (lf 161631833538599)) (node (lf 5436465225) (lf 134150754304026) (lf 5436465225) (lf 5436465225)) (lf 3490065) (lf 900818892459933748))) (node (node (node (lf 110511187435657) (lf 7822203192758487072784) (lf 110511187435657) (lf 110511187435657)) (node (lf 168228903354419) (lf 9002956941965119864846) (lf 168228903354419) (lf 168228903354419)) (node (lf 6241869853) (lf 14093533222) (lf 6241869853) (lf 6241869853)) (lf 3539285)) (node (node (lf 96766755176584) (lf 16778215457) (lf 96766755176584) (lf 96766755176584)) (node (lf 67623924883483) (lf 1071965570347876372) (lf 67623924883483) (lf 67623924883483)) (node (lf 1648386740299874350) (lf 1098989367538040882) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 783715955024183312)) (node (node (lf 85837127663781805736280084) (lf 909801899438981128) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 47834058006599) (lf 891795197510860822) (lf 47834058006599) (lf 47834058006599)) (lf 9372081034555501134010) (lf 981891931754414110)) (node (node (lf 12416524425) (lf 8781325797102559870990) (lf 12416524425) (lf 12416524425)) (node (lf 8929206034056162730178) (lf 90163309232164) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 3490077) (lf 927848737836482614))) (node (node (node (lf 42334217707533) (lf 9371765728147973521432) (lf 42334217707533) (lf 42334217707533)) (node (lf 1098981675520925860) (lf 1071939182068416532) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 2089119) (lf 1126030756914511910) (lf 2089119) (lf 2089119)) (lf 3211631)) (node (node (lf 10182981059645553156100) (lf 74770146295816) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 8389107765) (lf 693636809342795798) (lf 8389107765) (lf 8389107765)) (node (lf 16443662547) (lf 137452242026566) (lf 16443662547) (lf 16443662547)) (lf 774708756306296856)) (node (node (lf 105014032031887) (lf 675616917838544908) (lf 105014032031887) (lf 105014032031887)) (node (lf 181425459003467) (lf 90170288537626) (lf 181425459003467) (lf 181425459003467)) (lf 14093889002893308969022) (lf 1080956280485314600)) (node (node (lf 11879686309) (lf 738668407570071566) (lf 11879686309) (lf 11879686309)) (node (lf 16376307922) (lf 90167872667684) (lf 16376307922) (lf 16376307922)) (lf 3244331) (lf 963877535123947578)))) (node (node (node (node (lf 1335435) (lf 1144027565989544014) (lf 1335435) (lf 1335435)) (node (lf 104465417232526) (lf 1071934784022069262) (lf 104465417232526) (lf 104465417232526)) (node (lf 5973385289) (lf 891802894092255268) (lf 5973385289) (lf 5973385289)) (lf 3440961)) (node (node (lf 43433863667727) (lf 9396297740) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825655849) (lf 2818883604) (lf 3825655849) (lf 3825655849)) (node (lf 16712081609) (lf 108859570569258) (lf 16712081609) (lf 16712081609)) (lf 3449251)) (node (node (lf 48929945346057) (lf 90169080578056) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228309023) (lf 945838390623125526) (lf 4228309023) (lf 4228309023)) (node (lf 69827109511223) (lf 8781596043866528170054) (lf 69827109511223) (lf 69827109511223)) (lf 774708756574732316)) (node (node (lf 3020201989) (lf 108861046964236) (lf 3020201989) (lf 3020201989)) (node (lf 13893198023) (lf 1071941381091835930) (lf 13893198023) (lf 13893198023)) (lf 3482023) (lf 927837191689322542))) (node (node (node (lf 1122313) (lf 1080983770423492698) (lf 1122313) (lf 1122313)) (node (lf 11879702697) (lf 9530425358) (lf 11879702697) (lf 11879702697)) (node (lf 14698569883) (lf 108856349114406) (lf 14698569883) (lf 14698569883)) (lf 3342667)) (node (node (lf 26939175854089) (lf 311329) (lf 26939175854089) (lf 26939175854089)) (node (lf 16711622825) (lf 111055640870932) (lf 16711622825) (lf 16711622825)) (node (lf 16980222125) (lf 15972810802) (lf 16980222125) (lf 16980222125)) (lf 3408255)) (node (node (lf 120407194837147) (lf 1098953083654127624) (lf 120407194837147) (lf 120407194837147)) (node (lf 96718788214909369626001440) (lf 1071939182068645910) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 69827243499579) (lf 9003083080138081812562) (lf 69827243499579) (lf 69827243499579)) (lf 783715955963707422)) (node (node (lf 22542605918217) (lf 909805195020632078) (lf 22542605918217) (lf 22542605918217)) (node (lf 7583965261) (lf 7748524308352129875994) (lf 7583965261) (lf 7583965261)) (lf 3211543) (lf 963869287243235380))) (node (node (node (lf 900812294115631236) (lf 6641539518842936737816) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 31339638579237) (lf 1071934784559497230) (lf 31339638579237) (lf 31339638579237)) (node (lf 8389369933) (lf 16778215462) (lf 8389369933) (lf 8389369933)) (lf 3318163)) (node (node (lf 115459056910483) (lf 6051171642093026263048) (lf 115459056910483) (lf 115459056910483)) (node (lf 138001528610971) (lf 1098989367538040852) (lf 138001528610971) (lf 138001528610971)) (node (lf 9372026984762366017742) (lf 1098993765584617522) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 900809545336029200)) (node (node (lf 103364630364300) (lf 639588115719241740) (lf 103364630364300) (lf 103364630364300)) (node (lf 1035941177416278210) (lf 9224281846451064619030) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 14020102025499227619420) (lf 1144003926154002462)) (node (node (lf 1342104577880981547) (lf 693632410490978318) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 8929206034056095482002) (lf 945846087204519972) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3473695) (lf 981884785264377910))) (node (node (node (lf 9887797121271134789636) (lf 9298113862040845713436) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1499191) (lf 738675003700232212) (lf 1499191) (lf 1499191)) (node (lf 1925351) (lf 108856349179946) (lf 1925351) (lf 1925351)) (lf 3309935)) (node (node (lf 47832447000599) (lf 5682272789415183171592) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107381) (lf 693636813906198550) (lf 12685107381) (lf 12685107381)) (node (lf 68727597867093) (lf 13556957258) (lf 68727597867093) (lf 68727597867093)) (lf 837759151089598488)) (node (node (lf 12819095703) (lf 9224065668171392303116) (lf 12819095703) (lf 12819095703)) (node (lf 8634058123378647646346) (lf 8781388854094412939290) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 140204511707326) (lf 783720904101576748)) (node (node (lf 11611185293) (lf 8781388847497343172622) (lf 11611185293) (lf 11611185293)) (node (lf 48934106488855) (lf 909817289648783396) (lf 48934106488855) (lf 48934106488855)) (lf 3391789) (lf 1116994973108994106)))) (node (node (node (node (lf 873787397950750852) (lf 1117009266760155220) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1450033) (lf 9529868302) (lf 1450033) (lf 1450033)) (node (lf 1794139) (lf 909817292601770020) (lf 1794139) (lf 1794139)) (lf 3547567)) (node (node (lf 1216014783430770703) (lf 1056788) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3825639449) (lf 111055640772628) (lf 3825639449) (lf 3825639449)) (node (lf 136355549855912) (lf 1098989367538040874) (lf 136355549855912) (lf 136355549855912)) (lf 3219847)) (node (node (lf 10268885128) (lf 738665113598590984) (lf 10268885128) (lf 10268885128)) (node (lf 8523341855) (lf 1125982378402299926) (lf 8523341855) (lf 8523341855)) (node (lf 1684415537923153974) (lf 9003083073541012045894) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 837759151358033948)) (node (node (lf 810742502202319010) (lf 134149814779916) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 13893197967) (lf 909811792090644506) (lf 13893197967) (lf 13893197967)) (lf 3244301) (lf 963877534318641198))) (node (node (node (lf 40134926016521) (lf 1144046257687216240) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879686289) (lf 9002902898769591320590) (lf 11879686289) (lf 11879686289)) (node (lf 138003407855819) (lf 108856349179942) (lf 138003407855819) (lf 138003407855819)) (lf 3457359)) (node (node (lf 82209907429036952849072140) (lf 1056810) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 33539064487979) (lf 7919255572) (lf 33539064487979) (lf 33539064487979)) (node (lf 138554170245292) (lf 909835981346619442) (lf 138554170245292) (lf 138554170245292)) (lf 3539327)) (node (node (lf 6862900449933387776138) (lf 115457848393736) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1548473) (lf 111060741341206) (lf 1548473) (lf 1548473)) (node (lf 140204713140467) (lf 1099009158881902702) (lf 140204713140467) (lf 140204713140467)) (lf 878304192522305566)) (node (node (lf 10920724719606218145800) (lf 5682272792713718054926) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 50033618231379) (lf 9224281848650087874586) (lf 50033618231379) (lf 50033618231379)) (lf 3375385) (lf 1116991674574110772))) (node (node (node (lf 13624254603) (lf 9371657641756916432920) (lf 13624254603) (lf 13624254603)) (node (lf 29140480991253) (lf 738672804676943892) (lf 29140480991253) (lf 29140480991253)) (node (lf 1794255) (lf 945866977925742630) (lf 1794255) (lf 1794255)) (lf 3473761)) (node (node (lf 46730922074117) (lf 78074452492296) (lf 46730922074117) (lf 46730922074117)) (node (lf 137451705688218) (lf 115456640434196) (lf 137451705688218) (lf 137451705688218)) (node (lf 1974385) (lf 130849803452466) (lf 1974385) (lf 1974385)) (lf 963877532305375248)) (node (node (lf 1302559) (lf 639588120819515404) (lf 1302559) (lf 1302559)) (node (lf 44535120453641) (lf 1071939182606008342) (lf 44535120453641) (lf 44535120453641)) (lf 14020102025498824769596) (lf 819747502097350696)) (node (node (lf 1417261) (lf 7453178238191565750286) (lf 1417261) (lf 1417261)) (node (lf 64327672045651) (lf 1125990074983694372) (lf 64327672045651) (lf 64327672045651)) (lf 3227943) (lf 1135007172595253302))) (node (node (node (lf 112710479126669) (lf 7600878300367170224158) (lf 112710479126669) (lf 112710479126669)) (node (lf 30239992635415) (lf 1125984577425457172) (lf 30239992635415) (lf 30239992635415)) (node (lf 1925315) (lf 134148203626538) (lf 1925315) (lf 1925315)) (lf 3441009)) (node (node (lf 1252047979033116695) (lf 675614714251886600) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12685058221) (lf 738672805616582678) (lf 12685058221) (lf 12685058221)) (node (lf 68727329169461) (lf 14093828178) (lf 68727329169461) (lf 68727329169461)) (lf 918823944382414872)) (node (node (lf 270361) (lf 7305649320498383061004) (lf 270361) (lf 270361)) (node (lf 51132458688525) (lf 10335076378) (lf 51132458688525) (lf 51132458688525)) (lf 1056881) (lf 918828892922937388)) (node (node (lf 26941189349415) (lf 9529769998) (lf 26941189349415) (lf 26941189349415)) (node (lf 65426780905495) (lf 90167872733220) (lf 65426780905495) (lf 65426780905495)) (lf 3227955) (lf 963880282359513160)))) (node (node (node (node (lf 2483101701) (lf 981902379597906006) (lf 2483101701) (lf 2483101701)) (node (lf 7583703087) (lf 1071934784022134798) (lf 7583703087) (lf 7583703087)) (node (lf 51133398212635) (lf 945846089620799524) (lf 51133398212635) (lf 51133398212635)) (lf 3293511)) (node (node (lf 113811198713999) (lf 90163309215777) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416639157) (lf 7919157268) (lf 12416639157) (lf 12416639157)) (node (lf 2056427) (lf 115456640434218) (lf 2056427) (lf 2056427)) (lf 3342715)) (node (node (lf 1269787) (lf 891787497707978760) (lf 1269787) (lf 1269787)) (node (lf 17114325179) (lf 909809593067323414) (lf 17114325179) (lf 17114325179)) (node (lf 113643749955258445950812216) (lf 9224471024023693590598) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 963859940924637212)) (node (node (lf 30239724216359) (lf 909804098462236684) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405532684431) (lf 108861986488346) (lf 131405532684431) (lf 131405532684431)) (lf 3326223) (lf 1135014320159031342))) (node (node (node (lf 9740205152083120300036) (lf 1144052856904466556) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16174686353) (lf 9002920913168100835342) (lf 16174686353) (lf 16174686353)) (node (lf 1126020317460381850) (lf 134148203626534) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3293523)) (node (node (lf 97316510998665) (lf 13556596769) (lf 97316510998665) (lf 97316510998665)) (node (lf 67624193450027) (lf 15972810772) (lf 67624193450027) (lf 67624193450027)) (node (lf 62129856700463) (lf 108859570569266) (lf 62129856700463) (lf 62129856700463)) (lf 734173610343907344)) (node (node (lf 8043618171440365453450) (lf 137448081276936) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630403) (lf 10067296278) (lf 1630403) (lf 1630403)) (lf 139105067032763) (lf 954870333990141982)) (node (node (lf 101716168319113) (lf 675618012786769934) (lf 101716168319113) (lf 101716168319113)) (node (lf 185823505596499) (lf 1071941381629263898) (lf 185823505596499) (lf 185823505596499)) (lf 3277083) (lf 900819991971561526))) (node (node (node (lf 1155085) (lf 7379517368183718068248) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593222676) (lf 10066509844) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 2089175) (lf 115456640434214) (lf 2089175) (lf 2089175)) (lf 3424613)) (node (node (lf 46732801122309) (lf 9002650693891923230728) (lf 46732801122309) (lf 46732801122309)) (node (lf 4094124061) (lf 1126034055449444372) (lf 4094124061) (lf 4094124061)) (node (lf 1974511) (lf 115462009143366) (lf 1974511) (lf 1974511)) (lf 1144003925214478352)) (node (node (lf 10551816850933027127310) (lf 675616912738271244) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 13490503816) (lf 1125982378402955286) (lf 13490503816) (lf 13490503816)) (lf 69827243729007) (lf 927833893154439208)) (node (node (lf 24741897609229) (lf 693632415859687438) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308438262711230484) (lf 909817289648717860) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 3424553) (lf 918836589504331834))) (node (node (node (lf 6346382602072256233604) (lf 7822230230848925761582) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 93696104730989123407757334) (lf 11006148628) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1089999768120737954) (lf 14093533226) (lf 1089999768120737954) (lf 1089999768120737954)) (lf 3539313)) (node (node (lf 118209782161559) (lf 8781325793804024987656) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091053) (lf 7748371183765775745046) (lf 16980091053) (lf 16980091053)) (node (lf 139104933028021) (lf 137454926381166) (lf 139104933028021) (lf 139104933028021)) (lf 963877532842246168)) (node (node (lf 29140078370853) (lf 9395585036) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758972044) (lf 1071941381091803162) (lf 13758972044) (lf 13758972044)) (lf 3227907) (lf 981879287706239020)) (node (node (lf 61026049810471) (lf 1071934784022036494) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430134423) (lf 115459727441956) (lf 14430134423) (lf 14430134423)) (lf 3391797) (lf 1144024267454660680))))) (node (node (node (node (node (lf 1335429) (lf 1080977171206242382) (lf 1335429) (lf 1335429)) (node (lf 61026049777679) (lf 9529802766) (lf 61026049777679) (lf 61026049777679)) (node (lf 5973401673) (lf 7748524313849688014884) (lf 5973401673) (lf 5973401673)) (lf 3350935)) (node (node (lf 25840603766799) (lf 9127075848) (lf 25840603766799) (lf 25840603766799)) (node (lf 12752183446) (lf 1098968476816801812) (lf 12752183446) (lf 12752183446)) (node (lf 16040911047) (lf 945864778902454314) (lf 16040911047) (lf 16040911047)) (lf 3342711)) (node (node (lf 963870386419851410) (lf 738665108229881864) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228341791) (lf 10066640918) (lf 4228341791) (lf 4228341791)) (node (lf 1117027414004367540) (lf 8781560015069509140550) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 1135014318682636312)) (node (node (lf 2751766533) (lf 945832893065084940) (lf 2751766533) (lf 2751766533)) (node (lf 61028197556239) (lf 891797393312661530) (lf 61028197556239) (lf 61028197556239)) (lf 3350935) (lf 837765199141748782))) (node (node (node (lf 11074084997) (lf 1135024766928781398) (lf 11074084997) (lf 11074084997)) (node (lf 7583703081) (lf 115458251046926) (lf 7583703081) (lf 7583703081)) (node (lf 12765696388745191309338) (lf 9224471005331995918372) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3244363)) (node (node (lf 927837191354310794) (lf 1098968477689872420) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12416622745) (lf 7919190036) (lf 12416622745) (lf 12416622745)) (node (lf 16980517069) (lf 13288128562) (lf 16980517069) (lf 16980517069)) (lf 3539325)) (node (node (lf 1270064576834273307) (lf 9127215112) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 17114325167) (lf 891795194289471510) (lf 17114325167) (lf 17114325167)) (node (lf 69827377979483) (lf 1071967769908330570) (lf 69827377979483) (lf 69827377979483)) (lf 756694358199435294)) (node (node (lf 1384489) (lf 78068681179150) (lf 1384489) (lf 1384489)) (node (lf 7583965263) (lf 10335731738) (lf 7583965263) (lf 7583965263)) (lf 3178773) (lf 927840490224205876))) (node (node (node (lf 110512261243017) (lf 5829873772398985314328) (lf 110512261243017) (lf 110512261243017)) (node (lf 168229171789875) (lf 945833994992893966) (lf 168229171789875) (lf 168229171789875)) (node (lf 6241820749) (lf 15972810790) (lf 6241820749) (lf 6241820749)) (lf 3424599)) (node (node (lf 10403111059) (lf 630578715964833800) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124558541550665754) (lf 1098987168514752532) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140203907735727) (lf 111058593857586) (lf 140203907735727) (lf 140203907735727)) (lf 810737552788455440)) (node (node (lf 85837127663781805736280076) (lf 945830696458010632) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 179225630408775) (lf 7748542320551616135190) (lf 179225630408775) (lf 179225630408775)) (lf 9298289549712696230074) (lf 1080953531370700830)) (node (node (lf 828759099802157192) (lf 675618017350172686) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 8043744303020015894674) (lf 11006165028) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3359007) (lf 954863187500105782))) (node (node (node (lf 42334217674757) (lf 6715326497336932417564) (lf 42334217674757) (lf 42334217674757)) (node (lf 134153036562613) (lf 1098960780235292692) (lf 134153036562613) (lf 134153036562613)) (node (lf 1144034166482518174) (lf 134148338384934) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 3244399)) (node (node (lf 1237015) (lf 9126969352) (lf 1237015) (lf 1237015)) (node (lf 4094009373) (lf 84672461881366) (lf 4094009373) (lf 4094009373)) (node (lf 16846315731) (lf 115462277578826) (lf 16846315731) (lf 16846315731)) (lf 783715955561054232)) (node (node (lf 10671579279) (lf 693631311247785996) (lf 10671579279) (lf 10671579279)) (node (lf 181425459019851) (lf 7305649328194964455450) (lf 181425459019851) (lf 181425459019851)) (lf 17114816751) (lf 1116985077504344104)) (node (node (lf 11879686285) (lf 90169483231246) (lf 11879686285) (lf 11879686285)) (node (lf 1999061) (lf 1125990074983727140) (lf 1999061) (lf 1999061)) (lf 3260715) (lf 981886984287633466)))) (node (node (node (node (lf 1597579) (lf 963886879429279828) (lf 1597579) (lf 1597579)) (node (lf 130854635831471) (lf 1098956382188945422) (lf 130854635831471) (lf 130854635831471)) (node (lf 8120901717) (lf 7748542328248197529636) (lf 8120901717) (lf 8120901717)) (lf 3473729)) (node (node (lf 1215997190170869775) (lf 738668412871671822) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 3825655833) (lf 3355754516) (lf 3825655833) (lf 3825655833)) (node (lf 16712081577) (lf 1126008766681628714) (lf 16712081577) (lf 16712081577)) (lf 3473785)) (node (node (lf 84628054252200188107210772) (lf 7305649318299359805448) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8523341879) (lf 1071939182068547606) (lf 8523341879) (lf 8523341879)) (node (lf 66528440148023) (lf 9002956972751445442630) (lf 66528440148023) (lf 66528440148023)) (lf 783715955829489692)) (node (node (lf 3557072901) (lf 111060070252556) (lf 3557072901) (lf 3557072901)) (node (lf 131405532717255) (lf 1125984577425588250) (lf 131405532717255) (lf 131405532717255)) (lf 3547567) (lf 927848737299611694))) (node (node (node (lf 40133315338245) (lf 1135026963804553306) (lf 40133315338245) (lf 40133315338245)) (node (lf 11879702673) (lf 137448483930126) (lf 11879702673) (lf 11879702673)) (node (lf 16846119115) (lf 111055640805414) (lf 16846119115) (lf 16846119115)) (lf 3391821)) (node (node (lf 44531361898505) (lf 1056806) (lf 44531361898505) (lf 44531361898505)) (node (lf 16711622809) (lf 115454224252948) (lf 16711622809) (lf 16711622809)) (node (lf 138554573144268) (lf 16375513138) (lf 138554573144268) (lf 138554573144268)) (lf 3441023)) (node (node (lf 120407060603027) (lf 74774709944328) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564861) (lf 1098960780235522070) (lf 1564861) (lf 1564861)) (node (lf 1702429936701104186) (lf 1071972167954841682) (lf 1702429936701104186) (lf 1702429936701104186)) (lf 810737553727979550)) (node (node (lf 26940786663433) (lf 1071934784021889038) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436416017) (lf 891797396534116378) (lf 5436416017) (lf 5436416017)) (lf 3277079) (lf 963877534721294388))) (node (node (node (lf 900812294652502148) (lf 7379409281792660979736) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 31339638579221) (lf 9224443971639603740686) (lf 31339638579221) (lf 31339638579221)) (node (lf 6241755165) (lf 945864778902454310) (lf 6241755165) (lf 6241755165)) (lf 3375457)) (node (node (lf 29139004497941) (lf 639585916427550728) (lf 29139004497941) (lf 29139004497941)) (node (lf 104466222637210) (lf 111058593857556) (lf 104466222637210) (lf 104466222637210)) (node (lf 9372026984762366017710) (lf 115456640434226) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 918823943845543952)) (node (node (lf 12617752730) (lf 78074720927756) (lf 12617752730) (lf 12617752730)) (node (lf 1035945575462789314) (lf 8781596017478249103382) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 14020102025499227619388) (lf 783718705078321192)) (node (node (lf 163830319906859) (lf 693632410759413774) (lf 163830319906859) (lf 163830319906859)) (node (lf 1744981) (lf 1071946878649942052) (lf 1744981) (lf 1744981)) (lf 3490079) (lf 981891933365026870))) (node (node (node (lf 95117487743115) (lf 6715425577628246376478) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339772796967) (lf 84664945688596) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990887) (lf 111055640870954) (lf 1990887) (lf 1990887)) (lf 3342703)) (node (node (lf 47832447049751) (lf 6051207670890045292552) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107373) (lf 9224065673668950442006) (lf 12685107373) (lf 12685107373)) (node (lf 68727597867061) (lf 137452510462026) (lf 68727597867061) (lf 68727597867061)) (lf 878304192119652376)) (node (node (lf 855771350710796430) (lf 738667307253137420) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8634058124478159274122) (lf 738675009203240986) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1056895) (lf 810742501865848876)) (node (node (lf 12684992653) (lf 9002749776382260445198) (lf 12684992653) (lf 12684992653)) (node (lf 65426781003847) (lf 945846087204618276) (lf 65426781003847) (lf 65426781003847)) (lf 3506477) (lf 1135009371618508858)))) (node (node (node (node (lf 1089541) (lf 1135023665269669972) (lf 1089541) (lf 1089541)) (node (lf 3288719405) (lf 891790796242960398) (lf 3288719405) (lf 3288719405)) (node (lf 51133398278219) (lf 9224281854147646013476) (lf 51133398278219) (lf 51133398278219)) (lf 3211591)) (node (node (lf 113809185431691) (lf 82471291199510) (lf 113809185431691) (lf 113809185431691)) (node (lf 8120639541) (lf 115454224154644) (lf 8120639541) (lf 8120639541)) (node (lf 131956832010408) (lf 111058593857578) (lf 131956832010408) (lf 131956832010408)) (lf 3244411)) (node (node (lf 12349284502) (lf 74769609572360) (lf 12349284502) (lf 12349284502)) (node (lf 12819325111) (lf 82466727870486) (lf 12819325111) (lf 12819325111)) (node (lf 1684412239320891446) (lf 1071965570885075014) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 900827138327379996)) (node (node (lf 774711505958748292) (lf 9396207628) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 131405532717199) (lf 945840589646479386) (lf 131405532717199) (lf 131405532717199)) (lf 3211535) (lf 981880387217866798))) (node (node (node (lf 40134926082057) (lf 1135043456478969976) (lf 40134926082057) (lf 40134926082057)) (node (lf 16174686381) (lf 891790799464349710) (lf 16174686381) (lf 16174686381)) (node (lf 120410684874907) (lf 111055640870950) (lf 120410684874907) (lf 120410684874907)) (lf 3195219)) (node (node (lf 82209907429036952849072136) (lf 409633) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 33539064487963) (lf 13288128532) (lf 33539064487963) (lf 33539064487963)) (node (lf 1957999) (lf 945864778902454322) (lf 1957999) (lf 1957999)) (lf 734170311808974864)) (node (node (lf 8043492070650799079562) (lf 130851011411976) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1548465) (lf 115458787917846) (lf 1548465) (lf 1548465)) (node (lf 140204713140443) (lf 1126030756914577518) (lf 140204713140443) (lf 140204713140443)) (lf 900809546275553310)) (node (node (lf 10920724719606218129416) (lf 6051207674188580175886) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1522266157846528083) (lf 8781596019677272358938) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3424537) (lf 1135006073083625524))) (node (node (node (lf 10403045515) (lf 7600842268271616311320) (lf 10403045515) (lf 10403045515)) (node (lf 64324987412517) (lf 82465922400276) (lf 64324987412517) (lf 64324987412517)) (node (lf 2089179) (lf 1071967769371164710) (lf 2089179) (lf 2089179)) (lf 3514795)) (node (node (lf 46732801155093) (lf 7305550239107557474312) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548349) (lf 1099009158747635732) (lf 1548349) (lf 1548349)) (node (lf 1657395039200722992) (lf 134148338384946) (lf 1657395039200722992) (lf 1657395039200722992)) (lf 981874338628845584)) (node (node (lf 17044242358287) (lf 9395404812) (lf 17044242358287) (lf 17044242358287)) (node (lf 48933166964745) (lf 9224443976037650251798) (lf 48933166964745) (lf 48933166964745)) (lf 16980599029) (lf 837761900606865448)) (node (node (lf 26941055131685) (lf 7748326143371455447054) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132995624981) (lf 90163309264932) (lf 51132995624981) (lf 51132995624981)) (lf 3260711) (lf 1135014320695902262))) (node (node (node (lf 112711552868493) (lf 9297978755151535980574) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424633258023) (lf 90162503909396) (lf 65424633258023) (lf 65424633258023)) (node (lf 1925283) (lf 7919255594) (lf 1925283) (lf 1925283)) (lf 3457393)) (node (node (lf 118207768879251) (lf 82472499068936) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685058205) (lf 90170020102166) (lf 12685058205) (lf 12685058205)) (node (lf 7852433461) (lf 137453047332946) (lf 7852433461) (lf 7852433461)) (lf 927831143637172248)) (node (node (lf 270353) (lf 9395552268) (lf 270353) (lf 270353)) (node (lf 1495245659191222346) (lf 891797393312628762) (lf 1495245659191222346) (lf 1495245659191222346)) (lf 3162371) (lf 927836092177694764)) (node (node (lf 26941189349391) (lf 891790796242862094) (lf 26941189349391) (lf 26941189349391)) (node (lf 12618104419557713788950) (lf 1125990074983792676) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3277107) (lf 1080973872671359048)))) (node (node (node (node (lf 1409392645) (lf 1080981569252753494) (lf 1409392645) (lf 1409392645)) (node (lf 3288703017) (lf 1098956382189010958) (lf 3288703017) (lf 3288703017)) (node (lf 67626072694859) (lf 9224317882944665042980) (lf 67626072694859) (lf 67626072694859)) (lf 3342663)) (node (node (lf 113811198828687) (lf 90168610930724) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639145) (lf 344084) (lf 12416639145) (lf 12416639145)) (node (lf 1925323) (lf 1126015363751493674) (lf 1925323) (lf 1925323)) (lf 3375485)) (node (node (lf 32437673631771) (lf 1098953083654029320) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819292335) (lf 1071939182068580374) (lf 12819292335) (lf 12819292335)) (node (lf 13872528070710125068344) (lf 1126008766682021958) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 981874339434151964)) (node (node (lf 1324087980348211239) (lf 1098955282812141580) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 16040714383) (lf 111061009776666) (lf 16040714383) (lf 16040714383)) (lf 3375377) (lf 1144009973803499566))) (node (node (node (lf 9740205152083657170948) (lf 5829855753602429288464) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 8855234388183685070992) (lf 909805197973864462) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6241869909) (lf 7919255590) (lf 6241869909) (lf 6241869909)) (lf 3342675)) (node (node (lf 79724123619464) (lf 15972810785) (lf 79724123619464) (lf 79724123619464)) (node (lf 32439015923739) (lf 16375513108) (lf 32439015923739) (lf 32439015923739)) (node (lf 69826438094895) (lf 1126008766681628722) (lf 69826438094895) (lf 69826438094895)) (lf 756694357259911184)) (node (node (lf 8043618172539877081226) (lf 7453376393276635529224) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1663171) (lf 137449020801046) (lf 1663171) (lf 1663171)) (lf 140204578857179) (lf 963859941058854942)) (node (node (lf 12416524453) (lf 82472901722126) (lf 12416524453) (lf 12416524453)) (node (lf 120410953392339) (lf 9224443978236673507354) (lf 120410953392339) (lf 120410953392339)) (lf 3293467) (lf 900827140072210486))) (node (node (node (lf 24740152582149) (lf 7600878297068635340824) (lf 24740152582149) (lf 24740152582149)) (node (lf 134702591025317) (lf 891795194289242132) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761439) (lf 1126015363751493670) (lf 1761439) (lf 1761439)) (lf 3457381)) (node (node (lf 10182836931263069331460) (lf 9224011622776840503304) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 8389107771) (lf 6051225692985136201750) (lf 8389107771) (lf 8389107771)) (node (lf 16175194289) (lf 130855172161606) (lf 16175194289) (lf 16175194289)) (lf 734172511369134104)) (node (node (lf 10551816850933027094542) (lf 82472767504396) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 1663051) (lf 738675003834531866) (lf 1663051) (lf 1663051)) (lf 115457138711704186634747966) (lf 954870334661230632)) (node (node (lf 33538124898317) (lf 9224065669270903930894) (lf 33538124898317) (lf 33538124898317)) (node (lf 16376307922) (lf 945846087204552740) (lf 16376307922) (lf 16376307922)) (lf 3457321) (lf 927843788759089210))) (node (node (node (lf 7526974222789667537028) (lf 7896134300734210031662) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 104465954168982) (lf 891802890870751252) (lf 104465954168982) (lf 104465954168982)) (node (lf 958501) (lf 15972810794) (lf 958501) (lf 958501)) (lf 3211639)) (node (node (lf 819742003801809042) (lf 9002686722688942260232) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16980091037) (lf 8781388851895389683734) (lf 16980091037) (lf 16980091037)) (node (lf 136905641074869) (lf 16375529588) (lf 136905641074869) (lf 136905641074869)) (lf 981874339165716504)) (node (node (lf 24741763391493) (lf 76973733134348) (lf 24741763391493) (lf 24741763391493)) (node (lf 1695823) (lf 84670314496026) (lf 1695823) (lf 1695823)) (lf 3260675) (lf 1080958479508570156)) (node (node (lf 34637770743823) (lf 1098956382188912654) (lf 34637770743823) (lf 34637770743823)) (node (lf 118211661586583) (lf 130852890460196) (lf 118211661586583) (lf 118211661586583)) (lf 3359031) (lf 954876381639639118))))))
set_option maxRecDepth 524288 in
private def p28735 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x183c19640018aee00022c2c585000115e62bc800082b705c40ad415d82e205720acc17102b102de0bb80b682bf05c40af4369867e0da26dac1771b6919662ba8e1886d70cfc1b543c986820f221e3c341078d0f161a083c4869f0cf41a7434d867a0d321e5c34107950f361a083cc86df0cfc1b7436d867e0db20cbc179032d06560bc8194833705e40cd415185f605422eec68d0bb9184e12485f703a11826196846b0cb2184a300c32d058e18043044e898c120cb230ac32d0c2a184a743c2491b9b074c2fbcdcd0bed3a160b080a29d07121c1ce86409d03014405c80809cff031c0b08e149cfb02e40504e4780ae391a73dc3671b8a0ef2109c3ef083e3642108c2110666084a73cc4e508f9370e273847c8c5714cc6e1862a8aff15fc0004e778156024a73acd4b0be539ce0aa80949ce3108c1dd459d8c0e1672737cdbf0349166e326859a9cdb0fd41a54e6b88460ef22bec57d000139a61a585170c361a0e33586828d3319ac34c4e678696352c2f14e5b9cb61862333c6810ccd399620f8e639ac60d9a730c4211b25397e21283669cbb157472dc6810cce131272cc37f1c95395e0d28e558b021762729c00103a617942be4e5187e2392a6d9c5331b660ef2727c0c702c2041a726c3f51c9517ae2f585330c0e1a72725c34b0c2f000430b86950af104ee34a813a9c9315742624e4782c2029a332c6950cc939166cf81a49c8709b40d24d5b9ab607426b0c1570b3302540008d610b31385e2ba8e169c8308d40604e3f9a86073271ec23d018513662ba84d88aa70bac2a9446988d203ac71b815b1c77171c2da4e398936134a71ac3ab06f1381e0b883a3011a168e23585a302bd182e1728571042e381c3058e349c6f102c075810e9c6b15c422484f50aa938ce12b825b15550da602a83689c57032c7154e318cf6169632b85a49b6b08a41d880b48b8b195c2e24351867a12141a8460b8d42182a6a4c33d090a11f22e8c33d019213946a4458f8b1e1742321cdb509b5162e16281d087bb1a942c5864307b938be14b81730826033c08745df8cf2177a716c0c71c57014c00a460d865a044430685b78d1a16da355c49b099917fe24184948b4316dc34685a08b871aac2ff414782e604842e181469c53016400a45a38b8e193a2c6c58d0b4519c633885c78d56171a713c483099d389628c85f30cff1a5433f4e23877235ec1224e218bae359c1224e1f88e6124a339c06f002906660bc81988bdb19cc2f646778b1a19da311c6790c45387601480148bc3163c2f04e1b80b6005270cc2290762136a350c6a30d4116e62c785b89c2f089c26d4e1580ae04fa709c2d1027d38461de863b800218ec335857e9b3b121c320469382c204da2c8c6930b21176e2ed8d9d0691383e13a857a9c1b0ffc3204e0b8196015c00a4e09883e0eea703c30b05160cb2320c33d06a117f6235864107b9162623585650d52193a097c2f7025e053a12ec5890bfa0972702c2f11c070c5c19d4e01867237fe198820c9097022c044884a9bfb138c23e413b8c2e0d2209cc13b001604e242bc851010e215a6fdc60b065937e600d8a709bef17ac6ce83469beb07ec0d04deb9bd60cb26f9c179038d37c613a8a9c9bdf014c03e4d778582092232cc58f0cb121e62b7857310f116b66bb85ac8d17162c34545c388d6170c351865082a301ec0a846418ca21a8c3204c0d981a0fc460e45ef85d211340f083790bde18ce32b86329bdb0a2c288832d0aca37ae30486a98d561aa26f4c6950b59379e60f8421182d379609486390b771a042dd4de3858631aa6f0c49d0969377e24e84b29bbb08cc17a819103e1376e17a82649bb30bd4119833a9baf127423e4dd5870a0d1a6e9c01b1521374618b82ce9b9f006c55c4d8d9b1a16b26e6c66b0bcd372e1b883629b930e1466e45d39b1a174a6e3c3651b8b189c31c4dc38c9a1a6a6e0c48708f936e61758db89b7f02542ea8dbd8d0216626ddc01b153d180635586008acb15bc2b24db98ae2114419681490c161a8c2e14db78aea13646dac32d0cee19e430746738d4619ca6d9c6390d2f1a0434b4d5b9ab60d926a8c1fb1aa2073a6d8c32d0c1616242f681e09b5f175c2d7c66b0b5d36b62118d928c3b193430e4dab83f6074a6d4c01f1b1200046b085ba9b4f187c0e985878b0e17aa2c1c5e90b0300042c185809b4b0d9c6d1cd5b03a536862c385da9b3f176c1a58d9d8b0e187a2cbc6950b2d15ee2bd81a49b3709dc6b88d8a9b3318941b34d979b1e0d2a6cac48308f9364e1f78d9186960ef46c7c6171b1b1a5431b46278d02189a6c5c2770491169e34985a69b13050c0934d8784ee0fbc6be4d85848e35ec1dd463d8c9a18f26c1c66b0c7536060d381a29aff07f40e74d7d877a09246bdc63d0c9a17e26bcc207034935de34a85f29aeb050c00f80e49ae7068c2bdc5d30af617cc1244d71834a35042f94d6f848a17cc2bd85d3034535b61b884ae9ad7095c1234d6984b2091a6b3c66b0bed35961b28d638002189c6b0c6810af9357e05c8051014935766ac83669ab717a46acc64d0c55355e1c18d5586ce354e1a58d4b0c4935462f1857b0ba606826a7c02508ee11d46a6c0510029352e34a86168bcb1a042f24d4987fe0f326a3c1fd1a7a35160d28d438bc6350634a85d29a7f0e0c1a54d3d83fa074a69dc1fd0349) (q (ReplayFast.packedGroup 6 0x16a46b380e50246091a7eec3871cc51a4e00280030d253f6e22d8ece9fb3128c1b74fd7804a35327eac45506d935f61f98d7c9fa70fc413a8e189fa30fc413a8d7c8b830d4c0d38498828b05140ad85c70b813f3e18a815c9f9b0bac2a84fcb8b2615e27e4c02903da066a7e3c05702c2031c0a981349f8b0d6c1a64fc3870a392a7e0c229076213622d0c29b082604442d080b683d7021c188815e83d30a6c28e41e583d6079419d41e383c607a419d4fbf80b20e441b54fbd8aae15127ddc3cf01c93ee6251839706d53ede1f883b89f633ec47dacfb5070e0e2465a4fb599860e1465c4fb389de2cba7d8ca1d142e0e0c50c4faf890e13420dec027037a065a7d6c19705ea06627d5c41f07793ea62ad8548807f042c01f4e7b883e39ea7d3c45508b60f327d2c4351d9d3e8e1c383669f430df42594f9f85e204c40a74f9d88c611942694f9b84660bbc19d4f99884a14ca7cbc4b105f215627cac0f5069616cc30f4f93821209b40814f4f84ea3d3a7c8c4cd013a133a7c7c4a1090637f20d9c5e10c2a09cc0d94f8d819e102c0874f8b855e046a7c4c47309293e1e26e848305aa3e1619384cc85ab120c26e84d085a71374259426b85a60cbc16a426984d60cd41344f838a2213127c0c41506fe0dba7bfc63d0775073675081cc9efb3bd41244f7b87220dba7bcc3150ac5219e76685af01e1212643380eb10913dde35485629eeb032c21c81369ee702e40254f7183e63a1a7b7c2c503a53db613a82449d0b015c7424f6b85823a1a7b4c3ff07993a060128e809ecf10841dd4f658aba36ca7b1c05b086e0db22cdc59b01293d8613b8e449ebf3d7c2584da39b460d8a7afc1d506e23b1a7aec5fb1ad53c3e0d38f0e9eb7126c23e4ec79d8e0d8a7acc15701293d5e1c88f468bd717ac0e94f55840e06827a9c79f09721e62020c04101893d4635086108cb319647188db49abb35742f44f4f9caa068a7a6c0190b093d2e00c85809e93127406e4f47893e01541bd836a9e8b0b043094f43808e0aac08d4f4189ce10e406583ca8c2f185c1a34f3f86a6125a79ec31f1e770a841404f39814e028c11780c49e6f146c28b4f3587060d8a799c1fd1d7d3cc673a82449e5f065c0cc81d504963ba275fc2bf1d7d37ee3508dfa9e5b160c0e8406d828601b42ca857c9e5707ec2bd4f2981922cb2793c31b059d3c962508d949e47139c1a08f1e9e4310e40658ece9e3f05e423e4f1d84f2092278dc27b13793a860ea8ea09c570d047154e0b8682382a78cc48706993c5e13b82449e2b160c0e74f1384b23a62788c2a7022d3c3e12581989e1b1a0c2eb4f0b82aa03d2784c3f304f603d2783c3ef069137ae6f585629d3b0fcc12fc27b1d3906fe0df825f03313bf61f98efc9e0b17a42fc8dec9e0700a46a64f0183820d6c24b4ec79d8e18b277fc3e91d393bf613c8e9c9df70afc7434ef987fe3bde2158ece9deb359c2bf4ef3921a006c53e4ef18a8e3bbe22b85449ddb00940274eeb8546148a774c1d10bef17dc12342878f920a16143833105093b9e15f8d8a9dcb10743044ee383e60692770c12501293b7e21583fb1d9d3b7613b88f49db710541f48ece9db3125c2498ed7855a148a311c3590c4611aa76ac01108f93b4e0118a909da331140fd8a269d9f139c1e64ecd803615fa6e2cdc507753b2e1ec83b88b37166c2f44ec98c760ee2763c587039d3b1610181ce9d8700742c04ec184f6069275fc2771d0d3af62e7832c9d770dfc0aa80a69d73105473f46638d06198a75bc5cf0c093ad613b81a49d6707ec0d24eb19a8a073a757c2b31cfd3ab615981349d57007448d4ea984ae0912753c28105420402752c41506c93a8e0fd81ce9d43069c0cb4d53870a354c1b14e9f8692363e6c783b89d3b042c00d8e9b81e616bc2bf4e998b0217e41224e978b0a18b41b14e9580361612748c2cb1d213a4e12280d707713a46166833a9d1f006c2c04e8d87de0fcc57c4e8b86ce0fa471bc37f0c8138d6210834d069e0dfc1f483671b8a1a026e3c4211b8e1a0270cc3d904b2388a703c1f3039d37b615f8dd9848e07446dcc24b03aa066a42bc4a1067a121c06e484b8622381a346c33d02f21a322d6c057018e005209dc13b0af103760bc8dfc81ab037406a82450b5a03ca351c33d1c591a5621082bf06ce09242fd862c8d1b00a471645138ab6144a340c421077919e61c2834a8cd7011406146638a320ef42ad84150a9119861878dec828f11140a3465f9096215a32ec1731b71195e0ba8e368c9b111c71a45538ae2154a324c2a51bb1147e2b9851e828b05cc0a2414982e605222b0c56f0ac1158e2b785628abf15bc2af40b382ee02ca28ec5730a39153e2b8854e816b05dc05a44d78aea135a26dc57509b5043e0ba810e822305d408845518ae215422aac5710aa915362b8854c8c0f195c32445cf8cae173a2c2c6070b0917ee30385fa8b67181c2d945bf8c9a16fa2d8c64d0b6116ae32685aa8cab19e432a46358cf218d2318c6790c6117c633c85f08ca31a3432846478d1a191a329c6a30ca5192e351864a8c5f1a8c31746038d46180a2dec66b0b7916a633585a88b2b1a042ca45938d2a164a240c6630901196e33084808cab197c24046538cb61202328c65d090111ae32a846a8c9f194c23546118ca211aa307c64f08d50cb6308832c8aef) (ReplayFast.packedGroup 6 0x342e2118d0aa2bf17647aa515d8aae12ba8adc0e7019945662108366a2af1614867412f9ff60dec0f6812f1f91455611c80c28bd715742f5515383e63dba830d0610a6538de71b8e48a28b155c8a251519dea362a8a7cef51dcd3cfe0d38f3ea29b3f24807914b8496069c6b75149853e0a028a3c2bf226945161f08508a287004c0089108a2831354261513f8026004489ec49d1bf944ee72a8d78a273155c28450f984ee35e26c0cd810331037625280dca18707cc16a4ffd883e3ff486183bca097042c07940f7a1f240c40e080f7209544562c085d90bf2445287dc2c121f544de13a81fd1cad37162108dc5207144d613a8f7ca2670aac08c51318406074a897c5851c2218b4745512d84ea42ea895c3e91c2144a61608f7ca1770b0485d512784963f22892c41f05823692891c4211cc5438e16090e2a24307f488fc2c11ca531662108c58a23b02e4480511b8bf63c5a876c27921d9370e2508dc2a1c309d413c8c5c95a34384568511995aa0324534511782ae444e889857ea207440c320511583463c3c78b51138b5e03d2888c6831ff9443e1018f6ea21b17940ea9068a217080c7294ded8afe16046f65109894237f2883c565220b057c2c7c58f0d6943fe0fe85810bb217a487f5103872240aa878c63921e218fa880c1fd21ff073c75081a0a1f307041ad90f9209543f62128364a1f73a3c2f485f91bb143e680f8498a1ef0e747e250f585822e02879c27b034537b66b385e91bd9432625290c89fcf128c7f350f18bca43be2fd8deca1db2bb413a8b7ea1d70afc1618be6a1d312946e14d47857e09d46a350e784ea395a872c2591815438e2c18daaa1c3032453250df84b2437613a8e98a1b70964122500b851a402a86cc1fb1ac1435e0ab82bf0b35435619a8116a1a739547aa50d188763fea840d0810491381e0ea8e06a19f108431f862d1d161a02866c14101c9432e21d836ca0e3160483850c9885e4302863c2031e2943161bf8094a18718f43424d3d857e34f2860c38d06dd42fe13a8d78a17b0b0c64750bb83fa15ea85cc2791ff942de59280c9195542d61ec83baa1672ca40648cc0a1630e1473150af964a031c5c850ad955e032452d50ab804242a601189569aab0e146aa50a797fa032457b4e8186e23a02852c0d9024d428e57b80c716c9428606580c7166d427e52e80c91575427658c80c918f9426e5d080c915cd42660f98ebaa12f0fc43405095952e032c53750938582074a848c0cb15053cd63168f34a11f25cc846c021003e29f26bac25b1ae941ce2c082bf20e5422e00f8a9ea11308e406050879332007c56145b98b721a9a048c597012142160118abaa1072d940118a70a10304a42df85f890e30964438505b8016416c1b7507f97d241f60118aa8a0f72afc0118c00a0f30e241038d60a0ef0e2410181570b3541d621d836ea0e717a40e850718bd23a8a837c12301c941b66428ba9057e32ca6bdcd7b077941ae05c807ca0d30afc0e850678c3e18fc7c0506595fe031c5b64f299e52332a712c2791c49418e12c80e2a0c317ec34e4fdf8b0a3f7c31f83baa0431084810505fa036013282ec1170091416e00580b908b2028a82cc22f0675415e00e802311cd41561f8834aa0a707f478a4d9787e2365c7db505187e20d22827c3ef069541360a7807ca09700141ad804ea0930cdc17b82f5208f030c03e504585da0992821cd7b077104be0978082a0830e341fd835091030bc40a74871857e091a437c45b06dd216e19184d290b3220443780eb10b12136426887101d2216a81fc9bd13760afc4da484d81de03b4426503d87ce0f224d3c22f018507be4d389b104aa287a0f3c1ef03ce0cea4d3c25704b6269a81dc421057e361281cc42106c936366c680f29fcf0e3c7f3836e941707f45054f6d84ae3db281bc2571e2d40d622b84cc9f030d2c7c083bca06710d47ed836ea0630d6c1a74d6588423592817c2bf1dea35aa816c2c308463612815c45306dd40a621a8ffaa04f08c4106502587e23b22811c14103aa020a810c63b077506ce14681b29fe305d47f846618ade1982306c1750c19190e0bb86428aef0c0c2bb427d851a09f2805c177201540662419018a01b08748064e2d804a38b27c6c2951f193dce0128f729f9b11447e641e9882607a27b4c0c91ed10b5624d82d49f0f126c7c34f01890a3c022a9c4510aa53f162428fc4a03f0abc08b501d882a0fa41e6501b8556045a80cc4dd0929405e1c482071c894056199833904fd404e1fa8348a02308ac106500f805207b40cb457785b20a2c2bb500d897a13622e1c31f041909f6189840b01da14440ce811104fa170c2da500b85b6088430a460d88260a6c306500988a21552321c2290762190a2efc5770bbe06da803c4211c2139861c18e609aeb35d42d38000a00b09dc3dd4d95893a13746ca8e270a6a12ba801c4dd0999389e24d84dd1c4d40061cb8fd89fff126c6ca4ffd8aba14627fdc49f00aa0dec1b64ff98382065a6c7cd8f06953fde1f78f609d8f07ec7634ff589d6147a7f9ce890b8609f27f8c0e9051e3af40af4fef98023fb61ec8a7c9fd7080c2614fe980420de2454c8bb04ae22a2776c0c11dda030a7f3c4531b393f9617a82629fc70bf411581f09fc312742a4459b8b36074a6f2ce6b084637922a3c49d09c6155c2a34fdf8afe))) (q (q (ReplayFast.packedGroup 6 0x49ae23d80110792114c1e5526988f60044239926787f648c43205265835a00749024f1583ba008478a526382aa2c845988179160211ec008845902ce0f345768b5108420afc09485bf18b1498601980310f4a12443a9525f81b6035c36f4817906e205c27987b6a37f11ec0bc8269054e46fa92ec011000e00343f381210e69496e1198df2a4b300440068167026e029c09a84330632495e17982d0a4ab1fc425f87869a0b004400681791a092dc60bc8b70a4a7096453e4d0596d246e409e4b719a0a2dc2875cfef17f92dc60bc8bf721d62dc2928c425058a1f9a927cc7d07b22a7a926c5e90b7e049a925c1fd19f149260bc82ef03e146e6008800d2371491e115820ea48b170c3cb5243835a007401c5163a2c6327a5c5cb89083e2e2a920c011001a0bb48dc498b92d2262c15f896c92d30b141608968a47f17ec867523d82f247725ddcbbb171548ee0238df280c701840318774a47305e41344ab385a21bba213c3a3084d299e5338a9b04ea2aca91bc229016d48d619b833904cd48ce22e84d29b7f055c6df51d782c20402749c13705e20b42496c4851c1a11547b449138be618dc74948eb870e475c1b348e585fe053a470c8e51216244c12c88e091cb23ac496825b11c923ae12b825511d548c622a83cca2572dac895520986824822339c33d004a05e47fc81c101ee19cc917c35b00992eee5dd82c1172d48b60fd859a8f8b1f0c3e28014a45712948814d9f9b3e0682914c007001211f2913c2ed0675400602c90009e73015c0b38f38a44b0e1430b522382c2393c910c1010542046a90fc5fb20cd3f2e0858fcaa43b0e141b143c589ce0f1290dc1f31ca548661c18e5ea42f107c1b252158d92067436240df82163b342d480dea42701a409352118062023a7fcc0271ff13ee602c8fb89b83126c6e0419f833e15f2907c0231c2148360118e98a0ef0afc83b520b84b246d2904c4e71bad481e1f890669f973f2c01c45db8bb60692902ce550341480e1bf9158a4030e1c8ac51ff804207747964eb39d6636aa7bec2bf1ef947f613b90daa3f7095474c4ebf83f63afa8fcc1ad034147de00d8fcaa3eb0dc46ad51f39d463ace6a18eb2a3e304dc1674f1f89363c7a8f7c49d090a3c7a6aecd5d039d160e2c1858a9d1718f46ac8e8b0779386e02c80a693ef27e44fe838313ed342e0c885089a0b0b141608b62975b0cc4197826297572eb45d58d0b1a092eb670d8d13084a2eb270dc421083e2ec2325c33f1c35109e1b084410c22192c21351ed8bba19d426d51eb89ba120c24b51e980aa0052141c0f905420a0a377c6ed0dde00528f3c027032d416618f9058a3cb08d40f8473d8e7a1cec00a47358e661cd400a51e3845e08328f0c2f1059d39060398e4085070c8414151df82fa2da28eec2f704c5476e1f983b8a3b30c440ae4eef803e15e2701c29d1c0517de15f85f720d1379e0fe81a098bf155c24e8eef0a8d316615f85e90bf241a462bc18b048d19a6724855d0cd1315600c907090b30cb42e7815a909b213442c4c0f93ae28e42128a4896d72dac6078421084633ba607ccf7084a339a5b5cba91742107c5cf4b69981e2dc45b5841f16d1303e6f384250846303a5bdcc6516fa109462b4b7996f2317c5bd842518a92de662c8423083e2de262ccc59170119a629986990cd1475e31291d58cca39228e9cc4518920f6454851d18142118c05251cf85b20a4c74451cd847a03028e5c31f04620cea8e4c10b0036038a8e3c11b01fd4716237846d238721bc1e651bfa37e140a8bac47b22e9470624c823b892608ec6f951bf85f2098a8dec321050146ee230836ea37309ac168831b026d46de1768262a36b3bd412351b388ba15228d8c473054a0aa424c51af8f4a1e9c1a287ac9db311cc76c51ad826a116409e51ab98fe081c61551a983f6080c62d4e7783f6081c639419f9b7a39da0cac19f03aa069c0ca4f0f9e9e3c3c86e51a7890a440a71dce3b02b9469602d8b609fe30c347f846438aea190a874c33f21d103de24280f6807f006c01f509ba142426a819c4a5206540361d3900ca197016c865507580b641d2818c4852061468e01280b90099463619f8059231946861f98e10a33f15d42b784c0a33b081c873519b854e09928ccc2b302aa04fa8cbc415027d46560fd90e6a32710c41b74d4d867a35328a5c19b2296065a707c1fb1c1d464617782cea31f155c2a140e18b52038270ec1791c3946368818473002936761c78d9ca29b09d48a6518b894a37f28c4c4211a5501be0cb806f0099461e0bc8dd6a30b07040138198a20701641c891029c530cfc7145183872219028a0d1411e7d37862ab8de0a30309dc759517f89ba124a097c005001604ba8bec3ef18ed31d623f8c74a2f7155c258514589c645128bcc1090209360678b8d811b153cfe6a58d41068e3cfc0d0453f86de14fc26651778912141289cc4e32271432e25290caa0eb129483a51758aae14128b9c27b1d6545c66638f47131145be28b83530a36126227cc4f9096145b60fe81cca08705cc8214d81849609046c0504382ea038271fc3ef2086362a0e6ce3f0496091c2f985f51a8217940e681a09c7f06640cd81a703aa38fc0d0516b82e205d4078452f8ade15c42975169872e0b528b3c16b014535f613c8d7ca2cb07048075163884232628b0c49b0969) (ReplayFast.packedGroup 6 0x1c8e13a827714d11c6e3aa80370f791c163aa80ed0ec11b7e36f87c901d21cfa37ac01101fe11cc1a686eb0de21bec37b86e1068a03bc59946df81d603b439842dd81ae033c38d41458022001c00686eb0dd21bd437c86fb0dc21bbc36f844724be0c3407782dd023e0512222c7d50f6e1c14417874b0fde1c8c222830d01d20b7408f80cf0289390e04e8e009b4f05e43aa887b23be1f32688cb0916260fbc5864d058dc60674373487b8ee201cc389471f8eda01cc387470b8e1a1c44385871f02fa3412173c2dd05ce0b8c43d4bb988be03fc2014a5385760afc160858f82b6163c2b049478aea089c744469589e60a5c28e459b82f2098a2c9c0110b26118c22d859b0d2a041c59e46958b26294c1cf845508c2118c22d859b128e11ec00883cd06fe320c006826d050a2ee408081fd054234bc1408695062e04fc5de4a538b261154230846308b6166c4a38c8308f6004400684771a22041c0808bb9054207ec1408317027e15245294d118b362cf25dcc47b0022003423b828502023cf41508281062e1e1c09f8549057e0b045e049478022251c5988baf820e2596080885b862e3cea2cdc59308b6118c230845506fe320c073828512ca2ebc5dc885b144232f44a38399056608442cd879301de1e125dcc1fb03fa28dc1cc8a4c975f2594073828508f600442c9845b08aa0f34231846119062ebc13a885b0f9207ec1f88a46975f259423d80110b26116c22a83cd08c611841bf8c831442251c66781fb0566369c82a496588f600442c9845b08aa0f34231846106fe320c1cf8965175e251c6678cd5056641540fe8da6975f25942c9839f01ce0a1423d801108b611541e6846308c2320c13a885b0f9207f41f88d2e92cb164c1cf839b08c6118422a8c83197a345c0fe885a8b2711ec008847302da164c3208e4312ca1164232816b02ce0f341428efb04ea1f243e187cd17722ebc2108d10977309d4641847708e60fc41c18bb91a5e0afc7b884d29df705b44b2816b0b26498a4b2c59302da00340538f3d12ca164c006816d014e3cf414281f3014608bc72180851906004413a87311d0e0c1c15982bf058205742e786b30ac21f6422b8327027e083c2b38bc09c8705b4641800d02f22fd477d8e430566400c0518f1524ca262405c892ea00711ec23b845908ca059c2a492789df7003423b847303e607f40538f9d19a9390e23985930c8232f40bc8bf502da320c00881d30bc635040d081a5034e06b4136892f1c862cc40b581069c87320c0e985e31a9605e45fa847b0022001c0068e43199e0f34216842b08b209ac3f180ef0e69390e8288f1506a6468c4c4459382da003423b847308a6117c22e80a3014e08bc0f9859310b6251c18c9003041d251e23d8011001a11dc2a4813f24f1216e0738285190611ec008800d08ee09d43e687310fb23a1c159852d024a152409f8bc08b2700340b6845f014e07cc051822f08ba114c641847b08ee216c2a4854305660c6417981d30676178c2f485e70b26350431e8d6712ca390c054845f07d200440bc83fd01fe044c08482a7055e251c77d8bf523f224ba4a3cc1d23f2251a77dc47b02f20ee412383cf0a0e3fbc92188e090b7117c2298c830022003468f813f10b649e45ae8bc107fa0afc69984210fcd347e008800d04d60c64749485b88be114c6418011001a04fc928927915da0b041fe87e7083e2ee20b6cc8308f60044006847708e6216c0b6845308be117493981f30422133411885c3041a0c642a4813f1df6347c9288baf08022bb268fcd1f08022d7277dc47b08ee1524008800d027e3bec93ccc8319b249445cd4efb88f611dc2a48c8304ea1f343ec87bb1df614b45e0527382da117442d8c8308ee11cc2699279146e2884526840103fa49ca93cc47308ee05b422e84d310b6320c0fd878d070e345c66a840124e72cf4142900b84ea1e120b6c85b190611ec008847708e6190451b81fb02da1e341c38d1709a6159c22b8d1f079a1e5c20f8d1082db320c42d84730c8228dc0fd8cbd042238040b68285168a09d43e4900b08b21cc407581170dd5402e65e8c8308f6004423b83cd0f9a344420f8e871a3e0acc2b3854890b711ec008885b03e6084425b927902da28b41c2900b10020f3493983f1167949e6108847b0022003423b847307d2114c22f845d099a08c410683190a9204fc52983851aaa1ce440687df0a5a04945e04a539906294c92889dc82db084423b847324f211940b69283a04e1332939cc83199e49cc93c815502c6166c15f8bb8a4e7333c142927316a1402e1c281f31906105422b84591b4a0d9c4068f3d0e720c1c312862d0ade159414285971a82161c35a87c3012606848058ea2a50311fc528485b990611ec008847708e64a040fd81fd144229342698f9d0ace117422b885b14a60f344e382c1148e107c7e8528188f6004423b84730f1a0e141c18a4d09a6159c22e845714a60f343cb841f148d49fe0bc911d17c949f62c78564a4f70b0c8da4d6f84aa35ba553c255154d49e6008847708e6040479e810709a649de150927586460a02939c2750f8549c63e483450f7949be116820ca23b008c553485b8022003423b84730202041c79e82a1014e0a0442d8a4c9e7b00440808f3d020d25965898b2102f22c0400680a7014607cc78a9265223a2592936c47f16b1)) (q (ReplayFast.packedGroup 6 0xabc15182a9055a14841c5865d09b2051406180c505120cd437587a10f861f440a48099028d051676c88d308f60044006847702f211cc144833506720cc41ad81b7096e13442668e0108ba115c2328567010a02e41e6836f0ab20b440f883df06fa04fc0a7870b028a111417386df0ae217742e287a10f9a1f0431a83610f851776113821f0efd17169308ff10e8d06de10786710db605240ce8799044e0e9c2e291ed036d17160ce878302f23dc40be81f10e3e3d1c05c80cf0e463ec20a4c1790f421f443c28227201a19ec33e85c50bc206dc0be877103e201dc02e887b0f820b8c067844f0291136632e838b0a42001c0bc82ad05520a8c157828906720cc439b87a10f861074027848d0fa2089c1d381b50bba19d426c900d096e083c3c247378de219741c585210022001c15682a3055e0cd419c83310e6e013c1ad848d0e7a2ee41f3926a90271e3440384bb10191cf6477847b0022003423b84730e7a083c26684570ace0dbc1e682d107be04fc5bc91d310251cf6477847b002211dc23984d10e7a115c81e88ec8e7b0034053847b0022001c23b836f079a0f7c8e987ff0f221cf404689f691df11ec008847708e6117c2328459099a0f3410788ed87be474c37c88190f2209f440748d3802203fc22f81028e6f00440618919124223c40b580fe8de319741c58521000e00340bc82ad05520a8c15780490de2246420e87a111de2484700916711e11bc61578007055a012432e847b0022003423b847305460cd419886f101461cdc22f846502d6059c22c848d0c820b3c1b783cd0a9223b438087c30f7a1f2477d87cc8e03248413d892e8de30e2c1518e01242a0a8c1c58e010db60abc156800700921974290817905521bc43d0878501162374466825711a51bc60bc88e111dd1b6e3e1819d0f1919c668286ea8cbb0e2c15682a3055e197433886eb0dee1adc01a86f1091a1c0439b8e011a0a1b6a39bc00d08ee11cc19c8331014a028c107846509991b6e23b84731c0213442da84bd011627f2338c65d0ce20e2c290801108ee11cc15182af00621b3436486d1091a1b6c39b845d08be23fc26686dd01fe1af470084b901d216d40ce8b0e8e6f00c4364847b002200340bc84730c82040c36980ed24c6144436e845708ca0f340518d111c0206742da465d867200b4061867107160044003800d08ee11cc15682a3055e0a2419a83310e6e135432e86eb0dee0e9c48f80a70dc2083c0b884b7099a2d242b38ab29693089c18182d91b6d247e232891e8cbb0ce401680c30e6e135447f838b044e0314338852108f60044006847702f20ab41518289066a0cc40ba814708ca059c22c8099059e0dbc1e685490ab22d2432e8b69100a206c3cb8831097a19825b4cb79035a2da232ec05d0fb21e143ea8da70626033c32e414789aa23fc1c582270aea021402e852108f60044006847708e60ab41518289066a0ce419880a7041e12dc266856708ae1564168836f079a04fc5a492610f861f2439887cd1b4e0e9c2058146a4c305d42ba8011000e00347f887390e6a0e9c1818db696930b6417287ee8e6f0ce401680c3001a0ab415182af066a0cc439b86eb0e022d2448f9261014d247e23d8011001a11dc22f816708b20264167836f079a1bfc682854916f11cde19c802d018619c41c58521055a0a8c1578037123e123438d927901da03a43fa845f0e6d49e6239834d08f600440069279014e1e2422f816b08b206743fa83cd1a2149e619c833124c313741074b49801a0ce41988465014e2cb6263820e923f11ec008817908e61f4447f86410206207c07692630a2220d422b83cd1a2206b413b8af48ce300b41c582a905460abc19c86e924c200dc36387a5018619c424687b28ce31e9c37487a1002211dc23983390662135411383a711fe040c3d680ed0ce21e0c268819d097a2c3a338c085041e026425b872f09b20c34338815e91ff003423b847306720cc422e845f099a083c05348ef8d8e1e9c0068783014a067404588ce8e0b09dc60145b58dce00c4362441d9232247c12b890687170ab4477875d0a420e2c15786e302ea0aa43a982a30eaa0044006847702f20a2447f848d0eca15d41d38b2d02061d84382840b24c6044428885b50b6e1dac2e3864f08ae11941b787630e4e18d420e830d02b52cb63b2875d0dc61d54008847702f211cc22e845f0ed6133407f8727097203a45968b0f04ee498a47fc00702f2013c47048ef85520ab43a9852105460abc93c463596922bec12b8b288c1f23bc47a825711fd0e2e15482ad0ea60abc37182a30eaa148423d801102f211cc93c838b0c82040c3b0870524c614443b58457079a344413b841b964e0fbc595438b8a420ab415782a305521d4c93c875d0dc61d54008847708e60ce4198845f08ba114c07f87270ed61d8c074830d07161d642468765099a12e45aa8b2d082309dc587438b8ade1c9c3ae802d02ea00342398353082200cc1d284970d7e38f404280a702be083c2e685c70b9e12dc31a860f0d663de420d838aa4f31b8c3aa801102f21184231845b0ed603fc36f876124e71444931cb311602095c5ac524380661d62490c27904ea24828fcc0350de11ec63e687b104821f9a366c031006e1b32476c90311f623cc92888eca3bf11742a15003823e2b927b8c74f02fa1db277dc3451755) (ReplayFast.packedGroup 6 0x138c2ab850305523f942718557093a3bc424484330956155c03d913905ea138c281848f201e053422482a9046e0cec24684dd002613ac29282b3063a0c6c6f28319220e10542298455020e212426c8eed006a153434f86a50b8e16dc0b987410f2a1f2c36a86fd01d207aa0b9c1730fe61c5c3df86f3080a49820b9c33d067e101c0b988530cbe0c4401b8299022100d63fd883d0f3a1da43eb88270e0e00d413e443389c6155c244833f093a12bc2198d0b201e0df2219c557093a12bc2718503067e122489c82a910ba138c2ab8503093a12bc89c82a90912192421984e10026002417a833303e201dc02488410ad615146f28848886712242ab849d095e138c2818013001244e415484910466377403b84e10096210421988488c9311c432484970466071a324c33d06b90ca6267819188c20b5203dd13909120bd427185570a060aa424e8843095e217c03d83291fc901ee17a8649032201ea194c013001e07948078153063a0ca409a407b8026003c199831d065207c403d813490bf0cfc24e855709c61514166885d83ce0df2421c49d0aae138c11b8e91067615ac2a244e188a647e226cc00f014e028c11784d889131224004849d0aae12c4271850322720aa424784e1032e210422b91b70a89210688385470ad6489a41fc3f304f61f2232fc65f108620fc046884090a7270c4e289b9138210744dd485194ca296452b8a5f083a2982427cc5d02da348a424d01f08b2041a423cb4516960e144e346c18a222acc228417382e603bc0768851109e211c6e8885282e7212443980eb0d82217442f88630ade0e940b9487390ea21cc43b8dd1874a15c40b94489893a155c25884e30a0644e41548dd108ae151417684891e92098a6e8c2a9220e151c18e82ed09c20cea60dc48908f910ce24e855709c6306c21984570a8a0bb46e84c1b855249d48834a69804a3532531d0611e3923b61c38ee11f452216898820323aa178a436c58b058a4932097c055005205e4097801490d73b4c5e340df8036037a434cf551a863b12432cde71a8635fa42ac27703451d461c48f55040e175433384c28e53306c12c8bee8d8321940778854889b297c2268a688d732cec59b83d914b911462889236889b0fbc531444b870a4492224c44d08a21124225886a88a31134434845111091136223844d089e21b201ac035006e1ae2188c7290d82021c3a8426585f20992068c31111d9033e06780d10f511c8e3918a5a8c9b15bc6f54631888e103423586310c9949ce0fe8207137549860688dfe95072a0c5698257155d48de187856495672acc1fb4f7782fa43aa2c4c56f06123ddc8e744fd8ade14442c44265855213f41325215862a15828fcc45d220d47b622a8459014d441e271849d231d43262418444a1870164819500d86b6248a804c34f08b60d32618c693186239fa7f1c2571d313e460d68d6e9ef70fbc1dc4f31a1860692734c3ef1cd20d2c6c784f31e613d461608ee89e4b139c1a08f249df7014c09f4edd9dba239c00c89569dbb007c00d88c89db324d400d8aba9ceb108c2128c909c8708ac7a381f0812302ac04885789c6305541f481069c4b01647bd4e0388aa1902196c21f05c20cb26ffc28f01da043a6fbc3191f35269e02289a69be301548644de585da380a6e4c0552065369e1978337041934267368e751e3934160ab83f11bc9318609f813718630bc40a94bb99d8a0e246fb4b69845a37fc0e34b49853a0a0419782649567191c35749fb866e0ce4132496d96960ffc684496982c604da4b3cdc9144d24be2308640923f00642bf48ff808a0462477c4f30a3d23b604684bf220d238615581c6909b0c340af41b78e4606dc52b47c192ce25a44b6477f895e3f8c259473d835a09dc6b7473784ee3a6238fc2f30675183e7e08e310c1d1c2e009870988c6116c08042ad855a0cea175c2eb201105ce0b984511ea2154a28fc2970a3d1c0667282c118f11bc6183815c8dbb142c2b046cd89f6148a34ac40f0d290d461cd840106a10abe15781188d271a4c2d64675855e148a32ec5110ac118d62ba8309097214a46f5460f876248da2eec0eb022117164fd91a91861148610381fd1425136617683190675111626e86aa883b0e0c0fe8da487bf09ec1fa80f28717389478e42a38a66074c2ad81f31c71051615682a905460abc008847b0a420e2c0a2845508c6118422d88d3079a0f7c22286eb0e36123420e4445888a1b7c37080ef0df511160bc844509b200c4374870924e61bea26cc1790dba1b4c93986c6888b00b40bc83391c86030c1cd8445035a0674580879f0a221e4a222c1791a222bc45828b1104ae1eb220ec02d08e611dc0bc83390dd61f643e487d10dbe00c43648e4301863e443c2839b097634440d68afe87bf1484151814508c211ec239845b002211541e682af11a6118c1c5800708ee0ab4154841d0092013c721848d07be133c22286eb0f9a1f643e487850fa21f1c36f84bb076a2d3a222c17911da067433887830f3e1e4c36f9272883b05e42228149083a2134478444582f21bac3d086df0c1d0b9e36691f90d6d06de13c8df0828f318412b8c3a828b1974290800702f20ab415482a3055e234c26c8145091a013c0a488e10f41051626c82af0546234c378865d0716148415682a9028a051c0a4c7011dba24020a3c3390de2)))) (q (q (q (ReplayFast.packedGroup 6 0xa143ec92150d5a1a843e481e90f8e0acc008847b079211dc2398c8302ae14f462e8a471a8e3a1c69781f30aa70e7c269453d856614941da82490f9a17e429e85bf0faa154c0934647802209b40838b3d04ea312a28ec58118b114062c98b4a881303bc13a87e3057e30aa126c0110262043c126826d020e10243f180ef167910261208b3d01d203bc37d87ad203e46fa1fbc47f1a510936098824d021e05e41fb8f7d081216042ec85e90bf2091412482d9060e14044558a89049e14740e481a48a3b05c4838851d039d14062c085f9048a095412b85008a3b07d475e91d88a0300d456d4409826205e45e9847f006a319a1fbc29702f2300a14bc0231581093693f817917ca2a9c74c4131821e11ec00884770a4a04c41268545052e041c3ec87c9242a1acc35a86a90b9e320c3dd83f703d63c443d082d9062a15bc0b882bf1f9e021408b82890556380430a81f70d490fde5298b20852f11dc23d824d0a9210542a28131079e043c0088525050a039c79e810105420a043668301052e0fdc64182bf02e71fc43c381fd03f605ca1fbc17917a611fc2ab8c66852f05c40bc858f02b620a43cf87f1107217242e585c70ae61024301868b0c8e0fdc1dd863f0bf6091416c82971d120b2428e81f504ae2f4a126c011175e0acc098810f02e205e429282850fb21f242b78315242a1acc35a85cf03d207ac78887a10a023f3c1268f2b154e2f92126c08502f230ac5e98b7f049a09441668615042a07dc10687848a0304c4142810f0f9207ac78887a102f2320c280854f97a6095454e4501821e055c14287d9062a05c42928d471d0e07cc0fa8285049244d42f98d41034600340bc8293030619344f882d705c60b84050877110f647920f4c2850fb2485435985cf062a2c4c590858f02be047404281fb06121e12098c10f02e200440bc826d061a041c32e882901de2c4c13785010262047435787810a9e498c0f487b88a9f2c840bc8b0103ae226429284eb0aae20ec1748dfb0a9d1abe5908b13001a05e4177919106620ccc18c81f10f3e06740fd876b138e39f46f9413190522bb40ad85c90b961a8434586af09d604c427d874b107104c623d84770a4a150c41d81311f9a1c92357c17924da2c02280c47b08ee05e42a287f1048214043dc465d88f611dc0bc8525242a1abc345874716262c84580865d04de294c2a287e308fe2d6427d87ed0e97102428e474782f203a407782750df62f4c78886950f59197690a86b30b9e0c340bc8b1316422c042c7815f023a02140fd81e906121a543c143098632369c16741e982f20bb4167833104c5043e0bc85250e7e1d340f482850e620c3c288865d0d5e16dc08783090e8e1b8436f840b051e37fc0888b13160206b412a87270e5e0a948db47478e9a07a408783090e7e14941428731061e197435a85110ade3c443978747050a1cc41458179112e2c4c58082510c2a2c840fa81d703521cb43958727055637da3a3c73f050a1cc4288817904ea2f4c34ac255036d0c2639f82850e6214440088b31045232f41f88ef7061108a661f84730c82164c1c68cc6821f1cfc292874d03d20a14398830f0cba1ad4288810f0e7615bc23d8011000e003423b81790a8a1cd434a86df0dc23c4439782d90516090445d8c3f18ee2fd430a821503ae06a4395872709522384021874704521af236ec4731c051a56008800d000e1cd4142873102f22cc4120872f0a03140413441e9821e1cec3a6856f0e7e11ec0088007001a11dc239852501ce3cf408381010e5a09b41508313086615142a487350d9a10543a4850b08121b7435786b50d16191c1fb81e9187e31dc0fe81c919aa1cac281c4a9099d07a60bc83bb0c7e17ec122829705b2147445482570c2a2f4c0fa8be4821f1d3439f847b002211dc1e783c903d2043c2a48743076a0c244b2828486131cfc00881070e6214446678c5d04ea2d420f4c74d0e7e11ec00884770a8a1d2c0f481450866041c3988511061213ac27a84d90e5d0c261e7847b02f20c248db850883d31d2c1e7873f08f60044281874909da142c0f4830910b6041a184ccd718ce0a145ac82750e6107a600881010dc20a1436f8b58821f004423d83cf07921cfc202874d000e0034292853d0e6a0c243b487490a161b74357868b0b6e1a54397879d02021b8414286df03d20a6c5a883d9021d1e761e791be8ed31d34008873f0f3a14443b487308f3b05e4132872f00220034003853d0e6a11ec1e783c90e7e1e74083873104822cc466786df07e21b8465e82afa0620aba3cec0110ed30a1408087178aae19d2383c4ad0f011bf60d689fc8de7239439246a58f061d3c3528227043e1e64254876c8d4b1e1c8e7874e8c9304c48f0458f862a163a2a6c813097b3d4c25f84bd106913660bc9044891305e43b588190f023ddc3dc4123a4ba048c08f87428893003423b8fd507410bd64b1895d129221a44ad414d864e0c642a2403589c6155c28191390552122417a859b029a138c2ab8503006a127460d414d88920532255c19d097a27f21d3c3a709b5112622a827d88c2441a0a6c27d0aae127425784e32272140c1548489029a0df2219c31705010c4681f885284fb44e424482f520ea10bc88385470ad60b3a0f5c15507d21b7c07786ea82e744142af414d85ea07b4131407b8d42153201ad1390912) (ReplayFast.packedGroup 6 0x110c292815b00f61722087c05f0e7e0a143e4810f02f22bd423f8b2e821f0c342a0881b0a720c740bc8525021e2c4c13783c92472498c3d643c9904a110c15984eb07921eb417682cf023a056c12385c90bea1a842f2855105d207421e4c4eb104a15c40b8847b04960b942828551028a1a7c35385c70c2a057c10a81f5010a04c619d8da70f25043e186801108f615041e68539104a0acc0bc827715e22c340878b1104ae35ac3d685f909b218f40a283b909da208a087c01108f615041e68b0d103614e441284430566003423b84730a4a13ac087824b05ca14242a883cf0d3e0ee449791bb0b8e18dc5848b0b02be352c33c410f848e17e431e83b9079e00d202fc47b002211dc0bc813100be10bc414810f050a1f2413b82790a1a208c0a285030f5a09942a285430566136420a84ff07922c346bd82468a070a143e4827902f20b2613b8552821f0b24087842f10520c5402f847b002211dc29280e71e7a041c0808793054210cc2a287e3057e07240ad877b0b9e12a4359881f0976158a164c10f085e20a418a813100be00442928c2b04ee1f2414280e702020a8421982810fc60cbc28187ad05b20b2408e811f029e1c72281c2a105020cbc2cd42c982b63adc164444d8fe2142c3f6442f80be04c4087842f050a0edc184844d0a06155c14283b70612180c28886470a0613ac0a2847b08ee14942a187d5022e3e7c0f586eb0e263f342dc8f8c8c8f14441db8309028a05e48db87a08c070a141db8309028a11ec008847702f21f6413b82790c061ee426c826509fe150c1e486dd1a21180e0bc85538d2a2bc2226c131085e0a141db830900be11ec23b81790a8a099422687d90fe209043dc444d826210bc14283b7061211dc23d85490dba05e42a28265021e0044288850309f60f2480f844c8a7b171c8e7444d850a1f1c3d081eb0dd6035c2264503828a148a217c47b002211dc0838101054210cc2a28557026200440808675020e05e45a48603054211dc23d84330a921b7402f853d03d20fbc171c2e304aa095c56342e3a1ca29fa0f4c17915061ca40bc82551505017e098801102f2017c0f483ef05c6041c08082a1086610bc2818b490aa62fbc6668aaf04b6180e3dc850b0f69154e281853d88f6004481e45038262017c0f482e30022040408382a1086611dc23d8fbc885f11dc23d87170a890b8e1f783f500223bdc59541e980be04c4087847b08ee0b8c14281e9076e0c240a286dd231e148a1dbc50b0a1e1f62184c8390a221f4a0f4c285164e07a40f587d90a16407c3e942e380be04c423d801108ee3cf40838101054210cc2a285490dba0b8c3cf850b0e2e1e6a171cc3518da11dc23981fd03f632e42a98a1680bf04c4087847b002211dc239805f05c63cf408381010f260a8421985450a921f8c36e8c6d186a07240fe877b0a0632e2171c82908f611dc0bc8473050a1f2428681e910460d3c32086dd028a12342a186cd0736207c818839904ca203c10881190f5a1e4c37d84bb01d2035c53241e9964e09ec61a405f821e04c423d801108ee017c0f4810702020a84219842f0a9107a641482850f92143441181450a4608a4414850d104600447d2847b08ee05e40748af5162e2cac01a83cf09f613fc2a285430f5a0acc20a83b70c7218fc2c285e50312074202fc13100be07a479e82850f920b8c175cf1b13e50b8e292810f1052017c0f48211096e3de435985cf1e7a0c5423d847705c62ca40ad8d55023a1054184854885c707a479e82850f92017c700810f01d208a608b86fa83d3017c4148131021e14943c981e9062a28144f981fd1ef21acc2e7815f01ce09ec14341e9821e017c3c98343011a200471383a080bf017c00681e91cb2029a0f4c10f10520c542b7813102e211ec23b85251e7a0a143e4850d1046051429184eb0aae00d48838545104a053427f86490f5a1c7414582e305d61a7c35386a90c2a158c10a84b7041d017e414810f08f6004423b817903d220041a5839f08aa18642a18549079a206c31382f300be1e4c114881f0952155c3bd853d0c062f140fe8bd68c0706240bf87ad0ec20a9426c453d82f206345f8422982f2149425d8bf11986332c7bc8363082e1ab41d6862f1fd1017e042809d06321b4c1679247041e04743bd82311f9e017c40f85cd0b1a36d20f4c131105200341bf80a701463cf411782850f92143441181450a4611ec23b84730aae11140a6820e82e712e46564131821e00440988c3f02e6041c59881e901de08a465e853d0b26331a29ec00d08ee14f4725837f0b1f10bc1b7453d82f22fd40118ab4849b380408b41e9826200440b9810716621f240f48b9b1e42333c1f88229197907a6087813102e600440838b3103d21f2408e88810e2604843e686dd197a0fc42158cce83d31f2423d84770a8a15243dd86dd197a0fc46678f211736047c472871282e704c463b8c3f021e11ec00884770a4a0a140738f3d02020a8421982810a8a0c040f4811d02e6047c79e80e718ee30fc37992150d66173c0af81fb11ca1c3a0f4c011050a04041508281065e0c0421980e70b1e056c3f885c90b36180c3dc82d9058d04c60878011026209343238baf0566004423d83c90a4a0a140f487d90f8e1f2490a86b30b9e14f47e7865d07e20ed43e686dd191a3cac629465d993a3cac62e453d8a4a)) (q (ReplayFast.packedGroup 6 0x8ea2a0c7c30f0a12fc3ec44f382ee05d435b42b184ea15020b6c207040630aa0acc21102b2202437b878d09e6035c35d8aa5040626c20acc1791f6207a4171812d0d760f6412b8a84825b05e41c4838303de27aa067c2dd019e1ba2032c5070d59017e096805f08f6003423b846308b2119434f836f0a860c6c17982cf02560cec0b3816304fe0564032830882b311dc2398159099a08442a686be82b3001c006823d095201f40ac84a700c505664bc816d133904b602f8007001a11dc23983310672051415882a1054e1a9c790869108c611940b381630c8241d42a2812d0612083459e884f1f3a1afc2a684a9094e45d436190470186018c4cd895512fe0fc40ac46c3800e0034022807d00c626244cd899f12b23f4c4bc46bf98c605b4693469185620aac34842e785ce1afc92186e285630ac4353c05f066a3c9c34f42b180be0ac42ab84650a890ac60bc82690d4e051402f869505611af62538f888d7705e456b8cd304aa3082353cf21028a017c14f82a50d4e151409683090aae0f9435646af894e124a356c01102061ab435787030dd21be437584f305ba299a357c6af0fa61e843e384f301ae2b6a357c17901da2c4c3919263019e1c42356c0110206208c3e4880f0f5a13cc92f8a668d4f119402f46a5872e41d22dcc4730c8207dc0bc807b01da2d145808b310b721c8a350c47309311a7e23d847708b211942a442dda4be0b7437c469582c60a12348c473028a1262345c7ad0f42197603d81f68a8b0cd4198847b08ee15142a18133059d19260bc919a8c8f0cdc10740658aae148a031c06500c61dd2302d25b092d180e23b915c825b11ec23b812d025615221dbc1dd10c90c261db8309104516e612a91ae876f0edc414850d0f9116861909148884f1d9c35f86e30eb61d8c209842680d300c42d0406380ca018c386406580ca018403440658d76019438c45778d920904365442782ee109a2bac3a1100e1f443f587b304823ec22b8c7650eaa1d5c3a985750aed01a6367806380c601a4361456b8d8600cc372456782f208e402181c68aa708c41074551860618522a0ccbd07e2333a29bc78501de1cb2285c9bb137207f44e245038a061cb404586bc8a07023404486c4892b2c2c1c289b8885f05e45878aff035a23f220dc75501de1c9a163c27716490a1e8df850683ef34440fb8c5307e231720fbc3f307ea313a03dc27704f6106a02fc01103ee041c03d805f001a11dc2398287125e118422b856b0ace46ec14880a7085e1cc43e18785011a27dc1638443107e0fd451844438b2628fa217c42f01de1ce47d8827504f243841f88c52858f1184163442f9a222c941e4c27716790b5e5a8827716550b1e3e18731001a15ac2b382910f0a029c046927313890a46006820f042208bc051428780223bda0f5c1eb0dbe1b820fbc01103ee0a84138c1010509089e39680eb0dcd07de93a805e80f7017c008807b020e49dc080413183ee04c44f941f783f6080c61d415182a230aa0acc085040608443c941519cee2812098c1fd143901ee113807b0fc600440068179050a1f240fb8823050e04c412087ad021e0afc11491dd026904c603d81f71046017c0988537050e1f8c41282df0ae21b7414287c90e7e0c1c0b8847702f22cc458b8af5160a2c9c1388159023a047c38e82c70522171c74481d703521dec3b08151091e12ba163c08503f61e4c1938461041a08bc40080890da50a4614287c9109a1cfa0acc415060e149457282c70876181459485cf1aaa0562143c2850a0504c614287c90fc61cfc008800d103604fc09882d7052107de14287c900f61f8c39f805f0022003414381f70a6e206c09f813105af049487641f78a360a143e487e308f6209416b87ad0a0a090427781f685af1cfc14287c901d23c4437d4287844e01ec3f1873f00be004400682910a6e0b5c143923d026a400c38e4287904a146c23d82870f590b5e14287c90fc61cfc008800d04821eb491e81350e3a047c1144291850a1f243f1873f0022003440d813f02620494114cae104ee2bb2113c73f00f61f8c183817100be11cc19883390512051441182290df60a443d682a50ec2089c16b82db05be1dec41284a90929089e10c82270f262cb440f42d7882615cc0bc86150d223fd41344291850a092c11486fb028a208c03d87e300be11ec3e486df048204c429b8825050f14147d94229828a208c03d87e300be11ec15082a70f921eb412081310a6e209428284ef165e07de61e827b19ad04c63f1873f0022003440d813f024a2e6c572827b16e501ee02f8539104a01ec09882850dbe1bec0fb8145054e0a1a0fbc07b050a1b7c1144131885e1cfc02f831d0a82206c1e48539104a110c29281f71046051413f87c9061a0a443d682e5051604c2148c2ed0b3507de217807b0e7e017c18e854110360f2429c88250886149414287c90dbe0c3414886fb0a1604c416b82e50b361eb2098c57102e2154434f86a70b8e18540ae8215010a07dc098450b8ae205c415382ab0f5a1d8417285510d3e1a9c2e3861502ba086410f80850f2640443bd45038dbe407c37d442f985601ec14287c904ea09ec63b4287904613bc3d6407b80f60a1c58b810f985609dc590407b8e7e017c18e854110360f2429c8825050a043c3e484eb00f50f2608e8121059e0bc438e407b861a) (ReplayFast.packedGroup 6 0x1dc35683e9001a11dc2398151043e12641a9845b014e0dac0618fc507ce49ac24481e9065205643c8873b011a1ffa0f4c55302f228a411081e905c6056474f42218f4e12fc3c1421f841e1ab402f8011001a116c05380c100ea114c8f8823482a30714030829f1dd61af435681c506720cc4107800d0142018414f82a1000e012419a805f08ba3bac292845b0a06114c11a82cf023a109c10f81510b69087e0bc88cd08fe23720e2c061038a0ccc14041c5838a018419d831704690716030832f050105360bc8b4880c3017c22d8060816b2f840fd8bce80c31ab40308291063208d2030c0770d5a00340bc80a7029a047410f81c5046e1db4396878d0f0a1b140b8830d075208840ae85cd0b8e163405a80610e1e0a24111878305c20a2c74488931122095c44742898f0a1cb400880ff0dce0ba407481dd137508de10f86ad001a029c0a8422385ee19220e2c1c5046905460a8828c84131b4451441c5801a1ab4053814d043e047400882cb04460a240a282370412192407f82e9038a054623f8150838b003435680a7002203fc17480770eda1cb43c281c50f361b9c2b980e91fe2076c4dd42e982f227844f2828d201626da11bc223028a003435680a7043e05e411b89ef051a13c43cd42378446051410f814d001a1ab40538077046e1db43968785038a1e6c7b882e10ae60aac7f886e6846f04c412b81508413003435680a700ee1e0c3d3872f0f421dbc3da828d02e20c3410b857323b217342e385f11d120ba40ed87b7041214e425f87b88447087c0a6811d001a1ab4053807709b23a4411c823d044608dc0a8828d04ae1ecc3d387a109561d4a146c1790dca27b20a8c151149508de3b6872d0f0a1e0c3a7879902e20c3414582e1128e171c0ae422382f227940988f710f05087e0a6800d0d5a029c03b805f0a060b7410f81310e5a1e34186845d046a07142c7822309b23a44194823d051612f41464223801a1ab4053813100be140c22e879f0e5a0c343c6833905120514060828d0f3601741c3850d22e1087e35682dd02f2087c120855e843f1ab416e8503029a00340538077046e1cb43c3830d0c0607142c7828d05120a2c26c8328838b01dc3b68215043e088c748874f0f32071471e46038f1a1e1c1c486590d5a140c00680a702f214e42a68e3d1f8a09a417183288b1f1db40bc82e10abf09a4194428d8d5a1cb40b8805f0a4a193422e879e846f1ab416e814d00ee017c0bc852502da0c2c11b858f0e56085c2af8727033a0a3461588b1179e076c32686028abf01dc356872b0a06017c29282391d220a240a282ab054a1d2437083290ae605d41708e890d52157c301c45d0e99163e0b686ad05ba140c0a6800d014e01dc04687770b1e180c74881451f120714061460382da140c0bc823913f61d74194819d02fa2f3a2c7c6ad002211cc71e823d1d2205140e284990eba01140ce80ff0dee03a45874237846e1cca0a6c14d046908de04687de846b017c23d847708a646ca0a6c6ad00ee11dc0a684b3001a029c00381791102020c8e6850300c6254c23f894a829b053402f845d0cb2129c2a6414d801a11dc2c7823506e20534356805f07d2196400680a708e60d342a9823702f21a7c17982cf0662136430183288d3f30246a98c108c07095c67c43298f061e9c046872e846b003435680a700ee001c23b84b31102020c8e68234829b05341798658829b017c15986ad00ee0b3c198833309b2053211bc1790d75053600680a707d2004423b814f046e0dc422983e710de49ac19485030186011407f80cf02990ca64ec8a3b1b8e290a11bc00d014e001c04180c1046b140c0318950829b2ac454c8aa314ca383c4d740778d5a017c23d8011001a11dc0bc8473046e0ca411a807700e6053422d845308ba19642a4813709520bf41678603099a0cc418c8ddb014e153406180450d3d124e13b8279161d0b7639887c3011a1e120a6c23706520b7405c807300be11dc0bc84730e06125c249804308b6117432c814d099a153413285570d3f0f9c0678abc8aa73ec4098878c85bb11cc16e870d24b61a7c198814522fe154a386c473092e1c0e2548658829b053410842dd86520b74356805f0dfb003422d80a68df32af40fe8a9e85bb11cc71e82dc8d3f11cc34f925a8da307f4503456991a207f4467414d88f611dc2399011029a15a425484cc86531ab402f800d0cb212a436886cf0652404422d8f868de711fc645432988ee11cc19446e593c607f44f04151941e07f44ff413182620542368c05f08b61ab400680a30422140c32c84a90da2153450e817913da08dc02e85571496095c13486048da3117402f46cf873e028a2afcf790abe1d242868730846f08dc256865885bb0b7470f465980be11ec23b845323bd08de32c84a9046e492423b847b1de119660bc86ad00be003423b8473095e1dfc32c80a108b61174268854d1452140e28187390da2021c3c6465f802203fc00680a102f210bc32f86b713d9197e281865f0e7203a43e146c382da1e3235dca4b08fe27b235bc6fd11b51ab622f805e8d4f2aa41ec8caa8d3f0514249469184ea1ae43d482410fc119660bc82fd23c9181636386590f65151623991b123810206003800d0952129c04042dd828a1812067c2dd019e1c42213c75d10f2109a2a1c2e3197638cc5f5423b88e6))) (q (q (ReplayFast.packedGroup 6 0x1f7c3f184ad0dba1f6c1a28ca68cb3115c2564573895a115c02f826b0a521f8c2268cb08a5711cc35745298ed2201a256c659100e017c135880f107220f440c852b0fce206c25682c522fa31c2256c05f04d614ac3f388130cb211dc006836d06de201c5c185730efa12b4417852908c220c2295c05f04d6201c32c880f08ee00341b6836f108214ac38381f308c21fc429387ef095a1dcc5c8817908463dbc5f78c390bc635040c081a08e0f14ac32c880f108211dc006836f100e017c13587870e0e108c61c81fd03f6332c1cb8a1a8e0f14ac02f826b0f0e20e43f18659101e210441e8819172e2dcc1f881fb03fa2b944e8874b173114ae32c880f108211dc006836d06de201c409852d0a5615cc2308707107515ce02f81dd1ff615ca420c8071706108c638483d88ee003486048398cb2003423b880700be09ac0088007107220648c68fe7107920e623b800d0cb20dbc1f4880f06fe201c02f826b172220e43f382c51b2231c241cc4231955206632c880f100e017c1358b930f6a32dc21187e6901f11ec008800d08ee470a32cc80700be09ac23d8011103220e432c8455101e48c44208b9324a231b2420c39b073220f622e813104221e7c3cb852d0f0d196641c8cb524d2196241ccca9103211ec008880f24620fa41bf8807069618643138e5f1721203e403805f04d610f432c880f106b1db43f3465980be10f41358b95106a19643f34835900e2e541628c6e904f1f7c406852910152066403805f04d611dc2398769172232a46358c330fbe494421e845708a649a43f18ca707060d1465687db099a123422685929027017c0bc8b7117ad203e20f8425172d202623b847309a614fa403c05f19651ffe16182468ff71fec1038203185d1fee4fc81fd1411171625b85c5040e282a3f9c2771e891f5e02f8f248fa746a452147c7a442041a3e0d0cd02791efe2ae8a628f6f389423691828f6b1ed463690bd170d1ed63db87b5058a32fa3dbcb9305822ec21e3c3cd078e13941f347b585860afc647478181961e023d9cde703fa350c7b747a783fa1d923cec05f090a37f23ccc49f08a621ba3c1ccb30aba32b2117c05f090a4822020c5ad00ae391c051822f008110ae273842b07fa0f323bac2c50ee91e0602d843723891dde4d4801b11a91dd62118db28edf108c1628e6b1b6618e42ad85e522a6134a3b6d06d0ed31da416282c117211da66f18b848ecf0b04707476584f63b0478685188ec709ec88b475d8eba008400c890c8ebb25cc00e88c88eb731ac50a81fb18651d4e2008640855b121426e84a3029a367214dc1fd1a8a35fa130c2610675044614d8110846708cc156474d802e065c0cc81d504963d423a5c059072e05ac053474987de19e23a3cc4d083e311239dc3e91f491ce61f48e4e8e670e2473391308e5f006c396c3ef0e570f647644729870a084a392c27705823aca391c05b019640ca38fc3ef20cd1c761038dbf217d1c661f880f48e2f10546d44703804a1c0a27ec3190e3d101e20384fc8e270aac02181188e23015c053470f85aa0b4c1bf8dca85a7126c169470d86f63ee2381c33f23d11af60fd92048c6b01f403f81d523e917c61c382031b49177e88985850c3e0d2c0468e568b67119422b813e8aa70fbc74f43c397d22f1c60183c309062ffc7998bd887870f0c5fe80cb16c90f0e5b28c0317d2031c1e18e8d090616cc6048bc914fe2be413b8bdb03fa06942a98d41122516ce2418bc7018e0f0c746846d001609dc8338da1034a16cc83281fd15e516ce2fd8d8b04ee091416c8da110aa0a4c18282190b663c248b583df0bbe07f454286350b09177e53c889b2096177a1e1c5f1093e12140088bfd0016004c23e83c3218117c635e90a317d229f4242835f0be2300c1f982791c3230043688c0521721a1433f86e58b621b8648980f28d7b0d7c35e8c010be212143688c050dc20dfc1c889e718062f6416288848dc312143688c0508460d7c2f8864107d22f641628f6518051b46009801123151af635e925317d11af62428fed06be17c45f4902d180a48ac4f38a7d0b9a2f6235dc27501e91ab600d8fde8d3f117c23186408cb3196466884251981196621084231991192610190d68c6b034c07482448b9b21c415f85cd0be9180e00e88f68be3002c2f845ff884242d2170c27505c117c65ff8fe717f5177676685a9239117362f291308b6b0acc7d442098b6a08244fa45b5a35607ec1018c468b1f017c243833d2211163626f85fe8207002c081457393161f044bd82c3130108ae115822f2099154e0798daf03490b7e16f86348a7f0e842a942298a7e08a2196c2930659024600c80908abf031c911444588de111229fc0e721d905461e781508a73102c2ee44f5862a057a097c33f025d13b606391d689c3004c76a44d9890645fa25ec0c91df112ae1ce8f188913007c6ba4445894614fa213c0c702010ba615f824285c309e462542cf84aa27b2144c325063e03fa11bc1db0c2908d615f924d03a5088e18c9026816b116c919406182da05e405a405f80c2138402f421f857e394a0f4c023211d07160b881750dc105460a8881709da1ed20acc31924dd0186030805f08e6116c22e844482a313d440b414d88b6117426640778ee205f43d040618cb2071419c8331041e0184150829f066a017c22e814d1dd6) (ReplayFast.packedGroup 6 0x3b402f845700220034135800701f61cd43ef847708e61e1c2699255011a28a2076c16f08ba03b402f826b0fce0044006800701f61cd43f88123062a08447008311096e1eec11d86b30b9e048408b423b80be09ac3f3817308f600442b185650a4e09dc28687ef16f21fb436683ca8243039c6d3831500be09ac0ad81210ded05be076801101f611ec1e68691020e0a84006805f04d6001c39a8f3d05020c8c09140fb80be09ac3ef817308e614ac2a280fb0d3e117c0b787e306421eec13a807b108d03ee02f826b08b21f9c076852b0efa11943f887df08e603ec07c86410fc61eec5d58511051208ec8c48d32851327741c28bb2847749442118d2281db017c1358011000e003423b8473047603b43cb87430512134c36087df0e6a1e1c92a84590fce2dec3d88ca3192610945c647b180be09ac0fd89d9147649445274289802211dc239821105124a0a360c0ed0e8608ec23b84730d82134c24a47438022119422e81008d8305cc02f874318561ec41618c9914261484360479781da08ec0b9801108ee11cc0aa810101fe114c22e831109a6048c24a87430f2e0b0c3d8cb89139e05b436047979856017c5c78521024a1e5a3a1c17300be0afc1608bb51702277c0fe86c1870e1e3224ac17300be20e415f82c1177d0c4623b84730422369c70091cb0999048e02f826b0fbe11dc239878709a6495404689d91476293c9288a0c81db08ec02f826b0022001c006847708e603b41d9852b092a1bbc3ef873502461f9c229926908ae1f8c3f880eb08161b043c384d3011a0c42360c211103212dc36087ba8dff26ec58d83851639048e008800d00be09ac29580070e6a1f7c0918787011a1bfc50989cf084a282237fc05f04d61f7c008800d0a56001c39a81230f0e023423d8415079a1d0c14287bb01d21bfc92889c28e871f7c3c3808d00be11dc2398a0303fa48cc5274123882a017c135852b1b4e20643dd81230dff08a40b9412382461bde0a787148daf017c58e8ae3084a2c8a24ac0ed0a5608ec0b9805f092a1b0c36b88190dfe30ac13a87c30e6204945c486f7139d1bfe0b9805f057e0b045da89df170209d43e186f7870a49a43da46d78d8614ac0b9805f0dee0afc16089df170209d436b46f7802211ec20a83cd02e611dc23986f7058614b44e7845d09a61e7c0b68b8c8def1b0c0b98c2b04ea14ac02f8a130daf0a1416e46c382e6017c36182bf05862c8a361c17300be2b8c1608aee892b03b429586ff207e125422988050e86022436b86c3011a1e5a361c47708e608443618f8523c51b0e7008da702e6017c13581790462472c1068bad0f61125681f80ed076608ec0b9805f08f6004423b8473079a19043da84570d8608446d38e01096e13348e586f7092a0e144238b1d0e4a2d3237bc011000e003440087c5101a1bdc20586c08d8711dc23984d3105e0e24361482f80be2d5c1608b1e8dff03b4295817300be11dc23986ff24d2115c22987b5105e30ac14f90150b86134c11388390a42081c16189ce907305cc02f8b8d0586328a113c2270f2520be076852b047605cc02f82bf05822ed44ef8b8103f60e1414f878d103340542e146ff81da14ac37f874301d2204e14287cc8a5711ec008845908be0f32076c23b00be11dc239843d0a8a1a4434f845f08ca05bc190832509a6204c32c877d0dfe1f3440d80ed0a55204e2a2805f087a09ac0088007001a1f9c37787e30f761e1c3be80ed03f6142a348c54500be10f40b9826b0022001c00686910fce1cd43be8807101e10942118b470ece28e2407c80f084229240ab8b52901f29040ab8b4c900f017c135843d0fce1df42a28173100e2bbc70789de900f201c4eb876715d5201e20f8ae91c1e27523bec05f0d5e2e2c5c746af9cea017c8b1469180be10f40b986590d220b0c64c8c9f1646284c21081570e851a4632c854500be10f40b98bbb171e2b8c5c489cf083e09d440287430f9a023480a92448cb315140b9805f057e0b045b88aef13be46540118a748a8b017c21e817304d62de461587e704e30afc87a423b82e6017c1358011001a11dc239836f0cb240ac22c8641020209c411d8c2b03ee1f8c3e482bf045108ee138823b001a11dc32c902b00220dbc22c810102e60a7c2a24271801a11dc815801106de1164138454588e6017c0068477205619041b78457082a05cc13581790a5608446d38e01099a390c8e5848d06122c045768b21138e2d7415f90e3031a1dca295c05f04d611dc23984d30a5649cc3c687870f6a0e2481f452b82e6017c135870716ae2c7c16081fb0f0d0dae0b9805f18ca30ac5be8c5118b62c3c1608d048477003423b836b000e08ec02586af04720dec060429f8dbe09d40f5886084771abc02f800d08ee1964815801106de116408084730c82115c20a836b02e609ac23d817916d2134c8aa85030e0e15342478545047614ac14f850513ea15041f086908e0f017c5198a4f1486271450689fd05823f42357c00708e6013c3578e3d092d1abe003804f001a11dc32c902b00220dbc22c810105ce11cc0068477205619041b7841502e6017c3b68931123623dc7e889348cb311dc006842906dd15ce93887c28a53017c3b644ad801a47b20b9c4ad08a612b422a805f04d614a432c87f10ae611dc23987df0d5e12343f584cd02e51abe294805f04d6)) (q (ReplayFast.packedGroup 6 0x9ac01880eb013e1eec02f826b006211943f880d101d611ec008800d08be11640b587e31d060f347ec85110a0207da018c0d102e6017c135847b0022001c00684730e6a00c43f880fd09960c9c22e8457125e1f8c1138f3d079a3f643dd81f701de09dc28040fd801a034407e80ea8063003406880eb006203f61cf80a680630044006805f04d6001c39a80eb010a040408787bb050a039c27a85cb0b6e173c18a856f02e203440bc831f1e7a082c140914901fa0cd40a2829d0eae1bbc3f687a3082604441968e2f00621dcc38a86cb00e607c2087c011001a017c13580070e6a0c5406884b701d602140b982790a22143427a87e30fda173c0a286b30dfa1b3c04e84531fb208ea080c011001a017c13580070e6a0c5406884b701d602140b981790aca1acc2e784f502ba039c14287bb01d209d420486ed18562f4c37e86cf03e61c4c729875702fe060c2fb40d18202048c02f826b02421f8c075817308f6004410d87bb046e1fc428880d108b205ac1e687e704522d742118b5081a3017c13581210fc6040410d87bb01d608dc3f885110fbe048c0b98011000e00340bc81070e6a2c040878b5d01a2394c128c18d031e3d4211bc05f001a11942b68327014d086e075816f02d60a12080c05f04d604043dd812302421f8c075801108c21fc4288839508c603ec2a281070a010406091805f04d604843f180eb02e60044003800d02f2040404f809b06420a143c386cb08c203e410d87f10dde15bc18982812292051414e875700921fb422687a300621834128891482030484080822780223a9c142410180be09ac09087e3002200340038735024603ac042847b06020c8c18f815f0fe21e1c2e786b308aa0f343f380eb00be0e541cd85450efa2eac08081fd07de158c5db84251a41048e02f826b02e6039c0918275076905be00680a7063e0a42091c0e700be09ac09087e301d6048c003801108ee4634006839506de10a40fb412380be09ac09087e301d611ec0088007001a151491883cd08b212b439a829101de0c7c3dd412180be09ac0088007001a04843c3845b08be1cd41488331063e1eec09180e701d2045c376412380be09ac22987e708ee003443781230a8a0ff45708b15084a2c2a091c05f04d611743f880eb010a0044006800708be1cd427a85cf0d661724317845b02421e1c14887df024612e43f5831f0f760c5422987e702e609dc2b085270fde129c3ee83a306c211041bb412380be09ac090878708b6117c148831f0f760cc422e87f1002200340038735062a114c3f3847710de03ac042817304762dec35982750b9e13d2090c1f301d6117c37e410180be03b464181fd1a6e10945de40ed992e07f469340eb82420a7c080812301da118c1c9821101d61b0c1bc8227046e05bc4e740eb81da04041c98211071a03ec231829f0246017c13580eb0f0e142c0b6836b03f62c7a11bc17300be0afc11b40eb8022001c00680eb0ddd101e36f81eb0df50de6108829f02461b0c24a816d044d0a7e09180ed0022101c090c45b01d90406076845b0242151402f80ed06f2048c0b9826b0022118c0808819053e1b0c802850086f3048c0768011024215143848378880f118c080437981da116c02f826b01da0de40b98275076a115423d8011246219643be8812876b0a143dd40eb8fc603ac39a437981da115402f826b0d861e1c3f386d703f6270c4da842513910a2637787db00661b2a11bc289046d05be61580ed06fe05cc02f82c3092a1b0c38e8a12824703b4231812302de0de45c2416f82de03b41c9821086f305bc09180ed00be0de43b6805f04d61e1c0fd816d07262df21bcc12301da05cc02f826b13be2734160878703fa0e4c4ec416f824603b402f826b08aa14a43f3816f13aa277c20f80fb181d05be1bc816f00be09ac294878701da07ec07d854486f3017c13580ed08aa14a43f380fb0ef90a2616081fb13bd05be294816e846f05cc02f90f5185505be10884b701da132402f846108aa09ac0088007001a11dc0bc87350fce1fc43f58171062a08dc1b88441075a05bc3658fc10cf618cc1bc805d0efd08de02f826b01da11543f381f302460dfc008845b01f61514403877d020e368c1368eb313a905be23087f1042212dc7008da7134e41643ed87bb08b6101c3f1412382e6048c15f80ed00be09ac22d845501f61f8c3f3816f072608443c381d7076a0f843f041d78b8a1f4a0b7c05f04d605cc15f80ed08aa1f9c07d854502de49442118a391d7e348a0b7c0ed01f61514008800d00be09ac0b982bf000e118c39a84550fce116c407810704da3cac5208421181d048e076812102461154357805f04d620d2091c05f0eda03b409084551856017c13587e7072608443c381230846148465141238b8a326a090c0ed01f711ec0088fa681db14a402f826b0fbe03b4006847706de03ec3c381210fc611cc320841502e60044003842908ae11643f884d324aa1cd40468a330e0e290c07383ef01a10486006879881f711dc00680ed06de115c229805f04d61f8c008800d000e11dc076836f08b21cd40b881791b4e390c3b98211096e05cc3f883110ade0c543dd810701de1444228810f16262c0435a81d704de08da076c05f04d61f7c0088007001a03ec39a80ed08a61b7422b87e30fe2048418887bb020e03bc28888468243) (ReplayFast.packedGroup 6 0x17842bb8177076202dc2b88293036a09dc36d808b0f09010e0a8809b028a011c02f847702f211cc021837d02b61dfc19984d10a7e140c16882810ada15d42a6860f0aee1b1a021c15101360514018805f0022003402e901f00860b44140813f08a6041a021c04702f23e1c0b982110a9a2024281816f0c0900ce019813309f6001c2398047069a04ac0bc8265028a00c40318043009a125c8f5823d0952129c19d816902e607148e6815324b1071604d926b08e6011c1a6805d2346084429f81c51452075e023832903ae09547b88aa303f62a620ebc05f02f230440308c09184a30642258be0838b011c0bc80d1038a05b43cf87890f161e447b8878d0ade22841d18630838b05e44f382551ee226940fe89a282e700c4008800d02e5010e04d8145008e00c4008800d02f2010c24781c302a20cec0b48f870422140c29f815b00ba18140b7854d02e70c742d9416f859e26ba0adc47702f207c47d0409b808e00c400684772325018e7c5803388e6011c1a6812b026613ec0bc8265028a00c4008800700c6054c935803300ea01cc08c82d3091e08f4027833b018605a40b780ff0806101c37a8081043616e4090408188e6011c1a681110ae623e2019c473008e0d3402f800708ee05e4025808102a2125c5b48df324b61344199821505a20a042b688d30806026c0194151808e00c4006814982ce028a08cc47700ea01cc259406382f2099409984fb019e00440038473008e0d3409581450062003492c8063009e012c0e180c106763d1c0b48f8700ff04d409b82b3082a114c0188427050a101c42840638062011c0bc8265026613ec0679259028a0044003805f0256003423b80631be608e4247925b066637bc25982d106fa10c409e4063800e003423984971c7a12a4253807f00c60462095c0310022003409541338062017c008800d0ab204ae17f82f32359046617388c6810f054404387a8821f3a4c09f40fb86660cdc1684047808e00c4008845b02c62ebc0a4409d80be0bb4168408782a2205c277881480d3017c66b8d3905823292023c285013a021c034845b00be003423b847308c20c2422a846301f605240a2848d1a3e133c02383f507e607ac29b8119008a0abc05081d7190d011e034846108e611dc22d809d061212340a4846300be115468f84cf01f6011c043810f0fa21f643c284bb085e2d3c81883ef1685043e0a4846300be115468f80fb0a221e7c418819d03ee2c545868b0f071a0e6c20f87fa813b052404e80ed81fa045a032c03100be11ec099812b2482019204ec45b08c6101c59e404780d2116c04e8755092211841848b3d08c6052420380fd008e046204ec463013903ae15881f6813b021c034845b0062017c008800d08aa11840a4813705e20b44199809d167a0c2428884910ed5027620380eb0835021e22d808708c220a2043c06908b61f2402f847708e6156c22a809d0ec2021c184848d08c6052440f8d1f0f26133c0ce84bb161e09e461d408780d2116c04e876108aa1f2402f800d021e03b40a4846301fa347c39f88ff0f261b4c050819d010e2802087c81b0062017c008800d02f204f492091b90f5a0bbc179877b104a05f42938c28813b1154034845b0ab60274248830901da011c89940ed90361f2402f80ed0fc614b466c8c6904ea2d72076c7c9061e00c408e805f0256101c68f873f16422c4c0ad879303fa49f204ec03100220034231813680d301a480d86a1203e01a203dc593198e03b4805406988c205240bc806900f6027411c81c700620044006845508c604dc178810f1ee6054a087c149021e116c231840700be115468f800d0062004409b8473013a01a41a78477211201d41b68449099e123c0afc3090247140458940ef88aa04fa04ec07b00d2001c0258df30666017c0af409b800e012c008800d013604440918289000e012c08884f304820b6404e856b039230ac6388c77107e2c5a04ec7fd0fea1fdc25d8660813713cc3c287bd0dd61eec3ec86c90fa20ebc14a830505b212ec6db407b81fa0522019c00700961e843d286e90d8e00cc0884069850a116c0b980ef0136101c0e2809d010a001c0278473069e00c408e805f02f2082c09080fb043607dc33882d700f60a3c2058899168a2c845988b5d160209cc16081ad0eb21d3c393835503ea168c034846908320f5c6c2421b8ec21bec01b87f48417101c478867111e223cc018811d02221d543c287c90e620a640fc8e3b0a7103be0b98007009e116c1bf805f001a11cc17384970416028420381f301de132447a88f31206105447e82c10cd22402105c167006105ce003804f02e60b9c22d805f050a118c20388f511e6240c47888cb0e4a24020b9c05f01860ccc0afc33705a205260188011001a1154231813e82471e2437380330d89048638d86ea8223052448c8149124223c2087c0fd062e09fa077c09f006200440778e1482031d1c62140fd80be0cc419a82d081df017c04f8d1e81d70aac91d403180be1db401840d184421ee204cc567093101a60b8815f0b96171c2db8e8904a6195a018c0d108ee11cc0188f9d00620344075817300be09ac23d801100d2039c14287bb08be116413a87e31d060f340fb406980be09ac01880eb013e1f7c04c86cb075202140088007001a03bc14191bd0b421bbc0a287570fda089403440ef80be))))) (q (q (q (ReplayFast.packedGroup 6 0x2740308145000e123c23b80331f3612c2024c05f01f5001e0038049009e11cc023834d013a01840a284770866234c24b8081044638f417381110f861b243c2808b0ad2235c46d80b50ae5020604e8061028a10cc469809b000e01240278473008e0d34018805f02ce1c4468f8453085a101c0408123043619740904049814a01241ae40b7813a011c23b8473063a0c6c18c84d30a9a02dc23340a580c20124246809d008e00c402f8011001a11dc23986410802117c229845d029a0a1468f81370a9a029c17882d10666030c281865f138a1c9c3aa80e90dc50126003804900c20274023803100be11dc2398fc5091a02940b3871101760c6468f9035041d0296030848d013602740a2804700be11dc0bc8473014a0b4418e831b062e0c64266854d11a614fc13180c5818a124c35f40b7813614fc469804700621054229842d0e0e101c16e84110d7d0296019847705de12c204ec061028a00cc02380310022001c006847708e602741b7813f014a04ac0b4816708ca117c13f86410262013c24680b68263018404e80a5028a0044018800d027e059c0b4813d000e12440e1804b0676052c060412b802200c4006809d02c604fa052c0110062003404e813f008e01840a2812b0922123c6f9925b045a08e4052816308e6011c23b84d1001a0dbc1a6853f002200c409f805f08f64054232854d08be1afc1e684930fb21f343dd87c90ae604c429683f31a2504ae0088031001a027409f8477008e0dbc03081450066017c239816302d2059c232845f04fe190405b848d1c7a0b9c08887d90f9a1eec2b9852d128502de023847708e6133410888090a9a1afc24987c30dd61f543ec87bb0eaa1f443c281750532087416f409d88b201842298145008e00c40088007001a11dc2398135084e027413f812b08ae134c266848f04621234027833b016e052c79c412b801a027403084530062109c0a2827f080e004409a803308f605e404d8457085a148c091812b23ba1422098c0470f861e143dd877103921bfa095c031084e01840a2827f08e6011c1488641001a029c404840709fe1a2c0bc82c901890276018800d002204d4023803308ee0cbc04e80a300e601d40a9409d88ae0ccc0188453084e011c239864108ee027418f8211099a02de030848f000e101c2468eed009e0b9c040409d866600340088031026a00cc0238477013a140c72080c100eb01d425a409d808e00c404e84311011027601884310656011c239847709a60ccc18084150062047402f8011000e003404e8a0d13fa293c51982c10e6a1fc40ae85cf0d6615946c382851486109c1df926a813b011c030803300be001c2a6848f091a013c77682e711be235c46c8383104d018e023817913da0a344f589e907061e32030c06300c20a1203fc05f02f22fcc61382c117c50186018816300c1018e030803102c6018a034c05f154a2a6c56e89b10e4a2b6a032c7ad09de01a2031c06108b20184032803102d2119404e806280cb0184019847b00221414232845f079a0c2403183e300c901ce0bc82fb00e64792030c033008e00c402f847b0022003423b847300fe04dc09f8d1f01fa0bc4053923d05a2141418e831709a603fc03d804708e611dc269800d014e02dc09880c5025609dc194806102da051a03fc45300fd04ce01080cf84aa46d203fc45700fd018e14280110062003409f8477008e0dbc22f830902e6048a021c031002200348d64033808600cc232845700c500ce099803102c6056c019813308be0c2459e815b006604cc22f83090086033c0b9c03100be11ec008809b08b2059c1e681730886164c6638c970ece34aa0b9c04708e6190402f8c2b03ee30fc63482c10fc5057e5a28c5304ea32f20adc1330d2a00c2099c05f001a00440188043019e04d417f855900c600cc23d8453085a01fc11381071e220f8428340cf80be495a031c03100be00440068137027e0bfc16840438066010c0318119019d04ae05b82eb04f2142a03fc031084e0a1403f4119806200440068457063a04fa067c33306620cbc0188011001a033c18b813f08a6109c14240cf808e00c4008800d02f211cc469807f08a604fc27e8263014e38e403d80b7026203140db827704f22bc4587825501a10316023800d014e05e43d0854105ba05ba05bc79f0f3614343c2407b8136011c0bc86bf0246034403d854f187d01fe469809b080e057a031c1690061010e0188169006600c4008800d0086018c09f842d07c1018e1988043022e004418b8107009b0ff41f0404380be0cbc2ac847b050d00ce0218033008e11cc026845f0c820d72026c12b00be00cc248848d028a011c0188011001a11cc02682d1067616cc09a86ab02a60a440f38119047d0136021803301361234023817906663e1c0b9804d02a20844281854d13fa27b435f8a1d135e09dc35b8d6e809b010c019848d008e00c406180c502324962021c033028a05e4132813309f604ac248809b091a011c0188011000e00341ad80430092018c02683331f0e056c08c80cf00fd0136018805f00220034168833b009a04d2031c03100be0044006845902d20b4419d813d009b02f40a94043828a0d6c0168491013649ac023803100be11cc02281510086117c23291bd02c605a435582d1067608442ba82150a7e153426b86bf0cf619f433b868b0b4a) (q (ReplayFast.packedGroup 6 0xa0e0ee8d7e84ff41c40c086bc84cb099413ec023156d099613284831a2e32248a78cb884cb099463c8f3319c509960ba8c6c844b120c11f4075844a121403a423d9caa3b0203accdd044a121403a8435047a002c126c4a504fa0dba11ec23d00e908fe65c8d1714663afc644423d886a47e47d24075a052120c11b86f300ea263211cc1dd20a508de23f8d14844f11fc6704225894a0cfc1138115028a089419f84a5022a48ac6f88239046e11fc5224237846e176487c8cf4847706b4761915e8473261c66686a709122aba11bc58100422642114c02112f9089e252833f022a051411382ad08fe34b2113c33f094a0454112c47f1a1d088e237846d1b06198a0f5d09b03d62e9a110c0c90855087601185848437008c067421384262dd210ac387040e3922109cb65174e2e4413b908323f629c20b9c38303fa0d9c6ae81730c49082e1f98faa83df392c76d8e6283d7420c72641d786fe0d4c02341c987321d4a0e3c2792251071631583668387008c2c041b783fa49920dac1ad003a3d3a07cc38301f236620c8c1fd070605d40c38d9e82f3008c0bac57920a605ce6a081811bcd05be31d8e0882db095412241698b0a3cd2003c0071b850106003804082cf001c73c4165800e37020b1c00714d1057e0038c3082bb001c7ad415b800e1a4a0acc0071c51054e003864a82a3001c7814147800e35320a2c00721d104de0038d948263001c7eb412d800e3ffa095c0071f1d048e0038e2c8243001c6eb4119800e38aa08bc0071c1504560038dfc8223001c2d640fd800e1a8a00ac007002903ee003847c81f307f41c18665228103b61f78e1081d70fbc7d540e9804647ea062c3830425030e72a8de680c319fc03040c1800e4822045cb9f01162d945ba80c11752107c5d38b9101862e743b68d8681872e9c5c88277018a030a068c1851d3103165c88ba9170a1da474381f3010d030e5d38b9104ee2ea420f8ba31ffa0fa41f9903115ce241400e8fdd06a2274a060cb7501162e7c5b28ba101822e745ba8ba1174e2ea45b28b9104ee001c1a0847f174a13947ff8b85012e2e8a060cba91722001c1a0847f174a13947ad892d17462e148968ae6817715743d3409783fa025a05bc1f3014b0754387409d834a068c04dc1f3034e389c80c855b0a361452026c3ff0099025e0d283831cba1752030cf3700c1022e5d3808b16ea025c5b28b9d1722026423f8ba48133138c01a8c5f079e0acc71f4097800e48245d0407786e201da045c08b174a11fc5b2408b867a01fa043c1911c4d02061a991ea80ff001c89e407ba222186a03bc1d505a501d60fe8f1480e709dc88a4069804e07047e286731e0248bc04b91cc80cb001c6a4406380363c4a030cd4b1a820d242e081a280bf042c1ef404d9c061742025c39b0699012669f83831cb5011e26c90c90a36144a022c0070e05010e00b912e8067417c02540318046004612a82c12369001e0188011008a00cc003800d82c6041a003c0070086119486a800c8087012402284730066001c80f8043008e11dc2698309022e0a9c03d4049800e010c126400d8062017c008800d0232115c7094033850a011c239804900860c4400382a1008a1904019803108f605e407c8467013610b44048061065e0c5c131804d01a20f84284867505c6021c09680690fbe095403f404d801a004400380f90062018418b8135054205e41978263008e010c024831108e60114320809b1012119c216847709a6013428180730ace075a030cf3b000d0136021804708e60114320847700920c44269809b00c62024136817902de48344d74049800e0a840188011001a0c8c13f80f908ae04fc09b80491c090116022800708a6117c0088031001a04fc07e804d022d01160218473008e01141a6847708ba114c22f805f002200c4006813f1a3e134c04d80650a06018403140658086114c22f80110062003409f8477026e012401980c100e601d2022c00708a6117c02f80110062003409f8d1f0092010c02380450cd6140a022c043008a1004023847308ee1174229845f00be0044018800d027e347c269809b00c60ff41f08061802200c4003845f001a114c09f80fd026e0bc42cd804708e611dc22e805f1a3e134c021803308f6142433a81ef010e03445254045800e0044018845f001a114c076813e8087011c018805f00220034021845f08a61c4468f813e8087001c01880110086059c0a880450f8e0452021c007008e00c402181670e223cf480f4043808e00c4006806100860594053404380c20c7c193804280c30184003806500860a848de822680870c2402140658062004400685b2808700cc0188e4f0102018400380430fc63c44411847b0a0a0192021c0311c9e018402384730c82001c008800d02f2026c021816702a2048c0398f11027e1c4c216841b01d601dc6064081808e11cc320880b104a1fe43ea8837068a143c0af40618062059c023847300c203f4003800d0132028a030c0fd008e00c402f81670e22347c219800700222122003c03308ee05e40308145013a001c2478049038e12440408f73249212c2040c17900c20514003809d0092071c0238fc5091e00c4008800d08ee11cc0ac84d10102114c1b7845f08ba14fc09b854d05e2381413188d301890206040804708e619040308007091e027418b80b68103) (ReplayFast.packedGroup 6 0x433a164c5810bf232a416482d788fe33aa164c4e318be0acc6c58cec8507336c81083cf006a089a11cc23b198507ae13b90f910aa362c78b8519035216220a2c48500fd01560f5814500aa37220a2c1eb0472430c02ac14500aa0f0a11cc055211e07ac02a8239060a07ac02a903300b6272c0f5903300b601541418b67234a07ec21a84e7079a0fa45b18b6f04ee46047b090170bb6175c1bf8b6d06a61a0c023428380aa07ac81991a503f6016c27384351ed22b7c8738b62849b09d488b423989ce129416b41eb84722ff402ac055087641d414182c900b208e412640558592016402a8239094a0b7c21a90c306de38941bf81eb17390b7e02a823917410b2616490290472015416490d117410b2611c82c920ea10ec1418a2704720b2421d90750506264411c82c904ca0b7a126c24d05410b7e21d9075050631f2164c055059225ac19f8314859301545c2428381963f6a11cc23921a20a0a144c11100f2056a143ca15124e08ec6564283850e2d94143823905063d1c7fd82c9174d0a0e144828721060b7c14382390506274c2bc81fb05e62e8c2418f4709ba0dfc79f42f38712076a141c2831e8e0dfc5c289d303b707f483882ff0b0a1af42bc913b03b60c3433781ab0b2e3fac321809285072e741568ba284d30fa427642398472423c134828320ea0dfc72583ef0472300a134c26904720a0c83a839117f109a618b8239050e0a0c83a843b00b60dfc134894b05e625c2134c28320ea08e4134838f17f10bce84781fb05fe439c0aa90a318c109a618b821104720a0c83a843b17d20dfc02d824d0766423c1348fef07ca0bcc0fd85850afa21f431f8dbd0a860ee404983e9015640c448642f393de0bcc4d0825903fa21f218dc1fb1ca6466417f431784722f62141c28716ca08e61418317047241d41bf843b0d4a1294191831b018e0ca44c9898312be07f418e432980420ca218dc37f00b231840aa816102a6005c19489830636257a194c1dd0b02392c2f483f11afe2ce2191c059153e31ac12a832318c2031c58c827507e2487c122432382aa058458c831b84ea0fc47ca4239862e0a0c83a8391131a0084141831720ea0e443528c790472337a18bc28712d60a1c16f833f03ba00842be85e51afe11fc5d1812b17490a2614384a5234e2e72141c31720ea0dfc144828321520c6a18ec27507e2391218dce4b07de265a18bc28712d60a2618b907505060dfc0108e4b07de0c6c010828914590c6e010837f1c960fbc6414317850e0cfc16f83158042077414485810bd235fc4ec812b08fe276a16fc28717090a0e16f8315062e0ab4104831b21560a0c87389be850746542c0895f167217a4141431b84522c6463f919d140d0c5e4c68a23166600848ca8c78862b31ac6538983055a0084189c1dd20a632b2188c27b22750b7e14382df0622031c83a843b06fe0c54189894f02a6005c13f4313887641d41bf831500b6129419f80210626099423f879d14550c4e0638a2306260bfa18ac05b018e08a45038c79055a15f41048dbd012a0c4e0aa8c608623274c5ce896b055a00842c08ba30bb243e45d342ff83f61662178c02113050b7e63589830eb63c52143c2f1060a016402a84a505fe0b7c17882ff057e0c141888055076612941bd8ffb05d63efc20a82871b090c461888055211d0c46178805517b2453c601430987121ccc718922c85bf0b7c601430585e2015417f89e71d7e300a17fc05517b10bee2c082bf0bd236aa179c9e9055a27b2178c05517d10bbe31e861d07de3e02175c3cf006a43aa16bc3c309c10a3e4ba801f14fd0156147902905ae015484282e798fa453c67a42d7851e40a402a8caa843b0dfc0f98d9e80eb288483c8cd480ab01d41478055043a0b5c25282df052e147216fc71f0bf63b9a16ec023153d0b5e03a828f043a01542528a9f1906095488d871e859f0cfc82d8130843b0a3c03a84a519620154554821d0e3d04160aa8104859310541bf8d92855f095439b428f851e016415782c912fa260c4c884352066400406489931a8e257a164c2af051e01d485484a500b2161438f8996855f0a3c157802100b216042f485f9059207746bf9069195632b421a9000859331f463584352066427412682b19eda3202157c28f00ea129402c80210b0a1c7c2c085e9055e07748348cb0855f129402c858505571c7c64142a799e604ac67842a188fe33ca14ec47f19fd0a3e147829d129e2854010914f14590a76502894d0042160450885f904ee091412a89a4851f0a3c150829d13050a86132828e853b3afc4cb428f80ea0cfc6358229051e0a7463e820918fe439c1c4909d0e76392a14fc7d714510a3e19f828f053b04ac149c47f19010a3e2c28c830c3e413c1c48c7e82430fd43b1411598e2327487c8c9a813b09dc04e4075824237c4090828f245601d415684a5067e0454149429988fe28aa149c20908fe3c544ca407584520484147922b055a01d4148c92318fe08ec503407580ea04841479031067e129408a857f1b060fa41d98c81249e0ee2147c48502410996010828882430a3c0904237852232ea090c33f094a099408a8121052608dc02c84dd072e1112149cc791446338c75f8ca68523346c6458ebf14690a3e19f84a504ca045423f8d1b19163ccc65d428d80422632144c1dd20e10a1e12591450a85))) (q (q (ReplayFast.packedGroup 6 0x274112839b0b0217a469e89bb1e9e28440c28736844b08bc50b409d8fae149404e82fb044a07ae2be8dbd0b0a18b42c0866d0bb2081c1c390d321f20ebc04a84c3098a48541d686b10cee385a04ec7d70192139c002809d045e32e204ec57d1b7a081c1c3823b21a63d6404981a706d62c9c054922e8133001c02387d70192015404c809d004626b45308acb069e2ab204ec055000e011c04c80c9047e1f5c06483b300260d74859907919850266064809d0656026204ec7d71432270c51d8d47141102663eb80c909ce0ecc2c0857d0bb236f404c8393013a08bc683409d847642fc5a0836112da40c204cccb5047242cc14f8cc2808f001c02a81eb013202741418a270046011c14889b2808f288421083ef1b26355c340837f0c6e352c33f834906a6011c4d74283813a02642c085f905920a0c50d42c98b0a18b4009842101da0a84526812b25010a861c19158813b289404cc11d0132008c04e82a10592456c009812515a204ac1964125824a4462164c2a1070a008c856815706de333a150c3850046004c21082a11b262b64095847f15b50276195809981320c5404e409981320b2466041eb80aa07ac1c783b1003a0ca451143b18b0a288c24290cf144d0ca6513832911a90e3e003805503d60ec40d6801d04763b0c2ec838f090a0efc42a83b50c820dfc8918cf4877f161431f8013195632b40958caf0bfe2aa21c7c01d071d0ec6003805503d6004c1d88023077e0f0c1f18935213e40c40ab830504ea0fa467880f5025637a467985f31ed90f8e19490568787249c1948caa877f09f41d8c5850c5a0e3c1d882fb076a40c449143b585f60fa48038c7c8763249c65592031f890e3e009838e875f0e1c1b1438f8b0a18b466e920108fe337c0958ce083d728940f581ad1d861764654885519d907ae292832b0b021a142fc85d91266336c45e8ca920620fa40f58cec853f3f140ab8207218908fe4d689c3049a28620e5c9a9142a0abc5164007847e001c0e5829f071d0e6e52689af055e287214fc355053e0e461c181ee871f001c02a89ad143209540118737147d08fe00381cb045e288a003c23f000e415a1b5c8f5125a24a21b0c93f125a23ea11fc0070396015411f838f06d61f5c1b0438f839608fc1b581cb000e1f5c1c74239847224aa1c7c05504720154495423f800e072c1c8822f0fae0e3c2bc8d4121f208fa1b0c393128a08ec1b043938af2350487c83608723072c1178ca6871f250411d8d16871b11fc59d40d1825a2ce2060c5791a8209dc0688854800f001c01180c115823afc54f4125870a09dc103857b1cde0c5c09286251f450c161c3871c800f0c1406080070395093612a90dc847f09dc74c82550fae2b12003c36b000d08de3eb822595460abc6504007800e15e46a0857f1ace0d04112824d1eda42fc1f49031047e04ac11b4225844a1f5c58f8ebf16a908962be85e50af2350469e90f91641001e2738341125a0e341128007047d0e362be85e50af2350469e90f919190d762bf8d6706ba41e40908f6d06c204ac69443619a4e0abc565435d94c20abc5a543058182072c02a835d060a008c5508ebf159d0c161a085791a8215fc6b38361071a3afc182812b1a4d0e3655082af192d0d8617990f9192d0d7602a832b0396139c02a835c8183072c02a80c120fa0dac1b04379862e18921b0caad00460de401187d70af2165c1a18fb51986081c739836086f32ca483c83778fae330a1b7c3f504f63e521b6c7d719d10dae1c281ee86c30e24725913b07d209b408340c1818208bc0e540c184fa072c02a8361045e15f42f285790b2e16143168c6d03f603040e988ed04490d86273835d98f6336c4968fc5166a0dfc86c429187de0a443404287831a063c2fb41cb850e072c1aac02313510d462e990f2865b11fc5694287839642140e58055065a0a1a1a7c3890e390d360c681871aa10cb6011832b070a10846c98ac08657008c55c42918c7e17ec31b8d4110aa060c78b428785220a1c0e5827d067a12843ce801d06460ca44918ebf12750c8e23f8cae85230154191428783960154191829106560ca400e893b1d7e0a1a195c23f19c63ccc6534291852231e4194c35b090a38d2191cc7b19523afc67642a1a40218946a081871ea90a0e5238d8b04ee3aa415982a11489072e0e58283144d04566a5811506a63752141c28300aa072c04e8ce6822b47ac76b84d8813b0e1418e8581013a045218ec1fb1cc60bfc0928e52813b31c404e8c9c822b15e46a0811503f60bcc10f8cca862f081c1c28d4b1a82199433c8f831af10b26691914f1921072e14181cb00aa0b2421080ed20420f3c23f803514a10b2651f83ef1d920f3c01a8a3d0e5a26b20e5c05505060c540e585810bf20c5c164831d07ee027634285d901390c766638cc50e5a2ab218bc5790b2e161430f8389040e41e489d8e4b209e02545a5830d84da38c20e5c4e318be00d415985850c7e0f3c7bd85810bf2331c1238255159d02662c2861f0b0217e42f4809903f60bcc35e81a703960c14661830d198d072e24e84e318be0acc0e581d502fa45ec12384dd19850266637809908fe325204cc099192d0c5621090b0861b0fbc0408348860b3b9c8178d288593330c69390371a490a862718c5e85070a0c66e82a1067a0512141c05505060b2416fc585090a) (ReplayFast.packedGroup 6 0x44fa040c013028a336a025c0f905423d041e78f2107d210e41a0800700ae0604025808120ae07c412a8579000203046f485a701ca05047ba815b02aa1aec59e40819e820f3c79083e908720d0402b8131022e057c00b808104aa15e400080c11bd2169c0728b3d028209d47858f74810329747a790e70276069c04086f88097060400380f905423d041e7804b20ae03c40f88255040e177418e42079dbe2cca0f8d05711ce06b418940f1a0ae0ecc07384bd01e20abc671404b88720d04098804b022e057c00b8ab7049a2cca0c0c18100aa001c07c82a1040e3d041e78f2107d210e41a081f1047e2aa40118927035a087459285dd0722096c182423f81f23c841f4823f124e329c25e8cb104be2c9211fc22f155507c61a08131022e005c0f8823e840f3c841f4843906820c5c6548207157224cc0d68d6f043a09d459a431788720d04098811702be005c18b8ab904aa437459a4317930a0774829837683030c5c07c82a11e420fa421c8341000e31ac0c08923035a087458c82751ade2a7a10ec05702c204440ad815f00e2028410e80a28303001c07c82a1068210e4098815f062e015463d82a10682001c09882290b020e442fc818085430a8423f804720f501060b08040863b1cdc49d431798f20cf418ac48508fe01fc64043138b02176442a8ac0860b32bc0958cac85f709dc67642f3867a005216bc2750af243746a082c9830a068a158c38303fa3912150c2a1018211fc0238cfe8543011c191429f85663ae2141cab7067a121423f807f157d08de0f981550e21027604e9018844b015416b40f9844a415c00382250042008c07c9085068204c44ab416382c6343208acca9022a2ae2112c283044a084c02a8007053e0e4411b418198fe2c640c08c6a846f139c1a0812d046e32b48a78cfa853f31ec1a085810bb20a7c0988933035a379c1b6429f8b0217a44c781dd1afe0db214ec051002908de2738341025a08dc6394291a03a0d9a112c225045e0a0e10980f905ce32aa112c2251262329c0d685810bb221546714225800e0894025c35b090a012a11fcc6b0626260a112c21301f2001c66e8341026226346538ab70286089c12a8ce304ee09142fc85ab1f7600d20b1c485067a01fc69840f98426089411f80f902c60a1c148911c82c7084c112801d01f2001c141828718f2058c1144283802e1d740a38930847f089402a832a844b084c1128421047e408407683cf006a0a7211fc22501f2084c11f823b857e0a0c1138485219e3d7411d4283884200d462c83cf1efd08fe1128239042508ee16f8ce084730b7c63c422581f201542c0847f0bf233ac2718225048e0acc62f422584aa2ae2103ccdb067a12743ce82d681f301541038007004200746548017044a329c6358983124e353c09884710646084c21080f9195a32c41f78dc709ba155c6b64225828e260a103c055042631ac1038ca90b0217a42c2862d0842398c81c82a106fe0dc40ed8cac840f31ac0f58ca7067a07c6095832280cb138c03241eb82ea32b20edc2d51c0e0b4a0c8c17519bd011e1f08034800f06441aa8191000e084c02380c7142a26a412689be832306441a682dc832309fc0038213008e076c063819083b7031c2c085d918d62c948b98cb08397032c63e4191953e093458c4047808e0d54023834d05ba011a03ac1fb04ee01d209bce552301011e0e5827f008e04dc54f418182560ac209bc255024b1cdc641411584aa1cdc67640f1956e2aec25e8a5c808f41f40234075831a3ac2023c09900aa001c10980f100ea011a03bc38509ba120c0fd8f3f0bc6189403b4075942a13741c28075022a178c3128c6b03f601de0e7807706c501d61c2849d0aae45ec25781d506e23b1c635404780aa001c109809901e2011c50b858f0249011e02a80070426026407884dd093a329c19e80650b1e06040fd80471f5e3e1c03a404786fe04dc6d38075008e0b34192819103aa07c46ae8053232d064626e849d05a612c41be853b1df504de26e849d1c4e04dc29a8f5e8303163c63a40f181e228740c08a1703b6286c79083e90321076e50e8a2107de06460c88a048303127419e879d024b11fc50f40f181e20d0c1d081250302332c21c8f2123f207aa0c0c49d040e08940ed8181199e139c79083e90e6616d40244181862e178c3128ec5075e07541b88ddf030213543a84225882a10e47d18379199d076e63884391e4247e463a4125870a04940fd82f319aa1d241f786191b3e17940c081ce824b31cc1038323070a084463b83ef1aaa21fc20a91f881e303c409281db03d711fc66941db870e076a092c49d09c601947d881db197103c624e8c6d067a1e7463a409d89fe00d204cc055195101d626e84a1202208348bd8047845a0ce4291858c800f001c02383b30fae026404e8075004641fc55e89a9060a049203ac09d0132001c02387d701920ecc02a807501e20e6c1d980c90fae03c400085a70b0217e42c2861f070634fc73183e9082a0f141e789bf04ea39b44d9825520de090a078c5791bd200142929225070a0c740f58353044a09d40ab8f4f01e2069c0d68109009e2492112cad104aa1cdc5aa407586861f5c06483b31f6208944de8e4d00e908961128f29024201d2112d079216d027604c8007008e1f5c064809d004641fc52e8abd060a26a204ec7d70192)) (q (ReplayFast.packedGroup 6 0x13408b8017090a08e41b6426b890a08e41c74223845e088c63f40f798962c1c0268c2b045e09ac08b801701ed095e12b8255062d09ae2428c2b045e0e4c13c828504e209ac4418c470aba31321c9c45d125d0e3e1f38f40871b44a467e437997fe2e8c15f914f0c26075400b914a8447088c5c243779a8e44b45e0436f8aba3e620dcc1b923cd0db66408f13153d08e6065823886d7127c8814223823a1db46428c6b044631ea026d04100990d762ae838a809b01341ae8a2486c73c8421c91f886c30b0c8a8435d809a08bc1ae8ced195233bc3928c7a86bb01346214355893e03ea1a7d0e317c90d0e011833784aa49ea196c2bf22150ca612a8a9486470b04885431d95f6001c585404d845e013218bc25917a1095e53b825715350c5600f8abc8627265c00f8ac086232a4400f8976852f0a5c60142dd85ba2f620e6c1fb03990c161c3864885cf180c57b42e380462b0a15bcdf912090ac649e801b15850abe6dd8922854f374c48d42a3a0ae3bca150c61303aa452a14cc35513cd096e0fd82c103990136102804c849b00644be4215842a246a0f4d08d03d2255a08ccbe9003a249a03aceab178d013603a89bf023201a403a87770099046603a804d13ea279c51681cb142901d602680750232093403488f50036296a126c11900ea01341268b3d002e09dc8a581d523e62c62126cb07023301d40348119009a090e493801b1551055e49380191305046603a8069023201d48a68edd00990466626807500d201d408c893b009a006c560411984f2055c48d804d0036090c08c8a708487013410ac01912ed01d60268075042908fe13b8187031e388442a421595ee008c52e41cb84ea061c0c78e2121e501d6026821520fe01d4602876717b101d616e876700ea340a0abc1570586072a10ac86b0099072e212908082cb09dc8a5404d809a059410289be832b17642f4910082cb08fc0268165142a08248734165847e01342c0824d02ca2882026c22f040a0654026823f0b0219b459c8b3d042a2cfa0cac195090e013412d8b24832b08fc02685810bb2121c12d8b3d23022c62026c23f039601342c085d9032a09ec65841959cee0692026c23f0b02176486e824b04ea44ec026819518fd07c68388ea10d79072e11f804d039632c46358e5522e5072e13a85810bb2437412581cb190606560fd819520e1072e2c081658d0a176404d404d845e01320aec5871b5501360ae8a15090a08fc0ae816503e201346588b25062232b20b2c1f1067a13940b2415d890a072c0f8815d009a08fc4df8a29145e44b450341cb890a07c40ae8243047e01340e582750531072e57f81cb15e50a66873913b03f62f82121c04d047e030459e919d19f505760f8833d02b907c624282431c1a0ffc0f8425b87323832121c2870506096c11f825f04ea090c89d85810bb245cc0608be084b7096c143c38d15ed096e12d828386462fa204dc27b1d82026c879425f8532279a12dc23f049b16042ec8275034a07cc1cc82d4848744ec66a8d351fc6308a08cc029023108fe619822f047e0814583423f985603de62682e1225101a607b833d004e01a400a422b866e08aa114c22917b1059e1a08166847b12748bd423b881e23ba003c17b000d05c60b885a284731394933422583562f1a0aec4e502b9088e21287be843b080c475420797fe2214601420587fe121470681f1819211541e341cb96062c044db82c1070e22120e1c0a503a106ae23f8c4883530dfc15140d5a4260742069c0d51c460ee40698d8c8323186c6a585af0dc106061f9827521ba3a6c06b8ec882f33bd41744163826223a20adc0b920ba0cd48e88e07209905164c18131124d03e621c815e81e30a1c28e40ed8be63b9a04cc1dd0bed012e36c860f1059001e07680230132012c0038a9f050e084c0658aba8103120c07d400781da008c00380990102012c00980f10426031c52e8a9f04ea0fc4158847f157a04ac83d40f180460a1c54f40ed800e0264040804b002603b40788213019603e42c085f9213644dc7b682a681f3012c0408099000e03b407881cb042503c607c851d01e103e63eb82e681e322cc2c085f90b0a187c84e827521ce3d3c0d581a9116a2a7c63f8255070605a469f82050486398c30b83ab07da0adc77240ed800e0264040804b01da084c06380c105ae2cf2076c42101da14746414007800e008c14140b59576095439b8cf4800f012c0788213018e0264009800701f21284241812b028a3a0c05a847f03e62cec11e8cfe828b2ccc17190dc81f3004c07c8191090a051423f913f1675051686e825502ea2af207cc31518f103c604c8081009603c407c87d7028a008c84f8a9f1a8e2af20a2c145045e1f5c10f81fd19bd05161178c7881f3001c0258081013203c463e80f90046007466e909f126a351c87b8cf081f311fc66e848519e6450c2c085e918fa453c23f8d3d02c503c6078801d050e31e4242900d1c6903c611d823881330c8c0258013025631ac554817919590206112804b002604ac04c808101f201540a280130256339c06480f081f3015407c8055028b084c0658ce681f303e406481451e663b9c56581c30bf105165508b1d0046093207ccd211e663242078cc971a4e351c5a5408180aa012c04c8081002604ac63d8ce903fa33b41f78277034a15ec2eb82b30446) (ReplayFast.packedGroup 6 0x139c09641678936120c0b38283178e30143928c02881f2bf40268af8881730143948bfa88130d04096440783aa431a200c2bf01a90ffe6d683ef06fe1dba1dfc259077d03160628a2c87ef187c34383f687fb19fc0eb43fb89ca0c5a0a9c38502a50fde1f7904f03ae3c1a1f6c3851cc90c362de8d670619062e2f485f9048e062c0e843e385820f1e2c08f2d0bf2315a1e2c4150f810c366c182c3084639ac124830d0251073e05581cf011e076442c43c3803a24c21dfc3d90d590ed601089988757013463c439b8056302209ac16102690e562108035079e37141dd83710c7244346f0438b80863062179c42521fa0dc4179436d8f0632c21b4c04317fd0d56740836486071db410d8a9e85e7001400582c50b16408c09342df86da2fba16dc02b180d0ad61608cfc853f042c433425f80fa0bdc82641c58706071212bc3f51c9a3aec88942358172009482e420384aa1ffa0f0c3f522de404a021c4b7008502be242836a815b1954235404386ba08bc135804280f310841d5404397d2010c117823500f22f6415180ad120e233409b8914815b16042bc85e90cda165c05783870406442c7628093033e0ad405640af893a097a056c0af015a0e1c7f581e10bda136a03cc23500f22fea021c22f067a08d4021825717de29ec4858b63178a015474a8bed0c7e17fc242807f17e5095e021822f046a0db412b8b6106aa2f0c02a82df17b9095e11a822f06da010c14f8213090a0afc19e90cf0b0e17ec69e824700fe095a14fc48524562fea021c2350a4a0474021889f113a242c08c8bd7178a07f42c08e530bb217a46f381a51afe06bc0d8830305b61802021c235045e2f641518057023a0db402182f3214644dc5e34043890a48ac5fd833d00fe2f1c0fe91370086394c14f828686bb00ac196c04d17f108d6117826b17d23014151832c81b7108c88782030bd2179c11a863d1ace0eec06d87fe86ab29e400d8908865b2f648908bc685d729fc00d890e845f00ac5fc42079ac648620f7c34101920baa0a9cfc3203a398a03dc3f504f601ec736402b8056054c06583b317fe2f648538be916ca0afc601827907ea08ba0a9cbff17d22ff45ec8153076a300c103827903de2d9415f822f8716342425f8e86840f00ac851822f178d07be53e819120aa34fc1bf907517f5054e015815317fe03241968bd882a72ffc015815317b1036606c8e7082bf0fd41ae415397fa2fa460283b518060b041ae855d0eea428a015cbff00562f62017c15302bd00ae10381ef005e00ac1b4820309ce2fa41aa8ecf07d21ccc02482b30ab63f821b4c29907210d5620a84390be20afc1094207805e0e0c0f78be9180a279c1608206865b2bdc5f48c05225a2f1a14ec017053a1d72144c49d09ce3b3c14483ca83df00ac1a081ef002e005402881e8838b157421281c483df00bc015838303de2fa46028bc70e0a42ea18bc78106820d52175c059002903e61a080f88513477c2ab83e682bf0d0421b815e82a70d0421b8152805f2fec144804503d200ba144c2a3005f00bc5f4415385120e541b4402b80562ffa038c05517f500ae5fe802b07060ed473d8c0505d6363a015cbd900e200ac5f68213062e2f2a015c02b008a2fa45b28973211a161419689e700b20ed41cd407197d22fec0a98017005f2f1c02a81fd223e3012015cbff17b200ac1c183b50546392a015c02b17f601c448689e716ca2fa41018389065a0afc89885e31a96165c0174071867e016400a801716ca16042f48be91a7a2f1a015cbfb005601c21bbc2c106b901c65fe8be915ee0fc4038907506fe41546018279032229f2038cbfd15ee0fc45f48c0505820d74601402b80e200aa03cc055178d00ae02d8153002e00ac1bb90cb087601e44b4402b8056054a1bbcbe9180a0c8c4f3407186ee0cfc088801700e20dfc72583b597fa0ec61f78c0280e30cfc088801702c2016c70d8e8503e601c47568e5286ef0cfc1bb40d58842006448f8f4b1aca16f42f480d4875f0e141a3c1fb033d071616281c4805f00bc1a343ad982e1c9460a419f8032067a017c02f01250eae0a1823487270b0c1c943a784ea41441f881908737127c83340bb87ea02ea1ccc01f0e590e4e2118da8871b107c897437983ba3ba211fd23f0ffd05de0bb803880eb01d4003836d04d608fc1bc8d03083e12148974379818201d211fc01d018224ea0d5c60b0a6101d61358075090a0db402681ab0e8e44ba0d5c4850355030611f80c085a70df41694377805604421b6c04d17fa0db400e804d016a31121b6c26b009a24d212fc06504bd0d6e16082a083570cf403f81aa862f30545ee8f3318210a8613a82a084e3161c877426b890a0d6c8044205800e2ff2026c205009908e61608d68845f2ffc5ec8f331805088e00f8aa881bf050c06f40f78672083a026c04d01ee32c2026c0f7009a2c920e5c6150cfa0e9a026c04d0396088c07b822f090a08e43c18cb3195a07f476087650baa0fa43338e36847303dc6354223986603de02680f703970fec74140f783962cf40e580f7009a09d4641822f0446045c00b823884470ddc67d41cb81ee09dc0e58223045e09ac0fe8b3884d73dac59f42239632072e07b8277009a088c0e58117002e09ac11cd1370719072e11180f7045e09dc3b6857b226a07f40e58378844703dc13b90410446)))) (q (q (q (ReplayFast.packedGroup 6 0x1db46c58ba681af16042fc85850c7e035c0b381a91a022b0c5d482691d9506a62c085e90b0a1a74160841f0352399211cca2f135208e45154317a1c601dc67242ab99d633bc55c82398582482a05bc483001216042fc85850c5a3c7c05684e9047206cc087876d1ca602dc79642398b0217642c2868704ea026c8948d0283672cf459d91fd14b9043e002816109da03fc1e08087063e043a0b3c6b91c122cfa06bccf719e608e455d40ad9f1613647a190188033006405684e3067a47ba056c01901ae31ac275801901ae055c0bd8cb3155222e445b8983015a059c1e440ad8b0a18b445b88b9009a32ac0b780ad242d035e06b824d02f62a7c0268c7d09d606cc0ebce55055a31fc24f91a7140e43e464141b3916a32144be88b318f6107c2c2863f0c5a38241b280ad87a60f5c1b980ac81af3b7427580d702f60ab40d9899913260b040fe8d9b132d06ce15685810bf206cc18b40d79dba05ec06b85810bf213ac0eb81b306c60aac18bccfb085633f2155c48705560c5a1b1d0e3026e340a155c04d1d060aac8954317945e0e3451242ab873a3ce20d9c5810bd217642c2866f03fa35fc6f38e53233e069424081df03b20b0446281b2851333f41c68ce883af16042fc804d19ee0b046c58cf48103128c04040198032075c2718c6b130622dc45c8ca702ae13ac0bd85810bb217a41448341025a32b40fe8de71a7635fc7298481035e06c40ef85508513161431f8035079e32ac7bd8cb083af0064659801918d6260c45b88b902ae13ac0bd8167195a075c65580fb868203ea0ebc17b09d622e445b8c6b02ce32b42c286870c3e329c65883ef1e0e075c72541938ca210ca0b3c5810bd217640fe8d7f1bce394c0ef81d9090206c415e8614803300640b3895712fa3a540c9416785123b747a6863f0b0217640b3807380e6320a0b3cc79006a0f3c00180050012059c095837118fe320c0b482771ef631ec819840a85133d340c9c62d1dba160401a819300e606541f081f58fae33ea0c9c003000a00240958167032640cc023419386e200d41f0836305123a94209416789c6127491485571bc2059c0c99176803300644be817b1dba035e4cc8957111622341608e53236a3cb40fa81f9049e094c6d8401989d605ec32980d700320aac1a084e5025a00642c085f918f210d418b8c830eda362a21acc7f116a00644598c7b082205a430b837306ea0d5c30842ab82f613ac328858511662a7c63c8c85116a31f41c98b85086631ec24f805b055510ce2c2863f1c1239941e983d70702193a06bc01901ae05ec27584810682139409685810bb208ec217ccfd1a760fe613b8d02847716042fc85850d3a0b046bb8e530a5e46d4139826f03ea07f437c8253117e185206bc01907f205ec27586550d1e120400c85810bf2035c561842b1581067655d8f7b1581035e2c2869d033a035c2c2868719ee340c1e983ef04ee1cdc28f8516833b00042d385850d3a18fc821819d19ee3dec681419d8b0217e41608d771ca614bc21741778476145a06bc5810bf200042c882c11aee394c29791b504e609bc0ce81f504a6035c0bb8614885f46d4139826f03ea094c30a43f982f613ac32d860719ba10bc66d8433156e0f4c2c085f90b0a18fc3808ce5226a362c1fc8faa885f10bc672443399ba336c0b78ce48863000c002903280830cf4255839d0081072e2c0866d0bd217640fe8de71afe15747298e49035e06c40ef84c1057a072a217c5810bf20b048718e531b1628dc0f981fd22d2345a216c0cb08720a22215c2771aed0c36186857e87ef07041fb4387870a0e1c66f442784ea35ca1eec57f0afa0b046b385e51bb10b9620f82c103a23ba46ad85e90bce18f434c83bb1f5614c4223840505ca0f742aa4419883232b220dc41f0582091c77485f90bea35642f28697242e0d9c8498531074607d42f7435183da10647e4423f8d1a08fc5c2420b86a2082a20cc49b09ba3e5a209cb9f19d23ccc676441198f60e0c63f440b9a7631f21fbc52320310f2665482ad19590ed62108e8b1e090eb60f6914d0792452a1aec1e3032d0d3e2ec8ee2868b33d48c08a2685ff016438f41cd857e073216fc4611c4d043e02b810e80cf019c87e41c9890e072209ac0c702690a3e02682de851b0ed46024167893a4572082c28d051d01d60bd80748103139404040fb89ca04b2048c9e7007700ec5e34071870e07ec88591370b0204dc17f866d14a6131201dc03b00e22fe2047c2771ae23c5a038c26b0546300c5ec813717d100f674a863f216900ee0b38bfd178e00f4038808f070a00d41e78d8f07de00ea047c3ad070a300c3948ff703f62f9a038c071007a023c5fd802b09060cfc25180fb17ae2fd426e83f71b42161c6fa8ea3034e075427c9018811f0d740478ffb08aa3d1a047c02b011e16141fb834f1851023e6028c030e4a08a201ec16717fa2f1c0478091007a300a048c08f070a30042098c02811f01c4205403d87de1d2430d8d8317e63b2c53d403b882200aa01cc3e904da00042c8857d1b7a02ac01c8345007a00ec0ce8109020a023a01cc26d003200042c880ab033e02440ce815522f200e2209c2771cd1102e205802b067e059c274812c8817059c5fe840b1805104603b8be4875b2fdc3948bf486bb0eb45ee416782ce2f62040c3410101059e1ae834102ce) (ReplayFast.packedGroup 6 0x285465884a305fd02b62c08195199607c411d8a1a80af044402b8b2b04f63b040f982568157017c65385850c7e32ac6598ca901d632c204ec98d003e2ada02fc05f013a422c4be409d80be00040138072811f3c3c58c407784ea0fc4069405f8002009c0e08ff9230a3eb40ea824b00be01dc4c981fd011e265a03bc5f71dd20acc03b82751e1e0a6c18a407780ee007c37c808f062501de0f88581032a2e8c5148fc71671017e00081c1230a01dc02f4093857e46d203cd185038201de04e800880e3009c03883dc80bf000402f908700e307043a6405f8002009c02dc58107ba17642fc8d811a0500f68da8db91e59002601381c1230a3eb413382a92031000600089270002248c0048001007a013476e88c91262016c002843112660e443eb8936807b00240008edd119224d401e805b91ce3bbc2c08d410bf2360449d403d9192239c76e8005007a24c402d8933055a24dc49d81fd226e04dc79988f711aa017c482405b9dba239c464803d1262001402d893703fa44dc03888f711aa017c03c890480bf058449d82771d0e0acc7e3832f066a0a048e3405b91ce3b7442b8939127609641ec8137030240ec46a88f70082241201ec0030b0a00f449984a50e3e24ea01ec5810bd23bbc6a085850c3e221c444803d126e05a46bf8d3f1a760dcc1ba81df03b20fac139826f0c1100f62c085f90b0a1a1c4438525096e24ec13b873707de21546c58519034a094c127821905761932004c00100110066081813c80133b74491893d058216042fc8d8b127500060048c6b0002016c156835f0012055c02680191552260c65783e519560f241ec81fd1d9200f41f484150f6e285410880bf0156211202dc00902ae161431f8001009a00645548983195e32ac6548ecb0bfe0fa45c8848519623a74592864106fe157c3ad819f1429002600480010032016c12681d680b70ab40268edd015e08242c0857921ce17642f48597034206940d8827704e6017c5168345132e2b0446088c3077e31540ef81ce8013000400c8009049a035a004cedd0b0217e4004805b00be07c44d491fd1459016e2c085d9009a0d1402f805b04b203fc8da82b30159017e515813719fd00e653880ff1749002676e85810bf200246758ab905f6436a004c04d1dba16042fc80390bd2161424290cf225e105400485810bb2017c37c8eb51581017e2c085f90bb2017c13b90db2496069202fcba7012633fa01cccf3157647f467a4009873a0b5470382d2800300040ab80090032329c554898318d632bc01c8ca900be28546588399195610c40f8405f95523bbc6f48cb1073232ac861805f216d00e66358ca7195e160401c8cab0fae32b40ca8005072100e6554872f1961000600c80091dba00e405b85810bf209a4000810f0236096402dc9a9026e2b02000c72300b641d421d807706fe00044ab8347135100062c085f921b6096413a91b505660004850831b144d02de76e80d7016e2adc09c8a71229e2b0209cc7230d4a41d421d8abb0df20dfc7288e531d5e297205bc0b701fe043a08dd1b50e6e0afc5d340b780b21c8c352843b00ee024e12c858121ba46d41598e7f16722cdc056819480ef1c8c252899519c233cc7a6871f19fd00e676e80770b0217e40498c7b153e320463c897d140e096486d8fc321ba00e458c40938af2165c2c085f90126046c12c887121b6437405b8b9f12d62b9c5ce89d300723f0a08dcab912ae2adc1d789a8816f15e42cb809304b246d41598001071e02da000c2590e6e15e42cb80010b4e00f41ec841520c603940a0813902aa28b40fd92110d7902de7688a271322067c4b38ce6815b001400180010b4e00f41ec83c4812726545158ceb19c202ac0fd8385012501de03b8edd01ad01de76e85810bb217e403b80ad016e03fc7828a70815b0014056810f01fe2ae455b8a710722453c0fa410f974a453c67f40ad815a03fc55c89571576100453840ff8b0217e412c88710e6e2e9a056c99519d633cc2008ba480ef3b7403b8f0f015a16042fc85d91b022b02056cedd0b0217e40d98edd0b0217e40638161015a3b742c085f90bb202de6c08cfe80ef0e3c76e85850c7e01dc55f8ab71582067427b873680ef3b742c085f902f602dc03b825921ba06ca05bc0051dba16042fc817b02c201dc056c25921b646d413682b301fe046c7e340778b0a1a1c31f8ce119e619543478cff04ee1cdc1f781771ef5002605b8c6b016e055c2bc8de90012329c554898300ee042c1ef8cb080ef32cc45b88b90af2165c2c085e900ee1d6c50a8e531ede481415e82b90362073a03bc8b7117232cc11d8cad039632c2004c0b702ae006400481f10b0a18fc6598aa9130632bc6548a1504720aac08b8caa801302dc0ab85810bb21614343863f003200246538cb3155222e445b8983195e32a411c8cab055632c40e58cad015a01dc04d812d142a043c59242ab99661db45c884251b51046e19a811a84d3320454f90db04ee320a05bc0b7049a006406b4239883e42d206bcc81153e096409240b79dba006405b82390b02176406b842e847308ec1b1823884770e5c8008457219102de76e8019016e059e2c085f901ae340456183f921b5035e2c085e902f60b0411d9093236a120412c86f8816f0aac2c085f9062e08e405b8f0f1e0a059c24180ad01ad059e1a081b30222)) (q (ReplayFast.packedGroup 6 0x5264fa81458002001c048413d80361caa09cc0531c3904de1e7803523a504d60008054824b010c5e7411b89ce0f9c1e541198806474c0fb8810821f10a480041038e46311207fc00104ea0244164824481fb001c06cc00117b1030e0008c04817f07743f98040817700045fc800719c902de00f803c80f30ce4116823480b30b8474c4051817200940288425058a0162020c0bb0082012c50a4041809209ac0248041009a02ec0038cab1966000408c80791eae32a203cc41f00f202be243912e808302ec178898303ba01048388a1480830124020826b124d010605d898303ba0bc4024804d000e32ac65981ad0b060edc5c88cad079232c402080af164901e6242836b000e05d4144405f82c626aa02bc3ef1ef6154c6c783fd0c6d01260248a1500020244025c34d04fd012602580bb00ae0124653800700f21db48ff89830e1a32b402f818702e901e608e807915521054011900103d501260248caa80af02ec003804b00ae329c6598ca9083e01e4162841d195a32c424d848307fd01e685783f1241e2aa202bc0bb000e012c0058049198232dc6688aaf004616042be85e90b76189c05b8aaf004616042ec800500262e5c02b8cce80b318d40a0812710da16f40ea862906a9012e02480bb1956329c0258cb1093e016419f82ef0bb208ec65681fd1bce3c540d68144809700046558007196632a420f804b02e632b2025ccab196632a420f8085096e137404b8119003a0084178814500f202e402540bb80022fa2057c41f0416061c8d040979cca16142c0837f0c5a17a405781da811f0004109407980f210f2024c3410002023c2728cb1194e2fa40038cb30092020465681fd01762c940f7802f002e1da4729404980022fa40038cb3196232a40968cad06da07f405d8097038a0124592826d0e72084a05bc425058a397c7b79099025102b613d8581069e095a047c00105050026204822e8003002409780008107128c1cb82ce80bf32cc65687b31721016e49e88f7126e44b4491400181fa0002023c4230b7e18f406c81268013016c55c800900be3f24023805b015a092c026833d090a01fc02e817b153e2b0c20d8aba808f00240478047011e02b402d805f00520174041408f80be07b48078009011e046c245823c811f016c056805f011e2ada041ca9f1586020c55d408f811e2a7a02fc05f015b016c554408f801213941a083b300522b0c16082a1213e05444d4815d0139020e00484eb02f6106c6dc82e480b7016c6548083015a07b40148164810733b402dc0ad1f92092c02d833d0012121403f826b010602dc8a6808f005205ec05f8c85047e2c6205fc05d0836024c061408f810602b402d833d0012121403f826b0036023a05bc029067a0024242807f009a3b6463e83dd19ed020e004805b067a121403f826b0486020a056c0fd00b5023e0268029124624d4081868d076a2412041c04d19560e34659405b800200a40f6808302ca016c67640839952016e004800100b612742ab8035201e07b4258848b02360f82039c029037e078c07f819b0376098202dc00122ca000401480ad00b602dc63c405b800245940398001015a020c02d8c8500e60004056808300b622cc63e88b500360024275817b0325016e00d802900b5020e491805d02f624f449a9127083501ce05680010052023c041810f003602fc039408f8052040c00d805b011d02fe1ee80be821f235449e825b1245040e49e88f706b6248a056cca7000231ac8b28cb3117222dc00484eb02f6090c0568193195502b600484e50682090c0148581032a04b4656409d870a187c31682910cf101e602980b9073e0522000c05f000202b403c4001813a32b40568001021e31aa04ec0fb001101e603c8c6a80db007c03640399dba09ac04e400980720024097805e801331ac01c812f001103f6034800081070d040414039826e3f24807824b01fa00e40e082af024903f601c8c6a81872ea407e8b3e816f24c487d8ce4807304dc01480391f92403c0f6824b246a0a9413382f7016e32a40e08103208e024c0298b9e816f3f2480782a504ce0bb417b824b03da00a40288139020632a48a68b35026a024c5cf40838192054201cc0b7026e030c80781c11f92403c1528267049600a401c904900a6020c0e687770125020e15b81f113a500e60148fc90496403c152826705da07b417b805101060dc40ab813d026a00e20abcf050126356481c8ed880730adc01c413d80520eb2061c137201e0704061413980a241aa061c0290486030c0f88a1481873f2480782a504ce0bdc0d381ed0052014404183710af2160474b8d41032a0dfc0d081f305aa32b205bc0b722ca04da05bc137016e3f2480781ed093a046c152826709160be425840b7826e403c0d38351027202dc55e81fd1bce17542f290930562030a05bc0b70036059a05bc029016e45b4160893c8273090c7e4900f034e07b40618418826f002402f8c6a8237127479140098002017c0568009021f009c87f400980be00040048cac8207373c49940ff80520d72075c4210251035e24f91a7145102fe0f88a2e816f0d4449b40af86e2485a055c33b03ca06e2037c029038201ba03cc0ab00be00040138581032a01e465640ab80be02ac056c223130502ae02f80ab194e017c0008027015a00040138581032a161402f81f1195a) (ReplayFast.packedGroup 6 0x91a023c0a1152202ac0508c4d000a3c1415f80470b0102ae0508c328147022c05080a31866022c0508c4300ca031c5ba80a1000a0afc2108f0521e216fc2c08a91214a0eea051cbc7014301040008065018e02845388b65000e1db410d40a1808200040508a7d000e14741288ac28143010415f80010016086c048802b01422fec09a9001072e1d2c602845903e60e4c051821f12e602e415140a18002010415f821b0842027e6c38c02812f0004620408b80ca031c5ce8ca7156e310400080bb17f2080c13e8ef4810f00146f6407f800a09c2032c06500e700045834065964a2bdc58380c11679016603a80c1168900fe8fb803e80330164626835f076604dc00c8c3280b330ac7308c41067a1084162821d06de27d434d869d02a216fc6ac858705e501568678c428033310c7e480191856092c81d8b74805304bc0008c411f92092c625804d188a30ac01488af1886022c5ba82bf1e0a091c210903b0b7e35642fa812906ce35f41b283d107aa179442581d2806b0cc419c820d010d009627b801b00b230ca00fc03500aa006402b802521a2312c1f78977076604dc00f8ec8804b00d40128c3280af00d402a8103003101566198035806a000402a87d7040901560008007006a0a3c21682da809300040248bd6806b00e400380010a4a2fa4486826b017600ac2418035180500e60038001180600040038525093a00b45f48039017600ac241803584ee0fbc02b8061079e17cc01a8f1709ee300201cc00100aa001c5fd814500ca12146008c03054600042c0912f0bf210540ab8d8b1d5e2bda00ccc43004a30ac00c8415087204dc01c401980fe01cc2a3801910d64594153407380fe0b2c1668073003221ac15381ed037a02aa039cc4300fe0acc04b8b07059a009401a83cf013e3114812807310d5027e8fc8f20812f30ac012800d054e161400c8f2d1ca618b40ea81f31bc20dc474b921d06fe391c4fa407f92ee007c03f8c2b012e00665488c4904b200942c2857f236a3a6431f85a9056609b404f8f41026e311483180e5077204240a083e9003240945834019818e006204fc3e50196046a04bc54705663cb40ea837d1bc101fe6218439026e10540128c2b007331141dd86390bca189c1b3836506fe0e0c1b881db188d007e00f8a90804b022c620804d067a025c03f8c49026e09ac01c8c451522246c12c85dd160e031c09e83e90049025e2428c40811731048688c4300ea022c5e3833d0271022e620826b009a031c6228a9112362c1c77e8c4a8113086c54e408582160384766407d978e47fc4bb4079808230d202ec4071ff1003600681228067070479740258afe16a474c8f9301c5003e098800da2ca01e401984b7012e0d0419e805d005a003404280b91abe003c5838403050a07dc40187cb0daa0ea4059859f0d52009441584c70c1e2082012c30f0aca09e4619400f80f2003400780b922cd0036044807d00f200cc009800f08ea11c4012808b06660ce426f828109a208ac22e800c811701f403c803308ea11c404584d1064e0832045c4dd0065022603e8097068227d403c833d080607dc23288030e82023404487950daa0c9c05e820c80fb025c03c803308ea11c426984cd1b4e08c42e1820d06320cc41a089f501220cf419f826300fa100c0fb88030f961f943d7824102320e1461a407d864a0c641a0801308f2003c23a833f08e2041c229813f0a92022c0a78b790fd21d1408f872080f301e416f803280f3118c01980970682004c0078079073e11541f080911b4e04fc18c82d1041a404419c822d04c604dc07b40798066009419f800f012e21ac238808b045613240f9837f002611d4238839f029a27d42e18d61022500ce04b834100260cf4007833f004a01e41d080b9014202d404f807d0456083c0ae8bad08b6041c1f08033022901f619e833f00f20e84050809f068202d405c8097024a004c007802501de01f40a5826308aa0f8409f81631d2204dc11680f681df0cf419f80790742028404f80b50026003c0f3831901dd028619e833f074202e40078463014101e604b8161001e009405c8d5f01460c94107822b1d0a01e20b0c211067a0cfc1d089f5188608241c3878e82330ca461b4115868211e419e85070231044e0838b0681ef1eac3af817d0ef1025e04b80c5808231aa05ac33101ed025e04b80b902ca02d408980c5022a058422f816706820cf419f8bfb19b6339c676800707de10f45b5881c82cf0d040b0833f08e2022c009816708ca10f45b5881d10661f3c288829719ea0c34681416786820cf4292800701fa02ec6018bfd057e10846c341158026003c051845b020d02d605c80b4818b057414040b5801e05ac38580a2812f024419f80970656045204bc341028a0cf404b8a15194e32cc65587291961025e0488145067a0cfc05a81670532288c51780c5012e281a0b3c33d01820a5c67183ed1a0502d61a09085016905961a0833d08060a140b2816702ca0d041428b3706820cf4201816882cb2cf41a08285067a100c0bb8173197a09d40b287ca82ef0d0467a417387e21f2c13a8cb082d32ccc1f782c70f95059e1a0833d04f61f2c1fa83f319b905961a08b3d19ea0cf41f88ce2806700cc248905c82c70c6432382d082bb003c18f8321014103165178a29018a28920abc57f1b06476c13c84f71d31))) (q (q (ReplayFast.packedGroup 6 0x1fe0028146801f00140074077800a0f3200ac005002901d6002813e80db3dac020406b87860baa030c00b0639015e89b8040807f451c0204037a1c6010200cc7670081004e89680408017000462140058016014401f8019000a311c00983f1185600dc01f83b30032039c00f80cc80ab013c5ba4037989a0ddc62540138016312c005803f002631340028c4700a200641f983771855004e005803f18821214028801900261b446258c4908fe2f1c0348029042a055a009c00b188209ac621891b00260064005803f00a2312c170807507e635f41de86370c7e37a433f85fb209603cc28b8245052a0434278851f05b209743444013801600fc6218421003e2dd2002c00b007e0ecc00c800518820ab401b810100260fcc6254037801600fc0028c4104d60a9c15680af1885001601f800b1522014400c800507e200dc0098c4d1856015406983dc80ab01441708018802700fc0058a9100a20064009812b05c2015201bc00b006e30aa02ace19189100de0058a9100a22f1c018800b006e013e00f8c4c806f00fc1d9915b0031002e02a80370016176201bc055006e002e005800114fa2adc13590570b0100de02a8051003209d42fc8245000200dc0d1400b80a2006413a800100ae06940d1800b0bf2091401bc18514f9002e0d381f3003200fc1f8805104ea0014005861d0b620d2482a871901e60d4c1bf8155011a042401b80a7009e235202bc019007e0fc402882750bb2175c30e85b10c7a359c1a4905522d63edc1de8245081a0e9421f84f701410156028801904ea00fc02b83f100aa17646a086e480ab000402b80550056006401f805104ea0fc40c8834b06fe3cc202ac051007e00641d3827507e206441a583a50766039c0668055081a01dc2ef811d02da01842f983591bd235043108719034a171c8ec405780a2006413a800101d2015a030c051003209d47c84057803202445fc836904d63a0c77f890c80ab014400c8275007e0fc47db8d970c6e18fc1bf8de91a8217ec07a81a5046e03fa028cc6b008f0104619403f808e00fc0008057009a0064005805101222fac5fa907f0159014602380551551011e028804701b200fa028c055007e03045604047807e006402b80cb009a011c028806114e609f48a3406180aa0146023803f00020cb402b4047808e17e40308580808f015c065803f0002011c0288a6d1dce2a22030c03f00a2006413a85f30bea35042f281a3034e00fc000809100ae032c00c80e7000a002c151815b03d1014601f801904ea0144030806b05d217cc2fa8d410bca068c0bf906880d709d40c4818320d2350c0d14061803209d4839817902fa3d3a028c04700ae032c538404780aa00fc02b8001009a08bc06580190906011c8a38212808f00fc00c82750002015c065829707ea01840769082807f30cc03f803f212a29dc02382a7010e2a32023cff9230a075412585f7151900fe619805700fe032c026803f008e08bc48380510fae2f52028c09116be0b0c0288c430106400438b896e80a30b0c04884251b5225bc0288bc2808f011c48b8047054e021c035404780d6011c615406b81962dd2012c0250bb900fe00d8c330032015c03f80cb000a2f1c5ba88af115a00fc4bb806b033601b40cb80a9034e3f2a036c0cb000a002c12f406b83aa41cc615403f803630cc00c805700fe024c00280df028615f41258259049e094c04285950336066462483cf03aa069c2728d0b00da01ac01f850705fa111c058835704660f6c18086150c89024e0268c35009a2a4c0268bc9019601345bb8c2d057e00147828f2f1d1e070448e407f812601fc547409380ae032c049805514dd024e04980551519024e0bd80a280cb063430940578156015c5f78065155d015e02b80b50156006407380cd2122030456a405780ca006407380cd015602d413a80570716307c04982490be6350433f809b183902d60558a9700ca2f32055c0011889024e1608bde8117006c13a829f226a3d3c3788307035e14f202ac06500fe015412a80cb00462dd40498c2a80ff01940268ca71866032c5c880230032002c6588121015a2852032ccab04aa008c00c90e11d31015612a802321ba006600c80550002429c84f909b216e01940648007068633da02ac01900ca03246224047857e00140194019808e019400c80c500fe000413582a3018e084c02a836917f6120c8ab4055818e0004109826b00ea015203fc065018e006409a876d0002011c156836900fe2e14538908304aa09fc1bc89d31eae25aa03fc0190002011c15683690116012c03f80d68117000409a82dd190a0d84641407f80ca00640008047055a0da409a80c70eda3ccc69e85e71ace091c12a8ac080ab415c0038ab9066e33ba00ccc2b01162f1c0328c331522031c5ba804700fe0064156848300a900660028f050b7e0afc62380ab188610846c489770032312a055cc47090a004c1b589f501b6173462680dd1891022e0328c331522031c5ba804704aa30ac15f8099048e25dc2fa85fb0bca074c24281c9219e08247ab8c42808f022c0238c2a814322542fe408b808e31ac032804701b2001c0638302808f022c03280c701422dd404580a1008e05ec61980a390d62a4415f80ce808f022c05080a3178e022c0508065018e2dd405580a1008e002c25280051e0a0bbc62540b39b9a) (ReplayFast.packedGroup 6 0x4b427280c119fd00461a68036801330cc23f8c4909ca0d04096800c800b001400087d7009a31040068c32800b00241108007000a30ca004c4e7009a0022006c00b0056003400880191856246c002801d08fe31242728c4700be310c017851d16e90066006800b00560064005802b000e00340108cfd036e24f2010c34100160044006809b07c600aa008c00b005600440038021140e082451782c11b3628b2010c00b00560034008804b0033248c54f873d19050046006800b005600444fa8c2b188e3aac1048f15064625dc8148c4c802327d4006800b0056310c6158eab014200c42728c48801b004400c800b005600146158c4704123c544bb8045001a310c109886b00ed00660088005001600ac003820900321db42bd826d04ee28b4641808d19f50066005801100560304002800d145a265c1328c8280230064005802b0022001c00780210eda03048ff899680430064005802b0022001c08b8017078e05d415a40198022002c01580158182320a008cc2b001e002c015800512ee2a4412a837901320b045ba80f91899002e00283410002002c0138ff9230a00540ea824b002204445ba85f7185500467fc81d5000227d46158c47218e2ee4188835300dd002e0008c2b000205ec1a08c47115a22bc48d800b189a0b04008808312ee08547a58e53236a3cb42fc801b042e08040ef8d7709020a2c30a40118002313462389f5054e0c8a005c0011236311c273800b13ea08241c4819f12ee40a462182a70141002e273852500020d040418087042a017a002c019075600840058011003202a400280ab007e01341fd8b9c800b001402940238122400401540198022002c01080250002008c00c849f06f63d8c09a8275006632143b68eb3145d00ce16b8769030e109a012c00b002200840118135001e1c34012805a8033006404840238066000401182d7031e06347a88228804700040114033800204d414682d700470244087802a8023002c0088023185600cc626872316ea0afc03e4033858201f2011cc2b0042028c00580230066311c160815f189500ce1af8087189a27d43918b7520ee311a011c01100420d040118c4d09ce120c8c3402385820b846bb85f90027160400b803304290046008800f001600840098091185621ac8148c4d0582071c0444013825e002a008c00b025e002c8148c4d002602441518c2b00222a42009c00b0146004c00cc70d0055004e009800b003a11fc6158c490a3a0fec5ba4013801604bc8148c4d122e0b04483821b11c5002e009800b0145004e009800b004209d402e8057000a013489480ba800b001c0268341003a008c0028019159101660268701015d015e02e800100160134048800f00d60134000800b0026008413a858100ae44a42fc805921b629fa02ec02104ea0004009800b009a014c2c080570bf235dc02c90db1eda29fa02cc001009a01640038c0b01f60e6a02cc04d1a3a03ec68c40538002013408240138756002e0058c2b0042002c00980fb01fa31fc2088c8500f6320a009c29301b1002e005802100260164000805300561f5c602800100a600ac2418275058235dc2bd84270be617e42fa81f3034e352c33f8d590bca07840e18c1480a709d4029800701d202e202cc00101f600ac003802104ea016c02982d700b2003c146405981f6008402c800705c50166003827f00ae293a029c2c100ca44a2009c0130016089448d803580e246147fc8c4d0496075400f85f716e900c623f80350055004e621800b0042139407d803109ca310c623891b07060c4400789f504120274182859d0b0e2dd404a91312126014c62682b302aa10e403a400b8042002c00980fb004a374c272803180be311a012c001036a00aa009c00b0042004c0008c4900622a3412c8024806300840058013000231240188dd3006b000400d8c4d0126311a018c001189200b43eb8c4d003600041a8821480370b04000920b1521004e1128275036a03640098063036a036401582750fae02e40368d77058207cc2fc86131ab20292009c1b50076229c4528a8704ea006c74c803f0115002e010800b188609d40098031035a11fc6b78acc8063304c540801b21bd004e01080fb18f602c40098ce8804300c459a8b0700020a1c05e802101022c64583800100560b9c28e80c6804300c40108b39166a01640138085010200d41fb405981020a1a010cb19017a12dc018805900e600ac0c6818f030e3d440108061169900860108017010a0bd402e9029069a2c52043cc43010e313202ec1491391016602c80c900ba00044fa40c9896e00ac583827f137d016625b800f00b2009c0158a5d04aa257c0188099050e2cd4063c3fb15cd01660078031010a045c4b08b9f20e60774005802a806301cc58c80c7160e2bdc02c8341000e008c23f803109ca017c068403180622d6a063cb0714aa001c53582c104a20f1a02ccb070766000402c840e817b013459940b980022b7423f8a8a816b3cb461540b197f6001c6774079809a01e463640af98823acc51140ad81b22f0a055c04d044d02a6000832c814f003c0f440a3809a310202fc3831cc6017c7254077840e024c626405f87d2105403b4005800a017a04ec0050139028600281528137001414e4093800a0e42046c005061101160028044810f00148614085800a0562041c00502a1)) (q (ReplayFast.packedGroup 5 0x1600180070001000e00580018022004c023800500220004001812f18863f2412588af188a005412380b30bf217d42df8d590c7a002400f8b75001e0e540148c48801300146218c4d02020022007c4211ece1a04094812722b240e484b8405089e212a001c0010006005c6198a910022009c00080b712ed000e0088001001e000a00bc0110002003e00a8046801300140088c450bca189c34b81d103a6485c1b385330a6207541b884bf0a96458462340038022011c0008215016a00044bb8003042a246c0028011188622b46228f4b01aa17e434d8b751ca646d4124801f189a04040d5816e80070014008800112ee22bc4568c45093e30cc00a800f0012005c10a891b1e9600f42c28e531e5a46d42fc8003240e077c0ec82490e3e0c2c1458ff2802f004400080351865003e0008c33002a127c0088001055a311c03491a7042a003a00ac01105820afc02a4013978e00145fe8011008202440098bfb026a3014160849f002a0ab47128bff180610540fe85ea802b0044020801317f604d460282c1012200241178023082a3f4457b80850e96005c90d4013802624341358009002a0ec445188a11c22392c764813b082e0e042068622802b004c48680a70121004e0088041007602440168015011e0afc21088a30032005c009807f013e002200cc01100820afc2bf803f1aca448c8109007043e16f41d18447080a07e40b880ea802b0044016801509060104151801f0352301200ac011008200ac004826b002a0b0415f808f0086244401c80c2802b00440158009067a0244135809b003207f400a40199ca6004200ac011008200ac004833d012209ac04d857f1ace362c611401380021d72008c01101b230aa008cc6b002a002a007d10b13e9002e615804702f603c45ba886b0b02002c0c5400d831a063c774400b8582013a004cc41012e2fe40058c790082001c004400b812e2fe4620800718f20104380800b001e0f0c1e3400b8002024405d8011144500264c6870102662ada002c005000201340048c40800b00240268c7900160024002804d19ca26345fc8c41017e338a005c00900f200140268bf91882338c13b8059001e24c439e8ab680130064004800b001a0244000812f13ea00040028c4d185622b445789770582004c2f485f903a2074c6bb824703aa085c0ef81ff04960a2c0cd8615002e006c240400b8032001400e8001189a30ac00580fb18920d4403882150035007600c8009015a2f1c002809106822fec6028c03058209dc6c591290c2617e400b809b1ab2045c007808f00ce25ca006c10f00190066004804d009230ca004c009018a0034004834108fe) (ReplayFast.packedGroup 0 0xc0008051018200140288011000200341e340058022014400282c11a05))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28735 : (runProg 6 (evenMask 217) (s28735,get4 s28735 0) p28735).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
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
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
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
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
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
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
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
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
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
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h67 h74 h83 h85 h89 h98 h111 h116 h118 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u110 := (R u112 (R u111 Z2472 111) 112)
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s28735 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z4626,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1163,(R (R Z7105 u83 83) u123 123),Z1163,Z1163⟩,⟨(R u111 Z2233 111),(R (R Z7528 u34 34) u98 98),(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3589⟩,⟨⟨Z296,Z5592,Z296,Z296⟩,⟨(R (R (R Z1408 u83 83) u89 89) u123 123),(R Z7207 u74 74),(R (R (R Z1408 u83 83) u89 89) u123 123),(R (R (R Z1408 u83 83) u89 89) u123 123)⟩,⟨(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54),(R (R (R Z7649 u34 34) u85 85) u98 98),(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54),(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54)⟩,Z3854⟩,⟨⟨(R Z560 u67 67),(R Z6777 u123 123),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1572,(R Z7318 u123 123),Z1572,Z1572⟩,⟨Z2991,(R (R Z7767 u34 34) u98 98),Z2991,Z2991⟩,Z4106⟩,⟨⟨(R u50 Z896 50),(R Z6981 u85 85),(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z1978,(R Z7422 u83 83),Z1978,Z1978⟩,Z3325,Z4366⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4680,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1215 32),(R (R Z7126 u89 89) u123 123),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2313,Z7561,Z2313,Z2313⟩,Z3652⟩,⟨⟨(R Z347 u67 67),(R (R Z6361 u34 34) u98 98),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1445 96),(R (R Z7230 u74 74) u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u113 Z2718 113),(R (R Z7683 u85 85) u123 123),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3874⟩,⟨⟨Z622,(R (R Z6816 u83 83) u123 123),Z622,Z622⟩,⟨(R u96 Z1604 96),(R (R Z7341 u85 85) u123 123),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u116 Z3093 116),Z7799,(R u116 Z3093 116),(R u116 Z3093 116)⟩,Z4172⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z7039 u74 74),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z2026 u104 104),(R (R Z7446 u34 34) u98 98),(R Z2026 u104 104),(R Z2026 u104 104)⟩,Z3394,Z4422⟩⟩,⟨⟨⟨Z180,Z4737,Z180,Z180⟩,⟨Z1255,Z7151,Z1255,Z1255⟩,⟨(R u48 Z2350 48),(R (R (R Z7588 u34 34) u83 83) u98 98),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3708⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R (R Z6561 u34 34) u98 98) u123 123),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1484,(R (R (R (R Z7255 u34 34) u74 74) u98 98) u123 123),Z1484,Z1484⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7705 u89 89),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z3988⟩,⟨⟨Z671,(R Z6854 u123 123),Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7362,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3147,Z4232⟩,⟨⟨(R u116 Z1031 116),Z7059,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2121,(R Z7488 u123 123),Z2121,Z2121⟩,Z3451,Z4478⟩⟩,⟨⟨⟨Z261,Z4996,Z261,Z261⟩,⟨Z1351,(R Z7180 u74 74),Z1351,Z1351⟩,⟨(R u112 (R u111 Z2435 111) 112),(R Z7627 u83 83),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,Z3782⟩,⟨⟨(R Z481 u9 9),(R Z6750 u74 74),(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u32 Z1530 32),(R Z7294 u83 83),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u118 (R u116 Z2879 116) 118),(R (R Z7738 u34 34) u98 98),(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩,Z4054⟩,⟨⟨Z761,Z6924,Z761,Z761⟩,⟨Z1873,(R Z7399 u85 85),Z1873,Z1873⟩,(R Z3234 u47 47),Z4290⟩,⟨⟨(R Z1121 u54 54),(R Z7082 u83 83),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R (R (R (R Z2184 u74 74) u98 98) u108 108) u110 110),(R Z7508 u85 85),(R (R (R (R Z2184 u74 74) u98 98) u108 108) u110 110),(R (R (R (R Z2184 u74 74) u98 98) u108 108) u110 110)⟩,Z3515,Z4526⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4638,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1172,(R Z7110 u85 85),Z1172,Z1172⟩,⟨(R u48 Z2248 48),Z7535,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3614⟩,⟨⟨Z309,(R (R Z5991 u34 34) u98 98),Z309,Z309⟩,⟨Z1413,(R (R Z7213 u74 74) u123 123),Z1413,Z1413⟩,⟨(R u116 Z2659 116),(R Z7656 u85 85),(R u116 Z2659 116),(R u116 Z2659 116)⟩,Z3859⟩,⟨⟨Z565,(R Z6794 u85 85),Z565,Z565⟩,⟨(R u32 Z1576 32),(R Z7323 u83 83),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2997 u114 114),(R Z7774 u123 123),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4118⟩,⟨⟨Z900,(R (R Z6990 u89 89) u123 123),Z900,Z900⟩,⟨Z1996,(R Z7426 u85 85),Z1996,Z1996⟩,Z3331,Z4382⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4690,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u32 Z1221 32),(R (R Z7133 u34 34) u98 98),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u111 Z2332 111),(R Z7566 u123 123),(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3666⟩,⟨⟨Z353,(R Z6393 u123 123),Z353,Z353⟩,⟨(R u96 Z1452 96),(R (R (R (R Z7238 u34 34) u74 74) u89 89) u98 98),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u118 Z2775 118),(R (R (R Z7689 u34 34) u89 89) u98 98),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3880⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z6830 u89 89),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1608 96),(R Z7345 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z3109,(R Z7815 u123 123),Z3109,Z3109⟩,Z4192⟩,⟨⟨Z990,(R (R (R Z7043 u34 34) u74 74) u98 98),Z990,Z990⟩,⟨(R u48 Z2039 48),(R (R Z7452 u34 34) u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3417,Z4442⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4909,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z7157,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2360 48),(R (R (R Z7594 u34 34) u83 83) u98 98),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3722⟩,⟨⟨(R u65 Z447 65),(R (R Z6721 u34 34) u98 98),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1490,(R Z7264 u74 74),Z1490,Z1490⟩,⟨Z2823,(R Z7711 u89 89),Z2823,Z2823⟩,Z4002⟩,⟨⟨Z697,Z6885,Z697,Z697⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z7374,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z3157,Z4242⟩,⟨⟨Z1044,Z7067,Z1044,Z1044⟩,⟨Z2133,(R Z7492 u83 83),Z2133,Z2133⟩,Z3462,Z4490⟩⟩,⟨⟨⟨Z267,Z5158,Z267,Z267⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R Z7186 u74 74) u123 123),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u48 Z2464 48),(R (R Z7632 u83 83) u123 123),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3822⟩,⟨⟨Z518,(R Z6755 u74 74),Z518,Z518⟩,⟨(R u32 Z1534 32),Z7299,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R (R Z2942 u89 89) u123 123),(R (R Z7744 u34 34) u98 98),(R (R Z2942 u89 89) u123 123),(R (R Z2942 u89 89) u123 123)⟩,Z4070⟩,⟨⟨(R u111 Z766 111),(R Z6935 u89 89),(R u111 Z766 111),(R u111 Z766 111)⟩,⟨Z1919,Z7403,Z1919,Z1919⟩,Z3252,Z4308⟩,⟨⟨Z1138,Z7086,Z1138,Z1138⟩,⟨Z2189,(R (R (R Z7512 u34 34) u89 89) u98 98),Z2189,Z2189⟩,Z3524,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4652,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1197 u83 83) u85 85),(R (R Z7116 u85 85) u123 123),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u48 Z2260 48),Z7542,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3618⟩,⟨⟨(R (R Z322 u3 3) u5 5),(R Z6127 u89 89),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1420 32),(R (R (R (R Z7217 u34 34) u74 74) u83 83) u98 98),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u116 Z2674 116),(R Z7660 u85 85),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3864⟩,⟨⟨Z590,Z6802,Z590,Z590⟩,⟨(R u32 Z1580 32),(R Z7329 u83 83),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z3018,(R Z7780 u123 123),Z3018,Z3018⟩,Z4138⟩,⟨⟨Z920,(R (R Z6994 u34 34) u98 98),Z920,Z920⟩,⟨Z2016,(R (R (R Z7434 u34 34) u89 89) u98 98),Z2016,Z2016⟩,Z3351,Z4394⟩⟩,⟨⟨⟨Z158,Z4706,Z158,Z158⟩,⟨(R u96 Z1236 96),Z7138,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u111 Z2336 111),(R (R Z7571 u83 83) u85 85),(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3675⟩,⟨⟨Z365,(R Z6433 u83 83),Z365,Z365⟩,⟨Z1463,(R (R Z7244 u74 74) u89 89),Z1463,Z1463⟩,⟨(R u118 (R Z2782 u114 114) 118),(R (R (R (R Z7695 u34 34) u89 89) u98 98) u123 123),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩,Z3884⟩,⟨⟨Z654,(R (R Z6839 u34 34) u98 98),Z654,Z654⟩,⟨(R u96 Z1644 96),(R (R Z7351 u89 89) u123 123),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7830 u123 123),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4206⟩,⟨⟨Z997,(R Z7050 u74 74),Z997,Z997⟩,⟨(R u48 Z2050 48),Z7460,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3428,Z4450⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4929,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1312,(R Z7170 u123 123),Z1312,Z1312⟩,⟨(R u48 Z2364 48),(R Z7601 u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3759⟩,⟨⟨Z472,(R Z6736 u85 85),Z472,Z472⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z7274 u74 74),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2836,(R Z7717 u89 89),Z2836,Z2836⟩,Z4018⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z6897,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R Z1817 u67 67),(R Z7381 u123 123),(R Z1817 u67 67),(R Z1817 u67 67)⟩,Z3181,Z4260⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z7071 u89 89),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z2139,(R Z7498 u83 83),Z2139,Z2139⟩,Z3467,Z4498⟩⟩,⟨⟨⟨Z284,Z5241,Z284,Z284⟩,⟨Z1369,(R (R (R Z7192 u34 34) u74 74) u98 98),Z1369,Z1369⟩,⟨(R u113 Z2513 113),(R (R Z7636 u85 85) u89 89),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3826⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z6766 u83 83),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1548 96),(R Z7307 u83 83),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u50 Z2961 50),(R (R Z7750 u34 34) u98 98),(R u50 Z2961 50),(R u50 Z2961 50)⟩,Z4082⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6948 u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1924,Z7410,Z1924,Z1924⟩,(R u48 (R u32 Z3280 32) 48),Z4322⟩,⟨⟨(R Z1142 u85 85),(R Z7093 u123 123),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2204,(R Z7518 u89 89),Z2204,Z2204⟩,Z3540,Z4550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4670,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1206 32),(R Z7120 u89 89),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2301,Z7548,Z2301,Z2301⟩,Z3645⟩,⟨⟨Z334,(R Z6287 u123 123),Z334,Z334⟩,⟨(R u32 Z1430 32),(R (R Z7223 u74 74) u83 83),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u116 (R Z2678 u114 114) 116),(R Z7666 u85 85),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,Z3870⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z6807 u83 83) u89 89),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u96 Z1600 96),(R (R (R Z7333 u34 34) u85 85) u98 98),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7793,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4154⟩,⟨⟨(R Z933 u114 114),(R (R Z7000 u34 34) u98 98),(R Z933 u114 114),(R Z933 u114 114)⟩,⟨(R u111 Z2020 111),(R Z7440 u89 89),(R u111 Z2020 111),(R u111 Z2020 111)⟩,Z3385,Z4406⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4726,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u96 Z1244 96),Z7145,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2340,(R (R Z7581 u83 83) u89 89),Z2340,Z2340⟩,Z3701⟩,⟨⟨Z380,(R (R (R Z6495 u34 34) u89 89) u98 98),Z380,Z380⟩,⟨Z1475,(R (R (R Z7249 u34 34) u74 74) u98 98),Z1475,Z1475⟩,⟨Z2795,(R Z7701 u89 89),Z2795,Z2795⟩,Z3976⟩,⟨⟨Z667,(R (R Z6845 u34 34) u98 98),Z667,Z667⟩,⟨(R u96 Z1652 96),(R (R Z7358 u34 34) u98 98),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z3135,(R Z7852 u123 123),Z3135,Z3135⟩,Z4222⟩,⟨⟨Z1027,(R Z7055 u83 83),Z1027,Z1027⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7472 u123 123),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3439,Z4466⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4979,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1317,(R (R Z7176 u74 74) u85 85),Z1317,Z1317⟩,⟨(R u112 (R u111 Z2431 111) 112),(R Z7611 u83 83),(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,Z3764⟩,⟨⟨Z477,Z6740,Z477,Z477⟩,⟨(R u32 Z1520 32),(R (R Z7288 u74 74) u123 123),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2865 u52 52),(R (R Z7732 u89 89) u123 123),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z4032⟩,⟨⟨Z745,(R (R Z6915 u74 74) u123 123),Z745,Z745⟩,⟨(R (R Z1844 u34 34) u52 52),(R Z7395 u123 123),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,(R (R Z3207 u110 110) u128 128),Z4274⟩,⟨⟨Z1098,Z7078,Z1098,Z1098⟩,⟨Z2146,(R (R (R Z7502 u34 34) u85 85) u98 98),Z2146,Z2146⟩,Z3505,Z4510⟩⟩,⟨⟨⟨Z291,Z5416,Z291,Z291⟩,⟨Z1376,(R (R Z7203 u74 74) u85 85),Z1376,Z1376⟩,⟨(R u113 Z2518 113),(R (R (R Z7643 u34 34) u85 85) u98 98),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3830⟩,⟨⟨Z544,Z6770,Z544,Z544⟩,⟨(R u96 Z1558 96),Z7311,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2973,(R (R Z7763 u34 34) u98 98),Z2973,Z2973⟩,Z4094⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6969 u83 83) u123 123),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1950 u34 34) u54 54),(R Z7415 u83 83),(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,Z3319,Z4344⟩,⟨⟨Z1159,(R Z7099 u83 83),Z1159,Z1159⟩,⟨(R Z2214 u47 47),(R (R Z7522 u34 34) u98 98),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3560,Z4582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4628,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1164,(R Z7106 u83 83),Z1164,Z1164⟩,⟨(R (R Z2239 u108 108) u123 123),(R (R (R Z7529 u34 34) u98 98) u123 123),(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,Z3591⟩,⟨⟨Z298,Z5662,Z298,Z298⟩,⟨(R (R Z1409 u89 89) u123 123),(R Z7208 u74 74),(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨(R u116 (R u113 Z2602 113) 116),(R (R (R (R Z7650 u34 34) u85 85) u98 98) u123 123),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,Z3855⟩,⟨⟨(R Z562 u67 67),Z6778,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1573 32),Z7319,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2993 u114 114),(R (R (R Z7768 u34 34) u98 98) u123 123),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4110⟩,⟨⟨Z897,(R (R (R Z6982 u34 34) u89 89) u98 98),Z897,Z897⟩,⟨Z1989,(R (R Z7423 u85 85) u89 89),Z1989,Z1989⟩,Z3326,Z4370⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4682,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u32 Z1216 32),(R (R Z7128 u34 34) u98 98),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2314,(R Z7562 u123 123),Z2314,Z2314⟩,Z3656⟩,⟨⟨(R Z348 u67 67),(R (R Z6363 u34 34) u98 98),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1446 96),(R (R Z7234 u74 74) u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u113 Z2719 113),(R Z7684 u85 85),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3875⟩,⟨⟨Z628,(R (R (R Z6819 u34 34) u85 85) u98 98),Z628,Z628⟩,⟨(R u96 Z1605 96),(R Z7342 u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R (R (R Z3101 u108 108) u123 123) u128 128),(R Z7801 u123 123),(R (R (R Z3101 u108 108) u123 123) u128 128),(R (R (R Z3101 u108 108) u123 123) u128 128)⟩,Z4182⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z7040 u74 74) u83 83),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2032 48),(R (R Z7449 u34 34) u98 98),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3395,Z4426⟩⟩,⟨⟨⟨Z184,Z4743,Z184,Z184⟩,⟨(R (R Z1275 u9 9) u17 17),Z7154,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2351 48),(R (R (R Z7589 u34 34) u83 83) u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3710⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R (R (R Z6563 u34 34) u98 98) u123 123),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1485,(R (R (R Z7256 u34 34) u74 74) u98 98),Z1485,Z1485⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7708 u89 89),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3990⟩,⟨⟨Z676,Z6855,Z676,Z676⟩,⟨Z1765,Z7366,Z1765,Z1765⟩,Z3152,Z4234⟩,⟨⟨(R u116 Z1034 116),Z7060,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z2128,(R (R Z7489 u83 83) u85 85),Z2128,Z2128⟩,Z3452,Z4482⟩⟩,⟨⟨⟨Z262,Z5000,Z262,Z262⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z7181 u74 74),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u112 (R u111 Z2436 111) 112),(R (R Z7628 u83 83) u123 123),(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,Z3783⟩,⟨⟨(R Z483 u9 9),(R (R Z6751 u74 74) u83 83),(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u32 Z1531 32),(R Z7295 u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u113 Z2924 113),(R (R (R Z7739 u34 34) u98 98) u123 123),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4058⟩,⟨⟨(R u111 Z763 111),Z6928,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z7400 u89 89),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R Z3235 u47 47),Z4294⟩,⟨⟨Z1133,(R Z7083 u85 85),Z1133,Z1133⟩,⟨(R (R (R Z2185 u74 74) u108 108) u110 110),(R Z7509 u85 85),(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z2185 u74 74) u108 108) u110 110)⟩,Z3519,Z4530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4642,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1184,(R Z7111 u85 85),Z1184,Z1184⟩,⟨(R u48 Z2249 48),Z7536,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3615⟩,⟨⟨Z310,(R (R Z6061 u34 34) u98 98),Z310,Z310⟩,⟨(R u32 Z1414 32),(R Z7214 u74 74),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u116 Z2661 116),(R Z7657 u85 85),(R u116 Z2661 116),(R u116 Z2661 116)⟩,Z3860⟩,⟨⟨Z567,(R Z6795 u89 89),Z567,Z567⟩,⟨(R u32 Z1577 32),(R Z7324 u83 83),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z3005,Z7775,Z3005,Z3005⟩,Z4126⟩,⟨⟨(R u50 Z901 50),(R Z6991 u89 89),(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R Z2001 u47 47),(R Z7427 u85 85),(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z3333,Z4386⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z4692,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R u96 Z1229 96),(R (R Z7134 u34 34) u98 98),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u111 Z2333 111),(R (R (R (R Z7568 u34 34) u83 83) u85 85) u98 98),(R u111 Z2333 111),(R u111 Z2333 111)⟩,Z3668⟩,⟨⟨Z354,(R Z6395 u123 123),Z354,Z354⟩,⟨(R u96 Z1456 96),(R (R Z7239 u74 74) u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u118 Z2776 118),(R (R (R Z7690 u34 34) u89 89) u98 98),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3881⟩,⟨⟨Z647,(R Z6831 u89 89),Z647,Z647⟩,⟨Z1624,(R Z7346 u89 89),Z1624,Z1624⟩,⟨Z3115,(R Z7817 u123 123),Z3115,Z3115⟩,Z4194⟩,⟨⟨Z991,(R Z7044 u74 74),Z991,Z991⟩,⟨(R u48 Z2041 48),Z7453,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3418,Z4444⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4923,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1307,Z7167,Z1307,Z1307⟩,⟨(R u48 Z2361 48),(R (R (R (R Z7595 u34 34) u83 83) u98 98) u123 123),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3735⟩,⟨⟨(R u65 Z450 65),Z6732,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1502,(R Z7268 u74 74),Z1502,Z1502⟩,⟨Z2833,(R Z7714 u89 89),Z2833,Z2833⟩,Z4006⟩,⟨⟨Z705,Z6887,Z705,Z705⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7375 u123 123),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z3158,Z4246⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z7068,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z2134,(R Z7493 u83 83),Z2134,Z2134⟩,Z3463,Z4492⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5163,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R (R Z1358 u74 74) u89 89),(R Z7187 u74 74),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u48 (R Z2471 u47 47) 48),(R (R (R (R Z7633 u34 34) u85 85) u89 89) u98 98),(R u48 (R Z2471 u47 47) 48),(R u48 (R Z2471 u47 47) 48)⟩,Z3823⟩,⟨⟨Z519,(R Z6761 u74 74),Z519,Z519⟩,⟨(R u32 Z1535 32),Z7300,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2946,(R (R Z7745 u34 34) u98 98),Z2946,Z2946⟩,Z4074⟩,⟨⟨(R u111 Z768 111),(R (R Z6936 u34 34) u98 98),(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1920,Z7404,Z1920,Z1920⟩,(R u111 Z3253 111),Z4310⟩,⟨⟨(R u118 Z1139 118),Z7087,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2191,(R Z7513 u89 89),Z2191,Z2191⟩,Z3525,Z4538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4654,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1200 u83 83) u85 85),(R Z7117 u85 85),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u48 Z2261 48),Z7543,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3619⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z6159,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1424 32),(R (R Z7218 u74 74) u83 83),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u116 (R Z2675 u114 114) 116),(R Z7663 u85 85),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,Z3866⟩,⟨⟨Z599,Z6803,Z599,Z599⟩,⟨(R u32 Z1581 32),(R (R Z7330 u83 83) u123 123),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7781,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4142⟩,⟨⟨Z926,(R (R Z6997 u34 34) u98 98),Z926,Z926⟩,⟨(R u111 Z2017 111),(R Z7435 u89 89),(R u111 Z2017 111),(R u111 Z2017 111)⟩,Z3352,Z4398⟩⟩,⟨⟨⟨Z159,Z4708,Z159,Z159⟩,⟨(R u96 Z1238 96),Z7141,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u111 Z2337 111),(R (R (R (R Z7578 u34 34) u83 83) u89 89) u98 98),(R u111 Z2337 111),(R u111 Z2337 111)⟩,Z3677⟩,⟨⟨Z375,(R (R (R Z6453 u34 34) u85 85) u98 98),Z375,Z375⟩,⟨Z1466,(R (R Z7245 u74 74) u89 89),Z1466,Z1466⟩,⟨(R u118 (R Z2783 u114 114) 118),(R (R (R Z7696 u34 34) u89 89) u98 98),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,Z3885⟩,⟨⟨Z660,(R (R Z6840 u34 34) u98 98),Z660,Z660⟩,⟨(R u96 Z1645 96),(R (R Z7353 u34 34) u98 98),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7832 u123 123),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4210⟩,⟨⟨(R Z1011 u52 52),(R (R Z7051 u74 74) u123 123),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z2083,(R Z7466 u123 123),Z2083,Z2083⟩,Z3430,Z4454⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4935,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1313,(R Z7172 u123 123),Z1313,Z1313⟩,⟨(R u112 (R u111 Z2428 111) 112),(R (R Z7603 u83 83) u123 123),(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,Z3760⟩,⟨⟨Z473,(R Z6737 u89 89),Z473,Z473⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z7275 u74 74),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2839,(R Z7727 u89 89),Z2839,Z2839⟩,Z4026⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),Z6898,(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,⟨Z1818,Z7382,Z1818,Z1818⟩,(R Z3182 u54 54),Z4262⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R Z7072 u34 34) u98 98),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z2140,(R (R Z7499 u83 83) u123 123),Z2140,Z2140⟩,Z3500,Z4502⟩⟩,⟨⟨⟨Z287,Z5248,Z287,Z287⟩,⟨Z1371,(R Z7193 u74 74),Z1371,Z1371⟩,⟨(R u113 Z2514 113),(R (R Z7639 u85 85) u89 89),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3827⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z6767 u85 85),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1549 96),(R Z7308 u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2962,(R (R Z7751 u34 34) u98 98),Z2962,Z2962⟩,Z4084⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6949 u34 34) u98 98),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1928,(R (R Z7412 u83 83) u89 89),Z1928,Z1928⟩,(R u48 (R u32 Z3283 32) 48),Z4326⟩,⟨⟨Z1148,(R (R Z7096 u83 83) u89 89),Z1148,Z1148⟩,⟨Z2205,(R Z7519 u89 89),Z2205,Z2205⟩,Z3555,Z4564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4674,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u32 Z1209 32),(R Z7121 u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2303,Z7549,Z2303,Z2303⟩,Z3647⟩,⟨⟨Z335,(R Z6355 u85 85),Z335,Z335⟩,⟨(R u32 Z1432 32),(R (R Z7224 u74 74) u83 83),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z7669 u85 85),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z3871⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z6808 u34 34) u83 83) u98 98),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u96 Z1601 96),(R Z7334 u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z3052,(R Z7794 u123 123),Z3052,Z3052⟩,Z4162⟩,⟨⟨(R Z934 u114 114),(R Z7007 u123 123),(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R u111 Z2021 111),(R (R Z7442 u89 89) u123 123),(R u111 Z2021 111),(R u111 Z2021 111)⟩,Z3388,Z4410⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4730,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u96 Z1245 96),Z7148,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2341,(R (R Z7584 u83 83) u89 89),Z2341,Z2341⟩,Z3703⟩,⟨⟨Z385,(R (R Z6525 u89 89) u123 123),Z385,Z385⟩,⟨Z1477,(R (R (R Z7250 u34 34) u74 74) u98 98),Z1477,Z1477⟩,⟨Z2796,(R Z7702 u89 89),Z2796,Z2796⟩,Z3978⟩,⟨⟨Z668,(R (R (R Z6846 u34 34) u98 98) u123 123),Z668,Z668⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z7359 u34 34) u98 98),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z3137,Z4226⟩,⟨⟨(R u116 Z1028 116),(R Z7056 u85 85),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7473,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3445,Z4470⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4985,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1327,(R (R Z7177 u74 74) u89 89),Z1327,Z1327⟩,⟨(R u112 (R u111 Z2432 111) 112),(R Z7614 u83 83),(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,Z3776⟩,⟨⟨Z478,Z6744,Z478,Z478⟩,⟨(R u32 Z1521 32),(R (R Z7290 u74 74) u123 123),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R (R Z2866 u52 52) u54 54),(R (R Z7733 u34 34) u98 98),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩,Z4034⟩,⟨⟨(R Z747 u47 47),(R Z6919 u83 83),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u116 Z1854 116),Z7396,(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z3211,Z4278⟩,⟨⟨Z1100,Z7079,Z1100,Z1100⟩,⟨(R Z2157 u34 34),(R Z7503 u85 85),(R Z2157 u34 34),(R Z2157 u34 34)⟩,Z3506,Z4514⟩⟩,⟨⟨⟨Z293,Z5432,Z293,Z293⟩,⟨Z1380,(R (R Z7204 u74 74) u89 89),Z1380,Z1380⟩,⟨(R u113 Z2519 113),(R (R (R Z7644 u34 34) u85 85) u98 98),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3831⟩,⟨⟨Z545,Z6771,Z545,Z545⟩,⟨(R u96 Z1559 96),Z7312,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2984,(R (R (R Z7764 u34 34) u98 98) u123 123),Z2984,Z2984⟩,Z4098⟩,⟨⟨Z883,(R (R Z6971 u85 85) u89 89),Z883,Z883⟩,⟨(R u118 Z1960 118),(R Z7416 u83 83),(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z3320,Z4346⟩,⟨⟨Z1160,(R Z7100 u83 83),Z1160,Z1160⟩,⟨(R u111 Z2226 111),(R (R Z7523 u34 34) u98 98),(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3561,Z4584⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4630,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1166,(R (R Z7107 u85 85) u89 89),Z1166,Z1166⟩,⟨(R u48 Z2243 48),(R (R Z7530 u34 34) u98 98),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3595⟩,⟨⟨Z300,Z5800,Z300,Z300⟩,⟨(R (R (R Z1410 u83 83) u89 89) u123 123),(R Z7211 u74 74),(R (R (R Z1410 u83 83) u89 89) u123 123),(R (R (R Z1410 u83 83) u89 89) u123 123)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R (R (R Z7651 u34 34) u85 85) u98 98),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3856⟩,⟨⟨(R Z563 u67 67),(R (R Z6783 u34 34) u98 98),(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1574 32),(R (R Z7321 u83 83) u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2994 u114 114),Z7769,(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4114⟩,⟨⟨(R u50 Z898 50),(R Z6984 u89 89),(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1990,(R (R (R Z7424 u34 34) u85 85) u98 98),Z1990,Z1990⟩,Z3327,Z4374⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4686,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1218 32),(R (R Z7129 u34 34) u98 98),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2315,Z7563,Z2315,Z2315⟩,Z3663⟩,⟨⟨(R Z349 u67 67),Z6389,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1450 96),(R (R Z7235 u74 74) u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u113 Z2724 113),(R (R Z7685 u85 85) u123 123),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3876⟩,⟨⟨Z634,(R Z6825 u85 85),Z634,Z634⟩,⟨(R u96 Z1606 96),(R (R (R Z7343 u34 34) u89 89) u98 98),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z3105,Z7812,Z3105,Z3105⟩,Z4186⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z7041 u74 74) u85 85),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2035 48),(R (R Z7450 u34 34) u98 98),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3397,Z4430⟩⟩,⟨⟨⟨Z185,Z4819,Z185,Z185⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z7155,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2352 48),(R (R (R Z7590 u34 34) u83 83) u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3715⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R (R Z6565 u34 34) u98 98),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1486,(R Z7261 u74 74),Z1486,Z1486⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7709 u89 89),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3994⟩,⟨⟨Z694,(R Z6861 u123 123),Z694,Z694⟩,⟨Z1770,(R Z7368 u123 123),Z1770,Z1770⟩,Z3153,Z4236⟩,⟨⟨(R u116 Z1035 116),Z7064,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z2130,(R (R Z7490 u83 83) u89 89),Z2130,Z2130⟩,Z3456,Z4484⟩⟩,⟨⟨⟨Z263,Z5001,Z263,Z263⟩,⟨(R Z1355 u89 89),(R Z7184 u74 74),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 (R u111 Z2437 111) 112),(R Z7629 u83 83),(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,Z3820⟩,⟨⟨(R Z484 u9 9),(R (R Z6753 u74 74) u89 89),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1532 32),(R Z7296 u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u113 Z2927 113),(R (R Z7740 u34 34) u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4062⟩,⟨⟨Z764,(R Z6930 u123 123),Z764,Z764⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z7401 u34 34) u98 98),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R Z3236 u47 47),Z4298⟩,⟨⟨(R u118 Z1134 118),(R Z7084 u89 89),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R (R (R Z2187 u74 74) u98 98) u110 110),(R (R Z7510 u85 85) u123 123),(R (R (R Z2187 u74 74) u98 98) u110 110),(R (R (R Z2187 u74 74) u98 98) u110 110)⟩,Z3521,Z4532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4646,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1195 u83 83) u85 85),(R Z7114 u85 85),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u48 Z2253 48),(R Z7537 u123 123),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3616⟩,⟨⟨Z320,(R (R Z6063 u34 34) u98 98),Z320,Z320⟩,⟨(R u32 Z1418 32),(R (R (R Z7215 u74 74) u83 83) u85 85),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u116 Z2671 116),(R (R Z7658 u85 85) u123 123),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3861⟩,⟨⟨Z574,(R (R Z6796 u34 34) u98 98),Z574,Z574⟩,⟨(R u32 Z1578 32),(R Z7325 u83 83),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z3006,Z7778,Z3006,Z3006⟩,Z4130⟩,⟨⟨(R u50 Z902 50),(R (R Z6992 u34 34) u98 98),(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u111 Z2014 111),(R Z7430 u85 85),(R u111 Z2014 111),(R u111 Z2014 111)⟩,Z3335,Z4390⟩⟩,⟨⟨⟨Z141,Z4696,Z141,Z141⟩,⟨(R u96 Z1232 96),(R (R (R Z7135 u34 34) u98 98) u123 123),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u111 Z2334 111),(R (R Z7569 u83 83) u85 85),(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3670⟩,⟨⟨Z359,(R (R (R Z6409 u34 34) u83 83) u98 98),Z359,Z359⟩,⟨(R u96 Z1457 96),(R (R Z7240 u74 74) u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u118 Z2780 118),(R (R (R Z7693 u34 34) u89 89) u98 98),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3882⟩,⟨⟨Z648,(R Z6836 u89 89),Z648,Z648⟩,⟨(R u32 Z1642 32),(R Z7349 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z3121,Z7827,Z3121,Z3121⟩,Z4198⟩,⟨⟨Z992,(R Z7045 u74 74),Z992,Z992⟩,⟨(R u48 Z2044 48),Z7454,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3424,Z4446⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4924,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1309,(R Z7168 u123 123),Z1309,Z1309⟩,⟨(R u48 Z2362 48),(R (R (R Z7596 u34 34) u83 83) u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3756⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z6734,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1508,(R Z7269 u74 74),Z1508,Z1508⟩,⟨Z2834,(R Z7715 u89 89),Z2834,Z2834⟩,Z4010⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R Z6889 u85 85),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R Z1814 u67 67),Z7376,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R Z3179 u54 54),Z4250⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R Z7069 u83 83),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z2135,(R Z7494 u83 83),Z2135,Z2135⟩,Z3464,Z4494⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5176,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1360,(R Z7188 u74 74),Z1360,Z1360⟩,⟨(R u113 Z2511 113),(R (R Z7634 u85 85) u89 89),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3824⟩,⟨⟨Z522,Z6764,Z522,Z522⟩,⟨(R u96 Z1546 96),(R Z7305 u123 123),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2958,(R (R (R Z7746 u34 34) u98 98) u123 123),Z2958,Z2958⟩,Z4078⟩,⟨⟨(R u111 Z769 111),Z6945,(R u111 Z769 111),(R u111 Z769 111)⟩,⟨Z1922,Z7407,Z1922,Z1922⟩,(R (R Z3259 u123 123) u128 128),Z4314⟩,⟨⟨(R u118 Z1140 118),Z7091,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2198,(R Z7514 u89 89),Z2198,Z2198⟩,Z3528,Z4542⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4662,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1201,(R (R (R Z7118 u34 34) u89 89) u98 98),Z1201,Z1201⟩,⟨Z2295,(R Z7544 u123 123),Z2295,Z2295⟩,Z3620⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R (R (R Z6195 u34 34) u74 74) u98 98),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1425 32),(R (R Z7219 u74 74) u83 83),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u116 (R Z2676 u114 114) 116),(R Z7664 u85 85),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,Z3868⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R Z6804 u123 123),(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R u32 Z1582 32),(R Z7331 u83 83),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7791,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4146⟩,⟨⟨(R Z931 u114 114),(R (R Z6998 u34 34) u98 98),(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u111 Z2018 111),(R Z7436 u89 89),(R u111 Z2018 111),(R u111 Z2018 111)⟩,Z3375,Z4400⟩⟩,⟨⟨⟨Z160,Z4718,Z160,Z160⟩,⟨(R u96 Z1241 96),Z7142,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2338,(R (R Z7579 u83 83) u89 89),Z2338,Z2338⟩,Z3684⟩,⟨⟨Z377,(R (R (R Z6455 u34 34) u85 85) u98 98),Z377,Z377⟩,⟨Z1471,(R (R (R Z7246 u74 74) u89 89) u123 123),Z1471,Z1471⟩,⟨(R u118 (R Z2785 u114 114) 118),(R Z7697 u89 89),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩,Z3886⟩,⟨⟨Z665,(R (R Z6841 u34 34) u98 98),Z665,Z665⟩,⟨(R u96 Z1648 96),(R (R Z7354 u34 34) u98 98),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z3132,(R Z7849 u123 123),Z3132,Z3132⟩,Z4212⟩,⟨⟨(R Z1014 u52 52),Z7053,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z2084,Z7467,Z2084,Z2084⟩,Z3432,Z4458⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4936,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1315,(R Z7174 u74 74),Z1315,Z1315⟩,⟨(R u112 (R u111 Z2429 111) 112),(R Z7605 u83 83),(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,Z3761⟩,⟨⟨Z474,(R (R Z6738 u34 34) u98 98),Z474,Z474⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R Z7276 u74 74) u123 123),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2840,(R (R Z7728 u89 89) u123 123),Z2840,Z2840⟩,Z4028⟩,⟨⟨Z724,(R Z6899 u123 123),Z724,Z724⟩,⟨Z1825,(R Z7393 u123 123),Z1825,Z1825⟩,(R Z3184 u54 54),Z4266⟩,⟨⟨Z1095,Z7074,Z1095,Z1095⟩,⟨Z2142,(R Z7500 u83 83),Z2142,Z2142⟩,Z3501,Z4506⟩⟩,⟨⟨⟨Z288,Z5250,Z288,Z288⟩,⟨Z1374,(R Z7201 u74 74),Z1374,Z1374⟩,⟨(R u113 Z2516 113),(R (R Z7640 u85 85) u89 89),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3828⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z6768 u89 89),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1556 96),(R Z7309 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2965,(R (R (R Z7752 u34 34) u98 98) u123 123),Z2965,Z2965⟩,Z4086⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6950,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1933,(R (R (R Z7413 u34 34) u83 83) u98 98),Z1933,Z1933⟩,(R u48 (R u32 Z3284 32) 48),Z4334⟩,⟨⟨Z1149,(R (R (R Z7097 u34 34) u83 83) u98 98),Z1149,Z1149⟩,⟨Z2209,(R (R Z7520 u89 89) u123 123),Z2209,Z2209⟩,Z3557,Z4566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4676,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1210 32),(R Z7124 u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2304,(R Z7550 u123 123),Z2304,Z2304⟩,Z3649⟩,⟨⟨Z336,(R Z6357 u89 89),Z336,Z336⟩,⟨(R u96 Z1440 96),(R (R (R Z7225 u74 74) u83 83) u123 123),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R (R Z7671 u85 85) u123 123),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z3872⟩,⟨⟨Z618,(R Z6809 u83 83),Z618,Z618⟩,⟨(R u96 Z1602 96),(R Z7335 u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z3075,Z7795,Z3075,Z3075⟩,Z4166⟩,⟨⟨Z941,(R Z7014 u123 123),Z941,Z941⟩,⟨Z2022,(R (R Z7444 u34 34) u98 98),Z2022,Z2022⟩,Z3390,Z4416⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4732,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u96 Z1247 96),Z7149,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2346 u110 110),(R (R Z7585 u83 83) u89 89),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3704⟩,⟨⟨Z391,(R (R Z6537 u34 34) u98 98),Z391,Z391⟩,⟨Z1481,(R (R (R Z7253 u34 34) u74 74) u98 98),Z1481,Z1481⟩,⟨Z2797,(R (R Z7703 u89 89) u123 123),Z2797,Z2797⟩,Z3982⟩,⟨⟨Z669,(R (R Z6847 u34 34) u98 98),Z669,Z669⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7360 u34 34) u98 98) u123 123),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3141,Z4228⟩,⟨⟨Z1029,(R Z7057 u89 89),Z1029,Z1029⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7484 u123 123),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3446,Z4474⟩⟩,⟨⟨⟨Z247,Z4992,Z247,Z247⟩,⟨Z1333,(R (R (R Z7178 u34 34) u74 74) u98 98),Z1333,Z1333⟩,⟨(R u112 (R u111 Z2433 111) 112),(R (R Z7616 u83 83) u123 123),(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,Z3778⟩,⟨⟨Z479,Z6745,Z479,Z479⟩,⟨(R u32 Z1522 32),(R Z7291 u74 74),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u118 (R u116 Z2867 116) 118),(R (R Z7734 u34 34) u98 98),(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩,Z4046⟩,⟨⟨(R Z748 u47 47),(R Z6920 u85 85),(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z7397 u123 123),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,Z3222,Z4282⟩,⟨⟨Z1101,(R Z7080 u123 123),Z1101,Z1101⟩,⟨(R Z2162 u34 34),(R Z7504 u85 85),(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3510,Z4518⟩⟩,⟨⟨⟨Z294,Z5514,Z294,Z294⟩,⟨Z1385,(R (R (R Z7205 u34 34) u74 74) u98 98),Z1385,Z1385⟩,⟨(R (R u113 Z2521 113) u114 114),(R (R (R Z7645 u34 34) u85 85) u98 98),(R (R u113 Z2521 113) u114 114),(R (R u113 Z2521 113) u114 114)⟩,Z3832⟩,⟨⟨Z548,Z6775,Z548,Z548⟩,⟨(R u96 Z1560 96),Z7313,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2985,(R (R Z7765 u34 34) u98 98),Z2985,Z2985⟩,Z4100⟩,⟨⟨Z894,(R (R (R Z6972 u34 34) u85 85) u98 98),Z894,Z894⟩,⟨(R (R (R Z1972 u98 98) u104 104) u110 110),(R Z7419 u83 83),(R (R (R Z1972 u98 98) u104 104) u110 110),(R (R (R Z1972 u98 98) u104 104) u110 110)⟩,Z3321,Z4350⟩,⟨⟨Z1161,(R Z7103 u83 83),Z1161,Z1161⟩,⟨(R u111 Z2228 111),(R (R Z7524 u34 34) u98 98),(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3564,Z4586⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4634,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1167,(R (R (R Z7108 u34 34) u85 85) u98 98),Z1167,Z1167⟩,⟨(R u48 Z2247 48),Z7532,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3613⟩,⟨⟨Z308,(R (R Z5989 u34 34) u98 98),Z308,Z308⟩,⟨(R (R (R Z1412 u83 83) u89 89) u123 123),(R Z7212 u74 74),(R (R (R Z1412 u83 83) u89 89) u123 123),(R (R (R Z1412 u83 83) u89 89) u123 123)⟩,⟨(R u113 Z2613 113),(R Z7653 u85 85),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3857⟩,⟨⟨(R Z564 u67 67),(R Z6793 u83 83),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1575 32),(R (R (R Z7322 u34 34) u83 83) u98 98),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2996 u114 114),Z7772,(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4116⟩,⟨⟨(R u50 Z899 50),(R Z6985 u89 89),(R u50 Z899 50),(R u50 Z899 50)⟩,⟨Z1993,(R Z7425 u85 85),Z1993,Z1993⟩,Z3328,Z4378⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4688,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u32 Z1219 32),(R (R Z7130 u34 34) u98 98),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2319 u47 47),Z7565,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3665⟩,⟨⟨(R Z352 u67 67),Z6391,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1451 96),(R (R (R Z7236 u74 74) u85 85) u123 123),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u118 Z2774 118),(R (R (R Z7688 u34 34) u89 89) u98 98),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3879⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R (R Z6829 u34 34) u89 89) u98 98),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1607 96),(R Z7344 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z3108,(R Z7813 u123 123),Z3108,Z3108⟩,Z4190⟩,⟨⟨Z989,(R (R Z7042 u74 74) u89 89),Z989,Z989⟩,⟨(R u48 Z2038 48),(R (R (R Z7451 u34 34) u98 98) u123 123),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3412,Z4438⟩⟩,⟨⟨⟨Z187,Z4904,Z187,Z187⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z7156 u123 123),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2359 48),(R (R (R Z7593 u34 34) u83 83) u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3719⟩,⟨⟨(R u65 Z443 65),(R Z6714 u74 74),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1489,(R Z7262 u74 74),Z1489,Z1489⟩,⟨Z2822,(R (R Z7710 u89 89) u123 123),Z2822,Z2822⟩,Z3998⟩,⟨⟨Z695,(R Z6867 u123 123),Z695,Z695⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z7370,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z3156,Z4238⟩,⟨⟨(R Z1036 u83 83),(R Z7066 u123 123),(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z2131,(R (R (R Z7491 u34 34) u83 83) u98 98),Z2131,Z2131⟩,Z3460,Z4486⟩⟩,⟨⟨⟨Z266,Z5061,Z266,Z266⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z7185 u74 74),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u111 Z2453 111),(R (R Z7630 u83 83) u123 123),(R u111 Z2453 111),(R u111 Z2453 111)⟩,Z3821⟩,⟨⟨Z512,(R (R (R Z6754 u34 34) u74 74) u98 98),Z512,Z512⟩,⟨(R u32 Z1533 32),(R (R Z7297 u34 34) u98 98),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u113 Z2936 113),(R (R Z7741 u34 34) u98 98),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4066⟩,⟨⟨(R u111 Z765 111),(R Z6934 u85 85),(R u111 Z765 111),(R u111 Z765 111)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7402,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R u111 Z3251 111),Z4302⟩,⟨⟨(R u118 Z1137 118),(R (R Z7085 u34 34) u98 98),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R (R (R (R Z2188 u74 74) u98 98) u108 108) u110 110),(R Z7511 u85 85),(R (R (R (R Z2188 u74 74) u98 98) u108 108) u110 110),(R (R (R (R Z2188 u74 74) u98 98) u108 108) u110 110)⟩,Z3522,Z4534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4650,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1196 u83 83) u85 85),(R Z7115 u85 85),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u48 Z2254 48),Z7539,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3617⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z6115,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1419 32),(R (R (R Z7216 u74 74) u83 83) u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u116 Z2672 116),(R Z7659 u85 85),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3862⟩,⟨⟨Z588,Z6797,Z588,Z588⟩,⟨(R u32 Z1579 32),(R Z7328 u83 83),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z3009,Z7779,Z3009,Z3009⟩,Z4134⟩,⟨⟨(R u50 Z903 50),(R (R Z6993 u34 34) u98 98),(R u50 Z903 50),(R u50 Z903 50)⟩,⟨Z2015,(R Z7433 u85 85),Z2015,Z2015⟩,Z3339,Z4392⟩⟩,⟨⟨⟨Z154,Z4702,Z154,Z154⟩,⟨(R u96 Z1235 96),(R (R Z7136 u34 34) u98 98),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u111 Z2335 111),(R (R Z7570 u83 83) u85 85),(R u111 Z2335 111),(R u111 Z2335 111)⟩,Z3672⟩,⟨⟨Z360,(R (R (R Z6411 u34 34) u83 83) u98 98),Z360,Z360⟩,⟨(R u96 Z1458 96),(R (R Z7241 u74 74) u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u118 (R Z2781 u114 114) 118),(R (R (R Z7694 u34 34) u89 89) u98 98),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩,Z3883⟩,⟨⟨Z651,(R (R Z6837 u89 89) u123 123),Z651,Z651⟩,⟨(R u96 Z1643 96),(R Z7350 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7828 u123 123),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩,Z4202⟩,⟨⟨Z995,(R Z7049 u74 74),Z995,Z995⟩,⟨(R u48 Z2048 48),(R Z7459 u123 123),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3427,Z4448⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4927,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1310,Z7169,Z1310,Z1310⟩,⟨(R u48 Z2363 48),(R Z7598 u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3758⟩,⟨⟨Z471,(R Z6735 u83 83),Z471,Z471⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z7270 u74 74) u123 123),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2835,(R (R Z7716 u89 89) u123 123),Z2835,Z2835⟩,Z4014⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),(R (R Z6891 u34 34) u98 98),(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,⟨(R Z1815 u67 67),Z7379,(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R Z3180 u54 54),Z4258⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z7070 u85 85),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z2136,(R Z7497 u83 83),Z2136,Z2136⟩,Z3465,Z4496⟩⟩,⟨⟨⟨Z276,Z5235,Z276,Z276⟩,⟨Z1362,(R (R Z7189 u74 74) u83 83),Z1362,Z1362⟩,⟨(R u113 Z2512 113),(R (R Z7635 u85 85) u89 89),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3825⟩,⟨⟨Z531,Z6765,Z531,Z531⟩,⟨(R u96 Z1547 96),Z7306,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2959,(R (R Z7747 u34 34) u98 98),Z2959,Z2959⟩,Z4080⟩,⟨⟨(R Z771 u80 80),(R Z6946 u83 83),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1923,(R Z7409 u123 123),Z1923,Z1923⟩,(R u48 (R u32 Z3274 32) 48),Z4318⟩,⟨⟨(R u118 Z1141 118),Z7092,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2203,(R Z7515 u89 89),Z2203,Z2203⟩,Z3533,Z4546⟩⟩⟩,⟨⟨⟨⟨Z35,Z4666,Z35,Z35⟩,⟨(R u32 Z1203 32),(R Z7119 u89 89),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2300,Z7545,Z2300,Z2300⟩,Z3644⟩,⟨⟨Z330,(R Z6285 u123 123),Z330,Z330⟩,⟨(R u32 Z1426 32),(R (R Z7220 u74 74) u83 83),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u116 (R Z2677 u114 114) 116),(R (R Z7665 u85 85) u123 123),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,Z3869⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R (R Z6806 u83 83) u85 85),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R u96 Z1599 96),(R (R Z7332 u85 85) u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7792 u123 123),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4152⟩,⟨⟨(R Z932 u114 114),(R (R (R Z6999 u34 34) u98 98) u123 123),(R Z932 u114 114),(R Z932 u114 114)⟩,⟨Z2019,(R Z7437 u89 89),Z2019,Z2019⟩,Z3384,Z4402⟩⟩,⟨⟨⟨Z161,Z4722,Z161,Z161⟩,⟨(R u96 Z1242 96),(R Z7143 u123 123),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2339,(R (R Z7580 u83 83) u89 89),Z2339,Z2339⟩,Z3699⟩,⟨⟨Z378,(R (R (R Z6493 u34 34) u89 89) u98 98),Z378,Z378⟩,⟨Z1472,(R (R (R Z7248 u34 34) u74 74) u98 98),Z1472,Z1472⟩,⟨Z2787,(R Z7698 u89 89),Z2787,Z2787⟩,Z3974⟩,⟨⟨Z666,(R (R Z6844 u34 34) u98 98),Z666,Z666⟩,⟨(R u96 Z1649 96),(R (R Z7355 u34 34) u98 98),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z3134,(R Z7851 u123 123),Z3134,Z3134⟩,Z4214⟩,⟨⟨(R Z1015 u52 52),Z7054,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z2104 u33 33) u57 57),Z7470,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,Z3434,Z4462⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4971,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1316,(R (R Z7175 u74 74) u83 83),Z1316,Z1316⟩,⟨(R u112 (R u111 Z2430 111) 112),(R Z7608 u83 83),(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,Z3763⟩,⟨⟨Z475,Z6739,Z475,Z475⟩,⟨Z1519,(R Z7287 u74 74),Z1519,Z1519⟩,⟨(R (R Z2862 u52 52) u54 54),(R (R Z7730 u89 89) u123 123),(R (R Z2862 u52 52) u54 54),(R (R Z2862 u52 52) u54 54)⟩,Z4030⟩,⟨⟨Z735,(R (R (R Z6907 u34 34) u74 74) u98 98),Z735,Z735⟩,⟨Z1827,Z7394,Z1827,Z1827⟩,(R u118 Z3189 118),Z4270⟩,⟨⟨Z1096,Z7075,Z1096,Z1096⟩,⟨Z2143,(R (R Z7501 u85 85) u89 89),Z2143,Z2143⟩,Z3503,Z4508⟩⟩,⟨⟨⟨Z289,Z5256,Z289,Z289⟩,⟨Z1375,(R (R Z7202 u74 74) u83 83),Z1375,Z1375⟩,⟨(R u113 Z2517 113),(R (R (R Z7641 u85 85) u89 89) u123 123),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3829⟩,⟨⟨Z542,(R (R Z6769 u34 34) u98 98),Z542,Z542⟩,⟨(R u96 Z1557 96),(R (R Z7310 u34 34) u98 98),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u50 Z2966 50),(R (R Z7753 u34 34) u98 98),(R u50 Z2966 50),(R u50 Z2966 50)⟩,Z4090⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R (R Z6961 u34 34) u83 83) u98 98),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1945 u34 34) u54 54),(R Z7414 u83 83),(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,Z3317,Z4338⟩,⟨⟨Z1151,(R Z7098 u83 83),Z1151,Z1151⟩,⟨(R Z2212 u47 47),(R Z7521 u89 89),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3559,Z4574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4678,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u32 Z1212 32),(R Z7125 u89 89),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2312,Z7551,Z2312,Z2312⟩,Z3651⟩,⟨⟨Z346,(R Z6359 u89 89),Z346,Z346⟩,⟨(R u96 Z1444 96),(R (R (R (R Z7228 u34 34) u74 74) u85 85) u98 98),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z7672 u85 85),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z3873⟩,⟨⟨Z621,(R Z6815 u83 83),Z621,Z621⟩,⟨(R u96 Z1603 96),(R Z7339 u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z3078 u52 52),(R Z7796 u123 123),(R Z3078 u52 52),(R Z3078 u52 52)⟩,Z4170⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R Z7034 u123 123),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u111 Z2023 111),(R (R Z7445 u34 34) u98 98),(R u111 Z2023 111),(R u111 Z2023 111)⟩,Z3392,Z4418⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4734,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1250,(R Z7150 u123 123),Z1250,Z1250⟩,⟨(R u48 Z2349 48),(R (R (R Z7586 u83 83) u89 89) u123 123),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3706⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z6553 u34 34) u98 98),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1483,(R (R (R Z7254 u34 34) u74 74) u98 98),Z1483,Z1483⟩,⟨Z2807,(R Z7704 u89 89),Z2807,Z2807⟩,Z3986⟩,⟨⟨Z670,Z6848,Z670,Z670⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7361 u34 34) u98 98),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3143,Z4230⟩,⟨⟨(R u116 Z1030 116),(R (R Z7058 u34 34) u98 98),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z2110,Z7485,Z2110,Z2110⟩,Z3447,Z4476⟩⟩,⟨⟨⟨Z259,Z4994,Z259,Z259⟩,⟨Z1348,(R Z7179 u74 74),Z1348,Z1348⟩,⟨(R u112 (R u111 Z2434 111) 112),(R Z7617 u83 83),(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,Z3780⟩,⟨⟨(R Z480 u9 9),Z6747,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u32 Z1523 32),Z7293,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u116 Z2873 116),(R (R Z7737 u34 34) u98 98),(R u116 Z2873 116),(R u116 Z2873 116)⟩,Z4050⟩,⟨⟨(R Z749 u47 47),(R (R Z6922 u34 34) u98 98),(R Z749 u47 47),(R Z749 u47 47)⟩,⟨Z1871,(R Z7398 u83 83),Z1871,Z1871⟩,Z3233,Z4288⟩,⟨⟨Z1103,Z7081,Z1103,Z1103⟩,⟨(R (R (R Z2183 u98 98) u108 108) u110 110),(R Z7505 u85 85),(R (R (R Z2183 u98 98) u108 108) u110 110),(R (R (R Z2183 u98 98) u108 108) u110 110)⟩,Z3512,Z4522⟩⟩,⟨⟨⟨Z295,Z5560,Z295,Z295⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z7206 u74 74),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R (R Z7648 u34 34) u85 85) u98 98),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3852⟩,⟨⟨(R Z559 u67 67),Z6776,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1561 96),Z7316,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2988,(R (R (R Z7766 u34 34) u98 98) u123 123),Z2988,Z2988⟩,Z4102⟩,⟨⟨Z895,(R (R Z6980 u85 85) u123 123),Z895,Z895⟩,⟨Z1977,(R (R Z7421 u83 83) u123 123),Z1977,Z1977⟩,Z3323,Z4354⟩,⟨⟨Z1162,(R Z7104 u83 83),Z1162,Z1162⟩,⟨Z2230,(R (R Z7527 u34 34) u98 98),Z2230,Z2230⟩,Z3572,Z4622⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28735 ok28735)
