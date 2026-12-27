import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s34303 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3260747) (lf 2113540) (lf 2113540)) (node (lf 29140078338053) (lf 6346436649659320827928) (lf 29140078338053) (lf 29140078338053)) (node (lf 110514274869385) (lf 7453232278088559411208) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925283) (lf 8707754997987748134934) (lf 1925283) (lf 1925283))) (node (node (lf 95117487743115) (lf 3408255) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026049810471) (lf 7822257243650597011486) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197523471) (lf 891789696731217932) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192058063) (lf 1071967769371164708) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 117108257235091) (lf 981874339568369694) (lf 117108257235091) (lf 117108257235091)) (node (lf 8120639543) (lf 1071945231396356108) (lf 8120639543) (lf 8120639543)) (node (lf 14564368533) (lf 78068144439310) (lf 14564368533) (lf 14564368533)) (node (lf 1711438235534458972) (lf 1071984262045827114) (lf 1711438235534458972) (lf 1711438235534458972))) (node (node (lf 120409073901723) (lf 954865386523361338) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819292319) (lf 1071967772794011722) (lf 12819292319) (lf 12819292319)) (node (lf 6241869909) (lf 909808493555646484) (lf 6241869909) (lf 6241869909)) (lf 3424537))) (node (node (node (lf 4630683653) (lf 3539287) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 9150296715071022415900) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8560262142083443769480) (lf 1062924286098292744) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500509225) (lf 8781397861293667696666) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1216014783430656015) (lf 927831143100301328) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 8781505959783715618958) (lf 9371927861033094037534) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405532717199) (lf 891789696731267084) (lf 131405532717199) (lf 131405532717199)) (node (lf 1974385) (lf 882796790993535014) (lf 1974385) (lf 1974385))) (node (node (lf 1252047977422454807) (lf 1134999476013858856) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1531963) (lf 88520618442772) (lf 1531963) (lf 1531963)) (node (lf 14564384919) (lf 91268994875406) (lf 14564384919) (lf 14564384919)) (node (lf 1056895) (lf 1044946171204288562) (lf 1056895) (lf 1056895))) (node (node (lf 85837127663781805736280076) (lf 981896879892283468) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564833) (lf 639585916293333000) (lf 1564833) (lf 1564833)) (node (lf 14832803997) (lf 1062930883168059412) (lf 14832803997) (lf 14832803997)) (lf 3195173))) (node (node (node (lf 40133852274697) (lf 3309933) (lf 40133852274697) (lf 40133852274697)) (node (lf 1044931881915957384) (lf 7379535384781250838556) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 42336231399437) (lf 111059801817096) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 111061009776666) (lf 1941613) (lf 1941613))) (node (node (lf 9346855575561) (lf 918823944382414872) (lf 9346855575561) (lf 9346855575561)) (node (lf 16174686381) (lf 8043735281518988918842) (lf 16174686381) (lf 16174686381)) (node (lf 5436448841) (lf 8707745985290935238668) (lf 5436448841) (lf 5436448841)) (node (lf 9445818464106941382832) (lf 108862791794726) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 7896026205551422750854) (lf 837765199141748782) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074925) (lf 10805788698) (lf 4094074925) (lf 4094074925)) (node (lf 5973401673) (lf 7305793436785970806798) (lf 5973401673) (lf 5973401673)) (node (lf 3318163) (lf 8781713136357328388164) (lf 3318163) (lf 3318163))) (node (node (lf 52228882915343) (lf 1080983768276009050) (lf 52228882915343) (lf 52228882915343)) (node (lf 1459212463857246212) (lf 7305577260705321746440) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 14967070935) (lf 693636808805924886) (lf 14967070935) (lf 14967070935)) (lf 3391789))) (node (node (node (lf 900812294652502150) (lf 3424633) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 59926403915789) (lf 9371927859933582409756) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 666609714020384780) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057627309) (lf 108856349179940) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7674638256168252833928) (lf 918823944650850332) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685058197) (lf 882794046778015752) (lf 12685058197) (lf 12685058197)) (node (lf 8855378520966094717072) (lf 5682272792713718054926) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 15503909047) (lf 409642) (lf 15503909047) (lf 15503909047))) (node (node (lf 7969822190145161576584) (lf 1080962877555081268) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 9298010295745849426076) (lf 107762944606250) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16711885001) (lf 129751902421006) (lf 16711885001) (lf 16711885001)) (node (lf 3211535) (lf 129757942218856) (lf 3211535) (lf 3211535))) (node (node (lf 8191210140627843104918) (lf 6862900443329807499280) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1035941177416278150) (lf 7305604282303086018568) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 729121) (lf 91269531746326) (lf 729121) (lf 729121)) (lf 3522881)))) (node (node (node (node (lf 1204363) (lf 3440973) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 9372062965723380514840) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 91268592222216) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 127553416003606) (lf 15638257863) (lf 15638257863))) (node (node (lf 112710479126669) (lf 3539327) (lf 112710479126669) (lf 112710479126669)) (node (lf 61026049777679) (lf 9150422816960100646942) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929432590) (lf 1071933684510392332) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507191861423) (lf 15570108452) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 117110136348821) (lf 783718705078321192) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120639529) (lf 725164211931660302) (lf 8120639529) (lf 8120639529)) (node (lf 1745093) (lf 1044913185855143950) (lf 1745093) (lf 1745093)) (node (lf 14020102025498287898684) (lf 15972810794) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 8043618172539944263818) (lf 1116994973108994106) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 17114325151) (lf 15973228654) (lf 17114325151) (lf 17114325151)) (node (lf 6241820749) (lf 7231871355800711905300) (lf 6241820749) (lf 6241820749)) (lf 3244315))) (node (node (node (lf 11208302727) (lf 3375457) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241189) (lf 8043537106642709839900) (lf 57727112241189) (lf 57727112241189)) (node (lf 181424653697099) (lf 7453367386077380771848) (lf 181424653697099) (lf 181424653697099)) (node (lf 136905372803273) (lf 1044919782924959770) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 96217938927759) (lf 1080953530431176720) (lf 96217938927759) (lf 96217938927759)) (node (lf 3288719377) (lf 6862972516317008347180) (lf 3288719377) (lf 3288719377)) (node (lf 131406606491791) (lf 1071933684510441484) (lf 131406606491791) (lf 131406606491791)) (node (lf 111225898279995991998988336) (lf 1062940778772709414) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 87421443301511) (lf 819749701120606252) (lf 87421443301511) (lf 87421443301511)) (node (lf 34638576050203) (lf 1071945231933227028) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967038151) (lf 909805195020812302) (lf 14967038151) (lf 14967038151)) (node (lf 2105599) (lf 1062977062656868402) (lf 2105599) (lf 2105599))) (node (node (lf 103914386186381) (lf 981897979403911246) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105533) (lf 7305550239107557474312) (lf 2105533) (lf 2105533)) (node (lf 9298154428528259072156) (lf 7453367392674450538516) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3162407))) (node (node (node (lf 9740205143287027277828) (lf 3285391) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 32438747504683) (lf 8855274910680699322396) (lf 32438747504683) (lf 32438747504683)) (node (lf 100344827939109294114947140) (lf 8781713103371979554824) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792233005) (lf 91262820859940) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 82209907429036952849072136) (lf 981874339165716504) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 32439284441139) (lf 9371927876426256826426) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436416017) (lf 8707773006888699510796) (lf 5436416017) (lf 5436416017)) (node (lf 16711852213) (lf 8707908129171172032550) (lf 16711852213) (lf 16711852213))) (node (node (lf 48929945346069) (lf 954858789453594670) (lf 48929945346069) (lf 48929945346069)) (node (lf 8389107757) (lf 108862456250404) (lf 8389107757) (lf 8389107757)) (node (lf 8120901717) (lf 107761669537806) (lf 8120901717) (lf 8120901717)) (node (lf 3449251) (lf 111063962566726) (lf 3449251) (lf 3449251))) (node (node (lf 86441664369572614550798350) (lf 1117024659922944112) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 14228750533) (lf 8781316786604770230280) (lf 14228750533) (lf 14228750533)) (node (lf 14967038159) (lf 84672461881366) (lf 14967038159) (lf 14967038159)) (lf 3195187))) (node (node (node (lf 13624254603) (lf 3539321) (lf 13624254603) (lf 13624254603)) (node (lf 130304812884109) (lf 8043555122140730982430) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886822541) (lf 8707529812508821061644) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080994218401956012) (lf 409636) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10403111059) (lf 981874339434151964) (lf 10403111059) (lf 10403111059)) (node (lf 34638307680295) (lf 1071945231127920648) (lf 34638307680295) (lf 34638307680295)) (node (lf 119861130461330) (lf 7231799294908138962958) (lf 119861130461330) (lf 119861130461330)) (node (lf 139653413519542) (lf 1062957271447273514) (lf 139653413519542) (lf 139653413519542))) (node (node (lf 50029859676187) (lf 900819991971561526) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341791) (lf 1318954) (lf 4228341791) (lf 4228341791)) (node (lf 1794139) (lf 7231799298206673846292) (lf 1794139) (lf 1794139)) (lf 3408145)) (node (node (lf 270367) (lf 6420241635954756255760) (lf 270367) (lf 270367)) (node (lf 44535120453701) (lf 74769609555976) (lf 44535120453701) (lf 44535120453701)) (node (lf 1827033) (lf 10066673686) (lf 1827033) (lf 1827033)) (lf 3227973)))) (node (node (node (node (lf 872488965) (lf 3457359) (lf 872488965) (lf 872488965)) (node (lf 161631296618535) (lf 6862900449926877265948) (lf 161631296618535) (lf 161631296618535)) (node (lf 119310502109321) (lf 909801896485928968) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911015) (lf 84665751076890) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828892453707914) (lf 756694357259911184) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 131403519221903) (lf 7600977379558972555294) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405666967751) (lf 7231871351402665394188) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773452463) (lf 91262820892710) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 954862087519248530) (lf 900812295390167080) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12416639129) (lf 88520215904270) (lf 12416639129) (lf 12416639129)) (node (lf 14832804037) (lf 747675606287958030) (lf 14832804037) (lf 14832804037)) (node (lf 2089087) (lf 1062957271447273522) (lf 2089087) (lf 2089087))) (node (node (lf 15944730714125) (lf 927851485340483656) (lf 15944730714125) (lf 15944730714125)) (node (lf 499761) (lf 630578717441228808) (lf 499761) (lf 499761)) (node (lf 6241755165) (lf 91269397528596) (lf 6241755165) (lf 6241755165)) (lf 3473693))) (node (node (node (lf 13355835527) (lf 3490145) (lf 13355835527) (lf 13355835527)) (node (lf 97318121824393) (lf 6862972507520915324956) (lf 97318121824393) (lf 97318121824393)) (node (lf 129207314784459) (lf 107761266884616) (lf 129207314784459) (lf 129207314784459)) (node (lf 1117024664621465800) (lf 891797393312727066) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 113811198828687) (lf 734173610880778264) (lf 113811198828687) (lf 113811198828687)) (node (lf 7583703081) (lf 8043618180232095678508) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125297806) (lf 909804095509250060) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192107217) (lf 7453367402570055188518) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 118209782161559) (lf 927836092177694764) (lf 118209782161559) (lf 118209782161559)) (node (lf 12752224443) (lf 882787998994300950) (lf 12752224443) (lf 12752224443)) (node (lf 14430036119) (lf 9529802766) (lf 14430036119) (lf 14430036119)) (node (lf 3162371) (lf 15972810802) (lf 3162371) (lf 3162371))) (node (node (lf 8117414157133615939732) (lf 1144027565989544014) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1450145) (lf 8781289765007005958152) (lf 1450145) (lf 1450145)) (node (lf 8523604059) (lf 8707773011286746021908) (lf 8523604059) (lf 8523604059)) (lf 3309863))) (node (node (node (lf 92919001325703) (lf 3441009) (lf 92919001325703) (lf 92919001325703)) (node (lf 163831125229611) (lf 8043681221830785957916) (lf 163831125229611) (lf 163831125229611)) (node (lf 130306155323595) (lf 6124958620587021942796) (lf 130306155323595) (lf 130306155323595)) (node (lf 1639378441399271468) (lf 3355787300) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 114908697059465) (lf 734173611149213724) (lf 114908697059465) (lf 114908697059465)) (node (lf 1378133375436881971) (lf 108862456733766) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 16174948559) (lf 8781713105571002810380) (lf 16174948559) (lf 16174948559)) (node (lf 138555109834932) (lf 129753513033766) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 84122774184073) (lf 1116988376039227438) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685107357) (lf 1318948) (lf 12685107357) (lf 12685107357)) (node (lf 8120901657) (lf 8560199055398266290190) (lf 8120901657) (lf 8120901657)) (node (lf 3383707) (lf 129755660517446) (lf 3383707) (lf 3383707))) (node (node (lf 122606218076311) (lf 6346364587667236257808) (lf 122606218076311) (lf 122606218076311)) (node (lf 1468220762757857351) (lf 675614713715015688) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14966972575) (lf 1044917583901655062) (lf 14966972575) (lf 14966972575)) (lf 3391797))) (node (node (node (lf 909811796654784651) (lf 3391869) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 1062952877965025420) (lf 8043564129339985739806) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8707854109071898132620) (lf 693631311247785996) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826572574799) (lf 1062957271447273508) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 15944596496389) (lf 783715955963707422) (lf 15944596496389) (lf 15944596496389)) (node (lf 12819292327) (lf 725162012774154252) (lf 12819292327) (lf 12819292327)) (node (lf 1744981) (lf 82472901722126) (lf 1744981) (lf 1744981)) (node (lf 13872528070709319761976) (lf 1062958370958917674) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 1270064574955225115) (lf 963870386754863158) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 4228243487) (lf 891820489163980868) (lf 4228243487) (lf 4228243487)) (node (lf 14832853195) (lf 7305604288900155785236) (lf 14832853195) (lf 14832853195)) (lf 3522833)) (node (node (lf 1319071) (lf 7527055287578597376016) (lf 1319071) (lf 1319071)) (node (lf 57729259986953) (lf 909801896485879816) (lf 57729259986953) (lf 57729259986953)) (node (lf 1810641) (lf 10066739222) (lf 1810641) (lf 1810641)) (lf 3211591)))) (node (node (node (node (lf 1409392645) (lf 3359063) (lf 1409392645) (lf 1409392645)) (node (lf 127005338443943) (lf 7822131141761518780444) (lf 127005338443943) (lf 127005338443943)) (node (lf 8560262142083443769540) (lf 882780298319118344) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 1062934181702828058) (lf 1908841) (lf 1908841))) (node (node (lf 43432789811215) (lf 819744752043212816) (lf 43432789811215) (lf 43432789811215)) (node (lf 855780697969049742) (lf 8043744273325080887326) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 131405532717255) (lf 8781397853597086302220) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855513644349823500462) (lf 1044926379994726438) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 47830836387863) (lf 963862690173468712) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622837) (lf 1044923633766301710) (lf 16711622837) (lf 16711622837)) (node (lf 1540282755513507862) (lf 7453232281387094294542) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 17114718431) (lf 1044943972181000242) (lf 17114718431) (lf 17114718431))) (node (node (lf 51129237069837) (lf 1117002669690388552) (lf 51129237069837) (lf 51129237069837)) (node (lf 96718788214909369626001440) (lf 8559919828922833928200) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353243) (lf 1071938082556952596) (lf 16980353243) (lf 16980353243)) (lf 3473695))) (node (node (node (lf 7305658333200028598407) (lf 3309929) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 6862999529118679597084) (lf 128104447402121) (lf 128104447402121)) (node (lf 1053962173263995018) (lf 108860778528776) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16040960235) (lf 10335174682) (lf 16040960235) (lf 16040960235))) (node (node (lf 7600842271574581174410) (lf 810737553325326360) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11879702673) (lf 8043618185729653817398) (lf 11879702673) (lf 11879702673)) (node (lf 5436465229) (lf 9395650572) (lf 5436465229) (lf 5436465229)) (node (lf 132507057660081) (lf 107763280150566) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7895918115861830975622) (lf 1135001675037114412) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094124085) (lf 88521021145114) (lf 4094124085) (lf 4094124085)) (node (lf 14967038103) (lf 1044913185855258638) (lf 14967038103) (lf 14967038103)) (node (lf 3252619) (lf 8781560013969997512772) (lf 3252619) (lf 3252619))) (node (node (lf 17044242358287) (lf 1080981569252753494) (lf 17044242358287) (lf 17044242358287)) (node (lf 42336097181701) (lf 6124985639985762959368) (lf 42336097181701) (lf 42336097181701)) (node (lf 6376054815) (lf 129752305074196) (lf 6376054815) (lf 6376054815)) (lf 3195179))) (node (node (node (lf 110512261243017) (lf 3539313) (lf 110512261243017) (lf 110512261243017)) (node (lf 24741897609229) (lf 8043744272225569259548) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 8781289767206029213708) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639725) (lf 127550328487972) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114910844559497) (lf 810737553593761820) (lf 114910844559497) (lf 114910844559497)) (node (lf 33538661834789) (lf 725160912994074632) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027432081) (lf 6124985643284297842702) (lf 14027432081) (lf 14027432081)) (node (lf 17114800343) (lf 111055640870954) (lf 17114800343) (lf 17114800343))) (node (node (lf 119307280490633) (lf 837768497676632116) (lf 119307280490633) (lf 119307280490633)) (node (lf 16980091061) (lf 891803996489564198) (lf 16980091061) (lf 16980091061)) (node (lf 14564384921) (lf 8707908115977032499214) (lf 14564384921) (lf 14564384921)) (node (lf 3326217) (lf 8781713139655863271498) (lf 3326217) (lf 3326217))) (node (node (lf 105014031999119) (lf 7600761199080276983824) (lf 105014031999119) (lf 105014031999119)) (node (lf 118211393167559) (lf 8707538817509052563464) (lf 118211393167559) (lf 118211393167559)) (node (lf 778321) (lf 7231871356900223533078) (lf 778321) (lf 778321)) (lf 3408193))) (node (node (node (lf 42334217707533) (lf 3506557) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941189349391) (lf 8043600158137004769310) (lf 26941189349391) (lf 26941189349391)) (node (lf 61028197556295) (lf 747674506507878412) (lf 61028197556295) (lf 61028197556295)) (node (lf 1648379043718479918) (lf 1062958370958917668) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 46732801155093) (lf 900809546275553310) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515577) (lf 88520081621004) (lf 1515577) (lf 1515577)) (node (lf 1531274456747122708) (lf 7453178238191565750286) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 2039993) (lf 1062960569982205994) (lf 2039993) (lf 2039993))) (node (node (lf 120407194837147) (lf 1144014371850010678) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325103) (lf 1044943976006484038) (lf 12819325103) (lf 12819325103)) (node (lf 14967070875) (lf 81366679322644) (lf 14967070875) (lf 14967070875)) (lf 3277079)) (node (node (lf 1368227) (lf 6862891440528599253016) (lf 1368227) (lf 1368227)) (node (lf 99135754527527676485861384) (lf 9127100424) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1712289) (lf 8781532967083465801750) (lf 1712289) (lf 1712289)) (lf 3424585))))) (node (node (node (node (node (lf 1138823) (lf 3293515) (lf 1138823) (lf 1138823)) (node (lf 1315075283132653572) (lf 7600842268271616311320) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 128107132035271) (lf 8560036922513145774088) (lf 128107132035271) (lf 128107132035271)) (node (lf 15705358498) (lf 8781541974282720559126) (lf 15705358498) (lf 15705358498))) (node (node (lf 112709673787531) (lf 3441023) (lf 112709673787531) (lf 112709673787531)) (node (lf 34637770743823) (lf 7896044219945569435678) (lf 34637770743823) (lf 34637770743823)) (node (lf 61029271330831) (lf 909804095509135372) (lf 61029271330831) (lf 61029271330831)) (node (lf 132507192058031) (lf 13556596772) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 99516339658901) (lf 1080953531370700830) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825639449) (lf 10805673996) (lf 3825639449) (lf 3825639449)) (node (lf 14832804037) (lf 882783596853886990) (lf 14832804037) (lf 14832804037)) (node (lf 1711438235534458940) (lf 15570108458) (lf 1711438235534458940) (lf 1711438235534458940))) (node (node (lf 6862900449933387776138) (lf 963872585778118714) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17114325175) (lf 13557309514) (lf 17114325175) (lf 17114325175)) (node (lf 6241869901) (lf 1044916484390027284) (lf 6241869901) (lf 6241869901)) (lf 3473689))) (node (node (node (lf 4630814725) (lf 3359067) (lf 4630814725) (lf 4630814725)) (node (lf 1384489) (lf 9297870667660967264284) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443753096) (lf 1071931485487251464) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1621357445551554600) (lf 91269800181786) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 1216014783430770703) (lf 954852740864573456) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1071961176664227982) (lf 7379481348182792060968) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131406606491847) (lf 909804095509184524) (lf 131406606491847) (lf 131406606491847)) (node (lf 62129856946281) (lf 891803990382493734) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1252047979033067543) (lf 1144006675268616232) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 33539064487963) (lf 747686058761961492) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564384967) (lf 78068681359374) (lf 14564384967) (lf 14564384967)) (node (lf 1056893) (lf 1062960569982206002) (lf 1056893) (lf 1056893))) (node (node (lf 85837127663781805736230924) (lf 1080976071694614604) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548473) (lf 6124958618387998687240) (lf 1548473) (lf 1548473)) (node (lf 16980353229) (lf 1071938082557018132) (lf 16980353229) (lf 16980353229)) (lf 3227941))) (node (node (node (lf 40134926016521) (lf 3342701) (lf 40134926016521) (lf 40134926016521)) (node (lf 1044936279962468488) (lf 7527109337371195686940) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 59928551710733) (lf 8707908112678497615880) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930637) (lf 127553684439066) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 82208726765350394861289480) (lf 927831143637172248) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 11879653521) (lf 8855419042361449857082) (lf 11879653521) (lf 11879653521)) (node (lf 7583965261) (lf 107761535320076) (lf 7583965261) (lf 7583965261)) (node (lf 9445818463007429755056) (lf 8707773021182350671910) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1253401) (lf 900815593925050414) (lf 1253401) (lf 1253401)) (node (lf 4094074909) (lf 91270269943844) (lf 4094074909) (lf 4094074909)) (node (lf 8120901719) (lf 7453367389375915655182) (lf 8120901719) (lf 8120901719)) (node (lf 3326211) (lf 129755526299716) (lf 3326211) (lf 3326211))) (node (node (lf 52231030431771) (lf 1117012565295038554) (lf 52231030431771) (lf 52231030431771)) (node (lf 117111747322053) (lf 7453151213295266594824) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070927) (lf 7231817313704694988822) (lf 14967070927) (lf 14967070927)) (lf 3457325))) (node (node (node (lf 900812294652559497) (lf 3449251) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 90673421238059478307651596) (lf 6862945487022662680606) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306155323533) (lf 7231790286609372577804) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127393965) (lf 111055640870948) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10134659219) (lf 927831143905607708) (lf 10134659219) (lf 10134659219)) (node (lf 103366442524820) (lf 891801246032773128) (lf 103366442524820) (lf 103366442524820)) (node (lf 14698602709) (lf 6124994650483552600078) (lf 14698602709) (lf 14698602709)) (node (lf 139654621610198) (lf 891820483057057834) (lf 139654621610198) (lf 139654621610198))) (node (node (lf 7969822190145161560200) (lf 1135006073083625524) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1564735) (lf 108862456250410) (lf 1564735) (lf 1564735)) (node (lf 14564270233) (lf 130851414065166) (lf 14564270233) (lf 14564270233)) (node (lf 3244303) (lf 130857453863016) (lf 3244303) (lf 3244303))) (node (node (lf 8191210140627843104910) (lf 7379409277394614468624) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1035945575462789254) (lf 8559982879317617229832) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1056849) (lf 82466727870486) (lf 1056849) (lf 1056849)) (lf 3547567)))) (node (node (node (node (lf 1335435) (lf 3457357) (lf 1335435) (lf 1335435)) (node (lf 30239724216359) (lf 6346391615862070296604) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035269) (lf 74770146476040) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 129752439291926) (lf 15638257831) (lf 15638257831))) (node (node (lf 774704907479523466) (lf 734170311808974864) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 91277957943850287122137102) (lf 9297996769550045495326) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858300615) (lf 9395535884) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203773485263) (lf 1071986461069115428) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 810733705035423890) (lf 810740302842593320) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 8120639513) (lf 88520215789582) (lf 8120639513) (lf 8120639513)) (node (lf 14295802005) (lf 1062927584633061390) (lf 14295802005) (lf 14295802005)) (node (lf 16980484317) (lf 891820483057057842) (lf 16980484317) (lf 16980484317))) (node (node (lf 8043618171440365453450) (lf 1135009371618508858) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516153) (lf 5460866824533992112136) (lf 516153) (lf 516153)) (node (lf 8389369941) (lf 7305658332095684329492) (lf 8389369941) (lf 8389369941)) (lf 3277083))) (node (node (node (lf 13355786375) (lf 3408225) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241161) (lf 6862963500321660567580) (lf 57727112241161) (lf 57727112241161)) (node (lf 181425459003467) (lf 8560172030501967134728) (lf 181425459003467) (lf 181425459003467)) (node (lf 136905372803241) (lf 1062934181702877210) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113810124972175) (lf 1116982327450206224) (lf 113810124972175) (lf 113810124972175)) (node (lf 7583703087) (lf 7527055302971760164908) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092566125297862) (lf 9395585036) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225898279995991730552880) (lf 1071947978161668134) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 100615985504407) (lf 837764099630121004) (lf 100615985504407) (lf 100615985504407)) (node (lf 32439015923739) (lf 10805739540) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827031) (lf 1044913185855193102) (lf 1827031) (lf 1827031)) (node (lf 2105597) (lf 15570108466) (lf 2105597) (lf 2105597))) (node (node (lf 121506572230797) (lf 1080977171206242382) (lf 121506572230797) (lf 121506572230797)) (node (lf 1515697) (lf 7453124191697502322696) (lf 1515697) (lf 1515697)) (node (lf 1826911) (lf 107762072190996) (lf 1826911) (lf 1826911)) (lf 3211559))) (node (node (node (lf 9740205152083120300036) (lf 3342703) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1342104577880981547) (lf 9150422815860589019164) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 100344827939109294114947084) (lf 129751499767816) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1639378441600868428) (lf 882796790993436708) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 82209907429036952849055752) (lf 1080953530968047640) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3691421747) (lf 88519813898248) (lf 3691421747) (lf 3691421747)) (node (lf 7583965201) (lf 111060070252556) (lf 7583965201) (lf 7583965201)) (node (lf 16980287669) (lf 8781695105466144456742) (lf 16980287669) (lf 16980287669))) (node (node (lf 84628054252200188107210772) (lf 963865988708352046) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389107741) (lf 111061479538724) (lf 8389107741) (lf 8389107741)) (node (lf 5973385241) (lf 8560181040999756775438) (lf 5973385241) (lf 5973385241)) (node (lf 3482023) (lf 8707908146763358076998) (lf 3482023) (lf 3482023))) (node (node (lf 86441664369572614550765582) (lf 1135039058432458864) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1630279) (lf 81372987424776) (lf 1630279) (lf 1630279)) (node (lf 17114587351) (lf 747680004066017302) (lf 17114587351) (lf 17114587351)) (lf 3227955))) (node (node (node (lf 10403045515) (lf 3187075) (lf 10403045515) (lf 10403045515)) (node (lf 103365905588364) (lf 6715398556030482104350) (lf 103365905588364) (lf 103365905588364)) (node (lf 130306960629901) (lf 81373255860236) (lf 130306960629901) (lf 130306960629901)) (node (lf 1135037413930401964) (lf 891820483057057828) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1237139) (lf 1134996726765027356) (lf 1237139) (lf 1237139)) (node (lf 30239992635415) (lf 10805641224) (lf 30239992635415) (lf 30239992635415)) (node (lf 14363033746) (lf 7305586271203111387150) (lf 14363033746) (lf 14363033746)) (node (lf 2039929) (lf 1071964470836232234) (lf 2039929) (lf 2039929))) (node (node (lf 50031738724379) (lf 918834390481076278) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341883) (lf 1056810) (lf 8523341883) (lf 8523341883)) (node (lf 51133398212635) (lf 82473304375316) (lf 51133398212635) (lf 51133398212635)) (lf 3440913)) (node (node (lf 270365) (lf 6862963493724590800912) (lf 270365) (lf 270365)) (node (lf 48933166964805) (lf 74770146426888) (lf 48933166964805) (lf 48933166964805)) (node (lf 1827025) (lf 891795194289471510) (lf 1827025) (lf 1827025)) (lf 3293509)))) (node (node (node (node (lf 1409359877) (lf 3391829) (lf 1409359877) (lf 1409359877)) (node (lf 161631833489447) (lf 7379409283991684235292) (lf 161631833489447) (lf 161631833489447)) (node (lf 128106595131529) (lf 1044909887320309768) (lf 128106595131529) (lf 128106595131529)) (node (lf 1892551) (lf 882790193923653658) (lf 1892551) (lf 1892551))) (node (node (lf 918828892453732493) (lf 774708755769425936) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 105015105872015) (lf 8043699237328807100446) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858267791) (lf 7453232280287582666764) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773255855) (lf 882796790993469478) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 954862087519273109) (lf 918826693899681832) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16711622839) (lf 882794047180668942) (lf 16711622839) (lf 16711622839)) (node (lf 121510330671253) (lf 747675606824828942) (lf 121510330671253) (lf 121510330671253)) (node (lf 1720445434923434046) (lf 1071964470836232242) (lf 1720445434923434046) (lf 1720445434923434046))) (node (node (lf 33537051025429) (lf 954873083104755784) (lf 33537051025429) (lf 33537051025429)) (node (lf 466993) (lf 630578717978099720) (lf 466993) (lf 466993)) (node (lf 8389369885) (lf 882786895388819476) (lf 8389369885) (lf 8389369885)) (lf 3490077))) (node (node (node (lf 11208417415) (lf 3514795) (lf 11208417415) (lf 11208417415)) (node (lf 128104984289447) (lf 7527055294175667142684) (lf 128104984289447) (lf 128104984289447)) (node (lf 129207314800843) (lf 8560181037701221892104) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117024664621465768) (lf 1044919782925025306) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 6420178585566483398790) (lf 756694357796782104) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7583703057) (lf 7600878309163263246382) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125265038) (lf 1044912086343630860) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192074449) (lf 8560172046994641551398) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 100615985488019) (lf 963864889196724268) (lf 100615985488019) (lf 100615985488019)) (node (lf 12617998490) (lf 10805755926) (lf 12617998490) (lf 12617998490)) (node (lf 1761431) (lf 882783596854001678) (lf 1761431) (lf 1761431)) (node (lf 3195139) (lf 8560181070686570725444) (lf 3195139) (lf 3195139))) (node (node (lf 8117414157133615939724) (lf 1080980469741125716) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9445588753034933305504) (lf 78074452492296) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087583) (lf 8781559987581718446100) (lf 6376087583) (lf 6376087583)) (lf 3326247))) (node (node (node (lf 92919001391241) (lf 3457393) (lf 92919001391241) (lf 92919001391241)) (node (lf 1417261) (lf 8043699236229295472668) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 639588115719241740) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057873101) (lf 107756703268900) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 114910844559503) (lf 756694358065217564) (lf 114910844559503) (lf 114910844559503)) (node (lf 1482805) (lf 1319041) (lf 1482805) (lf 1482805)) (node (lf 14027448465) (lf 129751768203276) (lf 14027448465) (lf 14027448465)) (node (lf 16644735156) (lf 130853024677926) (lf 16644735156) (lf 16644735156))) (node (node (lf 119307280507029) (lf 1135002774548742190) (lf 119307280507029) (lf 119307280507029)) (node (lf 16980091067) (lf 1056804) (lf 16980091067) (lf 16980091067)) (node (lf 14564384981) (lf 8707773007988211138574) (lf 14564384981) (lf 14564384981)) (node (lf 3178761) (lf 130855172161606) (lf 3178761) (lf 3178761))) (node (node (lf 105014032031887) (lf 5829873768000938803216) (lf 105014032031887) (lf 105014032031887)) (node (lf 179225630408775) (lf 7231799291609604079624) (lf 179225630408775) (lf 179225630408775)) (node (lf 17114587295) (lf 10066624534) (lf 17114587295) (lf 17114587295)) (lf 3359035))) (node (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 129754989961356) (lf 6862999530218191224862) (lf 129754989961356) (lf 129754989961356)) (node (lf 8707854109071898083468) (lf 7453178237092054122508) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826572574767) (lf 13153894436) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 29139004497941) (lf 810737553727979550) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819292311) (lf 725164211797442572) (lf 12819292311) (lf 12819292311)) (node (lf 48933972254741) (lf 693632410356760590) (lf 48933972254741) (lf 48933972254741)) (node (lf 13872528070709319761976) (lf 1071965570347876394) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 1270064576834273307) (lf 981884785264377910) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 8523341871) (lf 909834887673495620) (lf 8523341871) (lf 8523341871)) (node (lf 14832853147) (lf 7453178241490100633620) (lf 14832853147) (lf 14832853147)) (lf 3277077)) (node (node (lf 1319069) (lf 8043618164838932889616) (lf 1319069) (lf 1319069)) (node (lf 57730333745221) (lf 1044909887320260616) (lf 57730333745221) (lf 57730333745221)) (node (lf 1810593) (lf 7305793441184017317910) (lf 1810593) (lf 1810593)) (lf 3227975)))) (node (node (node (node (lf 2483134469) (lf 3408215) (lf 2483134469) (lf 2483134469)) (node (lf 6715398561535624495238) (lf 7895918118056491204636) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7969930299079227113608) (lf 891787497708077064) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642313) (lf 10335059994) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43433863553039) (lf 837759150552727568) (lf 43433863553039) (lf 43433863553039)) (node (lf 1071961176731410598) (lf 8855419026968287068190) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 113813078204559) (lf 91268860657676) (lf 113813078204559) (lf 113813078204559)) (node (lf 9372026984762365821102) (lf 1062940778772643878) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 47832447000599) (lf 981877088682983464) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416524441) (lf 1062938032275816462) (lf 12416524441) (lf 12416524441)) (node (lf 12617996333166656798742) (lf 8560036925811680657422) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 17114718399) (lf 1062958370958917682) (lf 17114718399) (lf 17114718399))) (node (node (lf 85835946946058649289785356) (lf 1135017068199903304) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564861) (lf 8707493781512778776584) (lf 1564861) (lf 1564861)) (node (lf 14832853149) (lf 9932455956) (lf 14832853149) (lf 14832853149)) (lf 3490079))) (node (node (node (lf 1122313) (lf 3342697) (lf 1122313) (lf 1122313)) (node (lf 128105521160329) (lf 8043591149838238384156) (lf 128105521160329) (lf 128105521160329)) (node (lf 1053962173398212746) (lf 8560199052099731406856) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 15906726091) (lf 107762474844186) (lf 15906726091) (lf 15906726091))) (node (node (lf 7600842271574581174406) (lf 819744752580083736) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16174686383) (lf 8043681238323460374586) (lf 16174686383) (lf 16174686383)) (node (lf 5436465225) (lf 7305793435686459179020) (lf 5436465225) (lf 5436465225)) (node (lf 132506789224625) (lf 8560181054193896308774) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7896026205551489900690) (lf 1144008874291871788) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4094124077) (lf 88521021210650) (lf 4094124077) (lf 4094124077)) (node (lf 14430036119) (lf 1062927584633176078) (lf 14430036119) (lf 14430036119)) (node (lf 3260675) (lf 111063828348996) (lf 3260675) (lf 3260675))) (node (node (lf 34636696870935) (lf 1117010366271782998) (lf 34636696870935) (lf 34636696870935)) (node (lf 11953868503918762827780) (lf 666607514460258312) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 8523604047) (lf 130851816718356) (lf 8523604047) (lf 8523604047)) (lf 3244331))) (node (node (node (lf 756688309946753158) (lf 3252619) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 59926403964965) (lf 8855419025868775440412) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306960629963) (lf 78074720927756) (lf 130306960629963) (lf 130306960629963)) (node (lf 130307900154029) (lf 130849266024484) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7674566190327676371080) (lf 819744752848519196) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 33538661834773) (lf 725164211529007112) (lf 33538661834773) (lf 33538661834773)) (node (lf 16174948553) (lf 7305577264003856629774) (lf 16174948553) (lf 16174948553)) (node (lf 17114800311) (lf 127550328553514) (lf 17114800311) (lf 17114800311))) (node (node (lf 6789122479188201341064) (lf 927840490224205876) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12684992669) (lf 909818394999078950) (lf 12684992669) (lf 12684992669)) (node (lf 14564368585) (lf 8781695092272004923406) (lf 14564368585) (lf 14564368585)) (node (lf 3178765) (lf 129755928952906) (lf 3178765) (lf 3178765))) (node (node (lf 122606218043535) (lf 8043483056850111528976) (lf 122606218043535) (lf 122606218043535)) (node (lf 113812943986823) (lf 82472499068936) (lf 113812943986823) (lf 113812943986823)) (node (lf 761945) (lf 8560036930209727168534) (lf 761945) (lf 761945)) (lf 3440961))) (node (node (node (lf 42334217805837) (lf 3539325) (lf 42334217805837) (lf 42334217805837)) (node (lf 61026184060971) (lf 7379535385880762466334) (lf 61026184060971) (lf 61026184060971)) (node (lf 43435743043599) (lf 76968632811532) (lf 43435743043599) (lf 43435743043599)) (node (lf 1648386740299874350) (lf 1071965570347876388) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 46732801187861) (lf 918823944785068062) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825655861) (lf 88520081686540) (lf 3825655861) (lf 3825655861)) (node (lf 12544200349672429617172) (lf 8781343811501069385742) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16712016089) (lf 1071967769371164714) (lf 16712016089) (lf 16712016089))) (node (node (lf 120409073885339) (lf 900822190994817082) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325087) (lf 1071965573770756166) (lf 12819325087) (lf 12819325087)) (node (lf 14698504347) (lf 81367216193556) (lf 14698504347) (lf 14698504347)) (lf 3326231)) (node (node (lf 29140078370853) (lf 8043483061248158040088) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912455614661) (lf 747672308289945608) (lf 114912455614661) (lf 114912455614661)) (node (lf 9445732885817342951584) (lf 107762206408726) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3162443))))) (node (node (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (node (lf 1315079681179164676) (lf 7896026202248525037592) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 114912455614601) (lf 8707610875103090622472) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040927463) (lf 108861718052886) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552835723) (lf 3473791) (lf 112711552835723) (lf 112711552835723)) (node (lf 61027123585067) (lf 8043618172535514284062) (lf 61027123585067) (lf 61027123585067)) (node (lf 100948774286038799349235726) (lf 1044912086343516172) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203907735759) (lf 1062977062656868388) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117108525703317) (lf 1116982328389730334) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120639541) (lf 725160913396727822) (lf 8120639541) (lf 8120639541)) (node (lf 1810645) (lf 891790796242845710) (lf 1810645) (lf 1810645)) (node (lf 1711438235534327868) (lf 1071986461069115434) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 8043492070650799079562) (lf 981886984287633466) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819226783) (lf 15570575464) (lf 12819226783) (lf 12819226783)) (node (lf 8389369947) (lf 1062930883167944724) (lf 8389369947) (lf 8389369947)) (lf 3490073))) (node (node (node (lf 9597689991) (lf 3539291) (lf 9597689991) (lf 9597689991)) (node (lf 31338833174565) (lf 9371657643955939688476) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663051) (lf 9127215112) (lf 1663051) (lf 1663051)) (node (lf 1621361843598065704) (lf 84665751126042) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 96216999387275) (lf 963859940119330832) (lf 96216999387275) (lf 96216999387275)) (node (lf 1450033) (lf 7600842277067709333544) (lf 1450033) (lf 1450033)) (node (lf 122609439662223) (lf 1044912086343565324) (lf 122609439662223) (lf 122609439662223)) (node (lf 111225898279995991999184976) (lf 909818389160411174) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1252047979033116695) (lf 783720904101576748) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 33539064422427) (lf 891801246838079508) (lf 33539064422427) (lf 33539064422427)) (node (lf 119311441649815) (lf 882783596853936142) (lf 119311441649815) (lf 119311441649815)) (node (lf 1056889) (lf 1071967769371164722) (lf 1056889) (lf 1056889))) (node (node (lf 86322065875085) (lf 1135019267223158860) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548465) (lf 639585916695986184) (lf 1548465) (lf 1548465)) (node (lf 14832738461) (lf 9932521492) (lf 14832738461) (lf 14832738461)) (lf 3309861))) (node (node (node (lf 40134926082057) (lf 3211631) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034123400) (lf 7822257242551085383708) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 51132458639373) (lf 8781695088973470040072) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727060930605) (lf 129752707727386) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 82209907356971112272592904) (lf 954852741401444376) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16174686377) (lf 9150566947541339553850) (lf 16174686377) (lf 16174686377)) (node (lf 5436448785) (lf 8707754992490189996044) (lf 5436448785) (lf 5436448785)) (node (lf 16980582613) (lf 8781559997477323096102) (lf 16980582613) (lf 16980582613))) (node (node (lf 13745439023113) (lf 918829992434565166) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107765) (lf 10804871204) (lf 8389107765) (lf 8389107765)) (node (lf 5973401625) (lf 8707745986390446866446) (lf 5973401625) (lf 5973401625)) (node (lf 3350935) (lf 130855037943876) (lf 3350935) (lf 3350935))) (node (node (lf 86440483642843358226989070) (lf 1135026963804553306) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 13691846853) (lf 8559955857719852957704) (lf 13691846853) (lf 13691846853)) (node (lf 17114587355) (lf 7305604289999667413014) (lf 17114587355) (lf 17114587355)) (lf 3506477))) (node (node (node (lf 9597722763) (lf 3473785) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238059478307602444) (lf 8043537107742221467678) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306960629957) (lf 7305577262904345001996) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135039063399416012) (lf 127550328553508) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 10403094675) (lf 954852741669879836) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 909815644542287880) (lf 1499191) (lf 1499191)) (node (lf 14698586259) (lf 675618012249899022) (lf 14698586259) (lf 14698586259)) (node (lf 139654621610166) (lf 909834881834975274) (lf 139654621610166) (lf 139654621610166))) (node (node (lf 1269787) (lf 1144013272338382900) (lf 1269787) (lf 1269787)) (node (lf 4228341815) (lf 111061479538730) (lf 4228341815) (lf 4228341815)) (node (lf 16711884953) (lf 675621310382129172) (lf 16711884953) (lf 16711884953)) (node (lf 3293455) (lf 130857722298476) (lf 3293455) (lf 3293455))) (node (node (lf 8191210140627843072142) (lf 7526983229984559317008) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1035945575865442438) (lf 84671522357256) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 106390194915959185433296928) (lf 882787994900447254) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3178821)))) (node (node (node (node (lf 1335443) (lf 3490125) (lf 1335443) (lf 1335443)) (node (lf 1324087980348211239) (lf 6420178592157042720796) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 114912455598217) (lf 882780298319052808) (lf 114912455598217) (lf 114912455598217)) (node (lf 1958119) (lf 130851950936086) (lf 1958119) (lf 1958119))) (node (node (lf 918820095555379338) (lf 734172510832263184) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 97318524477583) (lf 9371783745845017919518) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967755) (lf 747674506776330252) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773485231) (lf 15838576676) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 954848893111279762) (lf 819747502097350696) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12416639157) (lf 747686058359308302) (lf 12416639157) (lf 12416639157)) (node (lf 1745045) (lf 1071934784022020110) (lf 1745045) (lf 1745045)) (node (lf 16980484285) (lf 909834881834975282) (lf 16980484285) (lf 16980484285))) (node (node (lf 8043618172539877081226) (lf 1144016570873266234) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 516145) (lf 630578717038575624) (lf 516145) (lf 516145)) (node (lf 6241820701) (lf 8560036929110215540756) (lf 6241820701) (lf 6241820701)) (lf 3293467))) (node (node (node (lf 10134610055) (lf 3440993) (lf 10134610055) (lf 10134610055)) (node (lf 57727112224777) (lf 8043555121041219354652) (lf 57727112224777) (lf 57727112224777)) (node (lf 181425459019851) (lf 8707745983091911983112) (lf 181425459019851) (lf 181425459019851)) (node (lf 132506789159081) (lf 1071941381091835930) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113811198713999) (lf 1144003925214478352) (lf 113811198713999) (lf 113811198713999)) (node (lf 3288702993) (lf 7379535393577343860780) (lf 3288702993) (lf 3288702993)) (node (lf 8191291231262545068174) (lf 882782497342373900) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279994892218925104) (lf 11140481062) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 118208171548823) (lf 900814494413422636) (lf 118208171548823) (lf 118208171548823)) (node (lf 11584834534455804051482) (lf 88520752709654) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14967038103) (lf 1062927584633110542) (lf 14967038103) (lf 14967038103)) (node (lf 2105593) (lf 1071986461069115442) (lf 2105593) (lf 2105593))) (node (node (lf 121506572181645) (lf 1117005968225271886) (lf 121506572181645) (lf 121506572181645)) (node (lf 1515681) (lf 8559928836122088685576) (lf 1515681) (lf 1515681)) (node (lf 6376087639) (lf 8707754996888236507156) (lf 6376087639) (lf 6376087639)) (lf 3227943))) (node (node (node (lf 9740205152083657170948) (lf 3375473) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 163830319906859) (lf 9297996768450533867548) (lf 163830319906859) (lf 163830319906859)) (node (lf 100344827939109294114897932) (lf 130851011411976) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1639378441600868396) (lf 1071947978161569828) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 79724190736521) (lf 1116982327987077144) (lf 79724190736521) (lf 79724190736521)) (node (lf 3959857203) (lf 88520082333708) (lf 3959857203) (lf 3959857203)) (node (lf 14027448525) (lf 8707908114877520871436) (lf 14027448525) (lf 14027448525)) (node (lf 16913465556) (lf 127554489745446) (lf 16913465556) (lf 16913465556))) (node (node (lf 84628054252200188107210760) (lf 981880387217866798) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107381) (lf 130852689133604) (lf 12685107381) (lf 12685107381)) (node (lf 8120901705) (lf 8781541969884674048014) (lf 8120901705) (lf 8120901705)) (node (lf 3514795) (lf 8781695123058330501190) (lf 3514795) (lf 3514795))) (node (node (lf 87421577519247) (lf 1144046257687216240) (lf 87421577519247) (lf 87421577519247)) (node (lf 47834058006599) (lf 675614713312362504) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967038111) (lf 882787994900398102) (lf 14967038111) (lf 14967038111)) (lf 3277107))) (node (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 129754989985965) (lf 6862972508620426952734) (lf 129754989985965) (lf 129754989985965)) (node (lf 8707854109071898132676) (lf 82472767504396) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135039063399170220) (lf 909834881834975268) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 1269907) (lf 756694358199435294) (lf 1269907) (lf 1269907)) (node (lf 12416639143) (lf 725157614727577612) (lf 12416639143) (lf 12416639143)) (node (lf 14631469202) (lf 7453160223793056235534) (lf 14631469202) (lf 14631469202)) (node (lf 1693423836756508728) (lf 13153894442) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 50031738740763) (lf 927841589735833654) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228309023) (lf 108862456250418) (lf 4228309023) (lf 4228309023)) (node (lf 1558297154291458074) (lf 693635708891643924) (lf 1558297154291458074) (lf 1558297154291458074)) (lf 3457297)) (node (node (lf 270361) (lf 7600833256674315042832) (lf 270361) (lf 270361)) (node (lf 57729259987013) (lf 882780298319003656) (lf 57729259987013) (lf 57729259987013)) (node (lf 1826977) (lf 909809593067388950) (lf 1826977) (lf 1826977)) (lf 3342661)))) (node (node (node (node (lf 2483101701) (lf 3424597) (lf 2483101701) (lf 2483101701)) (node (lf 161631833538599) (lf 7526983236581629083676) (lf 161631833538599) (lf 161631833538599)) (node (lf 128107132035209) (lf 1071931485487185928) (lf 128107132035209) (lf 128107132035209)) (node (lf 1892519) (lf 891797393312612378) (lf 1892519) (lf 1892519))) (node (node (lf 1171471) (lf 783715955024183312) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 8043708244528061857822) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967695) (lf 8560036924712169029644) (lf 131405666967695) (lf 131405666967695)) (node (lf 9372026984762366017742) (lf 891803990382428198) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1237015) (lf 927833893154439208) (lf 1237015) (lf 1237015)) (node (lf 12416622761) (lf 891801246435426318) (lf 12416622761) (lf 12416622761)) (node (lf 14295802005) (lf 7231871352502177021966) (lf 14295802005) (lf 14295802005)) (node (lf 1720445434923302974) (lf 13153894450) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 51129237069845) (lf 963880282359513160) (lf 51129237069845) (lf 51129237069845)) (node (lf 1056825) (lf 7231754255613330292744) (lf 1056825) (lf 1056825)) (node (lf 14832853205) (lf 891794094777778196) (lf 14832853205) (lf 14832853205)) (lf 3359007))) (node (node (node (lf 13355901063) (lf 3539297) (lf 13355901063) (lf 13355901063)) (node (lf 101716168335497) (lf 7600842270470639566876) (lf 101716168335497) (lf 101716168335497)) (node (lf 981897982156300426) (lf 8707754990291166740488) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1080992019110232232) (lf 1062934181702942746) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 7600770206283894702214) (lf 774708756306296856) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879702701) (lf 8043618181331607306286) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092016033906830) (lf 1062926485121548300) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507191877809) (lf 8707745999584586399782) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 118209782210711) (lf 981879287706239020) (lf 118209782210711) (lf 118209782210711)) (node (lf 12752216218) (lf 88521021095962) (lf 12752216218) (lf 12752216218)) (node (lf 14967038151) (lf 891790796242960398) (lf 14967038151) (lf 14967038151)) (node (lf 3219847) (lf 108864805060676) (lf 3219847) (lf 3219847))) (node (node (lf 8117414157133615890572) (lf 1117009266760155220) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1613893) (lf 5534689829625983565832) (lf 1613893) (lf 1613893)) (node (lf 6376054863) (lf 111060607123476) (lf 6376054863) (lf 6376054863)) (lf 3522857))) (node (node (node (lf 110511187435657) (lf 3482023) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055131661) (lf 8043708243428550230044) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849541) (lf 8559928838321111941132) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507057873069) (lf 108856349114404) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 97316510998665) (lf 774708756574732316) (lf 97316510998665) (lf 97316510998665)) (node (lf 31339638579237) (lf 725156514947497992) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027432137) (lf 130851279847436) (lf 14027432137) (lf 14027432137)) (node (lf 16913170612) (lf 107756703334442) (lf 16913170612) (lf 16913170612))) (node (node (lf 101715094462601) (lf 1144009973803499566) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685058221) (lf 91270269976614) (lf 12685058221) (lf 12685058221)) (node (lf 14564384969) (lf 8781559984283183562766) (lf 14564384969) (lf 14564384969)) (node (lf 3211529) (lf 8781695125257353756746) (lf 3211529) (lf 3211529))) (node (node (lf 122606218076303) (lf 6420169578360718196752) (lf 122606218076303) (lf 122606218076303)) (node (lf 179226167279687) (lf 7305586267904576503816) (lf 179226167279687) (lf 179226167279687)) (node (lf 778333) (lf 747680004334469142) (lf 778333) (lf 778333)) (lf 3350935))) (node (node (node (lf 24740957921293) (lf 3441021) (lf 24740957921293) (lf 24740957921293)) (node (lf 1062952877965025420) (lf 8043591150937750011934) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1695823) (lf 8707556834106585333772) (lf 1695823) (lf 1695823)) (node (lf 62129856700463) (lf 909835981346619428) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 46731190542357) (lf 819744752982736926) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282290327) (lf 88520081571852) (lf 12282290327) (lf 12282290327)) (node (lf 51132995510293) (lf 693632410759413774) (lf 51132995510293) (lf 51132995510293)) (node (lf 2040041) (lf 13288128554) (lf 2040041) (lf 2040041))) (node (node (lf 1270064576834289691) (lf 1080963977066709046) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8523341855) (lf 13154656324) (lf 8523341855) (lf 8523341855)) (node (lf 121510733373595) (lf 84672327663636) (lf 121510733373595) (lf 121510733373595)) (lf 3293461)) (node (node (lf 1319065) (lf 7600977371862391160848) (lf 1319065) (lf 1319065)) (node (lf 57729259970569) (lf 1062924286098178056) (lf 57729259970569) (lf 57729259970569)) (node (lf 1777873) (lf 8560172038198548529174) (lf 1777873) (lf 1777873)) (lf 3293511)))) (node (node (node (node (lf 4630618117) (lf 3424599) (lf 4630618117) (lf 4630618117)) (node (lf 8486285992611741450374) (lf 8043492070646436053020) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8560226109437932765320) (lf 909801896485994504) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642281) (lf 7305658335394219212826) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 43433863667727) (lf 900809545336029200) (lf 43433863667727) (lf 43433863667727)) (node (lf 1071953480082833550) (lf 9150566932148176764958) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 131406606491851) (lf 76969169731596) (lf 131406606491851) (lf 131406606491851)) (node (lf 9372026984762097385646) (lf 1071947978161602598) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 47832447049751) (lf 1080956280485314600) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622825) (lf 1071945231530573838) (lf 16711622825) (lf 16711622825)) (node (lf 14564384967) (lf 8707610878401625505806) (lf 14564384967) (lf 14564384967)) (node (lf 17114587327) (lf 1071965570347876402) (lf 17114587327) (lf 17114587327))) (node (node (lf 85837127537679366701088780) (lf 1144024267454660680) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564857) (lf 5460875831733246869512) (lf 1564857) (lf 1564857)) (node (lf 14832804045) (lf 882786895388885012) (lf 14832804045) (lf 14832804045)) (lf 3522847))) (node (node (node (lf 13745036271621) (lf 3178861) (lf 13745036271621) (lf 13745036271621)) (node (lf 828759099802173576) (lf 6863008536317934354460) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1679437) (lf 8707773004689676255240) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 8560181047596826542106) (lf 16040943819) (lf 16040943819))) (node (node (lf 7600842271574514024582) (lf 837759151089598488) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11879686313) (lf 8043699252721969889338) (lf 11879686313) (lf 11879686313)) (node (lf 7583965263) (lf 7453367388276404027404) (lf 7583965263) (lf 7583965263)) (node (lf 9445818464107210014928) (lf 8707755006783841157158) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 7896026202252887867526) (lf 810743601377476654) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094124061) (lf 891801247240732698) (lf 4094124061) (lf 4094124061)) (node (lf 1777753) (lf 1071934784022134798) (lf 1777753) (lf 1777753)) (node (lf 3285391) (lf 8781695121958818873412) (lf 3285391) (lf 3285391))) (node (node (lf 52228882915351) (lf 1135024764781297750) (lf 52228882915351) (lf 52228882915351)) (node (lf 1459208065542299652) (lf 666607514997129224) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 6375989279) (lf 693636808403271702) (lf 6375989279) (lf 6375989279)) (lf 3309867))) (node (node (node (lf 900803498022609030) (lf 3375481) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 33538124898317) (lf 9150566931048665137180) (lf 33538124898317) (lf 33538124898317)) (node (lf 121509793849485) (lf 666609713080860684) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104396091597) (lf 344100) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7674638256168252850316) (lf 837759151358033948) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 29140480991253) (lf 88519813136392) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027399313) (lf 8781316789903305113614) (lf 14027399313) (lf 14027399313)) (node (lf 16711868599) (lf 129749620244522) (lf 16711868599) (lf 16711868599))) (node (node (lf 7969714099905612644488) (lf 954862087988478004) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16980091053) (lf 1071947981584711718) (lf 16980091053) (lf 16980091053)) (node (lf 16711885013) (lf 127552879132686) (lf 16711885013) (lf 16711885013)) (node (lf 3244301) (lf 130855440597066) (lf 3244301) (lf 3244301))) (node (node (lf 122608365592719) (lf 6198817656675055681552) (lf 122608365592719) (lf 122608365592719)) (node (lf 127008023044231) (lf 693629111821877256) (lf 127008023044231) (lf 127008023044231)) (node (lf 761937) (lf 8707610882799672016918) (lf 761937) (lf 761937)) (lf 3473729))) (node (node (node (lf 9887797121270329483268) (lf 3359103) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 26941189316623) (lf 7527109338470707314718) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232104534031) (lf 76969169682444) (lf 52232104534031) (lf 52232104534031)) (node (lf 140203907735787) (lf 13288128548) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10182836931263069331460) (lf 927831144039825438) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 3825655849) (lf 891801246301208588) (lf 3825655849) (lf 3825655849)) (node (lf 14564368581) (lf 84671925010446) (lf 14564368581) (lf 14564368581)) (node (lf 16712016089) (lf 13556596778) (lf 16712016089) (lf 16712016089))) (node (node (lf 120407194820755) (lf 918836589504331834) (lf 120407194820755) (lf 120407194820755)) (node (lf 17114325179) (lf 13288874054) (lf 17114325179) (lf 17114325179)) (node (lf 999920078253801626) (lf 882786895388770324) (lf 999920078253801626) (lf 999920078253801626)) (lf 3375385)) (node (node (lf 24741763391493) (lf 6862900447727854010392) (lf 24741763391493) (lf 24741763391493)) (node (lf 119310502125765) (lf 7231871349203642138632) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925351) (lf 7453376400973216923670) (lf 1925351) (lf 1925351)) (lf 3195211))))) (node (node (node (node (node (lf 1335431) (lf 3391821) (lf 1335431) (lf 1335431)) (node (lf 1315079681447600132) (lf 8043618169236979400728) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 128107668906183) (lf 8781397851398063046664) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908967) (lf 111060741341206) (lf 1908967) (lf 1908967))) (node (node (lf 95118293082253) (lf 3506559) (lf 95118293082253) (lf 95118293082253)) (node (lf 61026049810447) (lf 8855274911780210950174) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929465358) (lf 1062926485121433612) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735727) (lf 1071984262045827108) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117110136316053) (lf 774711505823563816) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825541145) (lf 725162012908371982) (lf 3825541145) (lf 3825541145)) (node (lf 14832803989) (lf 909805195020763150) (lf 14832803989) (lf 14832803989)) (node (lf 14020102025498287898684) (lf 15838576682) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 8043618172539944263826) (lf 1080966176089964602) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 17114325167) (lf 15839010924) (lf 17114325167) (lf 17114325167)) (node (lf 6241869853) (lf 9932406804) (lf 6241869853) (lf 6241869853)) (lf 3522841))) (node (node (node (lf 10134560903) (lf 3318163) (lf 10134560903) (lf 10134560903)) (node (lf 22542605918217) (lf 6862945485923151052828) (lf 22542605918217) (lf 22542605918217)) (node (lf 50033081294923) (lf 7305793433487435923464) (lf 50033081294923) (lf 50033081294923)) (node (lf 128108608430249) (lf 909811792090578970) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 87420906365063) (lf 981874338628845584) (lf 87420906365063) (lf 87420906365063)) (node (lf 3288719401) (lf 8043618178033072422952) (lf 3288719401) (lf 3288719401)) (node (lf 131405532684431) (lf 1062926485121482764) (lf 131405532684431) (lf 131405532684431)) (node (lf 111225898279995991999184944) (lf 1044926379994791974) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 100615582834835) (lf 810742501865848876) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638576115755) (lf 909815645347594260) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564384919) (lf 891790796242894862) (lf 14564384919) (lf 14564384919)) (node (lf 1056881) (lf 13556596786) (lf 1056881) (lf 1056881))) (node (node (lf 103914386186389) (lf 1144026466477916236) (lf 103914386186389) (lf 103914386186389)) (node (lf 1548449) (lf 7231763262812585050120) (lf 1548449) (lf 1548449)) (node (lf 16980353181) (lf 7305793440084505690132) (lf 16980353181) (lf 16980353181)) (lf 3326245))) (node (node (node (lf 9740061028098951421956) (lf 3244399) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1044936280432255112) (lf 8043618171436002656284) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 59928551661581) (lf 127552476479496) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722466349) (lf 130852219371546) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 82209907429036952849072140) (lf 963859940656201752) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16174686353) (lf 9298140900131284402234) (lf 16174686353) (lf 16174686353)) (node (lf 7583965257) (lf 108861046964236) (lf 7583965257) (lf 7583965257)) (node (lf 16980582581) (lf 111061815083046) (lf 16980582581) (lf 16980582581))) (node (node (lf 31337759301653) (lf 927837191689322542) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094009373) (lf 107762944606244) (lf 4094009373) (lf 4094009373)) (node (lf 5973385289) (lf 8781532962685419290638) (lf 5973385289) (lf 5973385289)) (node (lf 3416479) (lf 8560199086184591867974) (lf 3416479) (lf 3416479))) (node (node (lf 86441664369572614550798358) (lf 1144034163059310682) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14228717765) (lf 8707529810309797806088) (lf 14228717765) (lf 14228717765)) (node (lf 14967070879) (lf 7453178242589612261398) (lf 14967070879) (lf 14967070879)) (lf 3506479))) (node (node (node (lf 10403029131) (lf 3506553) (lf 10403029131) (lf 10403029131)) (node (lf 130304007577741) (lf 6862963501421172195358) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793800333) (lf 7453151215494289850380) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135039063399415980) (lf 129749620244516) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1220755) (lf 963859940924637212) (lf 1220755) (lf 1220755)) (node (lf 31339772796967) (lf 1044923633363648520) (lf 31339772796967) (lf 31339772796967)) (node (lf 14631485652) (lf 675618012786769934) (lf 14631485652) (lf 14631485652)) (node (lf 136354878636214) (lf 1044942872669356074) (lf 136354878636214) (lf 136354878636214))) (node (node (lf 32437673631771) (lf 837769597188259894) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341807) (lf 130852689133610) (lf 4228341807) (lf 4228341807)) (node (lf 9150562459341049888920) (lf 6124994653782087483412) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3375377)) (node (node (lf 1318945) (lf 8043492064049366286352) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 747672307484622856) (lf 1646665) (lf 1646665)) (node (lf 1827037) (lf 1071939182068580374) (lf 1827037) (lf 1827037)) (lf 3195205)))) (node (node (node (node (lf 89070240874630) (lf 3359055) (lf 89070240874630) (lf 89070240874630)) (node (lf 1324087980348211239) (lf 6641539521041959993372) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128107668906181) (lf 891787497708011528) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911047) (lf 84665214205978) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828891648401546) (lf 734173610343907344) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 131403519221927) (lf 8043681222930297585694) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858300559) (lf 747674507313201164) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773452495) (lf 15972810788) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 954862087250813074) (lf 837761900606865448) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12416639145) (lf 88520215838734) (lf 12416639145) (lf 12416639145)) (node (lf 119311307415701) (lf 9529753614) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153060608667254972) (lf 1044942872669356082) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 1286173) (lf 918844286085726280) (lf 1286173) (lf 1286173)) (node (lf 499769) (lf 6124949611188743929864) (lf 499769) (lf 499769)) (node (lf 8389369933) (lf 8781397857995132813332) (lf 8389369933) (lf 8389369933)) (lf 3391773))) (node (node (node (lf 11208351879) (lf 3473761) (lf 11208351879) (lf 11208351879)) (node (lf 89464347826477860678582308) (lf 9297933718055750565916) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 120410416455883) (lf 8781532959386884407304) (lf 120410416455883) (lf 120410416455883)) (node (lf 136904835670185) (lf 10335109146) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 113810124955783) (lf 734172511369134104) (lf 113810124955783) (lf 113810124955783)) (node (lf 3288670225) (lf 7527109346167288709164) (lf 3288670225) (lf 3288670225)) (node (lf 8781587041621250719886) (lf 891789696731332620) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507192107241) (lf 7305793449980110340134) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118207768879239) (lf 918828892922937388) (lf 118207768879239) (lf 118207768879239)) (node (lf 104466222637210) (lf 82472029470742) (lf 104466222637210) (lf 104466222637210)) (node (lf 1761479) (lf 1071934784022069262) (lf 1761479) (lf 1761479)) (node (lf 2105585) (lf 15838576690) (lf 2105585) (lf 2105585))) (node (node (lf 8117288054694580748428) (lf 1135020366734786638) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 2105529) (lf 8707502788712033533960) (lf 2105529) (lf 2105529)) (node (lf 6376087631) (lf 108861583835156) (lf 6376087631) (lf 6376087631)) (lf 3260711))) (node (node (node (lf 84122371432583) (lf 3408241) (lf 84122371432583) (lf 84122371432583)) (node (lf 163831125213227) (lf 9371783744745506291740) (lf 163831125213227) (lf 163831125213227)) (node (lf 114912724082885) (lf 639588115316588556) (lf 114912724082885) (lf 114912724082885)) (node (lf 1639371844329504812) (lf 11140382756) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 114908697059469) (lf 1144003925751349272) (lf 114908697059469) (lf 114908697059469)) (node (lf 3959873587) (lf 88520216551438) (lf 3959873587) (lf 3959873587)) (node (lf 14027448521) (lf 8781695091172493295628) (lf 14027448521) (lf 14027448521)) (node (lf 16913465524) (lf 8781713119864653971494) (lf 16913465524) (lf 16913465524))) (node (node (lf 84628054252200188107194376) (lf 1080959579020197934) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107373) (lf 294945) (lf 12685107373) (lf 12685107373)) (node (lf 5973286937) (lf 108861181181966) (lf 5973286937) (lf 5973286937)) (node (lf 3547567) (lf 127556637229126) (lf 3547567) (lf 3547567))) (node (node (lf 105014032031895) (lf 5829855753602429288464) (lf 105014032031895) (lf 105014032031895)) (node (lf 1468220762757857351) (lf 6124994647185017716744) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 17114587343) (lf 891795194289356822) (lf 17114587343) (lf 17114587343)) (lf 3309875))) (node (node (node (lf 13624369291) (lf 3375485) (lf 13624369291) (lf 13624369291)) (node (lf 129754184654988) (lf 7600842271570151194654) (lf 129754184654988) (lf 129754184654988)) (node (lf 8117504253868195217548) (lf 693631310845132812) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 1044942872669356068) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 774708756708950046) (lf 1220629) (lf 1220629)) (node (lf 12416639127) (lf 725160913262510092) (lf 12416639127) (lf 12416639127)) (node (lf 14631485586) (lf 8781325797102559870990) (lf 14631485586) (lf 14631485586)) (node (lf 1693423836756377656) (lf 1044943972181000234) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 1270046982769180699) (lf 954863187500105782) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 8523341879) (lf 1318962) (lf 8523341879) (lf 8523341879)) (node (lf 12765570287955624935450) (lf 693635709831168020) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3490065)) (node (node (lf 270353) (lf 6715398548333900709904) (lf 270353) (lf 270353)) (node (lf 40136939708425) (lf 891787497707962376) (lf 40136939708425) (lf 40136939708425)) (node (lf 1810649) (lf 1062931982679687190) (lf 1810649) (lf 1810649)) (lf 3162439)))) (node (node (node (node (lf 4630585349) (lf 3539285) (lf 4630585349) (lf 4630585349)) (node (lf 100617059377319) (lf 7600770212876601507868) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107668906121) (lf 9127149576) (lf 128107668906121) (lf 128107668906121)) (node (lf 15503777959) (lf 1044919782924910618) (lf 15503777959) (lf 15503777959))) (node (node (lf 25840603766799) (lf 810737552788455440) (lf 25840603766799) (lf 25840603766799)) (node (lf 131404458745999) (lf 8043735266125826129950) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609439695047) (lf 8707610877302113878028) (lf 122609439695047) (lf 122609439695047)) (node (lf 9372026984762366017710) (lf 909818389160345638) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 30238650343447) (lf 954855490918711336) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416622745) (lf 909815644944941070) (lf 12416622745) (lf 12416622745)) (node (lf 1761367) (lf 7305658328797149446158) (lf 1761367) (lf 1761367)) (node (lf 14093889002892771967038) (lf 909835981346619442) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 33537051025421) (lf 1080973872671359048) (lf 33537051025421) (lf 33537051025421)) (node (lf 1056817) (lf 7305541231908302716936) (lf 1056817) (lf 1056817)) (node (lf 14832853197) (lf 909808493555695636) (lf 14832853197) (lf 14832853197)) (lf 3440927))) (node (node (node (lf 13356032135) (lf 3178857) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160359) (lf 8043564128240474112028) (lf 128105521160359) (lf 128105521160359)) (node (lf 1053955576194228362) (lf 8781541966586139164680) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1117020816129196200) (lf 1071941381091901466) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 7600842263877932630150) (lf 783715955561054232) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11879702697) (lf 8043618184630142189620) (lf 11879702697) (lf 11879702697)) (node (lf 1712209) (lf 1071933684510507020) (lf 1712209) (lf 1712209)) (node (lf 132507057856721) (lf 8781532975879558823974) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6715326495144419672198) (lf 1080958479508570156) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548349) (lf 747686059164614682) (lf 1548349) (lf 1548349)) (node (lf 122609976533143) (lf 909805195020877838) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227907) (lf 8560199085085080240196) (lf 3227907) (lf 3227907))) (node (node (lf 1302559) (lf 1135023665269669972) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 666607514057605128) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604055) (lf 127553281785876) (lf 8523604055) (lf 8523604055)) (lf 3162411))) (node (node (node (lf 110512261177481) (lf 3506545) (lf 110512261177481) (lf 110512261177481)) (node (lf 33538124898341) (lf 8043735265026314502172) (lf 33538124898341) (lf 33538124898341)) (node (lf 130305886871749) (lf 8707502790911056789516) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639757) (lf 111055640805412) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 114908697043081) (lf 783715955829489692) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339638579221) (lf 725157614459142152) (lf 31339638579221) (lf 31339638579221)) (node (lf 16174948557) (lf 666610812592488462) (lf 16174948557) (lf 16174948557)) (node (lf 17114800359) (lf 108856349179946) (lf 17114800359) (lf 17114800359))) (node (node (lf 119307280507017) (lf 819754099167117364) (lf 119307280507017) (lf 119307280507017)) (node (lf 12685058205) (lf 141298384584742) (lf 12685058205) (lf 12685058205)) (node (lf 16711885015) (lf 111060204470286) (lf 16711885015) (lf 16711885015)) (node (lf 3293449) (lf 127556905664586) (lf 3293449) (lf 3293449))) (node (node (lf 122608365592731) (lf 6862891436130552741904) (lf 122608365592731) (lf 122608365592731)) (node (lf 179226167328839) (lf 8559964864919107715080) (lf 179226167328839) (lf 179226167328839)) (node (lf 778329) (lf 747680004871340054) (lf 778329) (lf 778329)) (lf 3375425))) (node (node (node (lf 42333143965709) (lf 3473789) (lf 42333143965709) (lf 42333143965709)) (node (lf 1433647) (lf 6863008537417445982238) (lf 1433647) (lf 1433647)) (node (lf 44535523139599) (lf 84671790792716) (lf 44535523139599) (lf 44535523139599)) (node (lf 69826438094895) (lf 1044943972181000228) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 29138736029701) (lf 837759151492251678) (lf 29138736029701) (lf 29138736029701)) (node (lf 855785096552431766) (lf 141296639705100) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 12544200349672429617172) (lf 7305604285601620901902) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2040025) (lf 1044946171204288554) (lf 2040025) (lf 2040025))) (node (node (lf 102815008792731) (lf 1116992774085738550) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325111) (lf 909835987185123398) (lf 12819325111) (lf 12819325111)) (node (lf 14967070923) (lf 747678904554389524) (lf 14967070923) (lf 14967070923)) (lf 3211543)) (node (node (lf 1319057) (lf 5829873772398985314328) (lf 1319057) (lf 1319057)) (node (lf 99135164195684672269221896) (lf 1071931485487136776) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1777825) (lf 8707745990788493377558) (lf 1777825) (lf 1777825)) (lf 3342663)))) (node (node (node (node (lf 2483200005) (lf 3473751) (lf 2483200005) (lf 2483200005)) (node (lf 8486322021408760414342) (lf 8855148809891132719132) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8560262138234951729288) (lf 1044909887320375304) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129453998121) (lf 8707610884998695272474) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1216014782356914191) (lf 918823943845543952) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 1071961176731410574) (lf 9298140884738121613342) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 122609439694991) (lf 882782497342308364) (lf 122609439694991) (lf 122609439694991)) (node (lf 9372022478413690945710) (lf 11140415526) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1252030385236410391) (lf 1116985077504344104) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 16711622809) (lf 10805690382) (lf 16711622809) (lf 16711622809)) (node (lf 1777879) (lf 8781397854696597929998) (lf 1777879) (lf 1777879)) (node (lf 1153061708313116862) (lf 13288128562) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 85837127663781805736280084) (lf 927853684363739212) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564849) (lf 5534662808028219293704) (lf 1564849) (lf 1564849)) (node (lf 16980353237) (lf 909808493555761172) (lf 16980353237) (lf 16980353237)) (lf 3178789))) (node (node (node (lf 22541666230281) (lf 3244397) (lf 22541666230281) (lf 22541666230281)) (node (lf 1044936280432255142) (lf 8043600157037493141532) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 59928551710789) (lf 8781559980984648679432) (lf 59928551710789) (lf 59928551710789)) (node (lf 130857723322570) (lf 108861986488346) (lf 130857723322570) (lf 130857723322570))) (node (node (lf 1187857) (lf 900809545872900120) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 8043708259921224646714) (lf 11879686289) (lf 11879686289)) (node (lf 5436465169) (lf 8560172032700990390284) (lf 5436465169) (lf 5436465169)) (node (lf 9445818464107209818288) (lf 8781541983078813581350) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 7896026205551489900678) (lf 819750800632234030) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8389107771) (lf 1071945232335880218) (lf 8389107771) (lf 8389107771)) (node (lf 5973401685) (lf 9529868302) (lf 5973401685) (lf 5973401685)) (node (lf 3293443) (lf 127556503011396) (lf 3293443) (lf 3293443))) (node (node (lf 34636696870927) (lf 1144031964036055126) (lf 34636696870927) (lf 34636696870927)) (node (lf 1459212463588810756) (lf 7231790284410349322248) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 8523603999) (lf 6125012669280108625942) (lf 8523603999) (lf 8523603999)) (lf 3326251))) (node (node (node (lf 900812294115631238) (lf 3408249) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 59926403964941) (lf 9298140883638609985564) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886871693) (lf 666609713483513868) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091565) (lf 107756703334436) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7674638256168252850312) (lf 900809546141335580) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11363464596172608782356) (lf 88519813185544) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 16174948497) (lf 81373390077966) (lf 16174948497) (lf 16174948497)) (node (lf 17114521783) (lf 130849266090026) (lf 17114521783) (lf 17114521783))) (node (node (lf 7969822190145161576596) (lf 981883685752750132) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16980091037) (lf 11141390374) (lf 16980091037) (lf 16980091037)) (node (lf 14564368537) (lf 8781713106670514438158) (lf 14564368537) (lf 14564368537)) (node (lf 3293453) (lf 8781713156148537688168) (lf 3293453) (lf 3293453))) (node (node (lf 8191075032088930599054) (lf 6346391609265000529936) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1035945575865450695) (lf 693629112224530440) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1056857) (lf 8781397859094644441110) (lf 1056857) (lf 1056857)) (lf 3506497))) (node (node (node (lf 9887797121271134789636) (lf 3383707) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 25841409253391) (lf 7600896314765679738910) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197556239) (lf 882782497342259212) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507192090831) (lf 1062960569982205988) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10182981059645284720644) (lf 963859941058854942) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 3825655833) (lf 1044923633632083980) (lf 3825655833) (lf 3825655833)) (node (lf 1777877) (lf 747675606019506190) (lf 1777877) (lf 1777877)) (node (lf 2072701) (lf 1062977062656868394) (lf 2072701) (lf 2072701))) (node (node (lf 120407194820747) (lf 927843788759089210) (lf 120407194820747) (lf 120407194820747)) (node (lf 12819292335) (lf 1044946175029739594) (lf 12819292335) (lf 12819292335)) (node (lf 1810525) (lf 891794094777729044) (lf 1810525) (lf 1810525)) (lf 3408153)) (node (node (lf 29139809902597) (lf 8043492068447412797464) (lf 29139809902597) (lf 29139809902597)) (node (lf 128106595147973) (lf 7305658325498614562824) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892515) (lf 8560181045397803286550) (lf 1892515) (lf 1892515)) (lf 3244363))))))
set_option maxRecDepth 524288 in
private def p34303 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a854c02d039a02f23fec7fd0cf621164368844955f3f0c10a49f5955e28ac03b89ea93e30fb41de49e593e227d404e89e4a14f026404d8a709f4f06e43b1c0a300023e9c3b150a583d603d4183814e82c30afc06e405180a2058220fc4df058e037a20ec41d0bea107a851c35f0e1d40b6266902ca14313542cb85fa8d571c9c355509f89ba03720dac1f3036942761a58706a1371e543be50998bce17ac23850978aaa172426785faa12b18e434f48258c5218ac02f479d876e130422643f78a8e0edc1fb456d838e15b4412879ca127151408c814aa12307bc03b85910345423e0f5834700ea068a7e5c0011f9605ba7f7c0e71fdd42360348434a11715640af50898f66084a831d063077d421e22c908580d20232841c0ed20f93dde42b876f90661dba564c2b30996031a546c515078d1c262c9906d144a1c22530c5310271293e2c9834b0e12067c512c8790f2720cc3c9478f8f1e2984527816d14491e3e3c78a8d02d22b22550c3c308e521c60758f768e9f1d3c3ce480190021ab23c7c16b02ce2a822a4c54903d60c2c07a814f0f1e067a3a3c34b0b261c143a38870a103181c301507f81d241f6033800e8f03218c3c047db8fb60e6283dc6050c6541e60f6814f019641de3c088630ed520c641881a0a0eb0c2c377814f20e7219c3c2c8330f0941c6036802f001d41be0988ffca0db0d2c0d1506b81ce13aa834c5e5018e1d2c417476d8bca1e04431882c8e971d2c3b648258e9e2092426c84d0f2b21fc3ca50678c6208fa040c081001d042608486cc8de71794379887d1059218620983c48fd71fac10247718e9e1dc23a4c3990fb61d2443086eea0cb0ef4831c7eb0405418608482e28f1f1e3c439877e90a71d2c42947b58e9e1ed282fc06f001d41761ea905b877e1f943f750598566132c35650578696164c379870910be41564398870a0a7008c1e090518fda1e9c103504f9f9e084a3f5c7a50f0f209c3f5469d8e9e1e1a34dc69d0bfa1a6a826c06b0319412e30783e4a093000402687530e61411e0258fc18f521d4e43587528f671ecc7e083d4a08b14c41f25043806a0f92820c0ed00d6003a812c7290b9e17ea517d02320490d261a4833f067628ba1a4ca2b0692293281fc3990de221f43ed503389aa40ca81ec067011d40ee076818ca07317947f59013105140de1bf82b7042e0a6280dc37f20353da61d5839d1ed140d615a8270a0670f0c20d418984fe08447b88fd4830f06240048186a043133c2e1902f204217ec217855b079140c61e1859d08dd189e31386028d871cbc361502f8b2a165c1e4502d885e12b2085c0e502151f663ec83988f7f1efc7e083d2a043133c81085faa05715542755029869a0cc2813c5590abe13aa812c23d048e182c11050158e2a40541cc502383f208f2810c3fd0959407e033808a94131c843928a08a03b1d3c41a501b842e0bda43ec74910c120c62f2878f10e620aa3e0c8730f8113de2f284f71056204e43988128e9b1d3441885e48ea31794414875110fa1c5280cc5e909590f6e1ed8038901b20cc406501787323fac80ac7d7202721fc43e477790da1dda3e8c8730fa11d1e3a3885f0ddd1e2642d8788a023039c086500f8a2a0432806c6150c052bde57b8af50765402e15e835504d540263058602a00f185c3014b5786aa0af41d9415b83ea056a5aacb5516ae0eca802c6111e49400e28484eca00310f42144fff83ea158c0b04ffd83ea05823b0c76110da1ff27fdc0a31fe21fca7fccf6f0ff93fde30786029feb18343014ff38f5a3fc642d87628e2f1c842db87169fdf1434276473587a61fc439a87fd08511f4e43f87d28f5f039c3d74fed8e4216ec38b4feb8e421c5a7f4c7230b260e640d187d91fcf21cc3c74fe58e4e1aac400c39910a621543ee477985d61de2326c7230e4e19323d7c50b09d91cf60ba878b0e7a20042164779823e1de439e87af0425206643f8818901f21fc407483d8f6e21ac41e4fe384fe3e8c3dc824c9fc318343734fdf8f5e3f7642487789fb73ef41e947f5904e1fd27eccfa908593f5e7e382508e6f1cdc0004fd584fe09427e9c02501693f4610882051f9f0ebc3d44fcd80323ec67d880011f973e9c3c44fc980ca003a3a2c7450f7d3f1e3de874180021cfe3a0873e900710b440182509f8b1d143d94fc38f660f5c7e0c7450fed3efe43687609f7b1fd441387b08fff216c3ff4fbb8046081a7dcc01b040d1eee01187398f76080c39c87a28f4f1d143d34fb788b20f227dac2071f670ebc3db4f8780023e1c1034fb1832205ca7d7c027001d3eb6140824c8f3f0a2410a472d87da0f4a1d7c86b0f3d0ea6396872b075e0ea43678fad05c51d6e435875a9f5b1cb4395850d0d991f3642487cc9f5710ac7d4c0010ffe3e9e42d87369f4b03340128065016d3e8e7b782109f43008c1014f9f8f5610b27cecf910779200e3de87ab904e200a107c7350f56083a7cdc4791f3310b47cbc3d71f2b3dec3fe4f9388560f047c8c7fb0fcb21ac3f24f8f8a120f227c6c02d001d3e2e1028f8980023e1e3cf886b0e613e160c8807e9f070194012800e9f0310fc1e04f7f842a3dc41284f7d8f7a09427bdc86d0fe13de642d87ba9eef14c42774f7585023dac7b9c2151ee31ee47b7c86d0f553db623c83d69ed70a041284f6983f20a627b3c217047d) (ReplayFast.packedGroup 6 0x471e86091c5802a3e22868c06b21a1470e563816714bd470601183bca37f1d3443386eea37b019c0d28090a37706940728110a37309dc8bd51b7804a41028dac029001d46ce037857b087146c60dc91af84a21d9405151ad84b6008c8aa51ab80d2116421b51a987ce469e23d8734a34b43bc1df51a38a2e0f528d0c03707c514ee01a853b07c5438687087dea33f404c38a519d8e961e628cdc229042146661de87e50f6d41960119064a32f3f1441d51958c72180a881d1030851464e0dc80a2a0a341441de51918452084a8c7c2890421463648e89230ce624228c5c9550ce2253a8c4c3d90dc504ce09981e08f771eec1275187a0aa1f7a8c2d0311eee2b227cfcf9f0f79460e39f82128eb31d643fb5181887a19b28bfc853110945f631d806908be10da8bdc029043945e631c8694a2ef18ec21b517590f21c1a8b9c1af03660d5c08751718b2a15f28b7c06d001d45b615d86bea2d700dc1105169870a078a8b3c55b0aa60f7a8b2c7f107a5458e1f38634a2c30ae4070515f88f210a28aec70520aa1f628adc43f078210ac8acc4f122af15a427651559f8e093a8a9c19100fe45463ae8736a29f13c4275514d8c0a180a8a5c4f109cd452607684ee82e31cec3c58170a28f078405e51458c1e0f828a1cfc70499450616086be97c70fbc5f1513f89a20f8289ec699058e02da89dc25f00f9440e8818804a273005c5f3513788260f1a89ac3c1226713c42765131802e1cda897c73722221ffc82c47cd8f9a1cea6bed12f002e004c6be512f97da00845db512d89220fea895cf8904054486890808ca2531244893c40307c144963d18f79049d448e2738517078e0f9c1ea512186b609b22b6c5b30ad9447e278911da1de0f0288dc0e70a0e13b282cc3e720b144662b491178a2e13ba88ac3e70789444e1148b989b13007c6c45111a1de0ef2887c0130e7544363fa83d4a2171a8c311428f8c160a3c119c233043944260c281f3035617ea3b2c7650f79441e7ce8428a20b0ae414d51038e8a09321fdc3fb07c1430611390c0a2030a1c12650ff899a0f1287ec0150e8143ee3cd8398a1f309fc10a50f7902220aa87acfb3049943ce0a880609f233e4421450f1804600545fe50ef8fca0002876c0190e8143ae12d8206a1d309fc12650e787e20f525f0c3f517c13e5e23d8f97085143960918fdd0e75438e26c80dea1c3415438250df88ce0f2286ec43f002e0ef286dc0c100f9436612d90d2a1af0b4c36950d587de0f5282cd05907c1434e11690c1802a080a858d07504054296111821ca1470a5410e509d8442087c13b82232139427e13b824ca13b1ce412650938182004439b875d00f9422e1269075844609dc10e506d8e9a221a325c6ff0d42192a82cc4750851415e03590b0a0371ccc7bd83d49fd3019c07281a5031510062008b5780560172527c443085121fe23d83d690e7214c415486d8a2a0f222b6c1e90ad91d1e39187468e1307ac384486b8e46415a431c72520e9216e187901a90ab07ac7f445498b1a1522424c1eb149d20fe03790c0906f152c8524051863601421fbc4c107ed20d60f690928f3b16243ce48338e464272413c1eb20d91f5618a8b568de31c9437846ed8e4a1bb20d0c1eb0341067e0f5819e833707ac0cd419d83d606720d1c1eb03451c5639087148e271c8438940c383de030a062c1ef01891bbe39286ee8e071c8c38140cb83de032a063c1ef018d1a9e39386a68d4b1c9c35246ad8e4e1ab20a7c1ed029d052e0f6814a829b07b40a647058e461c12380c7230e011c1e39187068d531c9c354479b90661e6a3a1c7d50e851dee3ea877a8eb31f543ac478d904e1e323bac8270ee91d7e413875e8eaf209c3ab481190aa2042405c85510151f0e42a87c2903b218c40e481590c620523fcc8630ff1201e4398806904721fc411478b90921e2a3b9c8490ee520be42d883e8ebb216c3ae475590da1d52416c86b106d179641a85e4905720bc2f24829905a17923efc82b0bc91f7641485e487331f7c1cc47318fba0e62000c73100011d0e3a180008e671ccc00041c783d2071a0e4c1e9039107160f481c4819307bc06441cb83d2072a816c5c320591cae39590a282c307dc0b0504583ee427a81ac1f5211540ce1a79034959307bc56450318e4e416280ec03520891cbe2ad90328e53135481840e183ee038206dc1f701b5037e0fb80de836307cc0d840dd83ee03720d7c1f3035d06ce0f981b283cb07c40f241e183e20782360c72f0d811afe39786be8d7b1cbc35e416383ea058a0aec1f502b9057e0fa815e843707e410d421d83f2087210fc1f9043d08860fc822083bf07c40ef41e383e2078a38fc7290e3d1c3e395870e883f07dc20f47e18732179480e87e08faf1f5c1cc47e387321f8c3f050d1839a02d2867c60f094e433601883e4a1970194066808ea153033405a44b580d642a2257c289050e3a52151c4b50bd612ba14ec29d073e0a8a864cf7b0f411cee39d8000a0b7416c1e950c780460efa844c3f1211143161728517155d1d964138764903f204442a881ea18708ac10950c18af610ea85fc023078142f61eb8f7b0f7142ee7ed8214908f216c42350b99ede1f9a85bc2150e7f000439f87b0a16b006c10150b38af613ba858c0e91f1942be1eb87f180021fc44368732a15b015c05a50ab8bfe)) (q (ReplayFast.packedGroup 6 0x205c43d92e10d962a5c2c690908347079c389816707760cf43ed878113fe03cc0d1814ea12303d40a7909109f600f488852e18e260cf40b381f1258e4b7e3828a9ea5bb17e41d8862d0d854b6602084c925a7053c966c19101950eee0f887270e4a2a6c9628a9c834707c43898167074e17cc0d187230e1e2a7a0d1c71303e2059c4ff81f713ce00f43a187ed00822a3c079833d03ce07cc3f18399102e1e4c8488a6903462a5c1dd927f87862dd20d1c5f90be616340d1807308e60ed427d4a5f807e0abc93f814e8e2707cc3898a5f14bb17cc1d3870e8e2707c40f98a1d06d227fc19f92d314ba0c2c2a88712a283154492c47138e4607cc0fb89db03e2079c2fc92cd0c321bc442e886920261f8c15682a9056628b451b8a5b22821a1c33787130f1d4b3639181f303ee276c0f385f907621b0c9668a5aa5a70cfc39181f103e628741b481f713b627fc0f385f907624b4c3c78b8725b21b0c5c28a5b0d460acc3898881111241543f187050606162c51d92db8d92295a96cc1f303ee276c0f88a1d25ae2bac020803f14a218bc51452d783ee07d496b92d90c5e016a96cc1f703ea017296bc025004e2c7c0dc8b32a5ab018c01f8aeaa5a707c40f98a1d13fe07d436d86d9147e04ee09d8117166520a6414881d0a314b460fb81f113c20acc5434a4b83e207cc5448169149547760f881f323b927e60f881f303ea27e40b489fca5970d2c185855105664b2c3b8869d0fc606fc0dd92cf959206440a552cd85661d22965c8690ddd4b2652e816715394b1e0b38593153d27fe0f881f303ea27fc0b389fa8de70c2c2a886f2a58b17e41d8862b0d854b0e064874b0e6143ee08b82ff21f6072a8eed1dd15150406080815ea5831fdc1e952bf81ce03ac00282390c16087c0308637062247c28aec59b22b94af612c8202a47f4abc91f52bb850e19e295cc01b0046113295bc1350b9a078295ac06101bd4ace22b8438a28b412c9109144a5630bd491852af87c6133c1f24fb59f6a093a956c35505c505860b084d309be1a6a955c35d056a09aa954c439099a10ea340c681254f13443605229802e48a2952c47f1fb14a8e2788110a54309bc497529f81da42ca94ec6cd06321b5294dc4590869481626691e709de4814276529989fa0f1a94bc63d08754a5613090b4a52707dc0f883b1074202e405a802f05353f4e0fb81f11fa54a460fb81f10062126c05a5281805617dc0fb85f903ea10649408062a51f14bc1f2528d8a5e0f7a7e7cfcf04054a2e113906494c307c40fa80eb14c14a2637a86cea50f0bac5ac5285800e3fd2941cb6307de2b7a828c02320a14a061d683b1048e00a411f527f8f021f6a93ec5bf06ea072293dc43d222149e61a58704a4ef1bc443e876aa4eb1f941d783bf01f20812939c0f305a11fae07a80f30fd549c627891a4a4df181c936c6f50c6d49ae3aa873281770c4410f40b98172000c05d52698b3606d2933c40900560f82139c05b00c213740b0426f84de0e94139526588f642ba931c06100b6155426e83b28e5b120439652618566132c3555077861615440a690770191497e04b83710395497626285891051496e18782b7042e091292cc30b0ddd495e2e981e4a4ab009c0a0525388b20f12928c55b0aa60f8a927c617006e15f42e1852907c949362f385f10961492e036849b086d44fe919913f0d81492615d920f2466482a851c02f0c22428a923c60b0c69491631e84a1086d490e26e80dea483170c259523f88460f8a69acd351e3b3c7423f84811e2d3c76792847b1e3948f61c485d303c548ee2cc870e9a6b34f469a84791a6d48862e09220a47311041de52378b9a45a291ac4411f220f02905c037241548ce26d86c0a46300bc308829504413c6678c83ef1e1d48be2ce83b2a45b00dc1f2522b8b9e1c7a914c3ef077945ae30b916aa44f0514026520da41a1892912c5c30b9213ba911c23922f548862aa9096a43f11fc216521d870204d42e681e48ec311fc21687610145486e2e885d30d3d486615e834f06692c8e59b81911645485e0c88ad8a42b184c80e521387ce018a908c3310305483e268868905761b02906c7f51071482e30b83e08d7b136c35e52098b9a077a3bdc12507ae1dec3fb5207804e41fa902c553240717241d95201887e10a2831c02320c5460e1759182a3ff019406690cb011a45761ad81b08bc3176c2ef85e106d645723dac0eb0a6613aa117c7b50fc60ba411751fd86ca0bec3ec51fb8b2647e682a8706833b01dc0ce517788ae45da8fbc35d0cc61c3a8fac565063e058a8cbc22b0c4a465c10951f38aaa158c09e51f18aca057a09fc3590e1d04ee09d8005027d47be2ff8632a3db1abc30291e923d70e1c34a51e98c0a1abc34c51e78b2e167427651098bde06b42838111021a0c5c7fe50a18d5e19a211bc23705da087a1d4c3a92211425e1d490a0a0430ea484b47d5875240822fdc3a90fa90ece1d485fa866b0ea41d9433386660e6c19a51e5805a055c8ea51e38f4e3e828f0c43d08ea10da8efd1c3153d47760b48a4ca3b70ebc10151d980461fae3f583be9243248448e8645120d2af61ba8fea94d3294c54981671579299e5058a6902d6299a8ebc099012e440a8eac0cd00b9474e0d08ac923a31d2c3c851cf90fa1bba8e6c30b0aa21bc48e5c6ab10a621928e4c4790e69) (ReplayFast.packedGroup 6 0xf64210803b16fa032c0a783cf00321fc20ddc1a3027605ac0b681f103e617e41d886bf037616c42d7878f0d0a285a0ddc1a3027605b40b5828b037607c40f98a5d14460cfc2c2872303ce4382145c1f103ea07cc4fb854f0aa2284c1458a20837704ec0f881a302da05ac0f985f907621afc52e8a23067e1c8c33781f713a607d44fb81e70bb212fc2648a1714260d14344828b0f1e2834510836b05520c2c80b413b834607dc0f881e703e60e9c2fc85f3076227e409d8a1113c22b4c0dd8a4b0616177c2ec84cb097e2a1c53f86bf068a1a24387866f0f1e29b48ee837305520d2c80b45df83e204ec0d189f903e628440dd8a4b0aa22b4c2c381e70bbe1e3c2d8868f8e9a219c92c45df834627e40dd8a4b0aa20c2c56981f103e604ec508858703ce177c8df468d8d3a1dc496945df834607c409d88f70b5e29fc2ef868b0d1e180a1a2c5f907621a1435f41bb95a607c409d81a303e61a341a281bb0b5a16c454186d90f1d0d160f8813b03e628440d189f90a9615142a78a81150629ec36c878f05164b4434886c90dba1b145398a7723ba0d14079830306de2152348c1f103ee27840f98a110bf217cc0398077154229f2145c5f907620a2a346c1f103ee27842fc83b1099613245438a7b051718a436141bb834607c40f9813b1422161c0fb89e113f2079c2fc83b10e9a1f7c2f288791fce204c3b8869d03762a1c36192c50c52298c53d82af060e4b620ddc1a303e207cc09d8a110b0e07dc4f089f9056607c40fb89e103e6284493c8a8b0d8a1b1c5408a7306060d0c96c9090827717cc1d3870f037607dc0f981a302d2275c1458a49099607c409d878f0e4216cc4fc81e723ba16145c38b890d462e1434686f314951a360fb81f313ae4b5c5758041007e29043178a26837707dc0f981a302d2275c1458a49099607c409d878f0e4206ec2d989f903ce0e9c2f9866f1fd6221c38791dd0b0a1d342a88a4b1102415444381e703e61614382874d068a152c51c86c914890a2e0f881f302761e3c0dd81f7034605a44eb85b313f217e41d881f50d7e1b0c33786191fd6220c43e81bf14964b1431492d5144d06fe18585510de104ee0fb81f3034605a44eb81f10bf20ec409d8a490d7e205c3428a310172025c58f413b837607cc0d1816913f207c40fa81bf0bbe0a2c52586db0db204ec51e428b8cde07dc0f9816913ae28c404b84cb05661c9c2d989f903ce1544346874d0fba17943e388570f2a1dc414586ab24be032430e8117042600f439f468d83e60e9c2f985850e1e29322efc5ed07421c7a0dfc1a30bda0e8438f81690d1a1a440f988dd0c0506ee0fb81f3034605a44eb89f903e20e341ba81bf03760dc41b6878f146228f440b86db1492292c2659077007e00f43a08a270f62085c1068b5e834707c40f981a3150a1c4c56185df06ea0dc43c788171569177e0f981a3148e07c454285f907621c4c56186bf14ba470c1a585930cde07d450385df158a15441858ad303ee27cc0f38acf0f1e16fc7f5888711121d343f184bf05522afc3448ab4959f17e41d886bf03ee27cc0f88a8503ce205c3428ab5157e0aa42de84bf0fc12af62df8abc8e2707d40d18a070bbe2b1456981f3148e07dc4f981f1150a079c1d385f325961c3c8e141c38386132c15987e1073206540cc876f0f0a2b240dc814a83870acc0e181c1037a0e643b78785259d177e56981a303ea281c0f981f713e607c4542906d0bbe0c1c17f8303154e2ae455b92c50db62b0c3c784cb0b7e07d450381f3148e07c454281e70d921b1c56091c30b1a152c87045df8346429c83685df03ea281c0f98a4703ee27cc0f88a8503ce0e643ec878520aa2b3c553803f106e1c4c5604acf8346429c83685df03ee27cc9628acf09962b0a853c1f1150a07cc1ba836d0f1e1b6c55c506d83e6068c52381f1150a0d0c1a58ab70d8e470a567c1f5140e07cc52381f1150a079c1cc87d90f0a41543898ac10b1a152c07a87e1037a052a54ec7850ede153c96c47138d8a470c2c987048bbf07dc4f982af05662a9c9628ac2834707dc0f881e713fe1c4c0b3833d13ce068c2ef85db0a96153c2a88a97151e2a7413a83bb0e8e1f8c15782b314ca4b7454d474783e20c0c3648a74877707c443d86c525bd09d60f881f306ca0dac53c86db0f1d068e0f8871302ce07dc4f3833d13fe079c0f981a314ca00fc157830707761e3c3a38a9b0e4e132c52f836514f21b6c54e861d04ea49dc065427583e207cc1d383b100e601d413a8a6694bf0c1c157803f0732297c3b792cc8e8f07dc0f889e703ce17e41d886bf0d0a205c54a80b914e212fc8538367159e4b0a1ddc9ff060e07dc0f8816713ce0abc01f833d03ce17e41d8872106d6297c3f18399032222243b780cb0bb2132c7f58a9b0cde1afa0d1c1f10e26059c0fb89e713fe079c0f983bb03460e2c17f830b060629e454e8a75258a2a6c26586db0f1e1b7454c85b70e2a221c3a686c7258d068e389816703e207cc0d1836506d629e43c78a5d153e07c436d87471539205e2fc83b10d0e1afa0d1c71302ce0eec0fb81f113ce079c0f983a70bf217cc1d881a305520acc5388a9b0d7e4b7433786890d0e2a3c54a878f099216ec3878feb258e41b20d1c71302ce07c40d18a7513fe07dc4f381e707760cf43ed878107321dbc96c87930fc6))) (q (q (ReplayFast.packedGroup 6 0x163c53485d5148e0cfc39180f1143a0da40fa89fb03ee276c0f3809921f628fc36d888106161cc43a588110192031c01d804100e62944394872f084a0f2c2424193942607cc0618a47067e1c8c07881f1143a0da40fa89fb034604ec32081e70e0e21e443d87e305fe0c2c1818a3f110228ec36d878f0b7e1d342a592da81e307cc0618a4703e228741b481f513f607dc4ed88e9034604ec32081e70762178c2ee84c5099612fc5348a3d14aa1984329865d14260d24383887b0fc60c1c1858a29110218ac34040c3834604ec32081f703e2064c4ff816713ce065c0cc819507160d9c13a88810aa2070c50992c7106621d443b887b0f021d2c131814f0d1a05340c880f1097e3e9c06142638346064c0b381f103ee279c4ff8197033206541c5813b0c82070c9638a13106621e454e8a8f10ee214c1b38a7106ca29e401d803f14ca496c30c862d206228f20e1c1a3032627fc0b381970332065413a88810aa207c40f9836b0f1e0d9c538836514f20ca40fb89e7067a04ec32085ed03ce17e40e18a3d0996098c5338663152601dc2c8834310ae1dbc406874d018e112c23e8095084a2a5434984b0868707dc0f889e709960ec41d086ad0de618743378a6504cb085c14d4263899601d413187c50f821dbc42780cb0d5a00ec01f861924b629920e1c1f103ee279c0f9865d0cbe2a4c049807715f106660fb81f10346064c0b389e7027607cc3938723147a2a7c32e865f1526024c03b8acc832f07dc0f881a30326059c4f382b3147a04ec0f982ad14ce19541548a7112021a0c301419583e2068c0c98167067a27fc0f381950bb6152c2a88a9711021d1c3f183ba832b07c40d1819302ce27fc09d864103e6065417f830b060629e44408a750db61e3c3638a13258e20cc43790130e2a16dc36e8a98832b07dc0f881a30326059c4f3833d13fe04ec32085f703ce07cc2fc87310fc61f641cc87c31016214c43d8fe70f0a2a74547819714be06640e187e1258e16440ca858d14d2053c54b865d00760f0c51e84230c3220020e1c1a30326059c0f88a8f067a04ec32085d506861aa451e81c303ee07c40d1819302ce279c19e89ff027619040f9865f0cba299c549807504ca423c22692b90fd50d0e04a81f10346064c0b385ed03e617e41d0866f09062a5425983d9153216dc38f878e8333079c0c9833d0fb2065c3f1887b0e621d2c0fb81f10346059c4f3813b0c8207cc0cc80c70baa01d403b8a6714d2198c0e1c7071425065e0fb81f10346064c0b389e7067a04ec32081f3098a132c5348a3d0cba47ec5094193834604ec0fb81f103ce07cc2fc83b103ea26145428a0713e6064c0cb834311021c942a88a190f1e0dd40e18ac3068e1864360863914ee2afc340c6810c0529de0f381a303e22a140fb89f303ea281c1a188810e4a15440cb819303e604ec4c28a190f1e0dd40e18ac30b7e190425f809903320ab4558865f1426164c3a6917483331cc43f0874b0332031a1a3c7250c8221ac3788ac710d2197c3f182ad15610d0e0d190a7032e064c0fb89f303ea281c0f88a85130a04ec32081e703e628643c7872106862b0c15981c30fc6176c2a5887b15821c1c3628ac6868704ec4c28a1a832f064c0fb89f303ea281c0f88a85034604ec32081e703e60e5417f830b060621544408ab70db61e3c2df86c70d92284c56085930a9603d4383870910f201d403b874d156229a426586611585064e0d1813b071e0e441a381970686064c1a58ab1156e2b1c32f8ac314ee07dc4f984cb03ea281c83c854b0aa22b04364888094ef2ac409d865903ee27cc0fa8a07130a0eb41d8803b007e01045538abb0c4f189c1234a5d8e0e13148c348018566132c4004a5b83e607dc4ed8a47034604ec15682b3145a197c51e4a198bda0e84348871e90e7132c43990308e0307c40f981a314321b5c0b489f903ea1b143638113150203d459546d7834628644fc813b0c8207c40f981f511ba1b5c3c787010d8a1b1c0898a45149a28e2380c1f103e628441ba85b323ba161452d8700943304ec0d1864103e207cc0b5816d11a21b5c3c785b106d62864511833f0e071c0c52dd19f10dd28660f881f503e627dc36286c7022628645078a4d81f22caa51ec1f103e6296c0b38a9a943717e41d886f50d221b0236bc5ed07421c7c36b91949103068c4408ac49427068c0f881f323bd28360b38a3a910307c40f992c890ab068c0f881f3157229dc0b48a3c902f01a421c47f18a5e13ba3eec63922991f1e25092968e2707dc0f8800b000e02d2341c5f907620e8434186c10c160a6a379c2b30d511a4631c8ff48bc318ec034845f0871177e8e880ca8adf16142b745d99f5210a22ebc6f50c610f3e37a8632868b09fc881428b88fe0a1c88141bb8616154481f413b8276068e0f881f3030e2d0209dc28b03e6068c09d816d03ee07c40b589d30376287c26582b30e4e07d44fb81e714ba288c2c2833f0e0a21e43a6854b0a8a154450c8a1b14421b2436c8a0f0f1e0c0c2f0428b834607cc0f885ed074216c43c7871f03e6068c09d816b02da07c42f9828b067e0ce4511813f141d0a2e09d81a302da05ac0f881f30b621e3c2d78a170d2628341b3866f03ea27dc2d68a1b0db2288418585d703ee274c0dd8a1f09960acc39385f703ce17e47f283990c32186c3b787851426) (ReplayFast.packedGroup 6 0x209a1ddc381256d0e6601a8a60872701b4948438f8c12499a1c5c38924ad0d2630b91a0868f0c7c8f843438b4647da194c5a70e550c9600b83f5077d0c1e18d815e860707e4803427587da4702131c4cf0789086628483c6838712041448aae83830e7c1d582f6837b132c0638f770de5068e2a6861b0de1066615a8298832f0ce417d8730832b19d435541939a96356c23c8d5082770eac1d282e281e3171438f40c38c2648b201ec1f103e6068c078878f018600f40b6816b0276234450c40f78c06185411f40f181e2068c061803d02d607c40fa81f302da27dc185855103ee274c392813b0c82079c2d8836b01ee288c2c2833f0e0e21e443d874d0fc6131426582ad142a287c3308a6681ef00f41b580c30b6203c40d1816b03e207d40f9816d13ee0c2c0fb89d30e4a04ec0f380f70b06285432e8663143e299c159833b202903de09d81a3018600f40b5816d01ee0dac2d880f103e207d40f989f70aa21c940f3875081ef07cc0fb81f113a613142658a150cba287a01ec0f10e4a030c0d1813b0c8207dc0f881e703e627e42a8830b01ee05a42c389e111ee28643c785b1007a01042648199032a1d341c882ad10f21c1c533865f23b900f606181f103e6068c09d80f702d223dc50c878f0b6207dc4f0858701e227e42a8872503ce00f4262868e807b030c0d180f702d207c453d81f3027623dc50c878f0b62161c07889f90616154439286410bee17e41d88a7d007a064c1da81950ca619748ee886b0c3210647fb86c0832b07c40fb89e103ce2a1c96884cb032d064e0f881a3018603dc0b4858701e227e41858551032649fc540419381ea053c27d88130efd00f60f88a7d14f607dc4f085510e4a17dc2fc803b007e00f45319111032a4504211885f0786204c54080f509f503de0d180c313f207dc0f989d701ee010401e8a410326160c2c08a43222249fc52241938186068c0f881f3142207dc4eb89f90276237450c878f06ea16cc078830b0aa21c940f381932282219c434874d0fc613142658a431492198432e8348832707cc0fb89d70346030c4fc80f70082290401f8a2703e2284409d82b3055a0aa45248a2b146218b432a81c081ef07c40f981a30276237450c878f018628442d981f713ae03c44fc830b0aa21c9432081e701ee070c524819307220ab451586610cbe290c52e91dc832707cc0f389f903ee275c0f88a110b66070c5248375037a064a0e1c2b30996064a07bc1f3034604ec06189f90b0a160c2c0856b23ba290c5228b830d96115c7f78a3916ea2cac07b911c838307cc06181a302d223741d683b10076091410c86028327064c2f28771019106f60fb81f313ae19040f385dd098a290c330865d069247743f1887b0e0d06560f881f713c2079c30c862d0329066602084c9032f1a342f2419590e62a1a078c1950186068c078816903e205ac54488f70b0e04ec32081f30bf20ec450c87010f1e47742d8834b0e0e21bc8098197071a4b447f5862b0cde1b020cbc0f10346030c0b5816903e22a2438091dd0696161c09d86410e0e21bc80981f311ee28643c785b1032e0e2c38a419781e2068c061816b02d207c4544870123ba0d2c2c3813b0c821c1c43d81f311ee28643c78721032a079c3f1819706de21520cbc72103e223dc0f383b107421f8c1b98a6d042e1a4414d41958186068c078816903e205ac54481f513fa07dc4f0858702761904531803f0e0247741a5870710ea1e0441b8a810d9229cc0798fef165503c606181a30dae03c2089c01d223903c60f881f3149605b451040c3834604ec0fb81f3018623a452389db01e20acc51e811314362202089c13b018603c40d181f3148e07dc4ed82b3147a044c1568a2d0caa0e4c0f88a1d03ea27ec4748551032a053408b8119147e29643708602832b030c0788a5b142607cc0fb89db055a28b409d81a3148e0acc51e866114a6163c1c8864123f21dfa0c9c1b903821db40a6411383e607dc4ed82af145207d44fd83ad076200ec0208a510c5a091a078c1f103e6030c50e81f513f607dc4ed8a4711d2068c09d83ad0762064c07881b902260e3c19d8339145a28ec32c86c7110215440ca814d007600fc0208a290c4e29420cac1f3018603c40f88a1d03ee276c04b8a37013229540ca8a4703461e3c0e08369233e1df20cac5ed07420662078c1f30186291c0d181f513f607dc4ed80f1007e00f43a087a502260cec19282031689044e0fa81f3018627ec0c9811311020c2c3928a4703e228741b481e70fb621f40fa81f3018627ec08991411101044e0fa81f3018627ec36386c51476295c0898a4c81e307cc0fb80c313b603c4064876720261dbc52381f1143a0da40fa89fb034606544409077022e04640de8a3f14b21c5436f878e832b064c0f980c3148e07c450e836903ce065c5698399067206520cbc1f503e6030c4fd8303032b1b1c51d419383e6030c0f88a1d034606543c781930baa291c509833f06d204ec3208702832b07cc0f880c3143a07dc4ed85ed0742065452a8197012e28dc0ccc6930e3d065e06181f3032a295450981930b16295c0f881a30b1e29a42ea8a47067e1c8c0788a1d06d207d44fd81f713b6079c87d8a3f0db62204185873107321d2c3cd80c9039600ec020811914a229641ec872e832b07cc0618a130326162c52b81f10346)) (q (ReplayFast.packedGroup 6 0x10fc2738c730b8615f42cd859901221b5494e92ac94bb001452e527781ce03b46ba52758372497692e873aa4cf1bf431846ab87c21aac1f25079837241e439d5031a0621b8a4f3c2d313cd497e00e8740a1af1bac86b525d9fba049292dc6f50dc949667f581cb0e9f1d3c444524b8dea1b4a355c39309361aac925525785023cc28c4c00d210219fc34584c50dea4622916c01d15713dae1958f6aa40b1bd437150158dce1b8c80a83e48e8f18f43a35203801a180a8fec32b1cb947c616986d4a34347c48d051319ef244c28f8c61301da43be002800d0c060ccc29783e307ca4abc24b843309ce00f42ad90eea34346848f84f7586560bac7ba51f181ce361a8d0c61323e2398c30991a0a3ef11fc8ba51a1a3e246848fb51fb850247e617590b6a3ef03b472051a18c2603ac703852f001a180c0108641000a0f9423a8efd0c7e433c6ab91a123623b1a8f8c43f004241da7b5cfc71ed547b629780c2a3d308a487d51df84b644028eec3870d2648aa8eccf89151d47461958fc71fa9470e3a087b1207d46fe7df80a2a36309fc7d351ad802e0fd48884f7d8e820a1c7be51a183721cec7ee87410f9e1ef4002832b04a23f2c13b822105ca49cc08f483d907a193a8cfc1b9065646ba235c46308d5416682c8a76a30f096c1265175850e3e9a8a6c3f5244d45161168a8ea0b310fc82c512b887a4702252c4a509260eca894c535094a0f92885c3f5045a442a87dc73f231d3e467c891c0a1df14141d950598f0e1eac82c91c087e70fcc27983bea1d70e7c136509f84a6427a871c53509460f92870c25b14e9436e39f919aa14f096c848c2872285422e38f86e4a0f31e2c0ba5077800a44ba836c32b1ed541561bf8298a08b0a1c128503f85d61e7a818c6e7202b0e0c91550138a460f8a803c22b0421294e21f8a529ff711ec7ec4fcf845244aa7ccc47b1f313ebe21e90ca9f5303ac0738d689acf03ac0738d669d370fe43fc88089ccb17a40f24e4988f63e9a6cec1eb03da03f26a8c25b159d352e07380eb1ac906fe43e81be99f71d0c23d8cf9900a10a267bc80522bd339e011801d190532363af87a49577007455d4baf84be01fa5c4c25f049d2e1e00d82591f0d2b4e00d8259159f1d04566cf870f7a0b36166824e958f17440f04ac594be08a43d483af151d2b0e1308f86958308a42ed4abf84523f3c8cd4abb8042317255cc44722392ade63d801d1ca52ad655a801d003236aa55accc3004231aa558c05b208a0182553c44722212a8616086c2953f111c4f84a9d9d3609846464a9981ce2a6254dcffb07a528ee0048a3b08752a6672f801f1b392a5e24082891f4d2a5601180211aed2a4e240828723612a3e00f82dd04092a2e37b86e2950f089c8278204950b096c541c32b22a9279e37f89e695030cac8d64a7f85ba29f61958a7b84b63ed253cc2dd1f0d29de12d87a50f7a29d68458fa094e7007c538c2dd13f109d61f687f70fda0f4c8f0827494db096c534c7410f7a43a2533c25b21d1299624090ae902f1bac312445d8012117440b859b0121298e7768e3b06563c52530c01f05ba43aa52fc2eb23212976066805a94b703340454a5984b6295e195824e94a70fb45294a5585a60812529c021222129461f68bf2949b39941158e4894970fbc00b91649493017402d83e70446419251fc0cd000a28fa523c3ef07a529161cd839f148709b45094a4187e2406a51fd1d5060f0c1c02f4a3d82b6016a51dc005147300245164a3787de4b02518c3ef20b528b60668a1b0b8e02d2514cf8921b1289e15c83349447005400f8bbe943700140048a1a94431a8c3278a1f8e82210250ec0230e85286e0668fa5016a28661c281e0942b0fb48778275087a10dc23a916482b7056c0af856300bd284e045808f0b4a06c2235c46b076528462e19170941f06940864a0d887e2eba503c2c1058e023a4ffc08b21c602424fdc35504d927e612d8f8693ef0c5c2ac8ffc93e707cc0fb808a93cf081c328882f0f45276e23189d781ae023a440c3ed22c921ee1f7911090eb0ddc19a46d788a61b5a439c40500b921ae4358873141e05ac53a487382da2832435ca39156e05a4539486983ca4842431c43b2552480a42fc029043d21561c2869e909f171c0ef484999f233ec23c8cf6906f00a4841483399ce33941958ce0904f0c440af4801811a0d6c04747eb870a07923ecc42f09cd1f161a780928f871fb41e047c18a3e0eca3c7c3870e3d1dfe3a788688edb09a413383348ea308e40304747893210ec8a284368e5f00d4203852507c51cae2ca859d08711c261f683d48e0f01a42468453086d1c0e29084ea8e03481421d46f3805610241f146e184520fb48ec46d788ba0eca355d22108751a3e2ac83de8d1b0aec14c4683887a1a061f39110845f0bf411746598e4e21ca1d4c1ef100106ee0f681ba86cb019c1d4419786ca065a32ac1ef24b9194e01192748c4f0ce48fe45e386961c222eec1ed10c5098e2668262837b0acc0de4195855606522edc01b257917560718fae8b1f004486d419d8b2206722c6c7231091161626586f2898b181c2eb43cf8c0e0f3a25fc59324f104062af8100848718ec959424184860eac120440f881e4a62242c0692535120e31c91e8846f181c11b447d8c7247b2226c25f0499112e307912880a307d402843d98b26) (q (ReplayFast.packedGroup 6 0xec40fa805d00b60f9c11f840916e2469c39a8b1308ea3f4a253c28b07620e9c136826b08d22d1c00a828b04a610f41d383b104da09ac2348b7316c21d0c3a088050f7a129a524c48107ad280e1f392468ff7198c8498aea8cc72be457d8af115e60cac83c428b85160e9c1d8826a8cc31d043de8b5f21d22c7a289c03d074e0e84198446d802e008456c428b851610f41d383b104da117c32d86610a250a2e1da85f90be61094236865b201a0a2a253c42b049e0d162b4832100790a2e2f985f9076a1094237808508da1984331865b04a610f41d0828b094e066450184750ff62d0c5a2834516151fee129802308521fec1d787e5040e47c41e04a038c1a1a62253c5f30bf20ed4212846f010a094c21e81f703e2129c7e980b9016a09dc0188a03168a2b74898824c9407008c8a18a48894f10f42fc85f3076a1094236846f010a0a2c1298475094e29bc13b9103168a280c5244a6f894e11d421e81f703e202cc0128a6f15ba2d241f7873494df11d421e80230bb10a2e21285ed03ee07c42fc83b107420a6c14580b3017200c4255428b884a094c1d683b10516280c11e8a6e85172d145a6828b161529be2f685f9084a12c41d883a105360eb41d38a6f16ce2b7c5aa8b0f08fe0a241138aa494df29bc1458ae916ba43047d990e894df2c7456b8b0d050243d48604a49875a0e9c1d883a115be2d54941928a94070ed412985ed0bf20e849af8a49005600949408199095a120c5018b7b162a0a2c5b14a03875a07c41d383b1074207d48328b6716aa2c3c596847f05123e5c501811914dd41965ad8b1d161a2dfe140847922052d6e23d828b220609fc5ae451384a62d2c5b2851300462924014802516b629a458b4a4983ee07d452445139696144c1818ae5076a17dc2fc841b16ee0fbc8328223045a491c5bf535f83ee07d40138a488a272b945a583ad076208f45ad928b07ce0fd41f78b7f26be2dda287c50f0a260eca8b7c02522dd40d618d9034a6cb0fb482e536388823e4a9b0d02702bd4d7e3048634a6bb01b405e535b8aba13aa9acc2210052091a9abc231051a45ea9aad23b26421c3a9a9c50d02214d4636086910d854d3e2a9859f07654d3603380690af94d2e1ce839b05c54d261c0813d03bd405e2dd8721056619c480b534783c2078c016813c9fc33f8438f5345862e040c0af42df85f60b2416f5343804e04da9a0c105206912261e68488a2ff45fc7f5533f80d2003a99ec3a306614cee0fc82f6a67322f4007533786b609aa99ac2bd04d5289e1bf8a26a6670afc135533191f2003a997c8f7001d4cb619486d4a6571c7c371532986b21b32993c51709d54c9603485d4a6470d5c0da53218a0a13b2837c31120dd4c7e0118880a63b0dc40e44875861a21d298dc281042120f641e824ca29b1d5c3c3804d077e050c278810e9f83430c1158fc1229941be2ac906ea633102c31a4fd18b2a17141d94eb1802a089c7e84c939d863ac42238c92a62f14ac27753078e564c1a98ac4d10d1245b2989c597085e15f2988ce210372377a563c0b3158e02da987c4df0d814c3608181b08ea700843a982270ca60132985c00525de13aa984c37f05760cd207fc145002603fa380c50909d517f62fe870108714c1e2a98862a60b16542a985c107654c0e26983e0a6031b341ac82e2a5df4bbc1e352ff801a13aa97ec9a5254219144d152fb888210aa97cc1f91d3d4bde00684eea5eb18dc31882c52045418636786cd0dce0d5c1869060a5e70cc41bd8184a5e300342765221a4421154810843aa5df0f2491084eca5db0c3c11e52eb8bfe0c5418c8636a45f0f1c1e28553245d4ba6130892ca5cf0dfc17b52e59dd60a247494953929e24943228952a36b07e48da52e384fe0a2476f51898c1e462254fc01d153d19660f7865887531c9c1d4500d83f24032913c013244d21ce01588728ea300a43a8510981ce44222f1c7230bc50a4e30a8292a25300c4894483783f220da0cac4bd0329475601291d48e5f182439747078c7a1c1a379c6090de514ee309853aa5c30334012805e893700c4036849a8d1f158c34752df834a060a96ec0a30ad20c84895c1b7031942ae1f3912a893742ac24d52db8932412a42fc60b0472217a355cf892181126e036849b00621aaa96ccf751a6141c60fc9070a19b126c866479f8f3e4b4a96bc6af0c61479620b91e4a5ab0c5436952d39ef63dbc1e9916304214b4627886d4a59f18ec76e52cd8aa61b9a149c2f10526088252ec15b14b94b2e7338c7d22fa398a964c4c50c6e135c16286bea58f00743a152c58dea1b3210dc2e50446086a961c6fb0c6d3fd631e8ff49f473e8c399526d844649b2960cf2f0c763c9a95ec2c301bd4ae637a9014a56f1abc31a51638446458a8a6c02122994ace030805d058608fa8f8c4f123e14a6e11c8e888f3f1a8433c473f8e7e1e7a94cc73f21f1048e0a28122a343005c3a050e38c26438a877c8170da54056309901498e7184c6395077861a1b3a639c0ed21de31ca6b9c2bf13f531ce30990771e4e31cc83b80e723423bf40118a7d05ba36d2639d07701ce03b48d08d7318e61fb471387a714c141de3099076a523088c5475077887e46840119076a09f413c547527f8b961c7a93cd14b077d31ce07680ef2342008c00280090a5e0f941f183e7077e0ef4278843d088e) (ReplayFast.packedGroup 6 0x4b6a01ec3b1074205c414c803c82e31284389403d873209141d383a1065e00f43a187f7075a0bdc2178569001618f407b81f303ee421c0f885f9076202cc33181710d3245dc21b86c3087a2c3451782a10cc21fec587442f966607c40f981f511b622bc08b88d0854307dc591807511222264105889482e30f2c23a902d222a0f4a05cc4a707320eb41d0827105ee0e9c1d8842f02e201b4197829b252600f421980b882e305c4150442f8bda0e843098adc82e317e42f683cb096603dc0f981f7210e285c122868115f2273c0b88191165502e607b81f703e202e4036878b016610bc0038b0707890a861cc83ad07420bdc5998b6d250e0a82340c3990d01273e1d883a105360e641d682f716662c2459b8b3b15da0bac4f2468195be2c72289cf8f01ed09c607b81f90c2a180c12281f703e60e9c1d883a1065e00f425390870c7610c431e843304e22d1c8f6829f15f227545848b0f16362bec588428b89ca0f22122c24501ee07cc0fb9087010a407c1454393964e11fc594428b81ee07dc0f99087094d091607b82450036007c50b8aee848b0eb41d383b107422bdc00c8b21142e03de5aa8b2d16aa03dc145863b048a1824301839301ee09143048b550a260e9c1d08007065e0f84217803c87272d54289828b08be2d743418b74848b2d54289828b08be03dc5ba89e915fe00741228b5b07ce27ca122cb7516661a045aa80f7072627a458c85130516117c57f801d0e6e3fc40dc85f703ee07c42fc81f508462b9c06089e3139e027c022847513ba482c12249e98d022d54289828b08be03dc1c98b75087a46b44f483e713e62b5456b801d02e2485c07b89e907ce27c44f9c1f703ea2d5a4f8cb750a2610f48d68b550516117c0f981f515aa007488e84f1202127a65aa85130516117c5ba843d15ea4442340c0f703ee07d43408adb005601745ba8b550a260a2c22f89f115e51a065aa80f707262c24289828b08be2bcc21e909316aa144c145845f15e62cd412c8b3885172d542898b75051617e42f9868081ef2d542898b75051617e42f980f70d0311cc03489f2848f0514887877301f903de5aa86810c760eb41d88b4916d227a41238ae316c203da571c1f703ea001c02e4247875a0ec48118b61048d27a6571868116aa144c22f8afd13d21e942ed8b6295c72da43408b750a2610f40fb81f50446018c57191ad044e2de45ac81f916c12da63408b7516aa144c22f8afd13e3007434149e996ea144c21e81f703ea1e1c8d091c124262b8a340c9f113d22d54289845f16ba2dd421e81f703ea2d84003868093d32d544f8863b0bee0eb42fc83b10836181c84086f513d12d865aa8b5f8c7642025aecaf516e927c65aa851308be2dd44f88af58046007457a49f18a262dd421e87430fda27c45c24b5b96ea49ec2894b55894e17cc2fc851308de07cc0fb8b750516407a3c5c1f703e20094059434581ce46d20b8cb330e761e2c0dc816f068a05c25a8c44108564b1c4024b4d80da49125a3c06d25252d1622085d89683096489285da967f07dc0f881f5013a026c4e74b138c723fda0b8c1b902e12bb659c8281167d198e1cc866315d927d62788f928a270e9c1d08331007a17b40f881f30be6144c4fa818316264d345818b41007a15a45ba8b8308823eaa5a0c01d00362d1a4fac4a713ea07dc0f99085160527d61d383a106622dbc4fa8b68960318ec33549f580e60e9c1d8826b168207dc0f98b5104b227d257dc25f15052be65998afb15e62be45808aed15fa2d0e1958a928a27144c58183a707420cc45b7803d01da039c2898b4316d12d061958b40968715a455a8b4116560cac7d84b3387322cca59ec27f12492cb60768b128d031a0402e4b1f84b2093258ac613251d285e0738a16946b01d451a4b1383e207cc2bd806f0309071684d81c4848b0eb40fb83b103ea2d5c1224b0d83ee07d4209805c960f17dc2fc908108412aae7fc842c952349ac0254a33844e411c10947b38f660852125c53309dd083e12c8227041e092a4f7cb3d164a064457e49e583ee07c44f749d583ee07c40f989d513ca2a44555807514652a4604b809b15212bc6010874295672acc7ea4aeb80460812150cb1516b217b40fb81f10bf20ec41d08b7b054212cc14489ee942f07cc0fa900e9417115c1e249ed83f240224f4d0230c6d277e1ff83c6873303ac1cc81f103ea14cc09c802715d511b628b901a87330e6407585330f6a13c4380850d16ea00ec23683ef23490e661cc8b7c93b314243da49d583ee07c44ec89ed13aa01ec4ef809d13d127560fb81f103e6275404e89d293db07c40f98079013201dc50549d993b201dc50b49d983ee07cc4f6807b13b12ba65728145164d2b665748b7715b22dea574c47b09022e02559cf7121f1285e0f881f3146a025c50b4a6b87ce4592107c20f0f7127be55989ef013229aa570c1f103e60e9c1d080ed24212b7e5878b0d16222c247ba8b0695bb1c7c29786e88a2707dc0f980090119021604283b1074e09ac0fb81f30a26023256cc47908fe2c52552cf9f049929be7c490d28cb709fc55f451380ce129e2f685f30afa144a042c28b07620e9c136826b08d2021432d843d04a617dc0fb85f903ea129c5708a6f0052017402d823906061062537cb7316c229bc0038025250200ac5898b710fba2d6a537c3ad03ee))))) (q (q (q (ReplayFast.packedGroup 6 0x7e45704ae39e320fc41fa8f0a95c32fec1148c1e95bf27c40f34add921a01144b44abf802a2afa4b8c931079a24ca473c8e712e2045c47f48e78232046c47a48e59be637fc1fa8bd491bf237c47383cd11c503e607c80f311c92b6e459820b116d2b5e19385bf15ad2b6616281a103f2156418d81e70d6608fa56bc32b038e2b563a7871495a3040c1714acb801a002c19983790e251a363468694942f003450b4a358a1a13aa513c00d0a0213aa292c1a1000e17fc1f18525072528964b883cd12d1285e2ad902a942312440f349fb88d20f224f9c00d09d6170427649f1801a001c2ff852907ca170c27749ef84b2006c8a149e98c5e09024f2c1f90c5a09024f1c27f050206f2457c1f90482068400580530636055c11f81e7057a133404740fb81f603e445749dd80161804229843713ab134c04649d3862e4c024e8c00d000e002c4c28169265d273e2ff84d509ae18c24e2c91d123e186c48848d1857a408a43cd34903c5218e1a98330902b263433b89409013361412f8c5c8f2739a48fe8e1a8cd7002c137834f0cd5067e512819e8f1b1a1491545118a220f2235fc64104c2110c950466b811a0afc136465f8f7a1e340b945f1869e09aa2cfc31b0016024404682bd00a6408a0d0c00d034216642cf84ec8bc70d7432f82c104d916a62d785a58972109c243457f83f20ad414d457584b2325a0d0c1a10a0a1b520d0c00d23ce06820d6ce2f04b2386a0d0c8090b4a06b443185f1001618041e485a9012219ac40a88d1125e24e446a892b034201dc44985750c8624dc16385e30d7d15d67a184411e0e3cbc1958e450aea3d6a0d0c1ad0b4a234449c880911aa2054495800b01220d2c2bf8cab136e05940d0879310f21c124dbccb9065631da475c8e904b6327c21f8ca291d331fc21f8c8291a320242d2800b035a0244300866b0ff71f543fd826104be39723eaccd30faa3a32439c25f04b23a3240ac5a51012218c2d4857306652026431859b25e11fee645825b1955178e4978077088e110c44980dd169a3cea2d3ce451c36096c71745a58b321fea27dc12b025a1b9a1ecc3d904c2096471543d998ea096c638405980b2408a18cc07500ee24ba0d6c1ad0b46169c38588d0835b218c0d6800d22ad06b61ec81ad0b4a165c47441ad86aa218c366831905c603bc4e7857f001a002c30083c90bc606b4439808d021a239447086410cca23ac27d88de87b30d5443186cd06320b8c07789cf0afe00340058601031e04341ec89c5136e165c81789a50bc621cc04686410cca23ac4cd84fb8a8e0edc3ce84fb102a2022475c5f10bde015431484228bc71804475826e87b3063c4e783550bce003400585e307b219043c8826f13f61d2c439839f057e0ad41608597114e25344e08ac90662025404b818b03c624024e7c35500e609bc13582c10e161804332800d23cd23ae33282c104d52346439826e90eb07e4344829a90e7002c0468d730121218e2ca87fb801a4c823f0c7e104b23be42208ee88fc339c42208e7e8fab096478347c791d6192447045f7800e17da3e0c3090c3a1bc23c5c52309651db615980c8807b039c285803c8ea31b7c34f47478c2e030c95785c303cd1ce62e1859509fa0e4c0f381f521fd03de09c81410abe03da397c02d039a04e2389c18506a20cc236bc609006a407443885310e5e170c33092af0ae6079a092c2eb042a3f7c09246c381c6054409c4235846208d40c346818b4e0d7c0d846638b920f14266850e8cc313ac50884ee8bfb142401e45fb8e72093a2fcc96d001d17de2ff8405260621ca01ec03d09d517ce7e182108bdb263c301458f802e28c201ec03d25dd144e01e8a268a1f00f491744a7807a143a252c03d269d11de01e930888d700f49834433807a218a217c03d2615100601e85fc876700f47e843b1807a4c121d6c03d10e90e9e01e9220874300f42354393807a12921b2c03d0dad0cd601e8746865f00f43b6425d807a498a12ac03d2431091601e909683ef00f481041f5807a1f520f9c03d204907c601e85fa83cf00f41d94187807a0cd2093c03d08764aa4277849d0f81040642f8751024e0c44080414980da1f1a0a3c13901ef0c440b140858af213ba01ec5f903e607c40fb85ed0bee091401e808500ce023421e80ed06ca15a43a18805085602140fb81f301ee421c5c1408581ee07cc0fa832f0012403c01e832f00d601bc0428b0301ee2ccc0fb81f50726051c5b28b1702922ddc2008ae515d203044e882591695052601e832f00de01ac1c98147162e2d942f985130bf211c40058b03048a17b40f983b107420f2c39b84ad1fe21a4414f8b8115b20a1c8488a350141051e0a3803d065e01ac58782450e8620142f985130bf201bc238800b087a10a423f847b16ce2c4c5b14147848a00f4197806b0e8620143a087bd0a262c0c21e81f103e610ac2148569030e0c84127825104ba096412a8b0b0b5e03dc59981f703e2079c0f981f508ee11ec141809d01362cfc4e98147028a05242c387e115a2100456543938be6144c2fc803d065e01bc238806b001610f41228b27160a1d0c402842908f60e4c5898b24873332342c7432f95c200f2150c6130dc509c60fc9194817311ec214403d81ee0e641d681f703e60e8413882f7094e421c50b80b90c1a18f43019285085e00f44f781718a5e) (ReplayFast.packedGroup 6 0x46946154abd834244c247fcfeb157a16dc47f51a595da294240ec833103946861c480bca33b2e8c5d6822917412bd619c8afe95d32e8c603848117fd1626574858915e933b604b8d5a99d706dc28b88e7023a22ea27bc5bf09ed1f7e0f785410fbd2ca62cb85c103cd20766768cef19c633ac5948ce48e2f207438b5179808a41ce8818c2b04522ff20a5d0730295192e962864b098945de309928c9a170bc4176818698e3001400b83ef0e86406c3f68c70962b00c458a4c4f989e097c68544978a5e125c245861303ce2bdc2ae83e3000a360a8b9c3ef08f245926c4c0231b952a5654a8d891c9545760128065019a2b1a7e0c2eb1f81099615b837f04c9091e0098246a2af00dc30b821ca03f069480f4847a31e3dc488046798902463c14487ad108e19e28a1c74114ed286605a8a19016d44d600485fc9b1b1d6c3f2807f0782063c9514589844e08b46c644498b1211223efc4c90fbd44569ac823e889313041db8448961b02a491b495da22a06842ab86c513e6079a07ac0f301ea2572583c143160e2c32898c6f703cd4496162823ea22b1b1497f4e77a20629441fa83ef1ced440e5f68e6f0456392a574cbc515d22eda415cb8d17322e5411483ed171e0c0c5cb44f78982162427b431d863a08fa405c5890a8e20ac405879ca1ff089c1148c12a1f343d45898c06a1eb089c1148c448e2f0dbc38b481d903a1462651cca31992096c6414b578e422d5a879c5a30cae1c3a874c55509aa14ac96285a303cd434e2aa855725ad426e22781e6981f303c1da8be925f207e46098241083a08a484bc3ed1221424e2e185c7017911ce31d84728d5f1814357508f8dce1b941be927ea10f02348ae808ea10b13542385065873a4cf282fc4cf09ba02d2828c3ed18e21c22817c48f086d40ae07690258af24c5a810d26b009128ce00a8a32a03304f48fa86e6a023205c3734a1189462842807c0350bfe06841f192af23e6079a804c60724d93fde399877702413f7e175832b1efd3f4e28e81e696f7005c5fc4a3596f628d27e8c01700462fe2149c02f05253f0e90484ee9f6317042be4b0188be2c027d5c021002e2f2a7cfc4d90cd13e5e7cb8021003a005c5c54f979f2e2efc0088c629f2f00640098b949f2712048ba47fd8ffa487a7c8c5f52031020e11c80829f1b0ad4136917d04d53c662e391689de3184c2978e3d89de38762758b7587ca4abc2e1859524a2079a2efc0c7233a2d52156c2ad0b26177a1d6c05516e90d361a683ac93bf170c26681e68e73172428743ff87fe182429783e307be00144ef873909dd38662ae92cc96d3181c902410187ce4afa052c3e7244d020e305917b0052104c89b88610202017c26c91b5014a020c5b44dff88823e426edc39b074a0a626c2c44704be19426c1c4ed09d615c46bbc51f03cd35ce28087029417173494f47bfa20212043df42638bc245f42e1845f1416098c1e4855b205e079a6b8c2b7047a0e7414c481d903a220a3acc6f905de1b9a253c3c5078e1334253404d8eb201325f0cbe117c70fb45f14be197c238f2646c02721e531d620a805c86f706141bd818a98e3145c8a783be97af15a489a49f589d615a44fa4bcd806a0f825c2c43f234d2e0e223826120a12bae1148aea97031fd43c383d323c20ef25bed17302192dee4fb810c96f3034405a4b7787ca4abc0f94127800618f421c800523ce049a5bac2b924852cfe1c48b3e96e704ac0f241e383ca078c01380e920bd177e84780750bbd122625d848896e30c6c11e40e381c63e325b7c36d0b7a072a5b6c5f50aae0d242594b69857203725b3c5c309612d9633292ab0cd1213693e884d24c12d8e6b88dc51c2a38f47188ac51c392d869308f770ed92d76286906a96b70b14316923289ef151c1db84f696b3078c903838a860b0c143784b578b6e40e237ec6fd03cd2d561b481c89697171c0f143d987b231bc707825f1c312d2608b82ff029919562d68828863f0c7c2b28ffc87ef19543fc83f686f70dec0f24b4782562cfe2e981e09677167459cc4d503cd1f161a887c4891316d4244476d89961db259bcb39166e3bc41308ca0967339e4640825f1ca92cde12d825919892cd62ac81e6966704640a64b2d85120a0469846af8d5e45e2121d177048607d45054b2b89fa079a594c4790502200a217c509085d2c9e00b801d17192c9630292b695ef158426781e686730ce457b888a9363251c4d5867313612c8e69a82c910292c860068007026e173409e4adb95b622ea58ec00703f2002c30085ff07560e7405b80b50536174c34a4b1b800e016c26e8060963317fc3598634962f22dc01f889496273b2c1168e4c962318042ff86b30d312c3e30085ff0d661a52586c891000e016c48a88b3121a0034005813711da02d408b8099173d2c2e1f783f11be92c2626984cf160f2244582c04112212c0e489891d1122002c300808f120e19a403c864717352bfe0fc8bd7179a08a45e74afd845a376a57dc4e30da92be64c884dd114129365268227045a3a9a57bc043117d2bd66bb822b1b051fee3fd892e95e725cc4af82c913092bbe1148bf08adf109c2b74aed84522ff41f68bfe95d308a45dc4a5197de29445f64ae195c22faa573c32b182d264e48a8911079a246219cc03f008a227216fc33905bd152e2a5854f13252b960fc8c0895c3)) (q (ReplayFast.packedGroup 6 0x225c57c8aed1a6947c60d8810509d9356e05a84a923e1346e0fc8d1b1ab60a04695536783f2002c00380b5053a35149b38d091d0e2e841148ba2821304243674ceda6d633b23c5c4cd0f154dae003805f23de002c059936726d6242448e867512294dae4cc8e86a6d3001c57f805d07464cca3c5c78b03cd223e44788fd1142025c4a348f791ee226c04b8940a6cf223c87cc8b9128d27a64f48bb09a8b07e46a24e879a122eb2676c5ff0c6a001c02f81f919da266487c8e8699db17fc31a8007001602cc47688911212271467652f584de4bd4332535f82761b4a9acc1e70ab2037406d82c304b949ae0fc926aa69f4bac36952f586ba4cca403c0c5230a1da44cb89b31346201c3ce52eb8bfe4bac97a534d8c624aca5f9c00700ba07e42ff863109c20904584899917e54d26459891f0aa2052a99ec533167d2e3e0fc8b8ea6170d4c36753098bfe1b922d2c5510b5e169259ec2ab0566225249dc931126e19c449d48d984de07e462c8ca9111a2cf464c40f581f203d446c480983f216244048906a60f01e4475831890ab04140ae481b83f20e1414d48138aa61b4a2c0c6010bfe2cfc42a81e089f3270c4da8581137616b427c414b8616052c8a044f98a3213e4409881aa60b07e42ff902304820b1431853038712159436d9346a6030fc448852ab92da24fc33b8978a547157c2b286d2a27b07bc0f6888a960b001c00582bf056a02da526c007001618042ff8291227922e6144828725f119562c0865481eb03e407a88b892c70ce44488b05116524ce0fc8ae3149a2442493c27f1211191627f81e681f724cc48940f981f603e4462408b8016022c49388d9121625844b1889700ea191418c5113800e01742ff92af03f248dc9808339171f2e3c8898b8c85831ad415d82c096ff2dfc4614d45a1f23514726822b1d0d32261cd90ea911b3224654825b19a101ee446807b125d20264048c5ea52711ec8b24bf3800e133c02e86010cd2002c04781f904822c2419c8bf315dd474e0fc91d2953717fc00392af0bd606dc0fc800b0c0219bc34b8695092a123413b838508ea133426784d3053206640f2808f0cd20adc31a805f0dd204ac584833915de2a6c5f9cbf317321afc6214a9b8672180433483c503f22a6c8d289969613001c26784d300be2c244594a9b8016023c30085ff0c3e22742f6892d166e2a6c96351d381620a72882c99d132e19cc4a150f583f20e148824ce583f20e146724999a1ea272430f8998a1eb187431089969aa717fc3714c3b83f20ce46a28aef08f22ffc619822917dd2bbe0fc8c3b15de30026a2c1f917ee43d46034b09899a2c245814c698c3a47325bfc8c7117e4a4c45a497192e224b2499c91d0c8e241a03dc88d00f62352470cd531a8a110462b488d911a01d4499488d911a01e447048099012096412d8c6895db2264164889a940f0a8c4d58975130e25841648d34935f0fbc1138eba926701ec44f46498c924aaa18cc1f9192e321c1138b9a80f70c6403d88928fbf24cc3ef8930869709bc1a589ae937b0c648e942ad855a227a4cdc1f90586014c11e47df925a16d43ef475991aa237c59b434b937a24e4949899a833f0d2c0cf46b98bfe1d62160c00b09be134400380b709ae136c1e28601086e17fc9578a0705821ae416286bb114a4a04980882b125a17b44c892a3128520ae0fc86010086478473b8aed1056303c87c8c331886300c61d8261088e2dfa980c919120e24549498910a5e307e415d829aa5df02dc1c552cd80e606f2963c0790c8e06f2959c00703f24aca95bc91509122442959c31b00ba0902955c9370c8624e2946c4df25194a8e03c809b11d6315a452c8a51126228444e9293879a2cda947c97d09aa25ea83dc6b30bfe41ec31882b7099e2c42946c6010bfe134c94580a90d314a2e0fc86010bfe134c9358698a1ef1d2c4088853018e121c22185848b4b16942c190f6a50f00ec5b05285892a001c00586010bfe02dc26f869881a71254003800b0522034c05b4cef8d6607e42ff907b0c62105411e419f897e164c0cf4b79800e07e400582b7047a2de414c4ce5856e0a6a671c1f919ca338c1408cee911f4a14478809b111d4a1604e809911294a0e58388b28c571be40fc862a904b137c37c800703f24a0441291248c5718ac8925281800e137c26d805ea4ff001c00580b309a602f22c3c5870b06238293dd061030549b630084cd09a21992935c2b90531498e1f78910a48f1b4c0ac89d29ba3001c0fc800b05360a7415c80b495ff001c0fc92b295fb07e457f8afd1ba133ae67588e711612bf61138afca48b23c408c88b69ba307e457f8dcb04563742921c55b0da5484e0f3815382a6157c9094be9a1fe2fa41158e58a46f17fc31b84db23dd2c4e0fc8d0904fe0a1c5894d0983f23424115822d19fd488613f82871d9534260fc8d09044e346a689d23703f24884689523783f209fc1438eaaa45f4be49718d22a4430a0469e410986ae042417152198bfe1b9a90bc1050da9484e4e986d2a423137c34a520b83f21234247829c93d3089c68f49cb83f227a2324c6470c92272a902c4d300bd26c64d8918ba31619dc33a89cca3e312540f349d18c02111c475882b0086224a4d2c9d102d6059c48042ad934a24bc15688e0a3cf1c9c39289c8a3c307e473b91e1045a089c75951e183f2) (q (ReplayFast.packedGroup 6 0xf128ccd15f1f2a3db28adc80522b527d629789f50fe11d1e30b84eb0e8e13ba881c6150fe214bc3a384eaa0e701bc2bd84009a5b41cc8818d2d045a3aca5dbc019003600445db5043803a111c82144238bd2170421183de98ff15dc9bf449988b611440f34171893218f463f8437000605c263fcc7f0932183c29792db07be000c26a92970aee2cec6c15043a332113263fc009000a0cd2553c01d154d2e565ca801b00222fb25cacc7f002a2e52696c2272205313e1158622979b313c6298d2d1a0114de5e690430a6e2ce2355c0150d55093612691c184be096c63f4f7385ba2e1a58fc2811ee63eb253ac2590f4e1d1453a407d84b2110403e8b1e93cf492c4f392c480fb006c3de87b70ebe1e1c1d7807d2382010c10153cb81ba038401280609ecf0adc7b3520d8e56156c0f347bb84b61eea3a3c0370e8d432610290c921cd404611683f1241a439a33ec51720210b2e1658212876713ac277860721022da407886f509fe19f41d984150c614f262e28b68a78f096c8c88f71049d4f160189040a17b120485e9044a3271c0480190218a2e15a47cc4ff3851240fc7f99192848f10f40118f870ee6091c12983b7031e4084049c0bf01254f0e276856925f51aae12c86aaa7831cdc3a187ff22b71fb48ad48558b9a04b40f047298abe2152239c55916510f0e2ce8729078611cc21d4b578a822d5a9dfc02d01794ef6484800ea777014c9a14a018b7a07220e3c5bd038d0206459808114014ee603580bca76f35847a8847b1eb542861878216944310f45104399888e09841cc9294a003120c31c84752001404e1cf90128c7318e485053b588be2d3296fc06725bd4ece1759298a76309fc7d1480388fe0a1c40150b7a4ba1d0c3fb83d7013a42da41ec25f10792ebe221819100322eba9d7d2a90872116c0f353ad8032406a9d5c0091f6e494c8d5872b0ab64ea624f81e6a74f13fc28f84e6a74b14bc95c53a38f421d5491347658eca0282809c2c3158d0ff61fe9012a74348240ef85d107c902ee18d80baa33f0a1c8cf539fa242017a972c229238b007c8ec510f84b23f3a858d0b1230d349e8e282048ee7443c3b980fe9a2b4b946938d14a5cb4b9413f82871d6d28d651a8110a6ff15c40f34f81887e3e041de84f107ce192a078c6f516d21b9c1c180f0a6eb174443c4a87802a2a1a84cc55b076504ce1c081328b6316c47f545978b2e42642be5351936e32aa418c3a50c524d421cbd17f0b090e460f58397072220c210bc2b7042e08f215cc2b50572284a3a3c59524a21d1a8d6c6f50c0e0f3c31b84db083541ee5bb86e896b311048d64205845a0054102465587122d6229fc53f0ca9405e0f7901697e7133c5f94b6d85464dd2584c4d116111c5e2db871690f715845b645af802e21ea2b7c5af0add1ff623f87fc99df41ec67746d781d61b5a3a3c0370e8d2cce2a28b32a46b007491a50d386ea4dfa6b9c60521a52dce1c08b72968f039c6b94b2787022d1a43ac2bb10e91cbe0118b2681d303a439746c3804e1b0a896c60f22594b5e30292d6a627170c98943f380420fca9cec3532475277e2cb89de9677156c59d52238c16488a894c61322514e6e37a86cd06b2492a9ccc6e70b961b92983c0e902714af619582d0a24309bc15e9120a493137402b92bca08f49248ab4ff984fe11ec1088ff9085101361f8822b009a439a810c021028a408273bd0470421282626e80da919f170c076931291830e141bf813689ef4e2445888bf118a282446784f7118126be17f830b12ed197e0fc91e1135e39da128c32b0cbe09424cfc99f11f6026444f48ef91de24c404c8892994718040058437166e23ac651847b133d3a1e0b18ad11057041436946478bfe134431a800709a6017c0fc8647053a24244a789430c3e3a1a323c4cd078a17fc2688635000e134c02f800b011e068424783930c8e241c496882b1125191e2ff8635000e017c005808f166e191c983891d122222444898b0307e201e48c25307878a0c643f093988c8f0f142ff8635000e017c005808f01f64e64983864711514e661e286010bfe17b4415889e98af1f8418c4c4f989e34b412d8c56a72f07e4483892d1d0e34248d253958016023c4848925128a4c1c44a5393981e30329c8c6010bfe1a6426f888e9c9b350c0fc827f1d9e3b1475f825b08f624c26a1c8b903f2393235fc27719fe1afc6288d2d125e238422184471a8534b612c82611a591afe6af8d550d7e23629c7c3ef07da2d829c6ce8b1cfe11e473c538b86563f5a9c4c1e903da22c29c3c1510369484624a92111ab50d06492834112794e16003805f25024e0e068928a97e7134c26684d117e54e064ad86771279118e231808ea6ff16fc0e5537d83f202b414e4c5183f222e4628828118a5396e0fc82b7047a0e7414d4e4d9cb609fc726537b84c209647824f9f924a225403c8944966b017c12e84d31669351e26f8f9e9a4f349c6a34cff83f233fc686530d86ae4c329bcc55509ba079a910c8b924423c029bbc2eb15654dd669a8d13128d4dce1d886cca6e322e46a28915013a23b29b7c1f90bfe090446886f90c61349e1408d249a2f07e468b82811a4d4db64cb867513212e960fc8ba505022e8a9b5cc1304fe2eb24e2c999138948be4a189510c42242267fcd01050233fa689cd13245d0fde2a383f695f3) (ReplayFast.packedGroup 6 0x17fc27783e50afa4f6c2e289c7053a376c7b485210d29271e30085ff0d3e383424090f89093213c04580f7034207e430085ff109215f44f885c50b824f6c4e392f90cba070482a869f12962cb4784494ba48a252a4e3c84f011603dc0fc832b1c8233f4711827f08f619744a3893383824152424c84f011603dc00681f90c0217fc27789a91192240408b897303821b7c3f89055138e1a7c4a6809d0cee21241958d2e909f00344278fc28cbb239c1758ceb1409148623b86e881f326c44478bb081171804005843b086e0ccc0d0800703f217fc2bb852103ce2ca4122849906ca135c26c83e100ba289c0d78f970116138c32e863512c6202407c893314a22ae45318d2d121d2ae607b8c0f17c22ae453e8c3492670ccc4bd893317f12ae61f68c46901307e42c48bc51782425c5df465d800e01740fc85ff279a35c43188b110df2408c1cf813b16961c7c07a888f13623372045c1a1035e001c0f384d900ba09bc2ff83e109ae00342758b7f0eb213c432e86c50d92022c079c6f52799022e003805d1f2e06840d7826f0bfe18d44b1808b01e620245e38ab9177d289e300800b087610dc2bb852103420d94006850d16f9197613784d90bfe001c1f088a500ba135c0fc89cf0482444c4b189c500ea25c461945218a42147c51345218c02002c21d85770a42077c50b85f5086e00342ff84ff09d6155c36986cd02760d6491d82e322fa197418a8f6901ba1a646764a25944a25b28ffc5f5001a46c627f8d82a127001c0059092a2c74d6c0f3512f84b6096465a49bf84de24aa4cec9bf079a2672887cdd106fe1ba285ac0070bfe18c431b86891cb64df402e4fdb8bfe18c432e92c8929325144a483b712853e160f384d10989286e0058601099e4832499c49906ca4fbc9a8826f25d1211e4a3894b079a250a3aec3e315ee40c2357c00d00161804235452d8342170c2be441b8c521b8a1dfc46923fd03de73480f7003e008c6d2803d1e29085e23c8fd881ef068400680f7042e17a42be84ed0aa613ba10bc0f71f0a3cbc3ae8cb9034200340058847042e0e842be81e709da033c400808d0a1a06c210bc3bf108e03dc7c28f2f14361d7465c800d000e002c2f589f10a5a076c277866102724efc0a085c5016a0dfc18880cd1ba2085c612841b0d5e24ca1dfc84714363c543ae8cb90342001c00587430e821fb43de8fdb13e627c42788f1f223a0efc1f7843d07ce30948ff80cd00ba04140464fdb9f0a3cbc3ae8cb91dc207e475681a1000e002c0f380cf08c6286412984951c933eb479848479dc203dc7938a1b1e2a38e40fc8ead0342001c2ff8d3f04fe211c6f891b10372392478f89f1225e4e842be84271201211e07b8f27001a211c4f8852d1e3e13bc23d8b478ad23f62423c1f91d5a3b8413f80f71e4e3e147978a1b1e2a068400685ff0afa079c27684ef10e213c428b8f1f26ca11ec795905d0be61adc8b140f79f0a3cbc50d8f150eba32e471c81f91d5a3b84003800b22fa178422f84750aee3f6c69f91b11be203dc2908c7f27ca276c26784d31e62094c02f8223108d14860068007204e148443c813881ef1d7465c8f851e5e45f423a8ee103f23ab471c8a1b1e2a3f6c69f91b11be209fc2f085771cd206840068c25044e2d1c0f3902701ed2d1e8be800b2416134c268890908c6133c9b740f7801a001c5a3852109d621e407b4fdb83f23ab47348ee1001a180424d90b5276a3c7c50b90271e6247541408c2507de089c4a18e5b12213e1650d8f150eba32e47708e6904b607e47568fdb1e4e3e145348d3e9f0b07e47568e69001a42d450b902723aa3e1285ac1a1001618049d48437087615dc1b24fdb801a4f027c2d1c71849286e00685fc8ebb3f6c78a875d078a286c77081f91d5a39a48e38c250826443c795475d9fb63c5450d8e39087a1cdc3ae8f85007a36927edce39216a10f47348a1b001a3f6a85ace69143638e400690b51fb71cdc0008f870eba0b4c7ed50b583f23ab47348a1b238e309422384411e5e3c9c92f8a1b03f23ab47348ee100161e943de820315823eb41118f2b1e622c9420b93e49fb73e146c68da488d713b423584ee94373b8412c8e688fb303b407380eb147e4b848ea85ef0bd240d42af91ff0fb2286a2fdc3f11fb6401a0b5c44304be42d400d87a50bf61d7c3d5807f02d610aa138c61104e14fbe7978f07065639129f6c2b505360e6c1364b778c261b8c84c8b769b07360c2bb84eca7d701a484353e986fa1c7a9d4c48f2751346668c8289050e3a5a68ccd19050234a29f3c4df016d108e2f58422a7cb18f421b8439091a31fa5bbc61309de1b8c0028b76828f051c0a04c1184da20041374bab9756300413f8c10a7c713941e34b2b81d600b407b459d8b3a2caa09fc6d3027e1b32868c02d21a14f860f3855726b54f7e0549168a7bb13f463f53db9c7e4f5478f53d98a12139a057c0ab015e017224bc613092e40c29ebc4d508314f561958ef4a7a707dc929507381da41ca395c1e70e56360a9e8d37f03cd4f3e9bf9147078d2ce62848f8f26fe2ce41e345038a0613b29e6c1f904814dfe28190de9fc7096c7f1516184b617ea29ac5351fa5451e20681e6a10b3e3c8428218874f44d47c783a70431426e50c80e122c20e7c8a34b2988aa426a22dc63b08b611445948432a05f01b48175297881a)))) (q (q (ReplayFast.packedGroup 6 0x33fc1ec841b0c3218d411187bb230a111432c441b99fe03dc19986c91a362d744ac83ed05ba336a1ecc97b130e17fc4c486310c36346a0e3c1b101ee01dc1958333247a077c5b9898d022a1c5a0d8c08b00e9041e0d080070bfe079c25685590ac60f8a04cc5c308b501de03a80f70666068400681f9204e022c0f384d1099e13341e281070afa482c246848b036225ec4be894100ee34541db89810132350c68041b181ee06c48fe407780ea123490584cd09a60ccc0d0889b12fa25644a0930d11ba277403b8c51195106c697c807508ea17fc531884927b634c401188b923d21ccc9698f02820f01d40d0800d204e022c0f384cd066613b429089a51cba06c40e386cb020e4c3418b92ad24da237446a87c727dd071e4ac88f302da257a0d8c00d09da03dc04cc2dd0a1a366a045c00d244901d607b81a10116026403a81c707b2106c8fe832b036224044f988fd02ce238c986810512b60b746cd441b9c5e0f6404c81c703f21e4c67e8e2304fe251c6ed8f6913e6143407b82e31aea0b744ad43d981320f649ed807501ee106c67e847b1c81106e1958efd08f634c21ecc9f1038f01d404c808b028603dc0d080070bfe071c1ec91fd06564be477e8d3108f611fc9ea884907c21a3c1f381e7089644b42028a6321fe2b9c011904887b3071c0d080750afa0264045800d000e17fc813852103ce33f4720847b08fe4f6c42483e1203a10149c88f691ffd090e0118a62838f068403a857d036226a404c808b001a07e430085ff204e079c3c98e2f19fa388c13f8947053a3da40e38b0f0d2a449472182291229071e04581a100ea15f4290800d09de026436f8a050a6620ca0d8c9a90132022c0b6852111f901d604c808b01ee002c300843700ea1d4422d845308a209bc9a893ef126209848fe83d880eb1804005843b086e026404580070bfe01d4239845b07ca17a42e293db02d211dc34f8849136206c420d800b0832090c35e41b1933a19dc42341698bfe1ba203ac601001610ec21b80990116068400381f90bfe17d422984d709b2114426a826f26a20f849ed8169053a376c7b48f190d2a06cc1c38b79270a3ff429988a511be01d44b8416982d209bc04c86010bfe1a64492884909022f320b4c26f013218042ff82770d3221242408675179a24da04cc08b0666002c300897f02d210dc21d80991282071c40e845b08a611440d889be903b05a43a8c00b0c0215dc21d445b8342003481381e68363094c00385ff07ca002c300843708a6136422884d5036222920e3c00b08e6156422d845309b209bc44d892b0363026c5e640998c02002c0b4843b086e0ccc4bf808b03f217fc14e8ddb1f1a24ac04c86950362135c2394099801a002c19980071e324cbc2e2838724d6409c44d8365093202645e641b18bfe071a0b4c1a10bfe05a42be89c70b8a06c40e3c4770dd106c60b481a10afa1714006800b0666001c4278751265d05a6006800b0666001c427932f12fe022c0d085ff130a4bdc2ac81690b961b7c0f381b1128202740e3871f0db20e741cf841f084e25f44e784d709b2135488a8cec883f07e468c8d54838f06842ac81e7000e07e430085ff0d322b6458884d709b6243c9408d09078a0f844bd91a5175906c6006800b000e4cbc4bf81f9053a3da434383870cde261c36c926b16f2262491b8a51113505a604592f70ab20ccc4c2897f001a002c003884f265e16f40fc86010bfe263440e8375053a3da433786951fd6221c3cd81691fde057a0b4c1151ed207e46ed83750666068486981c7013205a444d88dd075a107c4cd8c8d0361294648780991a1218745b0484f81162404290c00d109e04b4277408b866607e430085ff0a422944346869f011625fc4a088151da63c2413f8d62920306842e3857c8d1b003400381f90c0217fc14e88c10d19022e2908a51011618042ff89010d3e2122528c00d000e48f409c8a278dbe04da480ca2725f23bf46988b2d1201289e07b81f9065639047118cfd0502240623f8946909303dc784832b1c8d11de0fc86010bfe0a746ed8f6908ee1a5240ec3330ea325fc30085ff12821a7c40a809d1ac5148604583330342003400381f9001618042ff884f0a424ce44bf932f0ea226142be89c713e217144c1898d0232151442489410d3e027440e484983f20a74499866f0e2f1c5c4b34751801a002c199884f000e4cbc4bf884912820274698833312fe0034005884f000e4cbc424856909de25fc4a0809d03f218042ff8cf11a42045c14089670ea2358a424c569001a002c199884f000e4cbc07b81a103f209dc6ed893312ce045c6f48849134a23746e981b1007a4e2c0118dfa909300346e38ce108f61fc46e24521909e022c07b800d0a4215a441989011266281497c82eb12da23d40b68e27109233d2502c00d0ad213bc276855301ee06840fc832b1c8233f471182eb12da23d4213847b013225ac9ed889909b22b7a499c1f9126524062b480f7001a07e4480832b1c8233f4711827f1092251a480c569109e003477e8d311c5e05b447e88498fe211ec9ed483381ee37241958de88a43213c0458849106614844e389a9120202644538a05013a2532502c1f90c0217fc14e8a0523d649aa502cf6903f2376c07b8333057611dc14c8af31fde4d2a4e3c1a11f611486419808b0342003400381f90c02) (ReplayFast.packedGroup 6 0x4b418d899b01650266299833312ce03dc0d0800d000e002c04c811705d64cbc59f85cd1aee05ce199898d04ee07e476988150ce625fc2688986820f001c0058601205e123c26c80b6813307e46f080779c1a0a046f440758666003400381f9001601dc20d81732412026499c932f020e259c08b8075053a250467188b903764c4203ac333013205cc0838075034217240e385ff091a079c2ab81c31282477437241c3866602640b981a100ea17240e3848d03ce155c0fb8007001601dc0069339020e25ec4c4866f0bfe1b94342898705561242083c077000e0ccc005800d01324ce403a81a102e607dc4bd854f0836482499786df12661b744c6894113120dcc2df830b020e19bc7f591cf1105041e04c8333083624cc4a081f900ea06840b981f712f617240e3800b0c021e2c21c83c512fa138c68a83b7130102660b985170836071c03a847501ee068441980990656041c1f582eb155e094204cc41b106605cc28b81c700ea03dc0d092f905d634c404c8849038609469ed848b0a69026604c8e0f1a62106c41980f725f20bac03a81a102e607dc28b81c7000e002c19a848d27b61ce412190b6813334c420d883301ee4be417581730a2e071c03a8475000e002c04c81b9066a1dec77a417380ea022c0b941bb84fe379a0b9c41b038e01dc03a80f70666003400381f9001621e49c484450d5e13ac2b4931314360f140dd933913064cbc4be811912f615142dc84c1064605cc6e18dd919d22cc413f827d04a105ce03b80070666002c00693390836372470283b909820fbc39b878902e616442dc85450a3220a441083950d3a2cca191c4c100ee001c199800b001a4ce42a2841b1b82379459783b90e6e1e240b9827d8b2220a20ddc1c700ea00342758a1b0d5e4c4c1e28445000e01dc43c841b001620cc9ed8a6308b624cc4a58107093a4cc41f68e2f00ee22c408392f906ce01d40e386af2626106c07b800b01320c8c9f28b6b1a62157413e81bb12091276083841b106638bc0dc8d30820f03dc195810682330034003800b02324ce2248c4c70c36473223bc5ff0dee1b9a22dc8e719d6231a222c007038e01d40d085ff25b61d7220dc07700ea0034003853308890f6629381e6838f01dc03a800d000e071c20d85eb22d20f6423b813887b301d400380770836133c269805d038e07e46b8896315ca17ac8b480f712660f6422d85170cb911de006800703f2230409b81990dba2fca22dc07503f2071c14e841b0922133c269827700ee11d407b833312660f641758967155e4f6a228c9330dd1071e0e3841a888b4dd409c441b80ea0684006808b0cc23f4c25641199306046499743ad861a1b4a0e3c075001a071c1d686d90cc10f66003805d06660034005883317b64ce44bd804111350eb6003807700ea134c267805d09a217fc5f9863126de0e5e4b181df938a311a0e3c07509a214b400686010bfe1a5c3f882a2820f0e5c1f54099a5f201d423a80f7109220cc7f98d3080ef01dc91e80750ba2077c09685ff16e61ba203bc077020e02647174107820e01d40d081f90bfe0a748ee920b093a079c2ac81b18aca1b8a04cc10700ee01d423a81a1001a17fc0d8809907d60e5c813808b0d5e079c98984d1099e122c1e2894512864f6c53183b907da390c969873281330ccc47b84d3013106c603b8cfc81330264357410780ee33f40e38333036201d447b808b09a6041a0d8c0771c5e01d40068077038e06c408384cf099a198428b83c514c60fac296814301ee1e4c19383970046253447889450b0615b417590e4872f09fc67e41c780ee01d423a800d000e07e42ff8277053a376c7b491dd0d12071c1d68f9127b60fac1cb81070b9205a41728933206e144c85d83e70c6a017c0a38be1151a298a1cbc3eb27b607e414e866f00ea1a248ee852d0c0217fc26984cf099a0f6444f83c5134223ec4d385ed1346298c1b485b3271e1e4c7178e41072e096c8eb43eb83f2388a1ecc43d00ea133c1e28a63096e4f6c0fc829d0cde477413b847501ee0f6416788f512f225cc85d81e906d216cc390858307d640e21ecc075099e07e414e827708ea0b941bf903721764e1458c8be2875b128c2488106838f0ccc03a800d0016001c99781c712fa13340458106838f0ccc03a91dd131a0dd40f481f9053a1a244c3852d130a160c26183ad038e226a1d6d1dd131a07e414e866f09a60eb4083897b0b922d5c4c141c7866607e46ed829d00ea1a244c381c70a5a26148ee898d06ea16cc3378396838f068432086430e1e262a03bc07501ee0ccc0d0800d03f201dc19581b1038e14b408384d307b2269446e841b11ee376c8f8441b866601dc07b832b038e01d429681b1020e134c2688987099e13341e2897d07b2106c337800d134a237444d81a1258e24ac1ad91f08837226c0fc829d128223dc68a841f088210fc4f18d2087b301d40d881c7020e134400686010bfe48f48b481df16e61a5c096900f0545071e0d880f700ee0cac03a8333034200340fc90270d5e079c98984d1099e482c24683c512fa261c4bd89411a2a0edc4c084e3130615041ec923d038e19cc4c643d981ee01dc195833300ea06840d8800d204e079c267897b0d5e4c4c4be81f9091a0f1490589411a2a0edc4c084e313061504268898709a6226c2458007001617fc99788f70b72)) (q (ReplayFast.packedGroup 6 0x8fc8118619250d0aae1998075039602a444d81a100ee026438c81190e36068c7f0800d2606079c16d869312fe260c2da8687130e12f43378095102243dc244928e83970ccc03b80990d2625fc0d189830b6a1c6408c871b1fc2259c3378075012a0684006800700164cbc1b6811d03961e64408848912f615840e4d05f03cd068e199807701321a4c4bf8687130e12f439387190232259c3378075012a0684006800700161b644c4830105564cbc05a81e90b7a0db49bc897b0346153442e8867101e1e543a68487039210942b5857d13090aae99e8099866604644b380770cde01d40068007001618042ff898d0dd21b94390809906de1be44a08291052e061c19b82ab01522154058889b267225fc34a8fed0c56243c89e82ff11120abc3f142ab823217fc37286e90aae01dc03a81a1000e002c3009211054f14ac0f3411980ee19bc03a80950666003400381f9001604641c682ab13120a9c36f83bb131a4cbc04c85bf12823fac14b839485570ccc36d833513190a9e08c8077066617fc37586e3054e477434289410556261a153c0770bfe1bac371871b023201d4199800703f2002c153825105ee02f41878687121e0ac44c342a7866625fc03b85ff0dd61b8c38c89830a8604643378075012a0684006800700160454177837112f60a9c16d813920be158c0f342a7854a07e430085ff12821a64153890f0c5a08fa16dc07700ea0ccc34380a9130e0acc44d411980ee19bc199800d000e002c1ba898d0dbe1b6c4c1898902322c9c59f933905de0b6c349868712fe261c25e91cd0c3218747b3890e85b72cfc08a854300ee1c643378075012a0ccc0d0928503ce0b6c4bf8371142e25ea1b8c5b5079a122440f851a85b707b459f81150e4a01dc33780750666128434280ab0a5a261c44d89850996124429f897b0ab6260208cc33306ea263436d89890dbe260c2a1807500ee1c6c38c81a1001a001c08c933b02720b6c942921285b701dc33780750666001c00586930d0e25fc05a8987133612f448787c10c3a472a08cc00d00160ccc003932f06ea263436d89890e4a1b7c4c180770cde01d404a80f705f20c44186830f267204644ac890f05b60dc44a086930d0e25fc4c384bd18d10b6e2dc81e903961e5c3ca87810fae0b6c41a437580ee19bc03a80950666003400381f9001617fc388809912820a5c19a89890dc60eec99785bf06ea3fac1cac883110e21f43cd90d3022a0bdc188914126710cd603b8075066602644a082970cde0254006800700161be436e933b130604542db833503b64cbc1ba9258866b1c4403b80750342003400586010bfe13bc275857d0aba4ea421b8c7f09ae1a5204cc71100ee01d40d086010bfe09dc942869f0952079c37b807700ea068425481e70bfe147c3714077813201dc03a8007001617fc19a83950dd2174c38e8dd101790e5603a81c703b6094219ac333013225fc03b8075012a003400381f9001617fc191898d0dd21b8c0e3838104a204ac99c833527be0994978889b121e016c4c3803f0ce2301c5fb822916c10cd6199807501320c8c4c68077130625fc2da80950342001c0058941016e20541b98feb110a2044244897b09ba15840f34323800e002c38f878f2341026603b8075034217fc04c86e923ba173c915838924fe0b6623b81e684fb1c9416c874881330ccc03b8983000e002c006827d04a204ac99c854500ea02c44a08381245626342db80ab11360aa42e88099012a06842ff903115ee25ec264804101921d9c40c851884fb02641998077130601d404a800d000e002c99785b904fa48ac4c6837515aa434a13ec33300ee260c006800b000e4cbc2dc809900ea02541b1839f07060dfc0e589410f36221c4c689830b723fac339898716d24a9a128c1f90bfe2cfc1c086e30df20bda0e3c007001602f41bf8dd08133045403b80750342001c00586010132071c1288437143213648ff81e684a301dc006809909d601d40d085ff2752157481841c78c02002c2ff849f0876171c2e2910f212502661998077130601d40d0800d000e002c33084ef0afa2404849932f1ba204741bf896680ef0ccc0068007001601dc4a080990b9217042e6932f1ba20e741bf8967038e045408b88bd1fde4d820e3c3330132172c4c68075012a003400580070b9a4cbc869879b110e0dd42d5871481330ccc03b894100ea06842ff878f131a02640f381c712fe094426f84dd01a2261c72d8671121e097631a8d4484a30ccc0e3897f00ee25043c7898d00ea02540d0800d000e002c50c80b511360764672812d25e209744879339130e00fc3388b610c3235120e3c1a10132079c25b833300ee25043c7898d0e4201d404a800d000e002c9d481f709a6134426691d30afa25ec44d898712fa4cbc4c281ef0566160c1ba85bf038e22f41289069159215343b389890f2a1be486981c9134a23742a3811526822602128c97d03f21804039807916ca4fb449541c783de153c02085e50ee21db204cc33300ee25043c780990387155c9844099866601dc4a0837f013101de03b807504ee0eec0b9c51f037502662ab81f90a4e0bdc186881280ef09dc03a83330342026445e855900ee06ec2e6885503ce0e240b941bb8342001c00580bd24fe17240f340778666026445e896704ee01d407b800700160bac1058077121e) (q (ReplayFast.packedGroup 6 0x90c7d141679226002c3008437122a02a42d5809900ee01d404a80f7064e0cac72084271236271c48085c51ba223b4491866f16aa1d3c47f40a983b20ac403b80f70342002c30080a9035a072c114891502ce0a441958211086e244c2be81e11c810a460b381d90152072c1588229035a24540d0800b0c02084421b89130afa3bf40f0c4271235059e15880a90396076411481ad013201d40b3829700ee001c2ff83e112224f6c1f683f11326298c0f081c88423068426a830083c34e1428741d98f2601da0e5c07701ee3c0c1958e42839301dc07b8ae717c906b6054809900ea059c14b8291056201dc07b800d000e07e411f830f063607249a3813d035907260d081c903ce07e404c807502ce0a44054823f06360c3c9e68277056201dc07b800d0aaa143c95991d514c62c349dd9351106600748fc41c983f2026403a8167052202a411f831b061e4f34111829704ee0ac403b800d000e002c2fb80d127b602d402e8211268e0f9c3d881698a2e4432054c09900ea059c14b8277056201dc0d080070152088c0b481e7161e112c9ed82110f621fd437a86b30bfe33bc318830f07ce468c7f041698152026403a8167052e05a40e486870c5617fc37186e50a4e216a0e4c5ff24cd05a630085ff0ac218b420b85550d2a42847f040a982ce02640d085ff01521be48f792370c6e1a1c0f385550dc502a604c807502ce0a5c148827700ee068400586010bfe061c0b480a90392079c3598b19263213541f38a6310024d445b2826f27de03ec82181ca839302642ff92c30bfe15842aa91ef0d0e1b8a0b4c09900ea059c14b81a1001a001c0fc800b0bfe02d40d981e702d20bdc29386fb0272158c31b41b389ba2c620b4c6fb02d106b632e883282d302640d085ff23de18dc343816882cf026403a81a1000e002c2ff8323035a0aec978881b07360e741bf80b509be4c3c0f386fb02ce18dc0b4d37902d1059e04c82b100ee01d407b81a1001a396c4cd803b2686033441981b305d6116c46d88bb12ee23d42a9833d02ce15244b741ad813201dc03a81a1001a001c0fc800b0bfe06b40e38dd1016a0e741cf81c91cb608fc4cd934301a2015c41981e70c62155c22d41c9839201d419180771092072c0d141c9813206b46e8839f073a01d4191807710920ac407b81f906561e4c0e4823f1c8608a40d141c980ee1e4c04c81ad1ba20e74003800b00ea02d40e38849056203dc00681c91cb6266c9a180cd10664d441758259163d072603a81a1000e002c2ff86330c6a1bec0e441ad80ea0c8c03b884901320ac407b8601070a33942bf81e11276068c0e5832b0f2606b42d38229044e4d443348e4317ca47941d041cb856201dc07b81a10bfe076411482271e0618cc31a856103ce10545738bde8347247449186711229026603b8075000e002c30085ff0132072c05e86990346212419189b083b301dc1b780f6839711d40e5807700ea03dc0d0800d011607649ed82c70a5a198427685170aa6079c0dd849507764cf442482db0ce60b3c4bc42db80ee0ac407b82cf155d0b1e03a848f001a360c03a81a1045f13fc9d441cb813201dc03a81a1039608bc9d486af142e4c4c4cb89a3078a298c1db84ff136508be03b81cb013201d407b800d0a5a1984276855303760eec167897483b301d40d0800d0c02126c1c9851d0cc1072e04c807700ea001c00586010bfe02f434c89ab03462124191918a813301dc03a81a1000e002c30085ff0232026411781e7039620cc16d80bd03b20b1c177869f1fc22c9c19a837189fe159a1b7d1fd1c1d0cd603a822f03420464180ca1703cd0bbe16d85ff058e01d4117809906461b8a174d38112c90b6e03b81cb1066068403a8119045e079c16d84a10a4e003433042db81320b1c2ff9030858f01dc03a81cb1066068408c822f07b1072e0d08075023208bc0f38077001a001c30085ff05b611d416393db093649440e542db856203dc175811500ee01d4003800b017a160459f81e110920e0495542c7856203dc1758115034201d4117800d000e002c163851709de15f416d80bd04a217e216dc075013217fc2509030858f0ac407b82eb034201d408c822f03ce0264003800b0ef606dc05e851f05550ac603b80f725f20cac1f542ab8bfe354c3429030845f026403a8007001617fc2f481a3017a06ec2549030834701d4849800d0b9a13ba04cc075001a02640d185cd212613ba0d1c075157a0466003800b09a24f9a04cc09900ea06840068007001602f405982c7261e1bec0dd93a90cc1026603a81a1001a001c0059285013202f425493e0813301d494281a1001a18042ff921b27c101de03a833303420034003800b00ee046404c87190e36068c94281e7045e261c34280bd167e149c9818fe0845f17fc08c81a100ee026438c807503464a140f38e19001a180435086990942072e29684ec834701dc04c871b0e320ccc08c866f00ea02540d0800d0016180434986870522261c0d18fe10df2072c98180a903ce226c158890f045e187c4bd84d5086e2404277422f81ee0ccc08c896700ee01d414880990e361c640d18fe10df2061c19b82ab0d0e261c39381cb05b602a444d81ef012a19bc158890f05fa1cc417492f90342003498181e70c0249845b0885710b2010c3b7822f12f62b2426a807304b22d944df42b183f2) (ReplayFast.packedGroup 6 0x2b64a1800d000e07e400585ff277a18dc9178045180502a68328377267501f603b8943012a012c0b2800703f200ec03e80af00c222dc478854f015224fc0928377061e0bda054c36d022e07145a4407d807601dc04a85c9009605940d080070ab201f40f38941024a134426684d3127e253c4a2889500be1c9c159876d03de40d43b4874b01de3f9c0cb819d127a040c46b405780ae172428b84750342001c2f98223166a145c23a80570be6088c5578077128617240d085ff00ea22dc05484d30156079c4788557022e18dc57e40a9808a153c17e8095112a132415780c90ed61e040a682eb184901de02b85c90a2e11d40d080070bfe47740568077155e17cc172822300be01d419c86e50aae079c268863515c20bac57e4077815a07e403b80750152258c60440a983f24f3415b90b50df208f203ad06f00e9015e02b81a103f202a476040758b9206842ff8559063e3ff40f3839d092a422a02bc1a1015201d402b80950b92012c0b2800700ee25044a1807d116e02bc030805d23aa153c0dd88f1058617c42ab892512a22cdc185906515fe18646b993e90162255203ec0950b92012c0b281a1000e15640f381bb09a2133426981d3030205dc4a7805f112a0cc44a688d70b0e0c6c12a8337137901de2e481a1000e07e4056805d00be156418d82b71f0a08fa03ac0570bfe01dc03a849509a2133424984d3078a01f48ee8e5b0dca0c7c07b896300b101f62ff8941128624fc44a908f00b20c7c02088b680eb06842e481e70aa615642ab873900ee015c2ff85350dca47744a08943127e423c03a86850c62239203bd06f0dba04e42ff848f09a2124c03b405783f217fc190805700fa070436e8099024a04e424784d100ef134c5f9863126de258c03b41398b9206846bb412583f2070436e80990dbe02540258165001a001c057806100ba413442d830f047e134c1d88951116e255447886190a960c2c058d27d0efe1bc204cc5c90342001c0fc85ff0ab241bc18881e701a21344833805e80fb0c8402b85c90096068400685ff00fa15640f384d1099a134c04c893f12d225d44b5889923ba02c439386e512f2413447a831f0b7e138c01d83f712dd026670282eb1e3d01f602b8e050b92012c0d080070132079c9d4849509a2133426983c500ba03dc17580591dae39847858f1712c601f49b7903d195d03de003805d03f217fc49f89691176226472d8041121a18d48d28c328133015c702800703f2155c2a98075127e25a445d80ad216a017444c920f0482010403bc9c5186501d603a80ad015622dc08b88f080eb001c02e805912c64d3c9e6405998360bac5ea4057834202a2025c1a101ee01d403b82b1013209dc025847500ae20cc17580590a2e2abc9ed80a9892614d202cc075009606840068661045e13aa02bc09900ea012c058847504ee0ac403b81a1001a001c02b83e703ee050409c82e50ac642ec1c993da80af01d404c804b015a11d40ec8277056201dc003852527b6015c28b85f30446089c02f81c880af015c03a8099009602b405891dd04ee02540d0800d000e002c30085ff028204e4371837f0aca21d40f38d5b099a09942bf86690c8d015e03b8075009614949ed8099015a02c423a82770562003400385ff095217240a0837f04ca21d402f8635039217ec0e5404b8152016429c8007001601d4054805903b602d402b81c700ee17fc02583e127b60764158800d02720c4438c899b132608a45b481ca80b3026402b837f00ee17fc003804b07c24f6c0ec82b12676216c37c831100c218dc0e481cb044e4c0202bc2b100ee17fc003804b07c24f6c05485ab013209dc03a809501ee002c300805710660bac4b68a250a2e172c2e0812512f210ec4b9836902da2d54720879b08f2221c2d84057800e02a403a800d03b614e40a0404b81520764158807700ea03dc003800b07ce012c1148227039607242098a6300ae0b94175883303b62c8402a80b480af0ac40ec809904ee08543d88787218e13c44f9404b8152026403a80070016059c025885b2142076c856404b82ce026415b805907ce02a40ec8277056201dc03a809501ee2c8441982eb041a22ec3d4882d02d20be437c831512ee255c2a882dd009607240a7823b00ae1e0c0e588990e961db4311404b82d20ac407b807702ce026415b805901522c8441982eb04ee08343d8875707ce076403a803b002a279402580bf163905a60ec807702ce026415b805901522c8441982b101ee0bac13b820d0f5222ec1f381f9204608fc01d838f082618bc9ed8a6312ee1ecc32985430bb9016618d805882cf02a4158807700ea025407b800d000e24540d681dd0cde0784476836902ce0b941758b6f10661e6c0a088870b963fb44914167800e002c03a80a903c202d405f81ad03ba059c1f385e903b2026413b82b100ee068400685ff121a05a4419853727b61ecc51985170392015409c4169813209dc1588077000e17fc08a933b041a438c38c86f90f624f6c0b486e283c30ac403b807501ee076c2e6883304a20bac48641dd8152026403b88491ba24bc42e981a2835b24540548099056201dc03a809501ee0e7c14b837f03ba0e1c424890d11da068c17582e716de48cc3cb86190c5221f4376891e82cf076404c82770562059c0d68d9b003e3e8a0d6c1d9013209dc1588077007a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b9a04cc14d00b20c6c2ff804b001a07e400585f509a2057c0b3839f071208fc0c18631020a02620b3c059063617d40af814d23ba173c022804b001a07e400582f71fc21c7c94281e5013204140c1414d80b20c6c4cd85cf008a012c0d0860101520df412a8fe10f1a0cc42b2834706a20d4c0f3901f0cce133407bc07b01e702ac66940b18bfe0114374408b84b2006c8aa40778df217fc079405980b217fc03b80b1011603ce26884d32699022e022800d09d6022c059c1a10c8902c603b800d008a13bc025857b011601642ff800707c64c1457f805d0c62134c25586850dc501de03b80590446001c02281a103f2002c30086f90c5602cc26684d3078a017481188d1074a19a4047870f015630846028c2d17b21cbc8c1407780b200ec9e686f500b200ec9e6800d008a13ac04585ff034218c4268864480b302c403b804501e6016437c80b326760dfc93f4059808a003427580b10152015c0d0805881e7011400684eb016202a402b81f900ee012c0d081d305ee1be402cc0590c8902c62ff8045034202c426986e908ee07ca059c1a1001a022c8b140b180ee001c022804b0342002c2ff80b10166074c0ea86e70dd248ac9429130816301142ff91dd0dd101de02285ff00ee47742284077800e018403b89630bfe011405884d101e603dc31b814d08b62f6a0a6c1a10ba21bf207bc0f3000e018403b80450272258c003806103f22bd45e88bcf124e2e7a079c0b109a2001c2ff804507c60684054805703ce12cc3428a8a8163001c030807712c617fc02283e303f2180431a80ad188e1be407980b1099a0f1407b81390db64cec34b83811296345457280af181d04e62ff86e90716116a07bc963000e018457a8bd5212e2f4a079c5ff0b9e015c05486e88163001c03080770bfe02b402283e3034218040f384b30d2e1b6c23b4077808a06840fc84d301be0e7c1d281c106620b6402bc04b001a002c2e185d10319011602581a1001a001c2e4804500ae01dc0f385570ab2154c03080b126b2037c507935e8163011402b80070342172403b81e70ab201842ff85570c6e258c056920f188e48bc60b81f9181202be13f8bb2815b258c00380610bfe18dc0ef407780ae011433185c900960034003800b0bfe17d426884cd09a602b431a805f00ee258c058808d015e09bc936835d04d60e7c43440b180ae134c2e48663008a17d426884cd00ee258c003805f0bfe18d425b804b001a002c0588073034a200481e825301ee03cc9368c8904da0794198813b15f60632092c43f188503de0fc8ba718562ff46068bed1446196a079c963000e017c2ff863501ee2bf40798ae081ef258c48888b3123a244c448854f05660edc06589170ed61b2c362887d12162714182891e81e73eac0fc858901e603dc08bc22917f103de0fc8a7917cd03ce0fc8bad18064ecc60940b180ae134c2e48663008a17d426880ad00ee258c003805f0bfe18d402581a1001a002c057826f266e0d6c936839f036a0794198818d09c6043c36381de815f11d40fc8b091a5a2bbc5c7872f168901de003805f009600340058ffd063e27dc1ce906503ca060c39486d280af01142e4804b034200340fc800b0c0217fc02b85590636079c26884cd00ee0264318823f073e0e9415e81e5066219a40c18329268a1b4204cc31b1ffa00ec26684d102be012c04c9345034e069499a86010cd24cb2056c1a10096002c300857b086502ae30086690c924bf204cc4cd09a212dc077831b133600342cf81110d8e402c93682ad00f6192466940778b92012c006800b2682138c1bd40578b920684003805703ce1344269805d279a01d62ff85d68083250c45b80411129015e2a985570bea015c02285c903f217fc29186e509661a14318824125aa2bfa02bc0450b92012c0d0800d03f2002c2ff921d03821b74054830f031a060c11f863109a214d41d884b325ae0ca4366404583f2015c13b804503821b7404c8075061e08f4057817280eb07e402286dd0382026402b82770b92012c0d0800d000e002c02c81e70aa6204c186933b0736074c17180b3141e4f2a02cc5ff0c6e001c03084d109a60e5a022c5c90342001c0228b3500ae09dc2e481a100b204646bb4059808a01dc2e481a10bfe01640f385570ab218c457f4059808a00ec03b805704ee012c0d0800703f2180425b85f5092a1334269927f00ba074c0af922b01de016411f8fef074a0af40bc90cb0cd201ec38782ad0c92329c64b828119a101662ff925a808b015c33185c908ea068403a80450aae1b640f38393092a134426980f303f217fc31a8963188e01f402c8be717fa2ffc878888080b317fc31a8c4704ee082c02c8911231a0fb4617407d92d2243430f8974808b01dc02b82770bfe1b949828637008a077c08c86850d820e7c3c640458bfe01dc982863700ea015c13b86630342258c03e84d3015614d40568045122223b408b8b0b11c901160228afd022e23e2056c5ff0c6e07e445f88cd15b622cc3108eb307de3aea03ecadd117501de37c85ff073a015c13b85c903421b9491592851aed015e2ff80771286015c03e8075116e02c405693cd01ee0e7437c86310f1a1b92056c9430b920684006800703f2002c2ff93bd015a01142ab81e709a2253c31a861f180503de0038a2f058622540208ae4816307e40e086dd25da) (ReplayFast.packedGroup 6 0x1bec07a816115fe4f344b18808816301dc0a5805700c20164022804b0342003400381f90c0217fc1378c89015a079c2ab83e301d204f425981990db61bec5508696815b01dc00584cd13a9025e056926d012d02b603b814b157a016204bc0770096134426684d3207a03da044cb9b185a110461e407780ee14cc022407780ae018402c804500960684003800b0c024c1c0e8817900ee4aa4898407780b2015c03080450096001c983800d027a1b6c0e880e90bfe0f8c25682a309a22a6a02bc059034207dc02b8af680c301642b2804500960684006800b0c0202b42e4812d03ce134426684d300c202340c1807724da19a41a9817280ef002c02280ad025a012c0068061030a060c0d080590aca17240f384cd09a619ac9ce807b001606842e481e7099a134c04684d102a501860568045025a012c006800b01b60634030835f06ae2bea030c1a100b2159405685c903ce134c26686f90096001c005806100ee0694047939f02c501de030832900b21be456881a1242e06d2030c0590df22b440d08565015a17240f384cd09a20114096866303f218042ff86690162025c0da8b6504d6054493f839f057a18d436c853b0d2e01dc68a813102ce303c030827f050202220b3c5ff0c021a5c1fa83ef1e9a197c8c641318bfe180434b8635122244146a240978c02068402c8565015a17240f384d1099a19a412980b10c8200340258045025a002c06d818d0ad2134c25b81310cc61be423a800703f201cc0d2826702c600ec02f823f0c32025c44e88a31152227c44b8aed0a8e065c1db816704ee2a9476a409783de025c8ee816905661ab40bdcf77019505a64d989cd132e240c4d187210b7e202a04bc807032e240c04b894e81b7068402c8565015a17240f384d1008a04b4025800b0c0217fc1a8817b066210cc565837d0d2e49fc29d82a2815b01642b281a101b6079c02bc057015a0d440a540db808a036c0a880590096068400381f900161334269805f02d206741949121207a4c8c0da83a525120c720cec00d016213aa0cbcb3d0d5a215c3b7880d01962274451879d113d05a600380db09a6017c26684d100161804046816924da19a41ae933482d3036c00584cd09a60234003805f09a201640d081f904de01ec0a9870f074a1b149cd831c82a709bc07940db8bfe001c1f180db25fd052e022804b001a002c0a540db80b247d42b2804500960684006800b020a036c0f3814b83a2170c0c240db89e2016423a800b0bd6134426684d3094e0234058826f00f6036c36280aa81b72e6c6438cc1198a005451840b180b21b1493640ad808a012c006800703a2015c0a08377066102260fc8d151a8a052c5d883f5122101de1e3800d000e002c4a193bd12924782030c5ff0c6a07e491580611a8a3b2c75f9301180d01860fc918d11722c4c5d14059808a01dc29382ab00ee01140a9806100b202b2030c077008a149c2ff800700b20f8c05880770bea0114025800d00161b9c17981691f22054c03092b5260e036c1d282bf0662065c81680890315065e025800b0c0210e40bc809082d30114025800d204e03a20abc7130319052e6a28c451e7a498c7a640b18bfe01643188077008a003400381f90482055c57f830f0a4e04f203bc059008a012c0d085ff00ee07440f384d109a613ec056c5ff0c62001c02e93cd072d01de02c8045009606840068007001602c48328057031a079c26884d300ee02b418883170282138c36940b180b2012c0d0800d000e002c2ff80b100ae060c0f384d109a618c40a5805f015a058c0d3800700b20684058805703ce134c005800d0096060c2ff84d10c62052c02f8e868297016402281a103f24c1411f8aff074a22bc9c340b180b201140d0800d000e07e42ff80b10b92079c26884cd09a618c40a5813702d208fc0c0c39f074a0cc20b4c5ff0c62001c4e2805f02c605a40bbc103105505a6005808d02d20d3c0b9c5f1073e0cc20b4c00b011a07e4300807b0cd22e6464a8c85199a089c07d414b8bfe18c4003813106ee017419893cd06a20d3c3e289c512c601ec5cc40b1808a0034003814106ee0cc4814930a80b306842ff81f7099e01640f986e280b3012c02281a103ee158c0748059022a14f42ad8007260e00348f9830f2492073c2ff86e30f1a02c40fc814b082e4d7c11f414b8ab64d7c81140b1a3ce44f4025800d01de04340bc81690296231c46588c9118a02c44454169a3ce26ec4da89c9138622ac058c4cb0a7d0166022804b034207dc0038563260e073c00691f30ab614f408a85ff24860c3437190310f1a19bc994818705c60a94077810d20c205e49a483290c8213e418486ef0296219446588530c3a1a9a022c1a100b217fc02281f70152015c57b86e307064cec26781e70ab60eb204ccbe925f101660d0804503ee17fc37486e70b9e2bda022c099008a17fc374805901620c6c04c85ff008a07e40e086e3047e18ac262416788920edc74d40b18132016402281a1000e053405880a90622015c0b340b1813202c20a6c5ff0361026602c80450096003400585cf013205341cd839d07120df40c18ad12546011402c85cf013205341ce81a1000e059e0f392051ff9053638f814d1fc20c4499d414d8342159418f938503cd02662e78059008a06840fc831b013207cc2b2814d05ee3f820a6c5ff0706)) (q (ReplayFast.packedGroup 6 0x289c983405580ae011400386010bfe0184063815500aa135426b84d900be016434a8699070e2de202cc05700aa13640308045000e002c05a81f9053a223c26b80f680ab031c02b929700c2031c0aa8059001601140a88057000e07e4029905f00aa038414e888f01ef02cc063806100ae17ac006871f05e614cc92a40e1808a012c00681f9001618042ff86950d32376c1c38331033206340c1903d24d1014e00580450c0210dc02b85ff09c2034402980870d2a1a641c39384810f17fc31a804503f203d468a80871356264448a861f2442346a043c0f50bfe18d4003804507c203a4043891111da0fb404e80e0810f07e414e85ff000e01141f080f711f24db404e8d1f0452021a07bc3ed0c3e038404e890281eb07e414e85ff0c6a001c02283e1128e253c4a189090c3e03a60c980e91eaa11ec7a640e9890211fc7a3405980160114300843700ae012c00381f909b64a0426f83c5224a02d435986b7053a4484447903d00b1036e2ff8007008a0f8406d40dd8bfe001c02283e103f2107c0708ba501d23452063c53300c2015c2fa8045001a001c30085ff07ca05040a38311018e136c06e86950db633bc01e841c81bb015c26d84d509ba002c003905f0bd607e42ff80dd16e2272c1cf932a81bb011400385ff07ca002c300843703f20a74447808701ba4d9c4f491ef0db626c206ec045111e015c25b804b02ca0034003800b277a244c448891d122a23b448c82a90cea16d487b87992639031e0068061000e05040638311008a001c2ff83e500ae07e400586010582137c26b8b71016a10dc1e29055111e037404380f512122254423894300862ea207ac045000e17fc1f281f91a2a107c070899313d22e94074c47907de2642070cd171a9903760fc905500ae135c1e284df008a002c30085ff16221ac434f8383030e200413780db979a4e5a063c00d00c2001c0a0831105ca015c2fa8147008a17fc02581f90016180406386950d320bcc36d90a119de271406d9055030205dc0c140db8bfe0114300869904ee015c025800d03f2002c06990d1030e136406781a716ca060c0c29033273a0c840558e851886333477f820f1d91031e0068061000e05041888057008a17ac0fc81c7053a0bcc38f89b11ac601142ff888f133618d49b88d451211018602b85f5025a018406383ab16ba058a063c061008a001c2ff812d07ca012c0e7812b039a015c2f584b702ca00340fc800b0c022dc414c86e90dce1ae438f91f5030e4a3434c80ef066e069c26d86b109ae2a3421b880105c209bc45281110eb201ec9ca82a90d8a066c1a587911fce1c8c2c685930e961f7c65180c680c317fc096804b039e04ac0e6815100c21ba204bc26f117219e459b892480c301142ff80570bd6012c0d081f90c023f8438f8825251a1a646ed829903320adc9c284d5207a19a40da870f01ed01665e686bf1249015e04b805900ae068403080da812f01640d0855f012d036e0f385650d9902ce4d88d62815b012c0068ffd02ba419496f40a9830201141bc881b1ba101660d08059012f01840f340598dee0162043c0451a1a33fc6838d0508f2251a030c04b001a409202cc05703f201640308381010e41dc17b408780ae1b3402c804b03a202ca030c057034217fc36680611c32079a03bc35b010e4cca02cc057009600340058059030a0634832810880b3015c9b980570096001c98385ff001a002c90c80a924f5015e4ae805700ee01640d081e7001a285c28f902706e101662e985c500b101de4ae85ff0dca01dc02b895d0bfe025c1d686e30b9a129204bc5ff267604d4371407780ae25740d0807703ce354c25286d3012e0c34293933a812f070c6a9407780ae01644ae85ff00ed0166025800d001606140c6835f0661015e4ae804b0342003400585ff00b2015c0f380ad012d02c602292ab1252316412c8d2e815b012c006800b0b8a0df40c6409780c20ddc0c680778b821b8a030c5ff2731015e27f853d00b2015c0d0839b0e1e0e7c1ce895d008a012c006800703f21b4c1718a0f142e159c03080dd00ba08f4975896300ee0e1c36f888f233a4a0a03bc1f9073a0e7c003805d047a01142ff930906fe42543608cec80c3015c025800d07360e744ae86d305c6283c0778059073e0d8c0228165000e002c04a80b5277203841bf8387052e00ec57f86191fb613dc4d7814f0efa1e143ca88670de226b4500890480b30e242ff838112ba1b9202bc1a10096015c1c481d703ce15640a6405783422574025800d0016015c02c81e700c215e40c640618bfe0ddc9cc40598abe491a02bc04b03420034005805703ce15642af86d313a6040c0a6837d0305015e1cf839d00960034003800b0bd23ff40b180570da604140c181850b820ddc0a0405780960034003800b0206060c0c2834d0b820502022c1a100ee052c02280b103cd0116022805700c2012c03b8059012e1b1c08586f90342001c0fc860109a2133426980ad0cd2017403d870f0d8a0e9407a823d12c62e2a022c05700c2012c03b8059012e1b1c085814b008a068400385ff0bc60d0c1e286c501ea02c40f384d300ba4dbc31a89630a762022058c6f700b1025e03b814b00ae018402c86f9008a012c0d0800d000e07e42ff8097016249b40f385570aba0f8c0749307027a0f1c08684b3039e1b6c956832f0332) (q (ReplayFast.packedGroup 6 0x3afc9498ec481033bcc9498efa80c309dc0228055071626c402b85eb03ca0e6c0058601086e068400385ff09ba035c1f083c50212351c38786bf015604da029c03f00ae016426e83c500a50166022827703f2223c6b18b2d1a4100fe13b805500ae01140fc824100b20184040808709ba00fc447936719fe338c48e8915002a19d468f91831a2500fe02b808709aa137413b8059010201840fc824100aa17d42f58045009618040f2838b073a26c47fe8d4501f2224481e8669120e00fc5e6408784ee0164040806103f2090402a80570bea17ac022808709b2258c7fe831f073a079467640878bfe001c02283e104ee0164040806103f2090402a800b0c0210dc1e280871a2a0e2c0b38130810301840fc824100aa015c2fa85eb0bfe136c26f89631ffa0c7c1ce8311211501860fc824100aa015c2fa80450c0217fc34c86b10d6a1a7c26d84df09ae0e2c4b183c5111e3ff405680db074609aa02cc27700ae011430085ff018e313434c84db09ae17fc003804507c2311c0fc800b0c0210dc1e28bab272602bc5fe8be717fe2e8c01183ed2525015602b80450096001c0fc85ff00aa018426d84df09ae0f841e2805d21a20164359824112c60434040812502562444448891501362ea41f68ba682570494003805700c2137c02a84db00ba011402590d10016180426b843703f20164359824112c604340408bab0d620f142ff83e11a5a46944c8889d131e026c5064125821a020402b806109be015426d81f9000e017402c86b30482258c022804b21a24dac601410d80b20114025805700c2137c86880550d0e1a32040c05700c2137c02a84db03f2001c02e80590d6609044b186b10016011430084d7086e0f142ff83e1116e24244a2894322f22bbc8d2812480b3002c022860100ae018426b84370096137c868800700aa136c02e83c50bfe0f840fc829d010201644b180c7128e242461d86b70d7630449ca40c791722e9202cc081008a012c02b806109be4344005860109ae10dc2ff800709b60f840fc829d16da016402a805d058a408c187831520ca4aac17482c9164625fa040c05700c2137c00384db00aa01740d080810c560b149e69023062a1adc1d1811081030114025805700c2137c86881f9053a002c30084d7086e001c02a84db00ba17fc1f08963176230dc61f810d08f6228203bc10d1121018602a8057096e0114025800d000e07e4005860100c2016406384dd09b210dc0858135096a26c4095825300ee042406b82411a8a04c407a808111a6244c48e89151246153c0f685910e4e16ec1b99038825701140308059026a26c402584b5018e042c005860100ae136421b85ff000e13741f081f91a8e04ac04880d7065209046a2892101ea357c09bce4d1e0904d6063806100aa0114006800703f20a7487a81c7026d04ae02b80c70c02351c02a80610216002c02284d9086e13741e2812b163604b66a280fb9226241c07d87e1111904ae02b80c70c02351c08581a103f20b0c11f83a30df20c54088c70f0d9d042e02b85ff09ba175a084c05709b2180497a40c780c2016402a8057008a012c0fc800b0c02434414e89b1018e03e430c810909aa100c20a84370216358c08688a1112a22b445481950b760dcc8bf410d808a00fc4a38909162e30dc23d8c3e807f01140fc809b1186245401f8c0704fe3052085c061008a012c868805700aa07e414e80591362031c07c8109082a17fc468862f061e1b92084c0070bfe01749b7863481f307e414e8045001a001c00580f900ba09046a28963112224549de809b176103e60fc829d008a0034003800b01f209046a28891122a4ef404d8d6281f3002c022860100ae135421b83e7096e07e401d8b1b0bee040c0f882bd224208fc32083a320ca0c3c1358a0715f201cc159817b0d51031e022806103f2012c868829d00b226c402a8057000e180406380f902124f3402e84d5207a19a446c807b065202ac6af8e8b1d9e3d7c782937b0036196a084c00702120174626410980ae0114005860107ce1354201840b082a10dc3348c37185e2ec461f8b851891040e02b800703f20e741cf902318ea08fa02cc0570bd61c7c1c4805881f307e403080450096434414e89b11ac6011403081f90096434414e89b1018e00ec120822300aa015c07c8103020b1bd44e741039a8607e414e8057008a012c0058601086e138481e86690806102c46c8e4d1a2a0e6478240f983f20a7402b804b0c02010444a84d5018240f433488d8818f01840fc80450096434414e805500ae17ac30080c712c603dc26a903d0cd22f3444781cf0e3e26c4446937b0182350c44a40c780aa015c58d806103f2011402590d1053a031c0e7805901f1031e0fc829d00ae17ac022871f13623132030c05500ae011402581a1001a001c0fc800b0c0217fc34a869904ee0e1c90a805900c2073494684371bb60a640cc84e1056e40f433483e716361c3c05580c70a6604f207bc8b5112600fc48340c780ae0b9436d9237018e2ecc5e68d09120d031e0fc80c7186a3d2c73c8ebd166e2afa063c1f9018e3b4410a90bb0f5211ec1d78e7f19922b0477c40c783f2310c6668ec91d0a005406082271ced018602280570c0217fc34a869900aa012c006800703f2135426c90d100ba35c431a89630a6604f436d81de80b30154025800d000e) (ReplayFast.packedGroup 6 0x17fc00383e100f90046020866f00ae12dc022804b000e07e400586010bfe1a6400893cd1ae20adc30c8075012a408c1d186f9062a273c31884dd20be44f40298073207a023489081790c82020404386a5037a214444581bf1155021e8f38057096e011446589ab139216944e04081934606f444f405380ae18044e781a116ca1c3c9444011808a18042ff80410d2a1a641c38057000e002c008928d09ba136494581b307c210dc1e280cf02122d9402980ab00fb01f44888913120e02243f08b3707de330203ec03f01320c644f78e8c80a7012c006800b0652218c0c1401180aa014c03a8041063e015c2fa8ffd20ca0c5c188815d01de17fc02286010d323da403e8afd000e002c05a81b702861b9c28b801101022e3c0908fdd03f200f469680170e75020602591bb09c63fa2008c01102423f7439d801b17f100460088ff680fb479c48e8891121a243c48581ef0566189c3e882de80a7011430085ff00821a5434c838700aa015c2f581f900a61fac4998199010201f44598b0709aa2c0a040c04b0bfe0114300869900aa015c2f587eb00161a541c381f91bb606640d0896301ee135421b80e1207a19a45e6870f007a267c05587e119a501f60fc80450c0217fc02086950d320e1c02981991bb6015c02581a100fa135481e86690e1e02ac625405380a602041e781f9010e3b341168e4e810f089c1158e888103014c1e78c4703f2045c604407d808a18042ff80410d2a015431a8afd188e266403e86d90db6232c4ba811b137101f64cc861f0db21b6c45f896902362652029c0570082034c04a80450c0217fc34a86990cde12dc48e88910566014c5b080c90ece1dbc40788570d52190403e84d5138a4adc36c891880fb01e458140539122247402b860112c6135448992c701ee01e432092cd16c9010602b85eb008a012c0d0800703f2002c30085ff00a601d4020807d0c6a4c6426e84d5086e020414e878f016a074c40d857f074a40f4334870f01561fec04480f70fc2334418c81a28103002c022805700a601042ff807d0c6a137491b8075007e01540038909016e2c5c62689b100ee1b6436d888f02722e7a03ec04100a601d430c80571cb601f426e80ae80fb00fc4a7805500ae17ac022804b02ca001c0058103112a02dc0f2871f11e2223c4d8884d12a901060298075010e00fc02b80450096001c0fc800b0c021a8426d84df09ae1adc35d8061078a10dc4a380b7008231345748079272a40f44928223012e2f3203cc00b1821014e01f8057008a001c0fc800b0c0217fc120805309b6137c26b83e1078a10dc0308947112a24244a180b700864694074406180ae137c022804b000e07e4005829d25e2074c05a405383f2090401f805500ae17d42f5804500960034003800b00a601846a293bd1122245448e829d01521e3c05a81d3121e248c40d857f06d60eac0e089071ffa243419d88b305fe405a030c1f9048200fc02b85eb008a0034003800b00c24ef43c781a280c3014c0fc824100aa015c2fa804526ce026457e807710360eac0e08ffd00c213544b18c4715c201f41758ae480c301140fc8077053a206c58280570bd61e3c49d83a500960684003800b0c0217fc21b903d0cd2018438783fb01561fec18c807904b24e34450407780aa0114003800b25de26c2030c00b008a180421b803f00ae17ac02581a1207a19a49ca881b0f1e0e9449d870f00c1014e0fc8241007e015c2f5804500960034005860109ba136421b83c501ea0c8c06781091a8e014c4d881a3127643d40548183065201860558c570ff5014e02b860103f2090401f84dd0016011426c843701ea033c0848d47078a04b201fc0570bd6011400381f90016180413b803f250a046419180b7019e041c4d884dd09b2034408483c51a8e014c030824101f5018601f8057001609dc0228007016e04640854053807e015c0058277008a001c05b80d109ba046494285eb064626c42ff822304b900fe13b8057008a07e401f8b1100c201d40408c4d010e014c6a180ad00ee089c76940ad80ea015402b85eb008a02b4057888f02060792057c0570bfe137c16186310df2408a056c0570bfe18d426f896280ef015402b85eb008a002c30084dd09aa223c21b81e5020601da029c08100a5021e02b8045000e17fc8934081807e018403a804504ee015c58880550bd622e4671808113620e2c38f839d073e0e0c811845b0db248da040c8b900c2011413b8057007e2c44005860109b6135c21b83c501b901d602a80570bea3ff418f831b246d0186022827700ae00fc588804b000e002c300841500ea137c26b92810d6e017421b8861044644840a1903d00c222e435f4075807e015c20a807480c3011413b8057007e2c4402a81f900a6223c0db8e0d1da6011413b8057007e2c443bc8d1280a7011413b8057007e2c446b1403f84ee011430085ff007e016434c805280b3015c00381f909b6137c940805d06364492029cd13007e09dc02a80570bea17ac022804b000e07e402984d509b2017402f831b047e057c1cf81c1057a079438f901f111e26c467f8ce31a3e0bac0584053807e015c0d0860100c2016402984dd01ae2c6c57f9369062a0e8c37c8d470221018600580450c0210dc01f827700aa015c0fc838b1362018427083e7081a101468a8d6303f2350c011808104fe)))) (q (q (ReplayFast.packedGroup 6 0x17a42be93a680eb001c5af4061843a45b41e7405f87da2e1202ec007267d016621f89f480af10448a340559c26145c28f852b007a0f1c9e78d6d07ce4eb463740538a123e3c1e3843d07ce4722025c3e7043101165ae8d6d04560bac7e090c31c261ec410c87570149010611585170a6614bc6de8e1505d6422201fc25900363ed2008c30700b9003604e931c80170354014823100b5001e0058059000e004402b800d09aa136402f84d7008200fc02a85eb008a18042ff804b073e0adc0f2894f0d32225403b888f0379012e02b85eb001a17d402583a100a6001c00884d509b2017402f831b09ae00fc02281f90c0208fc0c3826b0c32273c1b1847d0cce0a74363894f00ee24f41a0807c8097014c02c80070022015c00684d509b2017402a85f500be0c6c0af80410096334c80f82bd04d90166003801100ae003426a84d900be135c01f81a10c82002c029870f00b20adc15e895280b30684320800b00a61c3c003801100ae003426a84d900ba017c18d84d7007e01140fc86010bfe061c136807b12a5014e003801100ae003426a84d900ba017c18d81f907360e946ed823f0c3201d2005c0070022015c00684d509b2017402f831b008a07e400580b7056e041411f400d8022015402b80450342003400381f900160164029808109c2018420a8641010e293403c808f01561c3c1ac8329074608fc58d935302b5021e04080610c8217fc02280590c02014c34c8695070e06840fc800b1bb60664387808f015502062ff804500b2180402986990d2a0e1c008938300ad01862ff804500b2180402986990d2a0e1c337800b086e010400880570096003400381f909c20f9c20a840d00c2094c15a819900f2025405a8b65065e020404686f902f2021c04484ed09e2025c1648099114222a445588a7084e3c3479092cb0c3a418a04cc04b008a001c00581f90bfe016430080530d321a541c38061033202d415a807916ca02340bc866f0082025404080110076015c25b80c5037a1d9c4d589c1101e16a204bc60100b201842ff804500a61a6415a80790cca012c003800b03f21a541c38199016a2d940468179001a13b436580950cde01044b081bd112d02262ff804500b21804029869900c20ad403c8b650d2a0e1c197808903f2066404a866f008225d40de88988113004402a80570622216c58d40878bfe011402c860100a61a6434a838700c20ad403c866510c607e40cc80950cde01044c381bd1135018602c800b0c020104047866919a5014e02c80410022015c02281a1000e07e4005860100a60a7406880b5070a206c2bf83a5011e19a438780f280a7018402c8041002200ec01f805500ae17d425b80450096001c005894f010e225405b8b3d01961dbc42b8053011202340d2807701f21aa40af8641075601e203bc03f129e2cf444a8045128e010402b85eb096e012c0b289b100ee4fa4478888f128216f42ef4089810e014c020803f112a015c25b8011007601644a78b3d01961dbc42b85eb008a180413786410cca16141ae89b104d60e7c38f405380ae004402c804509c21034005803f128a180421b8041011e19a40294087808a00fc4a38059129e01840058601086e01040088057000e17fc26e80d701a204246a383e111b2334c35180e880c3016400580450c0210dc0208011007e015c0fc841510c2138406b80d10212351c669829d124a23ac4a240598016011430084370082004401f805709b6137c94080590d661adc03083c5224225140478053924a23ac6694041807e015c0398053010e010426f86b30d6e01841378f9e810f004402b8053082a135c262407d807e22540f78b3d002200ec02b85eb096e01145b08fe5111e0bec5b9893e80eb17fc022805709ae180434c84d9007e22544a78011007601542f581e50e3e223c4d88b6080a7004402a80570bd6011400381f9001618042ff80590082135426c805d00be0c6c11f839f056e02dc34c81e50e3e223c059404180a601cc01f8601008225145b2807480f747ac14e407580e61f54950405380e6004401f805500ae17ac022800703f2002c30085ff087a10dc029810904de13843328b65080a0d7405b869916da09ac1cf81c103ca1c7c49f888f136238341758d1e80a710f4020800b008a180421b8073002200ec02b804b02ca001c334805309c201ec20683290fc224e44988893126e01d404a80b50eda05e43b38935104615ba03ac03f124a002c0228601087a10dc02a80570bd623843f588ee80a7180421e86690082002c0228437002200fc02b81f90bfe137406c80d1078a1f84492829d23d60a62020c0730022015402b85eb00960684006800b0c8209bc055870f06520d4c1cd807b030603440f2401180ae01140fc800b0c02010400884db09be135c35986b10d6a10dc1e28079011e014c03a807d0886111c7728c931cda2e5479b91c11f9d01f603a805300ae004426f84d700821ad4358807903f21acc1208913125e097c04c407580ae004426f800b09ae010435a86b100f2023c0fc86b30482136c30085ff00ea227c48985ed00862e3a03ac05300ae004426f800b09ae010435a86b100f2023c0fc86b30482136c1e280450c0210dc2ff800707c223ac496890713a24782029c0570022137c00584d700821ad43588079011e0114300843703f21acc12084db078a) (ReplayFast.packedGroup 6 0x15cc1bd42a380262faa0d3c0e7034d0a663e692bc852f033451e839d07462b1c84f8a12808f0514023429181ee3b720e8c1d118c50a366598119183d09ae011801f1b51099611191ac83271fd43c390d50326029212ec4eb0a2e4352071c06501c5095e3a1880508824bec8ac911c84ab120c84f863884a3006c00f8c60848b00f45e04243863e18da11fc27f1fae0b3c94c419f80021d6c3a1884308860984328819f00fd08ee97190da83f3181c0fc421585020852119c3ef002a1d0c80d87ed0463145c8a780a4844b0054112422f9fde40845ae4225844e03e210bcdf9022e37da108c3e708d9083e23d8160841b11043e1420b8a5e2d72102cf95085507e637a8b69218a1b920fbc7f31ef244020b6c27f1fb207840b68fd683eb00ac00741f39f124a520dec1bd000107c66bf80211cd507be075824a83db07d492941e384461a841e740a1850229a40f0874327621ccc8f4873f04ae0db442582251f7e4aec1d480a083c309fc3b141df8046006c65641dd87e2313a0edce71003a321a0eccbb7171a004c62e41d78a2e06dc36141d598f600646bc41d3990200646bf41d182322efa0e7c01f1b25072e0118a22839328ec08c41c78f7a461a0e2c2dd1585070e28b8b5c837f2b0400d8f88837b3e1c1698d8c8377008c00d8cbe836b116481793aa836708a47f141b185d637ca0d6c0231531069e012800e83470e9c9ec41a1805601720cec015044e43ea0cdc0230036327a0ccc02700b9065e00d82590cb5065602086131c7e39043068e471c36060407a80531c75064e28b84f120d506060c08e4282bb3e3c21e815c831b11a47c741818c0e01020b9c70102e6400a0bccfef02e62d72080c21907ce4a4a020c1010082386c0bc81811c8238fc10c803d07ce35d47c7801f05ba10f49498f8b239233f411190a31c8d06060bc8e411c3604047188219007a0f9c6b78f8f003e10f439b901b0ffe145c215817b8ad24f620bcc081020105de1f3843d0e6905ce28b85691f35059e017810482a709647dc414b805e0a3411941478472488c204838f262a18d20a0c26120a5040671d81010082390470d81411c8638bc0a38005004622043a0847914ee391c07b8e44828f008c9e088811c8a11e406d8e46828339040a58e3e80c310540304101808239040a38e2f1c36008c0a0810124ee1bd40a982dd022e3e2c723822308f229ac31b4101804603843a181670fee11e48b983d302022f920a0ce3f027a05047224147808239048818e1b004638fc0a98743022e1fdc723814722323db20b4c47902c1059e71a81171c6d058e7bd8a4682c342bc88c8fd8829714bc8f6814b0691056e88c842c816314cc058413d98e6440a06eca611ae9022601b905880ab007c3a040418082388a026c52f027a001495c40458a161ebc3da84eb146a14ac044404182c2056c06e8e41226a10bc284803d0f6a2d8c020821907ce01dc022840d1f1e003c21e91a71c8608a4026805527b2165c4678a2d19f9015628b852b07aa079c3f785a3105a205c366404d885e44d40078f8f0a121ed4081803d01ee1194234865700ae1b54366929d0a560b8c1a393d907360e9446785c7047e0a6c05e8ab0808b01dc10c842109aa3e3a020c5090f6a10bc89a83b51c2e38446de804d078e3e3c1f3843d234e33cc0208bdd00aa10449ec88cf048a17142e386e90dc602f418992e680830104022416181020372026c3b50a121c0401e8055264e35b40268bdc82bf02bc4368515273643cc962415b81ba0556057850927364b1487983c8829f33f40ad8be4828f391c10b8e3e81bb38ec0aa8e4101ba386c7228147087e008c0a780e701d62d8c88883ed1c85053e0118e2f04b6456c3d3814f1f4208a4719414798e6051a0aac0dd02a905763a18cf682b7046463b41559c82386c0a9ce2f01c239120a7c25b0f4e1d141668fba829b0fbc3a940dd9c3603740a68e4101b6390c71f80f51c8d0536720852f028e00141f283e3029711d41f38142828f14bc3f8866109d62dd48b8802b0845037670d814101ee008c7208e2f1c7e037472341418282001407b93a48287008c3a18fd90fda15a493c4141822e04f629780f10fe104e61909376800f001c9e24137800e20c2071c00701c504d600391b68263001c0f1412d800e4c92095c0070ca904960038ff48243001c83e411b800e45ba08cc0071f05045e00387dc8227001c2ea4111800e481a086c0072105042e00390408213001c82b4107800e41fa082c0071f91003e003800e8207001c30140fb845203e63a08f8b0f620b2a07bc0070d2103d623c931e81d3096c13f80e881e710fc63989f481d3461c7d990c081c3096c011843f223e279a059c5330165037623c82810e6621143cf40db800e465206ccb25215618e206ac43f0171034e01183f5040a08b4169914c81a309847dd40cb806a14c443880eb1c39031e12d91e322b503162208112816f08e42048b24816b120414485f2816703ac05540b18c2a03ac3da82f509de1ba42e29170815f001c84040ada7b208647c78b690b8a091204cc237013102ae00383b28153171c36140a587de431a04ed01121ae432204cd39b05c6492a04bc4f120b902262cd857c809b004c0a2804c810f10540f340818a5e01f621793d91f1e0ff44ef83e480f7493c2734079864a42e480340778bde)) (q (ReplayFast.packedGroup 6 0x1e41398e5f220631cc0618e6684e709cc789910318e6030c7964273a20609cc6998c73018634ea139c1ad01da09cc63981ad01da09f414390911efa27bc12993ef26a218ec8be845d0a5e0ae213ed2cf060509ce76a8a631ef901e603c800b220603ac6fd8c730186382a03cc00b00f2440c6a48c730186358203cc00b2206039c07680791d1e39cc70d8d870042022472e407980f23d146398f65018718ec181407981da039c03c802318e60c0c31d93ef1efa3c1a044c32b1ef901e671d8dab003e47b423a91751dd9002e02c800b00f2039c07580891e1a3a947928d371cc6008c8f4804d1e4102267038d571d0609ac3998f6f1d8e40fc7ae407980b2355c02c800b1e7614bc77884eb005613c402c8ec71eba31041448079010b02247ab400b80b2002c15f910301da06540428e811cc647f46838f7d1cad021688180ed006e185c07593a106660654073800b00b214bc026901523da0d249578303010a0d1c13e924d07ce2d9c31f923f035e11bc27386c50d9213c4336886b04a609cc11190631e1a0b746d4400ba20603ac02c8e07006e0434199910301d6039c0ca861700b214bc1a480c3255e0f9c23a924d09622d9c2f4804d202a0adc18184e7247e0d1c36486f90d8a0bc431f84f10016061c1978361031e0b647408e631a0e467c72b42d984d6355c0dc87431f961fb48638a6285ab00d477842bf99ce32f400d8e6c839f0afc0e742a385462ef400a8d7a8547007c15141d983b22edc00a801f17150b36166802300423592166cdcd003e35a20e7c1cf1ca50b2623f919e8417392c00d8c9080b3082c0158059056a3bc407382c91ce60b2e00f8daa8593008c163c0211b0d082e15a805904160b160e58d7c858739cc00a8c30857f008c0108d78847708ec011801717d50a8660680151ca508ee72f80151831026e878809a8287050c5d08023174d050e00a80171a0504f609e8ba1003e2e7209ec0150026335a079cd891bb1026e89c8e4a80fb039c007405980b20824212809b011234fc03e8f2b047639a203ec6130a5e01f406d813d0286397c0798e66828708a4309852f00fa050c9d88ed48287184c06d93b101e63b7209ecf0f01e63ca2044c613019614bc044804c813704f4687813d0136013402c8d5d0a5e2d7430980cb19e22b1466f413d80b2026c0268613019604f46e991c31d1d04f607d87410f623d8c81f8e088137184c297807d00b2082421280db013604f474680f31ce504f607d8f3f01e63d8204dc613019614bc044cb690a5e0224081904b255e0afa044c1030a5e1bcc00287f109d6165404483db142219fc93340898fe214bc275859522ee459c201909916ee1ba431481c120aa1a6a040c2870ec101ee5278443089a026c89d40598112016403d852f069210948f680370c2e4abc08182bf0542158437482ed010248fc065910301ce209c17883e708ea343c6a48dff027a316c6b0800b065e03dc89f8d0b0e1a4604883407b8c2e14bc8f6834901020f9c23a807b1e2a0b0c734407b8c2e14bc21291ed006e4abc08182bf05420d242b086e90102032c88180e7104e0b940768195274201ec1998dfb14c636ac3a081b91f961f3c93989fc80f714bc21291ed0692440c07683e708ea04f40a180f7249a49c403d414382863a3215fc5cf0d1612c2044cd210c2602240408eb8811303cc30980cb0a5e378476880f71d3e022415f856922910b0e3a18fd90fda15a48a590c68113022469042c1887e441a15fced323ee388a02cc61900b10af612d87a50f7a42c2022c0e700890ae60b8849681e3181c07842b78c2641ea15ac61301010ace26a83c28563138c9e442af856e404a156c3a505710aae0cd8ab6854b0394507428f889e0f22141c63b275d04de26d813684fb17a443d412b8ba604aa13cc023157500362de800c849f115428841eb8e5e2e520c0c01d1b19047e00b914c81bf039c51a40b7802e45ca02cc0591d3e440c8f69189009b18240264089a54a3b4a042cb5b208d016602c853101d61d1c02c8ecd084a1b5a02cc059084a02140c082a501123a247048d5d23ee1d047b187bd04e229647b040898c2e00dc9d083330112374c68780370c2e0cac3a191f703721d049c588051d1e1ef413b80b7051e112c12780df04a6278480083ff01363a349008e728113185c01b93a1023e07ac0448cf083d7185c04040898c2e37ec0448e0b06563df41388e0c823f185c199811f0102185c6a480891ac2185c138804c823f0cac3a081b90e664e2c3e78fcb0eee09dc141827903d6455c8b582e524ea4af408f85170a8a0b541a4827d0c5e2a22152c059084a02140c08ecd1c9e0cac3a087bd049e094c52c938b04ee1d0c40286091da240040264085854a021476686090cde0132042cecd01da18240428e3d010a3b4c07685290a3a112c155414781da051a042c52f0006182407682af07be100c2038085055a079a157c475168e4522156c0ed0ae613a42d0837a8557051c0f3405980b203ac2988747084a1b5c753405980b239a2152c0ed2205051e2b9932080b3109402c8181028e34fc8fb8df0828f0a94756803723da14bc23a83e307ce050c79583ff1e29016607680590cde184c29791030fe203c4753405981da440c7538eab07fe045c75080591d5102de05b8146854b183c30b8eaa8357019c07685e70356) (q (ReplayFast.packedGroup 6 0xc1623c8a4e86071d0415e43018046005461442ff8c76403217ec01f02b90bee3a089ef0f4a09dc852929485f3185402042f78036007c63242378036007c63542358e8a29620bec01b003e317a099c02f052a18449188149094218f49ae817d243604ca0c3c01b04b22a0a02dc23500b5052e149802f029608dc9cd818680ab01543d285da8597008c16542f39e4e36d47b98cca85cf033451e40dd9c8a037471c414b8c16052a16bc4e301e1018611c806124dd0b1e337828e855f00a402e40bb81da17f202dc05b0176061a147c027050b001c73e427ba1be4b149cd870e84e735fc0098bee832306445fc424b8ad21cf2110c453205d068e07582e68243068c127828f04e604849f141cd81da046429987b5039a038c595413f81da04e62bd846a824315dc0f38561027d043e7418e8d149e322a042c0191b0d009e013810f1d1e39cc72e8e6901ce0b1c07580ed01ce00140048b4f16a6374c70d82f905ee361c9c58743052618543a0873304ee0a1413d87ed10761f3c3aa821d04422b1c11182af05ca342c05f92bd066e011c16b87db010a21f41f683f30dde189205ec0cd000a08e411b8a5c804f3a3c0138e5c810313fc3814027817a0204013810f024205a46878e691ce6008423c8dd31c9e0bf409c903f0ad22aaa090c0bd0102009c0878d0f1ce6374c17e81691fa200dc01481208103009c05e8115049615a468782870ffa200c0408ad71cd102f6013810f05e6046423c80bd02c10bce73980b717f106de08281ea817b05e455a40279d06009c179810f017a06dc17d8d0f1ba60bf670d8b431cd10bee010806f0af63f448da8d0f1ba604e601b8e691c9e361c09c8fe8836f005c08d8bf8817b02f417c857b1a1e445c532417587de417205ec2f305f6046c734806d17f2386c17b83ef27160cac017873722ca406c13b878908ea145c05e81b702ea13ba17dc2f305f604642bd806d191611ac276863b09e248b474642fb85e615ec5fc81d787de0546277809709d9009e179810f02a2005c010802717e20afc6c081110232065468381d70656398a0ebc2870902075a013c10f05ce0bec5bd8199004e2ad2173c06d005a003a0a8ce8305ce0bec17c402782a2009c299824b0d8615dc43c42f99cd2386c0448d0e814744ac05142e782360b9c74140978a2e025a173c2f305ce0be417dc57b04950be673482f79c9e3dac70d42e785ce2fe41f781c320350bd698b836485e7043c73942f187ce08e493742ef84ee4e2a0ebd1af03ae42f2087c10f1d1d0ba6017810a85cf185401982f50a664062087c053021e3a0a0bdc0191f9a05ec80d42b78a2e4f620d7c5cd0b8e4f620c8c0131b0d043e0c8863b201a043a0c8c1911d1905ee28b817a8323397473485091f6e09bc01e827d0a123edc12781af0666386c6c38c8b0656064412f8a2a85171164838828b078a4dfc7db84850ab64ea2087c10f1d1d057e12f801922a9043e7278e5d021e057c03a8e8c82bf0a040af82b71b0d043e72e828105ce14541e48fb7087a115c7448e8d021e322a173c2e11cba0a046c38e8d056f0adc1218c8a85c71bd484742e188ae3e3a16fc5151f6d0b6e640811917dd0b6631e80690e0e11ac8d88c7e82eb15a40ba42d598fe0b3e2808d82857312048b242b7a1da1ef422642b588ea423213ec57b01da400a139c509051e360a121c4591f1d067631d806d2752126421b4197a75210d20c7c01521fa2b3208fc11f057905be90f847f050e4b748224093887a1cdc3c48ff1037241e40b78427031e024c04f417184b2006c8484137859e3f5a08fc7ab149d043e351883c8063007491c400b8046007463c4007801600c4309852f07c644a458a90cf20622bdc00390cd02063bc4073863f0df2141438584e70daa4c4c17192ad026e19b203cc01d00f1034e03e8ab48197007412b40a1803a4d8a042d29b17f101e62208f9d25f501668a88bae809b0b7453d400b856a002a01bce73003a322a01ac63b0205002e005803502e201647934035806a002c02c81710c1e032c7034035801605c402c8e83001600dc104817100b200d43a087b114be021201bc00b02e2016401b8f3b18e603dc7ad4037801605c402c8ef1006e3b1a01ac1710057008c79d400b80563cc40158d3f005639a4015807900163ab478a804d1be214c4075803500ba32e477081970d563cac3798c24809b008c0268e3901da09ca026c2891f4e06748f48475184a0e3c795402b80f2002c0158e8f1a1e39cc7278289009a039c0758d871ba600848fc404d809a0b546e9404d809a09cc70d404d9eea3972015c079005602840758ed31e8a3834011804c81433b4c7a28023009a0b54706404d8e663dbc52f804d1ec500ae03c802b014203ac0768d2119fa4b6467840a1805601e400580eb01da039c00280d3004631cc08786130a5e0f9408184750c760284783410f9c46378404482b881a73ae46fd8dab0512007c8fc402b80f209f401540518af63fba015cd491a423bc401a802b19e22ecc1758227150e084c82782d30f621ea466f83af01a6047c5ae850d021e35741f3851d07ba0144121427d80f2002c13e8023056e09cc30980cb1b9202246f442b784e6008c15b42b9a3863a7a15bc7331ede40fc71180891d3d09f675c827d05aa37ea13ec0c31c7609ce2bd87f081873dd477640798016) (ReplayFast.packedGroup 6 0x8c00d8cba81fb39bc00e8c8481a73c847928f231e1a442c60e40d1801246ac22c81ed0871031e011801f1b4d028e0118015184d016e39b8ff1254a11fc2b480a280ab18540e24047800e3812022c047008a3b82023c61500b603ac07680e700120114149802f00aa031c14a90a301ee2b1c11180bf1cd203448ae82a30e821ccc15e87551bde36840238c2081a3057c65a40c780aa185402d9203008a009c06384250c7e03440d68cb90e8620140178f151e6202dc8af82671f5e3092068c0ed004e039c068937f077e0a8c07e40d1996e0bf463040c7804e015430a805b2406011406380d1008a1854960920281a306b430a802f22863c52063c0ed01ce031c068828b031a18fa068ccb10c7632d2063c64104b618fc1458c6126a2007c8aa40558c2a016c0048045005e01cc02a80d3018e03dc0998e68818f01cc30a9203004e031c0c892c080ab01cc02d80ed01ce01140688425032a03fc85180f7044639a40b5805481ff009c00d80fd82ba3cc2068c04501fa185402d9203008a00bc96080c7804e006c30a82fa80b7011402d80d101fe0114063801b2146088c30a80db03e63b72068c05b008a034407fc02f02cd0346068805b018e006c02280fe82cf041464e40ff82d23b7a063c0451ca1016e022802f01a203fc0b3805b2146088c08281df041a32b406380f71969083630a81c51e29016e0b380ff01a20114017805b020a077c10e861502f23c4c0e2c20d14ea13c440293c280b701140e280730232016c0b48f130466308a0e2c1df038a08760b48cb6838b077c0b482571e25064618a84791e61059e07f80d1008a00bc0138e5f020a31f40b3801d2781059e1388e6681ff011430a802f02ce03fc85180db044600f4734805502bf09441814055996a01546d0413386063cba07fc04501a205cc79840fd82663c9a068c04520e23c9a035ca8327161d0412d82770f4a36c4948821c80b7008c00f801503a101265da8a6117b10116035804501ce03b40758049052a48c4851813301ee0b94111805b238a366a02dc1950c2a0a4c017832b0116016c6358db922ba0c4c181405b803e0b743a087cf05a1012602280ed00b6065402480eb01ce01ac0688f091b363bf46f481cf1dda1d0c402915f01fa110465540d1808a016c02480e700d63c246cd82fd1df9016e024804501ce185402d81cf240618ec07680eb00d600bc6cd8e2f1dda37a406880fd85ba185401787411f161f3c111821f05ca0bb416882e715ce01f612385ae80b7185402292030c760124073806b051605f46cd8f07038a32aa024c04500d6012402d80ed032a185407580e7001200bc03e80fd05961854149802f0e824e2c3d28277043a457411180ff151e36ec5e580b71b5503f6195808b01a631ac9c582dd062101f6076819506561854901863f01d6039c0048007005e383470382cd1ad637ec23c82dd016e09a45ed8fb500ee31b405e80cd04a628fc231841880b703b40ca832b0c2a480c31f80e70116063411b8cd502ba332a024c61500d60114901863b00fa03ac07680e7001200bc07e815f05961854901863b00fa03ac07680e700120a4c003802f012a01243ec9357019a02f402d880108624e9c9eb404980e601247a18db918960b741f782472221012612d8a8324ee38ec0248be481fb382c1668d6b14fe372203ec0ed01ce0a2c11b8ad300fa2a1463b4045808a046407e90a3044601ac0c88cab00361d043d2929501ee3c1a0c8c0fd008a0464035802f0bfa0c6c174404580d603f4099802f03223bf402281050639011660b80150266428c111802f008a47646cd419180d603f40178191036e041417440ff98823cec6da83ef01fd0ba65698615060603dc66941d995a6332a0c8c06b01fa04cc30a802f02ce036c02281d9060601f2091c1a305d103f603580fd023217f418d819105e6048c18ec31b1dda095c655431b8046006c66142f380d6332c5698efc85d30ba40584191823603f20afc0d301a31d043d287bd02be3bb46558d9b1e0e0b74068415f80fa43845308daa828b0fb470440fd81fa01ac0a2815f08f23c220afc0fd02be00bc0db816082bf01ac07e81451e1211e407e842502ce00bc02281d902c105160178145036e058423c8c4d04663d120a2c425005e059c02281d90247058423c8ad319a903f607e90711df903fe9d18a8e81fb41c40358c4101fa08cc79d40fd805e059c02282f280930fbc12d82dd14c21e843d287a31ef61d543ba8787105e36743268145148e03fc91480fd07aa012425c85b509e613d41c8906880fb36e47b98cd280d70a4c0178027052a428c09992b1044601ac00480e701da03dc0ca8ac723fa02fc72e8e8d1b0e01f48ae815f191501f66e981910e66361c5fc8755008d01ae013831b00d604642fe80f7006e3a349e08e7280d7009c017806b036e39cc03e810f84e23a3203ed3c1063501ae01392b12146088c91882e502661854017816701b6374c02281d9021e361a022c04500d601f2087c743100a1ccc3aa873b1fba2fe40879227079a048a18dc02702663a0a18ccae307a50c5665c82691e290c4e00a8bca862341d47c542c7858e39ea186c01b003e319a185c40f27a104ce09990708613006c00a8b9684d329d42208cf884cf1854129826704d2342c84e420d804629d4106411f8036047a183c6152285))))) (q (q (q (ReplayFast.packedGroup 6 0x2c469f805b0086029401940438066034c04c805b016204e40998f270c76010c41f87e708ea058a099c0ed02663c3209cc03301da3074099c06f0c7604e2069c05b0066029404c80b100b600cc1e580d301da01ec60e8f0d1e460fbc76c825b14523c840b884f109fe099483140d3813202c402d8033079603b40b581431e1a3c741f7813320b620e4278817101a5050e076857b09de145c0a183d707aa12041f78f1282871fbc3f987e51ef2010c0a1416b81da30746108c230af612042778c0b0a2e096c0fb83d68287063476a409980b602640a180328133016c058803301da1c04284842f007a09f428b8c1d013a026479040b1816200cc02d816b17663524076823282d705ac058803300b603b438085090a2e2ecc04e81731ac6357407b817082d700cc058805b1aae03b413e857b09da13bc2788517176605d46a440b18066016c05280b0828703b48c940b18066016c05880bb02d603b40a141cb94c236ca0b5c0ed0af601ec7f784ef0a2e01bc3a1874114ca1fb43d28f4500862f24530816a816300cc058805a82e31bd4366939b26a904ce1f787f50f0e08c41e840b1826603b40588481028601ec78441439e7608cc62040b181da42bc8b28517216602c2099c27d1df903866ae81171ac1030610b8df4814b11ec0768160808715ec0769133014900ce0198043047600f4151404985aa11aa021c0331a7e04cc019805b00861d0c3a087f70f4a0124612814301823cbc1388f30818343647958f1501c23c9a024c3cb0a1210bc01e8c25043201dc04c8f2b084201242f58b388087016c09980330e861fdc0e58c250c2a00d402180c1028605c4796863d13d9072e0c7807b1e61010e02181251e61070e23d83ef058101261f88049252632c2060c3331e2244bc65a826f27de0fbc0608aad141227aa0b8c0690fee0f2c0b8917d08ea0c620b8cf111e5a3ca431e8a1482873df40b88a628087096c88087bf02861edc02191da828712041438765220104f60ae8d3c826700cc770404987e204ca019c0330386012409e803d0285070e019801517c901260198015003e016c02481c3039608bc18041c38a1200f47c783c7178610f48d44049802a007c00d802300920cac0e181eb0396039c5ae8517217a0b6461741c3807a090c5c54049802a007c00d802305422eec16f8b90806700cc67e803300b6012469887371ef229645d98d571ac209c40e180b71ac5070e39b8f7914b235841388d6300a63522024c033009234c206ec63d015d012639b8f7914b20bfc6b0403380b6037417c87430e821e943de87cf0386022452c821b03be11ec7ec85d90ad23fbc51b803304e23132019ca8304a60cac0458bc717360b74049816f006601220efc7410f7a29640ef80891eb9086e3a087bd14b202240f9847b0bb210f47c78f4304e23d120f9c7bd14b23d740efc2711eb5070e3a187ed03863bf460b83ef03be43741388f0683873bf40808eec81bb016c0f980dd0385083671d803d1ae903763a180010fee0ebc06e8be502e2391c31e827113da391486c8e4281bb00041d78e3b007a0b8406e41f380b61d040e18089041a086c0f987bd14b20bfc7b2421b8e82022403d87bd14b2086c17f8f4084370b847b2420d811208320b5cc490c7605aa106c07b1899070e02d8c170386077c0f9c6110c7a480c11941df8e861fdc0b88f088387016c776803d04860b840c7807b1b3232a416e937b1f0d063e02582b8826708b409941718902291a0b7c2ef257a086c7c5416b985e09d44f68c44816331041f78f3a8147070c532405b850a001c02d8f1e80f718440c8405b800e353c00380a300b63d2403d8daf016220dc0b840b1800e028c77a819501623d4c0b5802302dd05ae073816f04e205ac7a8407b800e028c02d8ef51e92007c16e818f106e331c12c82070f4a1e8c3af87ab1ef201ec880820d1ea1063e16e801f000e028c77a8f4927b6065453d8f51041a02c616480b11c0905c6663801b01ce095c0b7c03d1e69036600f80151781016e00380a300b6039c7a48ef5187200543a087bd01b205bc7a9818f04b607ca0b7c0150e663efc3a188050e821ef40b8816f00ce331a06ccef527b6065410e8a591ea1016e77a8f49187236bc0ef801505ba3dcc3a18d271f0e3e2c66387ed1e9e094c111821d06424f6c12480ed00ce016c7a980d90c7211a479a421d9efa08361388f5283db143406f41818a3e46b2051c18100d2001c12180a3106e0d1417f8e3f03da36546d38a811b5907b616e801f1dea38fc53e8615006a3d42051c1810486001c05181ed1b5e01440738fef00ba4f542b4803320f238120f6c00705ba03bc0ef863b13da30e46938f4e83bf3d4477a8c391b5e096c00a8a78838b15ec076929f0a064f4c24240519c7e01446d741818302001c66381c5010608e442f92231e6a09dc1bf8ef513da18f431d829f1ea20aec5019042838b001c66381810c1630e487e87bd1dea09648808f53032318f40814181800e06b40c88cc7003609640e281ed1e6a077c004806f1c7e09c47a8844714fa296416982dd0f6e06046d741f384e23d420f6d13503bf0d147b98dae838b096400d90911ea506467a78309198e064461c41ad800e3bd20c8c25914dd041e0198106831b3c4c8ef8f1082d708d48ad4167805201820afc32b007d04ce0608a9081ff) (ReplayFast.packedGroup 6 0x72631e84a103910796075819883bf051c2bd81df274e4ea484641df8af603b49d382f483ab03dc6d141d381ee3d120e5c0ad0a560c2a070c0e11ac507160218e0c82d717f47c7850926fe03b4230816b078d06ee9e081171a7506d63a18073021a03b463880850271056e23d87f7100a056c43f416381d6058a0cfc0f71e4905d6227859d02e9064600c9152831f05d484d40cf9f6e13f40e2824f08b24ea424293dd019e4faa0c6cad7237d061e67e811119e105fe0328a5a82fb14ac273417981ee3c220bbc013184d05d61e483c708222ca20b9cf6301ee3d820b7c1250a1217f47c783c701da13540b784710b2e17bc9ec90e9084105be7c78509078e13542fe80ed022e05bc0b5c16b084105be232851082d717a42aa857d27b1059e0038f1e82c714cc0ae41378e821ec414081370429057607884ee825b04b4054415780d2114c4eb413180de15ec0ab8a0b026102a608981ef0a6602a40bf86c2815307bc3da8533015245c2024c70701ce01220a2c00701ee3d4a0a1c57b029104fe0a28e04827b069403392f31fd1029600b80a5200d04ce3c387ab026504e61468d38826700742208bd725f5049e3968fbd231d048614d8ac6823f183411583f10cfa439a015c30d005503f60dd80fc806f0c6c01b400b8016082a087c17d03a9040617b81d281a306d40684045808a000a012c025052d036e102870880bf017c68740d59ce2005c5fa405f80be0a12041c2e101a9017e01380830c7a017c05880d58a120482041c08300bd034e284827a817f4c5c1bd405f80be3972058c0f7004d02967e2808480bf001c02f809f804e0b1a02fc0071cfa000c306805f03223a0a02fc0f71c9e017c739809f1d19017e7398e8d00be3a2204fcb85087e0f9c8048ff88127001c6e7405b84a6024a021ce0b022e3822008c5c703c9000e0088d0f013e016c0088043000639cc0108e83045e361a04fc0110006010c02d80270e863a0c4028e7301aa043a014c06f027d000e02d8011004e18f40218611013e480c05280030052049c0f582c50aee1c1c6c185010e5502960528e73006e008403483451b0d02960f582c50147039c02e409f80b6004402180270e8618f430892031ce602144f68e8881331d0c042c7ed0fee4142021c04300b60044041c0711d05010e02d801100f6009a019c085191500ae64180191b0100460158011004635240158011003e00f466f402b8022016c0198043005608bc165404380b6010c038c47b00d714247c78177078d010e0198011003e00f46da40338022007c011803300860c6c15780e71b55010e121803d046d00460088d3f0022010c019802900b601ac6a4807101da20dc6988d5700aa316a038c61500520be46988d5706061d046b087cf01ee05bc6b182dd02f2337a035c0110066185469880351ac2096c5698c5b106e2a0c67e40618c16059a008c06104e201ac02d8043006600a4038847b1fb2499494987430e6615a42d6851707ce20147df84ef09ce02e407680e701d64afc2c1819501060fb427f8011017e027c0dc8e088107130428b84ef01d6039c273854107ce00a427f8011017e027c0f481b9166220a2038c05b1e763d74240807105e24592038c7430fee1cb47ab406b85fe0186030805b008600cc0358f2f0e8620143a087bd005201c406a8ed904b6450c880900480d701ac7888edd0e821e9404c8f2d0c2218f404186111dba32d42ed822322f609dc4f740998e821ef43a187f7090244043969165225e3ca41f392bf055d01ae014807100d6184431e9203055e1d0c8a187ed193a2a7c4f68eda80d701c43a187f700520c1c0358edf0e5a3b6a038ced504b61d043d287bd040606348c382230c2246e2030c03300b601c404c806107963d6c9db929302c20f9c1f692bf1ec1018604c80710066016c3a187f700f618540148f6500c21cb47b0409980e200cc02d809900521d0c40280d5060e3bf204cc0710066016c3a087430fee185403d802914ee3c24030872d1e05020e90182ae80e3010c7a1805b0066010c05887410f7a028c30880a50e821ef43d280290106034c111809922f60d1413b8071049a0594772819f193d028e3a087bd0146029641b819514b23bb2051c743100a1d043d280d3014611ec7ec80a50ad23fbc63140d385ba29845618c9e81473ce40518da88163010c01980b10c2218f490182af0e821e943de8083044645ec13b824d1dd902c601480b11b56039c02e8cc304c22b3c77640b185ba2b0c66188371e8a38ec0448eec8133364c6d4809918c5029623d8a4e8107080c94a825b193d01ae30580608087016c0358043010609c469e82ff02ba34da041c03300d6010c04180a50c2234ec0148741057a348a052cd37027a016a041c06b008600cc0418d3904862f3403d8d3d1a7628847c7404380d6016c02181011e4d010e02d80430065026623d811e80d700cc014809900d6184406d86111ac20c0c698406b813201ac02d815d1ac501ae04c80a5017601aa052c2e11aad01ae0198099005202940ca8d290c2a00f403540a58486316c67e81871a61026602d8101013201ec058866f0e8207cc77e409980b6026417080a4816302ec17c40a5831e3d7204cc05b0066010c3a087a5007a063c7ac81cb1df5010e284824f078e015c1f38577056e406a019c04300460b0c05d80328087)) (q (ReplayFast.packedGroup 6 0xfc43fb883b07a607747588675023e3832083cdb71ad60fc4175919721ae2a1a072c03b000e05bc14740bf81ca02fc5fc8ac517b503967e287a721860bac6b591451ba500ce01e80330e85029e1e384111f1e10f489a842f007a3edc59c8ec701c6029c4028429085602e423a85691a42139c2e690a881c7001c76040a79b221d0c00f8e4e811b0f240ba857702f9013e09c8ea2802314348dd82a5062e04340d2806701ca004480f91bd014e13640c2847309d500460d28011009e038c06f404f80220694027810701bd013e00880e5054a04340038039025e13aa008c0e523760d5409e8579054a04340d280670232044c0278159011a0e8487583310021029e09481a500ce407c0d780a713fe3ff41cf8e64835f0394033901f009e003a0c5ca9d04b615d20c1d0911a4100460c58011030506a60d4805f003e008c09841a98006348402f80071a62069e12d8a830031067e3da81ef02220ac48b8419d86563a7a0c7d2b1000500ae015803d057d05fe0038cc682db0914613408181d602020abcf0107da3baa0a6c03d1cba366c284822525ca305c89b8f028243007c090413199be00f46a441218046005405fcc31007a2f2a05dcd6b007a37ea051c0230241018e575822905a643ba025c0070096018c7608e9f1da2276412d90f103de028c5418e23039a15ec6908eb903863b1a051c25b0146038c0e68bb914fe388a051cc0721222e8a031c04b00c63b040518e9d0486055a051c2430146005405d8e23150605b412d80be8147301c0298c0080c73b0474f806300e3096c768406380c643c40388a831c4603b40518ec702d204c2051c0ed0af6075c75c407194f22ee2031c0e700c6096c75a82331809018e8788a831c4606940f6404b80c6028c0668d21029a090c02580711d89012e025815780a63a5a025c04b017f014c761404b84b6012c3df40a3807a018e0668063017e348454a814d01d60794051414d9d7e3a5475e8d8b095e29847d99186817f018c54a80cd017e336468e8a711a2102fe0318a95019a053454a815701da02fc051c13109021d040b087bd0145055e74f81571c4205b4541415781120a1c3a081c71c3d04c67678ec527823ada05fc0690af606ac07693a7017e4c5c09881e703520e7c1368156829b3afc74a90a71d79018e06680631a423b1c1178ec081473b0c7628e971a32461a047c0e70a1a05c2031c06301ae039c6c182cf0a0e05fc0f34063814600140348063029a114c167818e80c7028c002808f08a6063c0ac80630ab6360a0c7c453000a0d940bfcc7f262d05b6767825b1d39023e03480cd011e094c7698eb91a423a7c0119090829b448404740cd819a019409a81a7023203ac0a68a4522b90536156829b0736290a0a3cd8309fe1caa09cc0070031048602f8017003a0b6a00ccf1f0003048400c8e69031e051c0a680230e8204e43de80e7000230940b6825304b6055c0ce8d3e82db04940bf4139803239a40c78121028e053403980230e821d0c11987bd010a30940b6825304b6055c09c819d9faa4fbc8be85e101ee490209ccd3b00ea04e20b6c2d902fd053601180ed0af613b427784f10a2e4474857843d0569051e0a381950242006473480231e4e05b469f4147831e05340768067028e048400c8e6900461d0c0ce825304b6067c4ed80f71a6a42bc28b84ef09d615e4322419f9e46056c69d419d8e821ef40768a691f5a34dc0da81bb1a7905360768019033e39a2090c18f003239a41048065029a077c0d7800501d6039c0008c25019a07240ce825314260e6c1d28120833b008c0ef81af01d6039c0008c25039205fe3a087bd1c9105360a68b5d1fde067407380e30b820464884857c829b078403280230e821e943de81af01d6000461280cd029a094c865817f142610f41ab868125a244720a6c0650406088c012400180461d043d88001044e471c0a6931b04b607546d041e9844e0fbc86090630f4213c47bd825c83c303b40d7c119033f08cc612418f9cd2006465c818f13de06fc1408f2b01ba3cc20c7c18f01ce32e40658f26831f36940cf81951972063c793419f9b4a03b40d78233033d06be0768cb9035e43b43d241af84b2008c2ed8ac1040e088c16980cb1e4249bc05592892496105429584a4833f03b460e80cb172505b623d816c833b069409a80e303d906060c0815c831f09642208190823b008c97086832195042e13c81191f55006678a8f1f031e006408582e104fe017c10489ef010609f4121863d066626dc897826f053a2aa2085c18f007a006402f810b0a1201c46cf801f033e1ed42408ded253242bc08e81e0821700f40388d9f02163c8a0c7c0191a7d012603480488217007c53640418c1a0102069c60705c502b607380cf01d603b40028009029212845a684e50aee113c0c7405980da06742b882828033006402b8f14809318f40244057849e020c7c78431089e4f649d382a680333c5400c8509085e1ed402c81350bfa3e3c03b8057015a2ce429593d9119e28e2056ccb71962014c6574059885e14247c783c70216135403b842121d202b202bc09f24ae27ba00cc0f71e2a006403285fd0a1210bc7c780d301da0f1c233816b00ee015c06681af1ab5006607b860d1e2a00f42fe85091f1e03b402090850b461b541698cb9170e35ec7318e6700320162019c2370065) (q (ReplayFast.packedGroup 6 0x40b8410580020412083c001036d03ee00081d081df00040b440ed800207d2075c0010379039e000814e81cb00049e040dd8002058206cc001034102ae00080aa81af000423540d18002456a067c00126a9033600084008197000408d40c780020462061c00109d502fe00084ec817b0004277400f8002003a02bc0010195012672780218002004c75c80071d82008476380230092326c02b820f1a4101260098eb900423b1c01180398e86000422088050fda4bec8ac90be8043004c75c8021193602f4071402181c6090c75c8001017e30240cc8de10002008469081191812090c05f8eb88043000408a83cb012a00e4010803180020b62010c0210fee090c75c8a1d1c9d008600081191a423b4c0348a490a2e13bc2bd84eb00423ae401e8459210e035c9ee4021800204646908ed31492145c277857b1c461cb472780211d9a00c46c840218002393c01180bf1812046c69080211936004471181991bc201247698f931d3d02fe0218e4e817b008472740578002046402b8c08816f04dc09c40ad81f604e2053c0d904e5024e8fd8138811b474409c4089818e07c203ecfdf027101de11f813880bb3dd409c4057800202dc7698e9f002e0fbc3a087430f7a1fb486e8ed1149611d42d7843d04aa02147664043800208ca018cead003e3a7c0448030807300e402e403181ba3b4a010c07300461d040028ecd00ea3b440c5844700ad001600080230131000600281070002008472e4001804201f4021800500ee007c00082dd158a0bac543904f044602347818c171dfa49bc3a183e71f0e1fb4949803104a634c408e8caa811b001403e804305d601dc16e904f04462a1c5628001003e024c0108f03182e049403a926f1e123c1c1f38a9703522e0c0468caa80ef008403b409381da0084717407d835a00860738007004236bc01080ed000e001403e804305d6007c16e82991c7d01f614280218042039c6c3800500860bac03e8093014e4af43e487cb1ede3de410981fd14ad029e175820103fe295c7b882128127010c048c2eb15060a640fd918280fb49dc010c00500860bac0768021209e007c16e8ac5044e4ecc7b9807d053206545f28cfd18ee023600282090c0e00d409280cc80fb001402180ed000e390c7ba81a702e50086003809f00260084744812501ee3a347398a531d050086003809f0026049407b807d004239ca03ec7430fda210c7468e731f023a0a035c013181900160358005008a0a1203bc0e71b3501ae0028e4e80b7004c749402580263a82004c0131da900160038009008a3bd407680e70012011430a8103004a016c0ca8003000e010c08a80051b5e007c00982dd14fa057c7a8817f04ce01dc0358c39017a432c9eb8a3e80d7000c02280430ee6349c278814b1e9d016e003863b1dea36bc5398f50804b01140b340099d5a03b47118e9f0656022c0718c9b01ce03b400480251d8e016c69080cf152a2a0c12981250096117c58086810121016e0128ec70656039c0218a9300b62a0c83c825b0ad217840928ece80b72a5400f80d10c7a363a012c0e7004a3484035832b00862a0c02d8cfa804b009403e807180e22a0a03ec0e700d7004c54a402581ce03b40128a95003e00549bf83bf1771009607380131b223ae416e80e71b221d043de80ed008604540048f8b0446009403e8c088003000400980071e6a01ac0228eb880d703b4021806b1c76030c0e9406b85ba007c7a189f91dd9000600380131e16011475080011da9010e07580470026010c16680ef00d6008c6a5406b8026010c16680ef1f51010e0568045012601ac0218de880d701ac0768040808702b41e5808d1ba603ec0d38042812702346ea8093014e359c16e8a7d01ee3772056c0451bc2023403587410f7a37a470680ed20da0652046c08d008a020a049cdcb008a024a041c0831bad01ae009806b01da3722053c0ed1b7d01ae0358046811b001c6f5406b80d601146f0406b80d6020e09c8de280d737ec0928dd31c1a008c7b58de880af1e94420820303c6193a00cc0191ca100be017800280a73b8c7778b59194100ce09c8ed8802717f402b80130a1200f400380ed008a06546d78e7d1e3e007c16e806b1de9004e019803d1b22020c604801300a63b1c170827d04863b447118c9b1d3e097c5418eac80a710940198083000e3b0428485fd1f1e0f1c07684d500a63b4c0b78077039605aa041c033007a36440038ec10a1217f41e38ead01da0f9c71180a7193606740bd4033800e00cc78f8007006600f46d78509010605547a74083800e39f456287b51c0901ae0038a7d02be3d444fd817e806700cc0aa806a806700cc05680bf0a1200f40468c41226e0392019c5090486020c01987f7224610c47c740e59eae36d45628f26811b14243da80bf17b60234703406b8a121ed405683b500d637c470492e5017501ae0358107015a02fc01e847908f603946238db702e6357400f82dd026a3c0c53e8e4281cb02b401e8ac514be36ec3d685fd01ee3de493b8db914b20532056c0bf0a1200f41478bf900be361c2fe81351f1e0f1c73480eb015a386c21e83e71ba63a0c175873508ea39748fe8f7f02f609dc7d28c8a817f1424003803b017e03947db815502d502fe0aa80bf020f04e477040bf844e00ec284803d076a1ed408382dd209e0b941758e09017e) (ReplayFast.packedGroup 6 0x17c0a4802680b30124021802b010201c403e863b08be46cc13182eb00b2008c7768a6315663522040c043009200ac038863b00d2035a03ec05f276a009a038c013006e0164035c125004d016602c87410f62460c31d82eb2322089c081907300d6024456980e680d702bc78140598e821ec48fc903f04fe05e2023c57700b1010e023804301c5011e021800700e2011c03380d5018e089461c4067800e028c00f80d9007a36ba023c0710086001c02f80c7008e028c03380a6808f010c023806b005501c601580470086015c035c093000e00447a94057800e028c080803d01fe019a023c1ad0087012402380431cba004c02b8eed0046305c04680c71a61015e023806b1df9011e02180490056004c0088027008e015c06381210126313202bc011005601c40098023003e01f402b820c80e301dc0498d62808f009c18d8ad3199603bc66a4043808e00440388013004e005402180ef1d6d01c61128026808f3b1c01582eb002601c401382270426413c3d88f3b032636d2015c0811c0e004c6fd8125008e00ac013804317b500ae0568007010200ac70181251bf900ae00980ad1c1a01140158081024a3b1a015cde90056017c6788dfb016f008c03b402b8102001c01580110c7a2d346fd843d015e04fc88840ad9bd2011c33780ad004e008c00f80ba8057031c065802a815b011405b8048813b0a1c3a184810e663df4425818d0cf502066f48047084a020404e80c1008e008c0568d5101de071204ec081008e01146c48047084a03bc0088dde8103011c21280bb01020274060c011004d0276023801f25ca354400980ef01810206023804500263762033c007007a39aa029c10900bd013e0408013000e14cc37a91ad011e1b9c187823d074a04ec06786ce80433eac0bb8da68023013c038805300ce004c01080110cde001c07281451ea1019e009802101b1004600380a3011239ac00880fe8043004c03380210137008c00f8057806e00446d5402180ce0114009802100ae03dc0098d511e85015e09c8ea080431d0c337805701ca021407b802100ee010c62580e1018e334a033c01301da026c033874301ca021474681171d11026e09a805e80cf0b1400881ea80a7004c7768071013639740298013039e01ac04e804900ce0bac6f440679b360b745438067182d0276072829080d7004c77680571955014e72e8071009e004c7f780110ad20aac03580531daa2d4464e406b8022001c09a87371fb21ffc215806b0882349423d8ee280d7001c650847b18a5014e7f78569009e0044038805300d62d445c8405396ba145c02780110a1a026c0388013000e037408b8053013a036a06ec04f16ba145c008809b00e2023c00982ab000e014c52080db844a3a6204dc007008a3bd2038cefd009e01c476381391c0e026c00881d91d05026e09c82eb00263a0c1358db500ee2b4c16e8d5719962a1c0638c4080e3001c0228f48809f004c0ca807100be000c027809b01b604e46908ec701ba008c75040db800e017c00980db00fa03dc094407d8046007c098802304fe01f46fd40db8656000c0098d211d8e11ec06e8a9501e63fbc0dc824a8137013c038805f00263bb401187431dfa046c698404f800e3bd400380710006065402780f701350346003804f1dad026e0038ef50006004c003809b01a206c475740d18006017c00380a301a20bac0d38e0081370cac001805f0026001c04d80a301aa03460688ec681ab001c043409b9d5e2acc6a040718026001c03882712146011411193db050a3cd402280070146001c77a800722c23d42038c195013601c407b800701aa39d405180e51cf103560ca809b00e203dc009813d021600745ae8fef011e145c295856901aa037c06380fd190623a406d40df81be15f206ac0d5018e076a09ec0f71d1a0394741407181ee008c0388efd01ca3c1a038c02301ee052c763813d004603dc03840d18046001c7518ebd046a03420a5c023000e04a60d380911c15026e009809b1ce503b60098e728137004c0ca8eed01da026c7508a8304b603dc75a40ed8026001c09c832b011603b40d3809101ee37da048c091027103b60098015003e03ec5ae8fef0a5615f406f80c7198500e601c8ca681b3001c79a409985ae043204bd26f0422044a046c07701ba3bf2043c14b1a9d019e043801f000e052c04b808700ce007c04c8e0702223bf404681948133021c0f2801f00ee37a204bc087012e007c03b8ee0812f007c03b8ac505d642dc28b80ab1e05021e03380c7003e355c06c81e51a9e33c469f8ac505d63574827822300ea49bc055810d07ce025a033c0c7084a019c69f8099025206540c3811103560bac827822324de40ac20b808680cf109400f8099032a019c07680dd029701dc77a409995e21fdc0a5801f011a001c77a887f01323fea0a5c0c7003e001c6a78d3f03524b9407780e08253031c0c38ac51ab9035e11080d70aee04a20a3c227148e163c3f784f1075e295492540df8a0e446c2cd80de81bb11ec06e409b8136031c005413d81ca3aa209bc44108f2466491a851709e2030a04cc5170ad202f2000c001013104ce00081d6825f000409941298002051a085c0010215028e00080a2823f00040f4411d8002060208dc00102b504660008150814b0004052411380020572042c001010901560008054821b)))) (q (q (ReplayFast.packedGroup 6 0x323c0298e90809700140158139002a039476e404380160ed40028003005604e401080270046005401d82e50106043408982d70a2e04cc85b8c0b018e348a01dc0450005008600280030056003e00a8edd1daa007464e4003800a003c3058015000e011c0068f1b00263c2c04786f500c200840728f1702260434001852b0a3e141401d84e300da065a01dcb3b2591003e068800d0017058c002c013000a059c005800d000a005400381ad1e6a3d44299806516ba4f6c6d7810b009a027a005c005001a001c02385331dea353c7608b5d011201da002c00b0006004c002800f1e29002e01380430076001402780131d42005400681150096003c690800b0139013e01d8005002a04e400780131e863cfc0d98d48808700140098f448077009c01d8005008a016c009805d1da900ee00280131dcd0016003804f000a010c02c8f01008a3a64013802301ca3bdc031829d1a560a2401d8c1303ca019a01dc3b50076089c1f7841d04822a8a031c059000a003c76d4059809e009c0118d51000a04e40228ea680a7031c0c14043808600146678ca5076a32cc006800f022a315407e809c800b0014013404f80860ed400a80270046011402780531d52012c64b4053802a014c02e8edc80a708a400a8139001e4ec46b0404f802a3bfc7948ec9001e01dc6ac4043808a007402180151d52010c00e801502723b72021c00d003a015400a80410f6a07bc27885690af602847ad4041802a391200ec04109e203140218041003a138c027812505ad013e00a860701e202ac008818f009d007602180410a1a007422384f107821f9c7bd805900e6014c6cb8ed91cae0b740a04053824a00ac76f8125017a145c28284ff002a292469893a900da10d406682b30dea4b22021c05900aa010c1f6805300c602f42998067801a3b6a029c05900aa010c1f68e29003a111c02084f107821fa43ff83b5084a02e41828d2b00ce055a021c01d088e010427883c10fd21ffc3f38f7b00864bec2b4805280cf04240084053a34602f2021c05900aa007408c80431c5d010600e844700820ef43f38f7b2346030a020c0410dfe0fb41f38059088e02fc06185c100d619441308067084a39642cc801500de18fc2be80530021019e223806b017e0154033406f82061814013406b817e15a402a801510821eac97d810d00c501061f6805900aa010442087ab017e15a497d92c500c5019e325806280830fb402c8055008202fc06185170ad24b147cd8062808301641f68055017e01042bd80671e021ed4008406787ce111c32540419c5a049402040639dee15ec7144059888e015400e825f245a016403f875f108236142c587bd089a2e241b3833f09e21c1443787d3065a1ed40064059803a016450f8d8480b32a9c25f887710a61d2c22385af003a0fa41f6805922a244ea02ccfc704be113415480c90e82440442092610c9d01560228029003a0054024813910e62a0a014ce5d0052111c00e8261032203ac6cd40299e0e005600a80071dea005400980071e6a001c0318015014639f400a805501a200343da84f103de15a400380590142038c7a78f49045218ec01493db1681016600a8055000e3b04003801500aa034400680771a9e00b402c4063802a0154068800d022e058a02ac055002a059a02ac00d008f048c00140158162005402a8139008e3b6c07b8edf00c60f9c0338d23022649bc28b82230169019e00a80550272004c76a806307de302c0238edb01ee3b7c0638c9d026e01d476c4063802a015409c80471db603dc76f80131daa008c08c811300ea15a428b803300f23e6423c8c9d1a46051c0638c16808f005402a813901ee3b7c0098ed5004608a41f680f5024e3b64691863b00da09d45c087a7023220e402384ff00c5015607b80150026015402e81bf0452003c00680051a92330c01f81890222298a02ec229001e34c477681271e1101560158f030056003c79f80b71ab900560228048801f0034016802b001e0154013801300ca01740118015003e006c08381a3015203ea02ec01300ba3dac000ceed00023c0a032c1090019017604a8e2f050227bc71d8e43014a039a02ac00d02460122007c00d0f6a0154006812303de15a43da84f1005a003c0d180651d8e326400980a11d6d015601384f10056015416e8f6300261b847a240558a1a36ea028c00d044a02cc60b40438af63bf201fc12100ed00ae0b1800d801a0114015403580620042017c07b002100ae142800d000e00bc0d6801300560b7401a832b00ba3cd402a80511e9100d60d6808b00b900ae0068615005600d400981ad005e000c0038f351e920154021402b801a000c0178013005606b4003805d007e054c79a93db1ea21e9409784470f0e3d241e0857b09e202fa02ec00d005e000c02cc00700870414663402b800e041407f400d800e003477a802b008601240068285000e019c0488e3f010e01440ef8f73198d0036009802b00860124006806b00b2049403780231c763bb402e8f4480df460c111809680b3010c024802b00b201ac00682eb00de3bb479f8a63278e3d0a037c043009200ac02c806b001a001c0118743010a390c0948f02801b004c2bd807100de05941758225017e02f4278851701361d0c8fc9183215e439480d925d0fda08a423a84bb0a9e003421a8797087a1fe485f83f880e3) (ReplayFast.packedGroup 4 0x358400a80131e0e0014004801500ee008c7a1400980be000600b80090002002c0038e5518f600740098e528033066c01e810e8003001400c80130036002400b819b00a2000200dc0170012003a00cc0071dea005e00480070032331c00980190016005c12d8005027200340048095000e330c01b811f034e042407340198016005c002801b1aa204e200bc0091916004c0058285003a39ca005c0151d1a004c00480150016329c00d8ee9005238ac00b80391df1005e0a180028017002c004801519a5002e00980050272003400a80071e863d4402a810900810016002804880130414016803500050016023802f0007000c0138003000a00ac0058009002e217c75580151d52006412d80131d4200740118053191d005e00b800b000a000c015804517f5005e00b800b0049005e00183ef002e04640028015013100660058005000600ac0228e9080170014001802b0272004c76a800700320054011800b18160264099400b800a000c01581390026008476a80070032008c025803300d23b7c1048009018e0794691808325c6120454b8e2501a607e42bd812b20750026002802b001600ec09c80088077002c012c03b000a00ac012400b800a000c015804300760054754801d1d56009c748825b00460ed4003804d001604740e092ec809b)) (q (ReplayFast.packedGroup 2 0x6002800b001204e4006825b00260004534803f003e008c18d812d1b55000600980050016001c0048139001a096c00081a91a9233f400e811f18b604445d940078002001c6a781ad000a00240058007027209fc53380e904b600343dc8a691ede015c00f80a3233605b40f28013033e3cca005c001002a) (q (ReplayFast.packedGroup 1 0x64006800e800b00040018013002214cc5ae81cf001a00040028013000600442998b5d039e002c01980e51da9003600080050012014407c82291e05) (ReplayFast.packedGroup 0 0x80070012000c00280130062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34303 : (runProg 6 (evenMask 217) (s34303,get4 s34303 0) p34303).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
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
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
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
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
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
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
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
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h61 h66 h82 h85 h89 h105 h114 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s34303 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3666,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z900,Z4937,Z900,Z900⟩,⟨Z1848,Z6810,Z1848,Z1848⟩,⟨(R u113 Z2517 113),Z7365,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z276,Z3882,Z276,Z276⟩,⟨Z1161,Z5261,Z1161,Z1161⟩,⟨Z1996,(R Z6950 u82 82),Z1996,Z1996⟩,⟨Z2819,(R Z7542 u82 82),Z2819,Z2819⟩⟩,⟨⟨Z489,Z4234,Z489,Z489⟩,⟨(R u32 Z1420 32),Z6086,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u105 Z2166 105),(R (R Z7083 u82 82) u85 85),(R u105 Z2166 105),(R u105 Z2166 105)⟩,⟨(R (R Z3179 u58 58) u61 61),(R Z7674 u85 85),(R (R Z3179 u58 58) u61 61),(R (R Z3179 u58 58) u61 61)⟩⟩,⟨⟨Z660,Z4526,Z660,Z660⟩,⟨(R u96 Z1604 96),Z6614,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2349 48),(R Z7207 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3724,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z988,Z5070,Z988,Z988⟩,⟨Z1869,(R Z6834 u89 89),Z1869,Z1869⟩,⟨Z2648,Z7419,Z2648,Z2648⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4018,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1199,Z5306,Z1199,Z1199⟩,⟨Z2019,(R Z6973 u85 85),Z2019,Z2019⟩,⟨Z2840,(R Z7578 u89 89),Z2840,Z2840⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4306,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1466,(R Z6178 u82 82),Z1466,Z1466⟩,⟨(R u105 Z2219 105),(R (R Z7106 u61 61) u125 125),(R u105 Z2219 105),(R u105 Z2219 105)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7706 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z695,Z4602,Z695,Z695⟩,⟨(R u96 Z1646 96),(R Z6734 u82 82),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2387 112),(R Z7243 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3489⟩⟩,⟨⟨⟨Z159,Z3816,Z159,Z159⟩,⟨(R Z1038 u82 82),Z5138,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1931,(R (R Z6862 u61 61) u125 125),Z1931,Z1931⟩,⟨Z2734,(R (R Z7467 u61 61) u125 125),Z2734,Z2734⟩⟩,⟨⟨Z354,Z4086,Z354,Z354⟩,⟨(R u96 Z1242 96),Z5733,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2041 48),Z6996,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2891,(R (R Z7604 u61 61) u125 125),Z2891,Z2891⟩⟩,⟨⟨Z564,Z4378,Z564,Z564⟩,⟨(R u32 Z1530 32),(R (R Z6346 u61 61) u125 125),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2247 48),Z7128,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3326,Z7759,Z3326,Z3326⟩⟩,⟨⟨Z739,Z4694,Z739,Z739⟩,⟨(R (R Z1737 u33 33) u50 50),Z6755,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2428 112),(R Z7295 u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3528⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3860,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1114,Z5186,Z1114,Z1114⟩,⟨Z1963,(R Z6906 u89 89),Z1963,Z1963⟩,⟨Z2776,(R (R Z7513 u82 82) u89 89),Z2776,Z2776⟩⟩,⟨⟨Z405,Z4154,Z405,Z405⟩,⟨(R u122 Z1352 122),Z5990,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨Z2079,Z7053,Z2079,Z2079⟩,⟨(R u123 Z3045 123),(R (R (R (R Z7642 u61 61) u85 85) u89 89) u125 125),(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩,⟨⟨Z616,Z4454,Z616,Z616⟩,⟨Z1570,(R Z6454 u85 85),Z1570,Z1570⟩,⟨(R u112 Z2285 112),(R (R Z7166 u61 61) u125 125),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3384,(R (R Z7836 u61 61) u125 125),Z3384,Z3384⟩⟩,⟨⟨Z773,Z4773,Z773,Z773⟩,⟨(R Z1814 u97 97),Z6784,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u48 Z2467 48),(R (R Z7331 u61 61) u125 125),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3674,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z936,Z5055,Z936,Z936⟩,⟨Z1854,(R (R Z6817 u61 61) u125 125),Z1854,Z1854⟩,⟨(R u113 Z2604 113),(R (R Z7387 u61 61) u125 125),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z288,Z3886,Z288,Z288⟩,⟨Z1167,Z5265,Z1167,Z1167⟩,⟨Z2002,(R Z6955 u82 82),Z2002,Z2002⟩,⟨Z2823,(R (R (R Z7556 u61 61) u82 82) u125 125),Z2823,Z2823⟩⟩,⟨⟨Z504,Z4258,Z504,Z504⟩,⟨(R u32 Z1431 32),Z6110,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u122 (R u105 Z2170 105) 122),(R Z7089 u82 82),(R u122 (R u105 Z2170 105) 122),(R u122 (R u105 Z2170 105) 122)⟩,⟨(R Z3184 u58 58),(R (R (R Z7684 u61 61) u85 85) u125 125),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z668,Z4542,Z668,Z668⟩,⟨(R u96 Z1608 96),(R (R Z6698 u61 61) u125 125),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2359 48),Z7217,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3758,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z993,Z5083,Z993,Z993⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6840,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2671,(R Z7428 u85 85),Z2671,Z2671⟩⟩,⟨⟨Z334,Z4034,Z334,Z334⟩,⟨(R u32 Z1209 32),Z5420,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2023,(R Z6978 u85 85),Z2023,Z2023⟩,⟨Z2864,(R Z7583 u89 89),Z2864,Z2864⟩⟩,⟨⟨Z543,Z4322,Z543,Z543⟩,⟨Z1480,Z6218,Z1480,Z1480⟩,⟨(R u105 Z2226 105),(R Z7110 u85 85),(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7718 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z705,Z4630,Z705,Z705⟩,⟨(R u96 Z1651 96),Z6739,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2399,Z7249,Z2399,Z2399⟩,Z3498⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3823,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1044,Z5144,Z1044,Z1044⟩,⟨Z1945,Z6874,Z1945,Z1945⟩,⟨Z2754,(R (R Z7490 u82 82) u89 89),Z2754,Z2754⟩⟩,⟨⟨Z378,Z4102,Z378,Z378⟩,⟨Z1255,Z5746,Z1255,Z1255⟩,⟨(R u48 Z2048 48),Z7011,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u122 Z2988 122),Z7618,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z569,Z4394,Z569,Z569⟩,⟨(R u32 Z1534 32),(R Z6366 u82 82),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2254 48),(R (R Z7136 u61 61) u125 125),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3333,(R (R Z7775 u61 61) u125 125),Z3333,Z3333⟩⟩,⟨⟨Z748,Z4710,Z748,Z748⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z6760,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2432 112),(R (R Z7306 u61 61) u125 125),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3864,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1141,Z5217,Z1141,Z1141⟩,⟨Z1969,Z6912,Z1969,Z1969⟩,⟨(R Z2783 u114 114),(R (R (R (R Z7521 u61 61) u82 82) u89 89) u125 125),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨(R u65 Z443 65),Z4170,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1371,Z6014,Z1371,Z1371⟩,⟨(R u105 (R Z2131 u97 97) 105),Z7058,(R u105 (R Z2131 u97 97) 105),(R u105 (R Z2131 u97 97) 105)⟩,⟨(R u123 (R Z3051 u121 121) 123),(R Z7647 u85 85),(R u123 (R Z3051 u121 121) 123),(R u123 (R Z3051 u121 121) 123)⟩⟩,⟨⟨Z622,Z4474,Z622,Z622⟩,⟨(R u32 Z1575 32),(R (R (R Z6490 u61 61) u85 85) u125 125),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2295,Z7178,Z2295,Z2295⟩,Z3393⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4799,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1819,(R (R Z6794 u82 82) u85 85),Z1819,Z1819⟩,⟨(R u112 Z2473 112),(R (R (R Z7342 u61 61) u85 85) u125 125),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3684,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5062,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1859,(R Z6821 u85 85),Z1859,Z1859⟩,⟨(R u113 Z2614 113),(R (R Z7400 u82 82) u89 89),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z298 u66 66),Z3986,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1184,Z5277,Z1184,Z1184⟩,⟨Z2009,Z6961,Z2009,Z2009⟩,⟨Z2831,(R (R Z7567 u85 85) u89 89),Z2831,Z2831⟩⟩,⟨⟨(R Z510 u66 66),Z4274,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1445 96),(R Z6126 u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u122 Z2179 122),(R Z7095 u85 85),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3211,(R Z7692 u89 89),Z3211,Z3211⟩⟩,⟨⟨Z676,Z4558,Z676,Z676⟩,⟨(R u32 Z1633 32),(R Z6719 u85 85),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2363 48),(R (R Z7226 u61 61) u125 125),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3762,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1021,Z5104,Z1021,Z1021⟩,⟨Z1905,(R (R Z6847 u61 61) u125 125),Z1905,Z1905⟩,⟨(R Z2675 u114 114),(R Z7435 u89 89),(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨Z346,Z4054,Z346,Z346⟩,⟨(R u32 Z1219 32),Z5459,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2027,(R Z6984 u89 89),Z2027,Z2027⟩,⟨Z2869,Z7589,Z2869,Z2869⟩⟩,⟨⟨Z548,Z4338,Z548,Z548⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),Z6255,(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,⟨(R u105 Z2230 105),(R (R (R Z7117 u61 61) u85 85) u125 125),(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨Z3317,(R (R (R Z7729 u61 61) u89 89) u125 125),Z3317,Z3317⟩⟩,⟨⟨Z720,Z4646,Z720,Z720⟩,⟨(R u96 Z1655 96),Z6744,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2404 48),Z7267,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3505⟩⟩,⟨⟨⟨Z175,Z3828,Z175,Z175⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5152,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1953,Z6888,Z1953,Z1953⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R (R Z7501 u82 82) u85 85) u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z386,Z4122,Z386,Z386⟩,⟨(R (R Z1275 u9 9) u17 17),Z5919,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2064 112),Z7027,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u122 (R Z2995 u121 121) 122),(R (R Z7626 u61 61) u125 125),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z593,Z4410,Z593,Z593⟩,⟨(R u96 Z1548 96),(R (R (R Z6398 u61 61) u82 82) u125 125),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2261 48),Z7146,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3341,(R (R Z7790 u61 61) u125 125),Z3341,Z3341⟩⟩,⟨⟨Z763,Z4736,Z763,Z763⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6767 u85 85),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2436 112),(R Z7314 u82 82),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3564⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3874,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R Z1145 u85 85),Z5230,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1974,(R Z6934 u85 85),Z1974,Z1974⟩,⟨Z2795,(R Z7526 u82 82),Z2795,Z2795⟩⟩,⟨⟨Z470,Z4198,Z470,Z470⟩,⟨(R u123 Z1404 123),Z6038,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2136,(R (R Z7067 u61 61) u125 125),Z2136,Z2136⟩,⟨(R Z3077 u59 59),(R Z7655 u85 85),(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4490,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1580 32),Z6534,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u105 Z2326 105),Z7193,(R u105 Z2326 105),(R u105 Z2326 105)⟩,Z3399⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4817,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1828,(R Z6798 u82 82),Z1828,Z1828⟩,⟨(R u112 Z2478 112),(R (R (R Z7352 u61 61) u89 89) u125 125),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3716,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,Z5066,Z969,Z969⟩,⟨Z1865,(R Z6829 u89 89),Z1865,Z1865⟩,⟨Z2628,(R Z7406 u82 82),Z2628,Z2628⟩⟩,⟨⟨Z309,Z4002,Z309,Z309⟩,⟨(R Z1195 u85 85),Z5298,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2015,Z6967,Z2015,Z2015⟩,⟨Z2836,(R Z7572 u85 85),Z2836,Z2836⟩⟩,⟨⟨Z519,Z4290,Z519,Z519⟩,⟨(R u96 Z1452 96),Z6146,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2212 u41 41) u59 59),Z7099,(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨(R u123 Z3254 123),(R Z7699 u89 89),(R u123 Z3254 123),(R u123 Z3254 123)⟩⟩,⟨⟨Z680,Z4578,Z680,Z680⟩,⟨(R u32 Z1642 32),Z6725,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2377 112),(R Z7234 u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3464⟩⟩,⟨⟨⟨Z139,Z3799,Z139,Z139⟩,⟨Z1025,Z5116,Z1025,Z1025⟩,⟨(R Z1922 u97 97),(R (R Z6855 u61 61) u125 125),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u113 Z2708 113),(R (R (R Z7443 u61 61) u89 89) u125 125),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z350,Z4070,Z350,Z350⟩,⟨(R u96 Z1235 96),Z5658,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2032 48),(R (R (R Z6991 u61 61) u89 89) u125 125),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2882,(R (R Z7596 u61 61) u125 125),Z2882,Z2882⟩⟩,⟨⟨Z560,Z4362,Z560,Z560⟩,⟨(R u32 Z1520 32),(R Z6302 u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u123 Z2234 123),(R Z7122 u89 89),(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨Z3322,Z7744,Z3322,Z3322⟩⟩,⟨⟨Z735,Z4678,Z735,Z735⟩,⟨Z1725,Z6751,Z1725,Z1725⟩,⟨(R u48 Z2408 48),(R (R Z7286 u61 61) u125 125),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3519⟩⟩,⟨⟨⟨Z187,Z3832,Z187,Z187⟩,⟨Z1101,Z5178,Z1101,Z1101⟩,⟨Z1957,Z6897,Z1957,Z1957⟩,⟨Z2769,(R (R Z7506 u82 82) u85 85),Z2769,Z2769⟩⟩,⟨⟨Z398,Z4138,Z398,Z398⟩,⟨Z1312,Z5962,Z1312,Z1312⟩,⟨(R u112 Z2071 112),Z7040,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u123 Z3031 123),(R (R Z7635 u85 85) u89 89),(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z606,Z4426,Z606,Z606⟩,⟨(R u96 Z1558 96),Z6414,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2275 112),Z7158,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3359,Z7808,Z3359,Z3359⟩⟩,⟨⟨Z767,Z4760,Z767,Z767⟩,⟨Z1796,Z6774,Z1796,Z1796⟩,⟨(R u48 Z2458 48),Z7322,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3615⟩⟩,⟨⟨⟨Z263,Z3878,Z263,Z263⟩,⟨Z1151,Z5253,Z1151,Z1151⟩,⟨Z1989,(R Z6946 u82 82),Z1989,Z1989⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7534 u82 82),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z475,Z4214,Z475,Z475⟩,⟨Z1413,(R Z6054 u85 85),Z1413,Z1413⟩,⟨(R (R Z2159 u41 41) u58 58),Z7074,(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,⟨(R u123 (R u122 Z3082 122) 123),(R Z7662 u85 85),(R u123 (R u122 Z3082 122) 123),(R u123 (R u122 Z3082 122) 123)⟩⟩,⟨⟨Z648,Z4510,Z648,Z648⟩,⟨(R u96 Z1600 96),Z6578,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u105 Z2334 105),(R (R Z7203 u82 82) u85 85),(R u105 Z2334 105),(R u105 Z2334 105)⟩,Z3427⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4910,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1844,(R (R (R Z6805 u61 61) u82 82) u125 125),Z1844,Z1844⟩,⟨(R u112 Z2485 112),Z7358,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3668,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z906 u17 17) u50 50),Z4971,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1850,Z6812,Z1850,Z1850⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u121 121),Z7366,(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u121 121),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u121 121)⟩⟩,⟨⟨Z277,Z3883,Z277,Z277⟩,⟨Z1162,Z5262,Z1162,Z1162⟩,⟨Z1997,(R Z6951 u82 82),Z1997,Z1997⟩,⟨Z2820,(R (R (R Z7545 u61 61) u82 82) u125 125),Z2820,Z2820⟩⟩,⟨⟨Z497,Z4238,Z497,Z497⟩,⟨(R u32 Z1425 32),(R (R Z6098 u61 61) u125 125),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u105 Z2167 105),(R Z7085 u82 82),(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨(R (R Z3180 u58 58) u61 61),(R (R (R Z7677 u61 61) u85 85) u125 125),(R (R Z3180 u58 58) u61 61),(R (R Z3180 u58 58) u61 61)⟩⟩,⟨⟨Z665,Z4530,Z665,Z665⟩,⟨(R u96 Z1605 96),(R (R Z6626 u61 61) u125 125),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2350 48),(R Z7209 u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z989,Z5071,Z989,Z989⟩,⟨Z1870,(R Z6835 u89 89),Z1870,Z1870⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7422 u61 61) u125 125),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4022,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1200 u85 85),Z5330,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2020,(R Z6974 u85 85),Z2020,Z2020⟩,⟨Z2841,(R Z7579 u89 89),Z2841,Z2841⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4310,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1472,Z6182,Z1472,Z1472⟩,⟨(R u123 Z2223 123),(R (R Z7107 u85 85) u89 89),(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7707 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z697,Z4606,Z697,Z697⟩,⟨(R u96 Z1648 96),Z6735,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2388 112),(R Z7244 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3491⟩⟩,⟨⟨⟨Z160,Z3817,Z160,Z160⟩,⟨(R Z1039 u82 82),Z5139,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1934,Z6869,Z1934,Z1934⟩,⟨Z2748,(R (R Z7478 u61 61) u125 125),Z2748,Z2748⟩⟩,⟨⟨Z374,Z4090,Z374,Z374⟩,⟨(R u96 Z1244 96),Z5743,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2044 48),(R (R Z7000 u61 61) u125 125),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2892,Z7607,Z2892,Z2892⟩⟩,⟨⟨Z565,Z4382,Z565,Z565⟩,⟨(R u32 Z1531 32),(R Z6350 u82 82),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2248 48),Z7129,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3327,(R (R Z7762 u61 61) u125 125),Z3327,Z3327⟩⟩,⟨⟨Z740,Z4698,Z740,Z740⟩,⟨Z1749,Z6756,Z1749,Z1749⟩,⟨(R u112 Z2429 112),Z7297,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3531⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3861,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1119,Z5197,Z1119,Z1119⟩,⟨Z1966,Z6907,Z1966,Z1966⟩,⟨Z2780,(R (R Z7514 u82 82) u89 89),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z434 65),Z4158,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1354 u82 82) u89 89),Z5994,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u105 Z2110 105),Z7055,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨(R u123 (R Z3046 u121 121) 123),(R Z7643 u85 85),(R u123 (R Z3046 u121 121) 123),(R u123 (R Z3046 u121 121) 123)⟩⟩,⟨⟨Z617,Z4462,Z617,Z617⟩,⟨Z1572,(R Z6458 u85 85),Z1572,Z1572⟩,⟨(R u112 Z2286 112),(R (R Z7169 u61 61) u125 125),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3385,(R (R Z7839 u61 61) u125 125),Z3385,Z3385⟩⟩,⟨⟨Z774,Z4774,Z774,Z774⟩,⟨(R Z1815 u97 97),Z6787,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u48 Z2468 48),(R (R Z7332 u85 85) u89 89),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3675,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z941,Z5058,Z941,Z941⟩,⟨Z1856,(R (R Z6818 u85 85) u89 89),Z1856,Z1856⟩,⟨(R u113 Z2605 113),(R (R Z7391 u61 61) u125 125),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z294 u66 66),Z3974,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1173,Z5266,Z1173,Z1173⟩,⟨Z2004,(R (R (R Z6958 u61 61) u82 82) u125 125),Z2004,Z2004⟩,⟨Z2827,(R Z7557 u82 82),Z2827,Z2827⟩⟩,⟨⟨(R Z506 u66 66),Z4262,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u32 Z1432 32),(R Z6114 u82 82),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u105 Z2171 105),(R Z7090 u82 82),(R u105 Z2171 105),(R u105 Z2171 105)⟩,⟨(R u122 Z3201 122),(R Z7688 u89 89),(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩,⟨⟨Z669,Z4546,Z669,Z669⟩,⟨(R u32 Z1628 32),Z6714,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2360 48),Z7218,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3759,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z999,Z5091,Z999,Z999⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6842,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2672,(R Z7429 u85 85),Z2672,Z2672⟩⟩,⟨⟨Z335,Z4038,Z335,Z335⟩,⟨(R u32 Z1210 32),Z5422,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2024,(R (R (R Z6981 u61 61) u85 85) u125 125),Z2024,Z2024⟩,⟨Z2865,(R Z7584 u89 89),Z2865,Z2865⟩⟩,⟨⟨Z544,Z4326,Z544,Z544⟩,⟨Z1483,(R (R Z6230 u61 61) u125 125),Z1483,Z1483⟩,⟨(R u123 (R u105 Z2227 105) 123),(R Z7112 u85 85),(R u123 (R u105 Z2227 105) 123),(R u123 (R u105 Z2227 105) 123)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7722 u61 61) u89 89) u125 125),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z706,Z4634,Z706,Z706⟩,⟨(R u96 Z1652 96),Z6740,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2401,(R (R Z7256 u61 61) u125 125),Z2401,Z2401⟩,Z3500⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3825,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R (R Z1063 u5 5) u17 17),Z5145,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1948,(R (R Z6877 u61 61) u125 125),Z1948,Z1948⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7491 u82 82),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z379,Z4106,Z379,Z379⟩,⟨(R u57 Z1258 57),Z5875,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨(R u48 Z2050 48),(R (R Z7015 u61 61) u125 125),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u122 Z2991 122),Z7619,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z588,Z4398,Z588,Z588⟩,⟨(R u32 Z1535 32),(R Z6370 u82 82),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2255 48),Z7139,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3335,Z7782,Z3335,Z3335⟩⟩,⟨⟨Z749,Z4714,Z749,Z749⟩,⟨Z1765,(R (R Z6763 u61 61) u125 125),Z1765,Z1765⟩,⟨(R u112 Z2433 112),(R Z7307 u82 82),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3866,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1142 u82 82) u85 85),Z5223,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1970,(R (R Z6916 u61 61) u125 125),Z1970,Z1970⟩,⟨(R Z2785 u114 114),(R Z7522 u82 82),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z4182,(R u105 (R u65 Z447 65) 105),(R u105 (R u65 Z447 65) 105)⟩,⟨Z1374,(R (R Z6026 u61 61) u125 125),Z1374,Z1374⟩,⟨(R (R u105 (R Z2133 u97 97) 105) u121 121),Z7059,(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R u105 (R Z2133 u97 97) 105) u121 121)⟩,⟨Z3052,(R Z7648 u85 85),Z3052,Z3052⟩⟩,⟨⟨Z628,Z4478,Z628,Z628⟩,⟨(R u32 Z1576 32),(R (R (R Z6491 u61 61) u85 85) u125 125),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2304,(R (R Z7187 u61 61) u125 125),Z2304,Z2304⟩,Z3394⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4802,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1820,(R (R Z6795 u82 82) u89 89),Z1820,Z1820⟩,⟨(R u112 Z2474 112),(R Z7344 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3708,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5063,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1860,(R Z6823 u85 85),Z1860,Z1860⟩,⟨(R u123 (R u113 Z2615 113) 123),(R Z7401 u82 82),(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩⟩,⟨⟨(R Z299 u66 66),Z3990,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1191,Z5280,Z1191,Z1191⟩,⟨Z2010,Z6963,Z2010,Z2010⟩,⟨Z2833,(R Z7568 u85 85),Z2833,Z2833⟩⟩,⟨⟨(R Z511 u66 66),Z4278,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1446 96),Z6130,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2180,(R Z7096 u89 89),Z2180,Z2180⟩,⟨(R (R Z3233 u59 59) u61 61),(R Z7693 u89 89),(R (R Z3233 u59 59) u61 61),(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨Z677,Z4562,Z677,Z677⟩,⟨(R u32 Z1636 32),(R Z6720 u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2364 48),(R Z7228 u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1022,Z5106,Z1022,Z1022⟩,⟨Z1911,Z6850,Z1911,Z1911⟩,⟨(R Z2676 u114 114),(R Z7438 u89 89),(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨Z347,Z4058,Z347,Z347⟩,⟨(R u32 Z1221 32),Z5524,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2028,(R Z6986 u89 89),Z2028,Z2028⟩,⟨Z2872,Z7591,Z2872,Z2872⟩⟩,⟨⟨Z550,Z4346,Z550,Z550⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R Z6290 u61 61) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,⟨(R u123 (R u105 Z2231 105) 123),(R Z7118 u89 89),(R u123 (R u105 Z2231 105) 123),(R u123 (R u105 Z2231 105) 123)⟩,⟨Z3319,Z7735,Z3319,Z3319⟩⟩,⟨⟨Z721,Z4658,Z721,Z721⟩,⟨(R u96 Z1658 96),(R (R Z6747 u61 61) u125 125),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2405 48),Z7268,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3506⟩⟩,⟨⟨⟨Z184,Z3829,Z184,Z184⟩,⟨Z1095,Z5160,Z1095,Z1095⟩,⟨Z1954,(R Z6889 u85 85),Z1954,Z1954⟩,⟨Z2763,(R (R Z7502 u82 82) u85 85),Z2763,Z2763⟩⟩,⟨⟨Z389,Z4126,Z389,Z389⟩,⟨Z1307,(R (R Z5951 u61 61) u125 125),Z1307,Z1307⟩,⟨(R u112 Z2065 112),(R (R Z7030 u61 61) u125 125),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u122 (R (R Z2996 u114 114) u121 121) 122),(R (R Z7629 u61 61) u125 125),(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩⟩,⟨⟨Z595,Z4414,Z595,Z595⟩,⟨(R u96 Z1549 96),(R (R (R Z6399 u61 61) u82 82) u125 125),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2269 112),Z7147,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3351,(R (R Z7793 u61 61) u125 125),Z3351,Z3351⟩⟩,⟨⟨Z764,Z4751,Z764,Z764⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6769,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2437 112),(R (R (R Z7319 u61 61) u82 82) u125 125),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3589⟩⟩,⟨⟨⟨Z247,Z3875,Z247,Z247⟩,⟨(R (R Z1146 u82 82) u85 85),Z5236,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z1976,Z6938,Z1976,Z1976⟩,⟨Z2796,(R (R (R Z7530 u61 61) u82 82) u125 125),Z2796,Z2796⟩⟩,⟨⟨Z471,Z4202,Z471,Z471⟩,⟨(R u123 Z1405 123),Z6042,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨Z2151,(R Z7068 u82 82),Z2151,Z2151⟩,⟨(R Z3078 u58 58),(R Z7656 u85 85),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4494,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1581 32),Z6538,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u105 Z2328 105),Z7194,(R u105 Z2328 105),(R u105 Z2328 105)⟩,Z3417⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4854,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1832,(R Z6800 u82 82),Z1832,Z1832⟩,⟨(R u112 Z2480 112),Z7353,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3718,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z983,Z5067,Z983,Z983⟩,⟨Z1866,(R Z6830 u89 89),Z1866,Z1866⟩,⟨Z2645,(R (R (R Z7410 u61 61) u82 82) u125 125),Z2645,Z2645⟩⟩,⟨⟨Z310,Z4006,Z310,Z310⟩,⟨(R Z1196 u85 85),Z5303,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2016,(R (R Z6970 u61 61) u125 125),Z2016,Z2016⟩,⟨Z2837,(R Z7573 u85 85),Z2837,Z2837⟩⟩,⟨⟨Z522,Z4294,Z522,Z522⟩,⟨(R u96 Z1456 96),Z6150,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2214 u59 59),Z7101,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨(R u123 Z3255 123),(R Z7700 u89 89),(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩,⟨⟨Z692,Z4582,Z692,Z692⟩,⟨(R u96 Z1643 96),Z6726,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2378 112),(R (R (R Z7237 u61 61) u85 85) u125 125),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3465⟩⟩,⟨⟨⟨Z141,Z3800,Z141,Z141⟩,⟨Z1035,Z5122,Z1035,Z1035⟩,⟨(R Z1923 u97 97),Z6857,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2713 113),(R (R Z7452 u61 61) u125 125),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z351,Z4074,Z351,Z351⟩,⟨(R u96 Z1236 96),Z5712,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2035 48),Z6992,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2885,Z7599,Z2885,Z2885⟩⟩,⟨⟨Z561,Z4366,Z561,Z561⟩,⟨(R u32 Z1521 32),(R Z6306 u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u123 Z2235 123),(R Z7123 u89 89),(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3323,(R (R Z7747 u61 61) u125 125),Z3323,Z3323⟩⟩,⟨⟨Z736,Z4682,Z736,Z736⟩,⟨(R Z1734 u33 33),(R Z6752 u85 85),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2409 48),(R (R Z7289 u61 61) u125 125),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3521⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3854,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1102,Z5183,Z1102,Z1102⟩,⟨Z1958,(R (R Z6900 u61 61) u125 125),Z1958,Z1958⟩,⟨Z2770,(R (R Z7508 u82 82) u85 85),Z2770,Z2770⟩⟩,⟨⟨Z401,Z4142,Z401,Z401⟩,⟨Z1313,Z5970,Z1313,Z1313⟩,⟨(R u112 Z2073 112),Z7044,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u123 Z3032 123),(R (R Z7637 u85 85) u89 89),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z612,Z4438,Z612,Z612⟩,⟨(R u96 Z1559 96),Z6418,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2279 112),Z7159,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3372,(R (R Z7811 u61 61) u125 125),Z3372,Z3372⟩⟩,⟨⟨Z768,Z4763,Z768,Z768⟩,⟨Z1798,(R (R Z6778 u61 61) u125 125),Z1798,Z1798⟩,⟨(R u48 Z2461 48),Z7326,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3616⟩⟩,⟨⟨⟨Z267,Z3879,Z267,Z267⟩,⟨Z1152,Z5258,Z1152,Z1152⟩,⟨Z1990,(R (R Z6947 u82 82) u85 85),Z1990,Z1990⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7535 u82 82),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z478,Z4218,Z478,Z478⟩,⟨(R u32 Z1414 32),(R Z6058 u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2162 u58 58),Z7078,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u123 Z3086 123),(R Z7663 u85 85),(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩,⟨⟨Z654,Z4514,Z654,Z654⟩,⟨(R u96 Z1601 96),Z6586,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u105 Z2339 105),(R (R Z7204 u82 82) u89 89),(R u105 Z2339 105),(R u105 Z2339 105)⟩,Z3430⟩,⟨⟨Z894,Z4916,Z894,Z894⟩,⟨Z1845,(R Z6807 u89 89),Z1845,Z1845⟩,⟨(R u112 Z2487 112),(R (R Z7361 u61 61) u125 125),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z907 u17 17) u50 50),Z4996,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1851,Z6813,Z1851,Z1851⟩,⟨(R u113 Z2602 113),(R (R Z7369 u61 61) u125 125),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z283,Z3884,Z283,Z283⟩,⟨Z1163,Z5263,Z1163,Z1163⟩,⟨Z1999,(R Z6953 u82 82),Z1999,Z1999⟩,⟨Z2821,(R Z7552 u82 82),Z2821,Z2821⟩⟩,⟨⟨Z498,Z4242,Z498,Z498⟩,⟨(R u32 Z1426 32),Z6102,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u122 (R u105 Z2168 105) 122),(R Z7086 u82 82),(R u122 (R u105 Z2168 105) 122),(R u122 (R u105 Z2168 105) 122)⟩,⟨(R (R Z3181 u58 58) u61 61),(R Z7678 u85 85),(R (R Z3181 u58 58) u61 61),(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨Z666,Z4534,Z666,Z666⟩,⟨(R u96 Z1606 96),(R (R Z6670 u61 61) u125 125),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2351 48),(R Z7210 u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3741,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z991,Z5072,Z991,Z991⟩,⟨Z1871,(R (R (R Z6838 u61 61) u89 89) u125 125),Z1871,Z1871⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7423 u85 85) u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z329,Z4026,Z329,Z329⟩,⟨Z1201,Z5332,Z1201,Z1201⟩,⟨Z2021,(R Z6976 u85 85),Z2021,Z2021⟩,⟨Z2861,(R Z7580 u89 89),Z2861,Z2861⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4314,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1474,Z6198,Z1474,Z1474⟩,⟨Z2224,(R Z7108 u85 85),Z2224,Z2224⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7708 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z702,Z4614,Z702,Z702⟩,⟨(R u96 Z1649 96),(R Z6736 u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2389 112),(R (R (R Z7247 u61 61) u89 89) u125 125),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3495⟩⟩,⟨⟨⟨Z161,Z3820,Z161,Z161⟩,⟨Z1040,Z5141,Z1040,Z1040⟩,⟨Z1942,Z6870,Z1942,Z1942⟩,⟨Z2749,(R (R Z7482 u61 61) u125 125),Z2749,Z2749⟩⟩,⟨⟨Z375,Z4094,Z375,Z375⟩,⟨(R u96 Z1245 96),Z5744,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2045 48),Z7004,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u122 Z2984 122),Z7608,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z567,Z4386,Z567,Z567⟩,⟨(R u32 Z1532 32),(R (R Z6354 u82 82) u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2249 48),Z7132,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3328,(R (R Z7765 u61 61) u125 125),Z3328,Z3328⟩⟩,⟨⟨Z745,Z4702,Z745,Z745⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z6758,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2430 112),Z7298,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3862,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1121,Z5203,Z1121,Z1121⟩,⟨Z1967,Z6908,Z1967,Z1967⟩,⟨(R Z2781 u114 114),(R (R Z7516 u82 82) u89 89),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R u65 Z437 65),Z4162,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1360,Z5998,Z1360,Z1360⟩,⟨(R u105 Z2116 105),(R Z7056 u85 85),(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨(R u123 (R Z3047 u121 121) 123),(R Z7644 u85 85),(R u123 (R Z3047 u121 121) 123),(R u123 (R Z3047 u121 121) 123)⟩⟩,⟨⟨Z618,Z4466,Z618,Z618⟩,⟨(R u32 Z1573 32),(R Z6462 u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2287 112),(R Z7174 u82 82),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3388,(R (R Z7845 u61 61) u125 125),Z3388,Z3388⟩⟩,⟨⟨Z775,Z4775,Z775,Z775⟩,⟨(R Z1817 u97 97),(R (R Z6792 u61 61) u125 125),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u48 Z2471 48),(R Z7333 u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3677,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z957 u3 3) u17 17),Z5059,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1857,(R Z6819 u85 85),Z1857,Z1857⟩,⟨(R u123 (R u113 Z2612 113) 123),(R (R Z7394 u61 61) u125 125),(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩⟩,⟨⟨(R Z295 u66 66),Z3978,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1180,Z5267,Z1180,Z1180⟩,⟨Z2006,(R Z6959 u85 85),Z2006,Z2006⟩,⟨Z2828,(R (R (R Z7560 u61 61) u82 82) u125 125),Z2828,Z2828⟩⟩,⟨⟨(R Z507 u66 66),Z4266,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u96 Z1440 96),Z6118,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u122 (R u105 Z2172 105) 122),(R Z7091 u82 82),(R u122 (R u105 Z2172 105) 122),(R u122 (R u105 Z2172 105) 122)⟩,⟨(R u122 Z3202 122),(R Z7689 u89 89),(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩,⟨⟨Z670,Z4550,Z670,Z670⟩,⟨(R u32 Z1629 32),(R Z6717 u82 82),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2361 48),Z7221,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3760,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1005,Z5097,Z1005,Z1005⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6843,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2673,(R Z7430 u85 85),Z2673,Z2673⟩⟩,⟨⟨Z336,Z4046,Z336,Z336⟩,⟨(R u32 Z1215 32),Z5454,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2025,(R Z6982 u89 89),Z2025,Z2025⟩,⟨Z2866,(R (R (R Z7587 u61 61) u89 89) u125 125),Z2866,Z2866⟩⟩,⟨⟨Z545,Z4330,Z545,Z545⟩,⟨(R Z1489 u61 61),(R Z6246 u85 85),(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u105 Z2228 105),(R Z7113 u85 85),(R u105 Z2228 105),(R u105 Z2228 105)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7723 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z715,Z4638,Z715,Z715⟩,⟨(R u96 Z1653 96),Z6742,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2402 48),Z7260,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3501⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3826,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5146,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1950,(R (R Z6880 u61 61) u125 125),Z1950,Z1950⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7497 u82 82),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z380,Z4110,Z380,Z380⟩,⟨(R u57 Z1261 57),Z5879,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨(R u112 Z2058 112),Z7022,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u122 (R (R Z2993 u114 114) u121 121) 122),(R (R Z7622 u61 61) u125 125),(R u122 (R (R Z2993 u114 114) u121 121) 122),(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩⟩,⟨⟨Z590,Z4402,Z590,Z590⟩,⟨(R u96 Z1546 96),(R Z6386 u82 82),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2259 48),Z7141,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3337,Z7783,Z3337,Z3337⟩⟩,⟨⟨Z761,Z4718,Z761,Z761⟩,⟨Z1770,(R Z6765 u82 82),Z1770,Z1770⟩,⟨(R u112 Z2434 112),(R Z7310 u82 82),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3868,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1143 u82 82) u85 85),Z5224,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1971,(R (R Z6931 u61 61) u125 125),Z1971,Z1971⟩,⟨(R Z2786 u114 114),(R Z7523 u82 82),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z4190,(R u105 (R u65 Z450 65) 105),(R u105 (R u65 Z450 65) 105)⟩,⟨(R u123 Z1395 123),Z6030,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R (R u105 (R Z2134 u97 97) 105) u121 121),Z7060,(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R u105 (R Z2134 u97 97) 105) u121 121)⟩,⟨(R (R Z3074 u58 58) u59 59),(R (R (R Z7651 u61 61) u85 85) u125 125),(R (R Z3074 u58 58) u59 59),(R (R Z3074 u58 58) u59 59)⟩⟩,⟨⟨Z634,Z4482,Z634,Z634⟩,⟨(R u32 Z1578 32),(R Z6498 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R (R Z2318 u41 41) u61 61),(R Z7188 u82 82),(R (R Z2318 u41 41) u61 61),(R (R Z2318 u41 41) u61 61)⟩,Z3395⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4805,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1821,(R Z6796 u82 82),Z1821,Z1821⟩,⟨(R u112 Z2476 112),(R Z7345 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3710,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5064,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1863,(R Z6825 u85 85),Z1863,Z1863⟩,⟨(R u123 (R u113 Z2616 113) 123),(R Z7402 u82 82),(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩⟩,⟨⟨Z300,Z3994,Z300,Z300⟩,⟨Z1193,Z5287,Z1193,Z1193⟩,⟨Z2013,Z6965,Z2013,Z2013⟩,⟨Z2834,(R Z7569 u85 85),Z2834,Z2834⟩⟩,⟨⟨Z512,Z4282,Z512,Z512⟩,⟨(R u96 Z1450 96),Z6134,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u122 Z2182 122),Z7097,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R (R Z3234 u59 59) u61 61),(R (R (R Z7696 u61 61) u89 89) u125 125),(R (R Z3234 u59 59) u61 61),(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨Z678,Z4566,Z678,Z678⟩,⟨(R u32 Z1638 32),Z6721,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2375 112),(R Z7229 u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3764,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1023,Z5107,Z1023,Z1023⟩,⟨(R Z1919 u97 97),Z6851,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R Z2677 u114 114),(R Z7439 u89 89),(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨Z348,Z4062,Z348,Z348⟩,⟨(R u96 Z1229 96),Z5537,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2029,(R Z6987 u89 89),Z2029,Z2029⟩,⟨Z2876,Z7592,Z2876,Z2876⟩⟩,⟨⟨Z557,Z4350,Z557,Z557⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),(R Z6294 u82 82),(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,⟨(R u123 Z2232 123),(R Z7119 u89 89),(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3320,(R (R Z7740 u61 61) u125 125),Z3320,Z3320⟩⟩,⟨⟨Z723,Z4662,Z723,Z723⟩,⟨Z1712,Z6748,Z1712,Z1712⟩,⟨(R u48 Z2406 48),(R (R Z7271 u61 61) u125 125),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3515⟩⟩,⟨⟨⟨Z185,Z3830,Z185,Z185⟩,⟨Z1098,Z5167,Z1098,Z1098⟩,⟨Z1955,Z6895,Z1955,Z1955⟩,⟨Z2764,(R (R Z7503 u82 82) u85 85),Z2764,Z2764⟩⟩,⟨⟨Z391,Z4130,Z391,Z391⟩,⟨Z1309,Z5954,Z1309,Z1309⟩,⟨(R u112 Z2067 112),(R (R Z7033 u61 61) u125 125),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u122 (R (R Z2997 u114 114) u121 121) 122),(R (R Z7633 u85 85) u89 89),(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩⟩,⟨⟨Z599,Z4418,Z599,Z599⟩,⟨(R u96 Z1556 96),(R Z6402 u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2273 112),Z7148,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3352,Z7804,Z3352,Z3352⟩⟩,⟨⟨Z765,Z4754,Z765,Z765⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6770,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2456 48),(R Z7320 u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3613⟩⟩,⟨⟨⟨Z261,Z3876,Z261,Z261⟩,⟨(R Z1147 u82 82),Z5242,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z1977,Z6941,Z1977,Z1977⟩,⟨Z2797,(R Z7531 u82 82),Z2797,Z2797⟩⟩,⟨⟨Z472,Z4206,Z472,Z472⟩,⟨(R u123 Z1406 123),(R Z6046 u82 82),(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2154,(R Z7070 u85 85),Z2154,Z2154⟩,⟨(R u123 (R u122 Z3080 122) 123),(R (R (R Z7659 u61 61) u85 85) u125 125),(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4498,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1582 32),(R (R Z6566 u61 61) u125 125),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2330,(R (R Z7201 u61 61) u125 125),Z2330,Z2330⟩,Z3418⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4868,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1834,(R Z6801 u82 82),Z1834,Z1834⟩,⟨(R u112 Z2481 112),Z7356,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3719,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z985,Z5068,Z985,Z985⟩,⟨Z1867,(R Z6831 u89 89),Z1867,Z1867⟩,⟨Z2646,Z7414,Z2646,Z2646⟩⟩,⟨⟨Z320,Z4010,Z320,Z320⟩,⟨(R Z1197 u85 85),Z5304,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2017,(R (R Z6971 u85 85) u89 89),Z2017,Z2017⟩,⟨Z2838,(R Z7574 u85 85),Z2838,Z2838⟩⟩,⟨⟨Z531,Z4298,Z531,Z531⟩,⟨(R u96 Z1457 96),Z6154,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u105 Z2217 105),Z7102,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨(R u123 Z3256 123),(R Z7701 u89 89),(R u123 Z3256 123),(R u123 Z3256 123)⟩⟩,⟨⟨Z693,Z4586,Z693,Z693⟩,⟨(R u96 Z1644 96),Z6731,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2385 112),(R Z7238 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3467⟩⟩,⟨⟨⟨Z152,Z3810,Z152,Z152⟩,⟨(R Z1036 u82 82),Z5127,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1924,Z6858,Z1924,Z1924⟩,⟨(R u113 Z2719 113),Z7455,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z352,Z4078,Z352,Z352⟩,⟨(R u96 Z1238 96),Z5720,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2038 48),Z6993,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2887,Z7600,Z2887,Z2887⟩⟩,⟨⟨Z562,Z4370,Z562,Z562⟩,⟨(R u32 Z1522 32),Z6314,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2242,(R Z7124 u89 89),Z2242,Z2242⟩,⟨Z3324,Z7755,Z3324,Z3324⟩⟩,⟨⟨Z737,Z4686,Z737,Z737⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6753 u89 89),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2410 48),(R Z7293 u82 82),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3524⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3858,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1103,Z5184,Z1103,Z1103⟩,⟨Z1959,(R Z6903 u82 82),Z1959,Z1959⟩,⟨Z2774,(R (R (R (R Z7511 u61 61) u82 82) u85 85) u125 125),Z2774,Z2774⟩⟩,⟨⟨Z403,Z4146,Z403,Z403⟩,⟨Z1315,(R Z5974 u82 82),Z1315,Z1315⟩,⟨(R u112 Z2074 112),Z7049,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u123 Z3035 123),(R (R Z7638 u85 85) u89 89),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z613,Z4442,Z613,Z613⟩,⟨(R u96 Z1560 96),Z6434,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2280 112),(R (R Z7162 u61 61) u125 125),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3375,(R (R Z7814 u61 61) u125 125),Z3375,Z3375⟩⟩,⟨⟨Z770,Z4768,Z770,Z770⟩,⟨Z1811,(R Z6779 u82 82),Z1811,Z1811⟩,⟨(R u48 Z2462 48),Z7327,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3617⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3880,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1154,Z5259,Z1154,Z1154⟩,⟨Z1992,(R (R Z6948 u82 82) u89 89),Z1992,Z1992⟩,⟨Z2815,(R (R (R Z7538 u61 61) u82 82) u125 125),Z2815,Z2815⟩⟩,⟨⟨(R Z480 u9 9),Z4222,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u32 Z1418 32),Z6066,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u105 Z2164 105),(R (R Z7081 u61 61) u125 125),(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨(R u122 Z3092 122),(R (R (R Z7666 u61 61) u85 85) u125 125),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z657,Z4518,Z657,Z657⟩,⟨(R u96 Z1602 96),(R (R Z6598 u61 61) u125 125),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2345 u125 125),(R Z7205 u82 82),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3432⟩,⟨⟨Z895,Z4926,Z895,Z895⟩,⟨Z1846,Z6808,Z1846,Z1846⟩,⟨(R u113 Z2511 113),Z7362,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3672,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z908 u17 17) u50 50),Z5007,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1852,Z6814,Z1852,Z1852⟩,⟨(R u123 (R u113 Z2603 113) 123),(R (R Z7376 u61 61) u125 125),(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩⟩,⟨⟨Z287,Z3885,Z287,Z287⟩,⟨Z1164,Z5264,Z1164,Z1164⟩,⟨Z2001,(R Z6954 u82 82),Z2001,Z2001⟩,⟨Z2822,(R Z7553 u82 82),Z2822,Z2822⟩⟩,⟨⟨Z501,Z4254,Z501,Z501⟩,⟨(R u32 Z1430 32),Z6106,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u105 Z2169 105),(R Z7087 u82 82),(R u105 Z2169 105),(R u105 Z2169 105)⟩,⟨(R Z3182 u61 61),(R (R (R Z7681 u61 61) u85 85) u125 125),(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z667,Z4538,Z667,Z667⟩,⟨(R u96 Z1607 96),(R (R Z6686 u61 61) u125 125),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2352 48),(R (R (R Z7214 u61 61) u82 82) u125 125),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z992,Z5077,Z992,Z992⟩,⟨Z1873,Z6839,Z1873,Z1873⟩,⟨Z2664,(R Z7426 u85 85),Z2664,Z2664⟩⟩,⟨⟨Z331,Z4030,Z331,Z331⟩,⟨(R u32 Z1206 32),Z5368,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2022,(R Z6977 u85 85),Z2022,Z2022⟩,⟨Z2862,(R Z7582 u89 89),Z2862,Z2862⟩⟩,⟨⟨Z541,Z4318,Z541,Z541⟩,⟨Z1477,Z6202,Z1477,Z1477⟩,⟨(R u123 Z2225 123),(R Z7109 u85 85),(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7711 u61 61) u89 89) u125 125),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z703,Z4618,Z703,Z703⟩,⟨(R u96 Z1650 96),Z6738,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2390 112),Z7248,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3496⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3821,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R Z1041 u82 82),Z5143,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1943,(R (R Z6873 u61 61) u125 125),Z1943,Z1943⟩,⟨Z2750,(R (R Z7485 u61 61) u125 125),Z2750,Z2750⟩⟩,⟨⟨Z377,Z4098,Z377,Z377⟩,⟨(R u96 Z1247 96),Z5745,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2047 48),(R (R Z7008 u61 61) u125 125),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u122 Z2985 122),(R (R Z7611 u61 61) u125 125),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z568,Z4390,Z568,Z568⟩,⟨(R u32 Z1533 32),(R Z6362 u82 82),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2253 48),Z7133,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3331,Z7770,Z3331,Z3331⟩⟩,⟨⟨Z747,Z4706,Z747,Z747⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z6759,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2431 112),Z7299,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3863,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1137,Z5211,Z1137,Z1137⟩,⟨Z1968,Z6909,Z1968,Z1968⟩,⟨(R Z2782 u114 114),(R (R Z7517 u82 82) u89 89),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨(R u105 (R u65 Z441 65) 105),Z4166,(R u105 (R u65 Z441 65) 105),(R u105 (R u65 Z441 65) 105)⟩,⟨Z1362,Z6006,Z1362,Z1362⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),(R Z7057 u89 89),(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨(R u123 (R Z3049 u121 121) 123),(R Z7646 u85 85),(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩,⟨⟨Z621,Z4470,Z621,Z621⟩,⟨(R u32 Z1574 32),(R Z6478 u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2292,Z7175,Z2292,Z2292⟩,Z3392⟩,⟨⟨Z777,Z4779,Z777,Z777⟩,⟨Z1818,(R Z6793 u82 82),Z1818,Z1818⟩,⟨(R u112 Z2472 112),(R Z7339 u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3680,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R (R Z958 u17 17) u51 51),Z5060,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1858,(R Z6820 u85 85),Z1858,Z1858⟩,⟨(R u113 Z2613 113),(R (R Z7399 u82 82) u85 85),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z296 u66 66),Z3982,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1181,Z5272,Z1181,Z1181⟩,⟨Z2007,(R Z6960 u89 89),Z2007,Z2007⟩,⟨Z2830,(R (R (R Z7563 u61 61) u82 82) u125 125),Z2830,Z2830⟩⟩,⟨⟨(R Z509 u66 66),Z4270,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u96 Z1444 96),(R Z6122 u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2177,(R (R (R Z7094 u61 61) u82 82) u125 125),Z2177,Z2177⟩,⟨(R Z3208 u125 125),(R Z7691 u89 89),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z671,Z4554,Z671,Z671⟩,⟨(R u32 Z1632 32),Z6718,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2362 48),Z7223,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1011,Z5100,Z1011,Z1011⟩,⟨Z1899,Z6844,Z1899,Z1899⟩,⟨Z2674,(R (R (R Z7433 u61 61) u85 85) u125 125),Z2674,Z2674⟩⟩,⟨⟨Z344,Z4050,Z344,Z344⟩,⟨(R u32 Z1218 32),Z5455,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2026,(R Z6983 u89 89),Z2026,Z2026⟩,⟨Z2867,Z7588,Z2867,Z2867⟩⟩,⟨⟨Z547,Z4334,Z547,Z547⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6247 u85 85),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u123 (R u105 Z2229 105) 123),(R Z7114 u85 85),(R u123 (R u105 Z2229 105) 123),(R u123 (R u105 Z2229 105) 123)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7726 u61 61) u89 89) u125 125),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z719,Z4642,Z719,Z719⟩,⟨(R u96 Z1654 96),Z6743,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2403 48),(R (R Z7264 u61 61) u125 125),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3503⟩⟩,⟨⟨⟨Z172,Z3827,Z172,Z172⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5147,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1951,(R Z6887 u82 82),Z1951,Z1951⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R (R Z7500 u61 61) u82 82) u125 125),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z383,Z4118,Z383,Z383⟩,⟨(R u57 Z1267 57),Z5883,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨(R u112 Z2061 112),Z7023,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u122 (R (R Z2994 u114 114) u121 121) 122),Z7623,(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩⟩,⟨⟨Z591,Z4406,Z591,Z591⟩,⟨(R u96 Z1547 96),(R (R (R Z6397 u61 61) u82 82) u125 125),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2260 48),(R (R Z7144 u61 61) u125 125),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3339,(R (R Z7786 u61 61) u125 125),Z3339,Z3339⟩⟩,⟨⟨Z762,Z4734,Z762,Z762⟩,⟨(R (R Z1786 u33 33) u51 51),Z6766,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2435 112),(R Z7311 u82 82),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3873,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1144 u82 82) u85 85),Z5227,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1972,(R Z6932 u82 82),Z1972,Z1972⟩,⟨Z2787,(R Z7525 u82 82),Z2787,Z2787⟩⟩,⟨⟨Z459,Z4194,Z459,Z459⟩,⟨(R u123 Z1396 123),Z6034,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R (R u105 (R Z2135 u97 97) 105) u121 121),Z7064,(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R u105 (R Z2135 u97 97) 105) u121 121)⟩,⟨(R (R Z3075 u58 58) u59 59),(R Z7654 u85 85),(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4486,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1579 32),(R (R (R Z6530 u61 61) u89 89) u125 125),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2319 u61 61),(R Z7191 u89 89),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3397⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4814,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1822,(R Z6797 u82 82),Z1822,Z1822⟩,⟨(R u112 Z2477 112),(R Z7348 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3715,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z967,Z5065,Z967,Z967⟩,⟨Z1864,(R (R (R Z6828 u61 61) u85 85) u125 125),Z1864,Z1864⟩,⟨(R u113 Z2617 113),(R Z7405 u82 82),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z308,Z3998,Z308,Z308⟩,⟨Z1194,Z5293,Z1194,Z1194⟩,⟨Z2014,Z6966,Z2014,Z2014⟩,⟨Z2835,(R Z7570 u85 85),Z2835,Z2835⟩⟩,⟨⟨Z518,Z4286,Z518,Z518⟩,⟨(R u96 Z1451 96),Z6138,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2189,Z7098,Z2189,Z2189⟩,⟨(R Z3236 u59 59),(R Z7697 u89 89),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨Z679,Z4574,Z679,Z679⟩,⟨(R u32 Z1640 32),Z6722,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2376 112),(R Z7230 u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1024,Z5110,Z1024,Z1024⟩,⟨(R Z1920 u97 97),Z6852,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R Z2678 u114 114),(R Z7440 u89 89),(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨Z349,Z4066,Z349,Z349⟩,⟨(R u96 Z1232 96),Z5603,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2030,(R Z6988 u89 89),Z2030,Z2030⟩,⟨Z2878,Z7593,Z2878,Z2878⟩⟩,⟨⟨Z559,Z4354,Z559,Z559⟩,⟨Z1519,Z6298,Z1519,Z1519⟩,⟨Z2233,(R Z7120 u89 89),Z2233,Z2233⟩,⟨Z3321,Z7742,Z3321,Z3321⟩⟩,⟨⟨Z724,Z4666,Z724,Z724⟩,⟨Z1723,(R Z6750 u82 82),Z1723,Z1723⟩,⟨(R u48 Z2407 48),(R (R Z7282 u61 61) u125 125),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3517⟩⟩,⟨⟨⟨Z186,Z3831,Z186,Z186⟩,⟨Z1100,Z5173,Z1100,Z1100⟩,⟨Z1956,Z6896,Z1956,Z1956⟩,⟨Z2768,(R (R Z7504 u82 82) u85 85),Z2768,Z2768⟩⟩,⟨⟨Z392,Z4134,Z392,Z392⟩,⟨Z1310,Z5958,Z1310,Z1310⟩,⟨(R u112 Z2070 112),(R Z7039 u82 82),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u123 Z3030 123),(R (R Z7634 u85 85) u89 89),(R u123 Z3030 123),(R u123 Z3030 123)⟩⟩,⟨⟨Z600,Z4422,Z600,Z600⟩,⟨(R u96 Z1557 96),(R Z6404 u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2274 112),(R (R Z7151 u61 61) u125 125),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3357,(R (R Z7807 u61 61) u125 125),Z3357,Z3357⟩⟩,⟨⟨Z766,Z4757,Z766,Z766⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6773,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2457 48),(R Z7321 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3614⟩⟩,⟨⟨⟨Z262,Z3877,Z262,Z262⟩,⟨Z1148,Z5247,Z1148,Z1148⟩,⟨Z1981,(R (R Z6945 u61 61) u125 125),Z1981,Z1981⟩,⟨Z2807,(R Z7533 u82 82),Z2807,Z2807⟩⟩,⟨⟨Z473,Z4210,Z473,Z473⟩,⟨(R Z1407 u89 89),(R Z6048 u82 82),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R Z2158 u41 41),Z7073,(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨(R u123 (R u122 Z3081 122) 123),(R Z7661 u85 85),(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩,⟨⟨Z647,Z4502,Z647,Z647⟩,⟨(R u96 Z1599 96),Z6570,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u105 Z2332 105),(R Z7202 u82 82),(R u105 Z2332 105),(R u105 Z2332 105)⟩,Z3424⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4904,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1840,(R Z6802 u82 82),Z1840,Z1840⟩,⟨(R u112 Z2483 112),Z7357,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3721,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z986,Z5069,Z986,Z986⟩,⟨Z1868,(R Z6833 u89 89),Z1868,Z1868⟩,⟨Z2647,Z7418,Z2647,Z2647⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4014,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R Z1198 u85 85),Z5305,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2018,(R Z6972 u85 85),Z2018,Z2018⟩,⟨Z2839,(R (R (R Z7577 u61 61) u85 85) u125 125),Z2839,Z2839⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4302,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1458 96),(R (R Z6166 u61 61) u125 125),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u123 (R u105 Z2218 105) 123),Z7103,(R u123 (R u105 Z2218 105) 123),(R u123 (R u105 Z2218 105) 123)⟩,⟨(R Z3261 u125 125),(R (R (R Z7704 u61 61) u89 89) u125 125),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z694,Z4590,Z694,Z694⟩,⟨(R u96 Z1645 96),Z6732,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2386 112),(R Z7240 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3488⟩⟩,⟨⟨⟨Z158,Z3813,Z158,Z158⟩,⟨(R Z1037 u82 82),Z5133,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1930,Z6859,Z1930,Z1930⟩,⟨(R (R Z2731 u85 85) u125 125),(R (R Z7460 u61 61) u125 125),(R (R Z2731 u85 85) u125 125),(R (R Z2731 u85 85) u125 125)⟩⟩,⟨⟨Z353,Z4082,Z353,Z353⟩,⟨(R u96 Z1241 96),Z5727,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2039 48),Z6995,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2890,Z7601,Z2890,Z2890⟩⟩,⟨⟨Z563,Z4374,Z563,Z563⟩,⟨(R u32 Z1523 32),Z6334,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2243 48),(R (R (R Z7127 u61 61) u89 89) u125 125),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3325,(R (R Z7758 u61 61) u125 125),Z3325,Z3325⟩⟩,⟨⟨Z738,Z4690,Z738,Z738⟩,⟨(R (R Z1736 u33 33) u50 50),Z6754,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2411 48),Z7294,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3525⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3859,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1105,Z5185,Z1105,Z1105⟩,⟨Z1960,(R Z6905 u85 85),Z1960,Z1960⟩,⟨Z2775,(R (R Z7512 u82 82) u89 89),Z2775,Z2775⟩⟩,⟨⟨Z404,Z4150,Z404,Z404⟩,⟨(R Z1330 u58 58),(R Z5982 u85 85),(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u112 Z2076 112),(R (R Z7052 u61 61) u125 125),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u123 Z3044 123),(R (R Z7639 u85 85) u89 89),(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z614,Z4450,Z614,Z614⟩,⟨(R u96 Z1561 96),(R (R Z6446 u61 61) u125 125),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2281 112),Z7163,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3378,Z7833,Z3378,Z3378⟩⟩,⟨⟨Z772,Z4769,Z772,Z772⟩,⟨(R Z1812 u97 97),(R Z6781 u85 85),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u48 Z2466 48),Z7328,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3618⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3881,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1160,Z5260,Z1160,Z1160⟩,⟨Z1993,(R Z6949 u82 82),Z1993,Z1993⟩,⟨Z2816,(R Z7541 u82 82),Z2816,Z2816⟩⟩,⟨⟨(R Z483 u9 9),Z4230,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u32 Z1419 32),Z6078,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u122 (R u105 Z2165 105) 122),(R Z7082 u82 82),(R u122 (R u105 Z2165 105) 122),(R u122 (R u105 Z2165 105) 122)⟩,⟨Z3158,(R Z7673 u85 85),Z3158,Z3158⟩⟩,⟨⟨Z659,Z4522,Z659,Z659⟩,⟨(R u96 Z1603 96),Z6606,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2348,(R Z7206 u82 82),Z2348,Z2348⟩,Z3433⟩,⟨⟨Z897,Z4932,Z897,Z897⟩,⟨Z1847,Z6809,Z1847,Z1847⟩,⟨(R u113 Z2514 113),Z7364,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3665⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34303 ok34303)
