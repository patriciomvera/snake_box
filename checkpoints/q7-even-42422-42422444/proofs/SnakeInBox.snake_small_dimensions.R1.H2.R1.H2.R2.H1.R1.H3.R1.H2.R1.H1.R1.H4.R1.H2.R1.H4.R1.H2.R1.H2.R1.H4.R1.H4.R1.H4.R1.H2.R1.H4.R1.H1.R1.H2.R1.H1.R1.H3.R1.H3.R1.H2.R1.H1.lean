import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s41487 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3457321) (lf 108856349081620) (lf 2113540)) (node (lf 98967590576290) (lf 1144016570873266234) (lf 98967590576290) (lf 98967590576290)) (node (lf 1712329) (lf 7600869301964008489006) (lf 1712329) (lf 1712329)) (node (lf 729169) (lf 141301337702442) (lf 729169) (lf 729169))) (node (node (lf 43433863553039) (lf 3539291) (lf 9224317875248083648534) (lf 43433863553039)) (node (lf 3288719405) (lf 7526983229984559317008) (lf 3288719405) (lf 3288719405)) (node (lf 131406606491847) (lf 9372026963314640552008) (lf 131406606491847) (lf 131406606491847)) (node (lf 69826572574799) (lf 675614713446580232) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1252030385236410391) (lf 927831143100301328) (lf 9224317882944665042980) (lf 1252030385236410391)) (node (lf 12416639145) (lf 8043591147639215128600) (lf 12416639145) (lf 12416639145)) (node (lf 1098999269854716114) (lf 1157536164304470028) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16712114361) (lf 6051207673089068548108) (lf 16712114361) (lf 16712114361))) (node (node (lf 33537051025429) (lf 927833893154439208) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819292319) (lf 9372026939125384740892) (lf 12819292319) (lf 12819292319)) (node (lf 138003676356819) (lf 945844442500841494) (lf 138003676356819) (lf 138003676356819)) (node (lf 3285391) (lf 9002704740385986658318) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40134926082057) (lf 3227955) (lf 1126008766681628692) (lf 40134926082057)) (node (lf 101716168319113) (lf 963883580894396494) (lf 101716168319113) (lf 101716168319113)) (node (lf 1053962173398221003) (lf 9298086850338686091310) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 2105553) (lf 945866977925742625) (lf 2105553) (lf 2105553))) (node (node (lf 783713206245908618) (lf 3342703) (lf 1071941381091803162) (lf 783713206245908618)) (node (lf 16174686381) (lf 8043591143241168617488) (lf 16174686381) (lf 16174686381)) (node (lf 7583965261) (lf 9372081014206750490710) (lf 7583965261) (lf 7583965261)) (node (lf 8855513644349823500462) (lf 7305649318299359805448) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 963870386419859607) (lf 900809545872900120) (lf 1071967769371164710) (lf 963870386419859607)) (node (lf 8254873643) (lf 6862900449926877265948) (lf 8254873643) (lf 8254873643)) (node (lf 122609976533143) (lf 88520215805966) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204578857179) (lf 7305649320498383061004) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 17044242358287) (lf 1080958479508570156) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564833) (lf 9371729702649489375262) (lf 1564833) (lf 1564833)) (node (lf 6241869909) (lf 909811792090505242) (lf 6241869909) (lf 6241869909)) (node (lf 3244301) (lf 1125977980355788814) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10403045515) (lf 3211591) (lf 9224065673668950442006) (lf 10403045515)) (node (lf 24741897609229) (lf 1080983768276009050) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980237) (lf 9372026952319524274228) (lf 13758980237) (lf 13758980237)) (node (lf 16175128777) (lf 5682227753418909384712) (lf 16175128777) (lf 16175128777))) (node (node (lf 114908697059465) (lf 3473785) (lf 9002920919765170602010) (lf 114908697059465)) (node (lf 93091568025198314593222676) (lf 5829873772398985314328) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728595) (lf 141296371138568) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 1071931485487185928) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269787) (lf 900809546141335580) (lf 1098989367538040874) (lf 1269787)) (node (lf 8389107771) (lf 7895981168451274506268) (lf 8389107771) (lf 8389107771)) (node (lf 8120901657) (lf 1098956383061966862) (lf 8120901657) (lf 8120901657)) (node (lf 139105067245757) (lf 1098955282677317644) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 122608365592719) (lf 819754099167117364) (lf 122608365592719) (lf 122608365592719)) (node (lf 1671368) (lf 7600977379558972555294) (lf 1671368) (lf 1671368)) (node (lf 14832803997) (lf 90168610865188) (lf 14832803997) (lf 14832803997)) (node (lf 3162391) (lf 8781596013080202592270) (lf 3162391) (lf 3162391)))) (node (node (node (lf 112709673787531) (lf 3490125) (lf 891795194289405974) (lf 112709673787531)) (node (lf 25841409253391) (lf 7600743184681767469072) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197556239) (lf 9372026953419035902006) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846282987) (lf 8781289765007005958152) (lf 16846282987) (lf 16846282987))) (node (node (lf 46730922074117) (lf 3359103) (lf 909817289648717860) (lf 46730922074117)) (node (lf 104465954168982) (lf 7526983234382605828120) (lf 104465954168982) (lf 104465954168982)) (node (lf 1089988771796639890) (lf 639588115115261964) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1135043461982863572) (lf 639588115719241740) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 120407060603019) (lf 900809546275553310) (lf 8781596046065551425610) (lf 120407060603019)) (node (lf 16980091037) (lf 7527109337371195686940) (lf 16980091037) (lf 16980091037)) (node (lf 67626206978075) (lf 130852689133588) (lf 67626206978075) (lf 67626206978075)) (node (lf 1153061708313116862) (lf 5682272792713718054926) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1351717) (lf 954863187500105782) (lf 1351717) (lf 1351717)) (node (lf 126458200129735) (lf 8043618178033072422952) (lf 126458200129735) (lf 126458200129735)) (node (lf 14967070935) (lf 141300800765990) (lf 14967070935) (lf 14967070935)) (node (lf 3473693) (lf 84665214124052) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 10872832138) (lf 3244331) (lf 134148203528212) (lf 10872832138)) (node (lf 161631296618535) (lf 963880282359513160) (lf 161631296618535) (lf 161631296618535)) (node (lf 1646729) (lf 9150404811357684154414) (lf 1646729) (lf 1646729)) (node (lf 1827037) (lf 141303619682346) (lf 1827037) (lf 1827037))) (node (node (lf 1216014783430656015) (lf 3440993) (lf 738675003834531866) (lf 1216014783430656015)) (node (lf 3288703017) (lf 8043492064049366286352) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125297862) (lf 9372026965513663807564) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1648386740367253582) (lf 8781325793804024987656) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 87421443301523) (lf 1080953530431176720) (lf 108856349114406) (lf 87421443301523)) (node (lf 12416622745) (lf 8043618169236979400728) (lf 12416622745) (lf 12416622745)) (node (lf 47834326425623) (lf 1157555955514064908) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056315) (lf 7453160222693544607756) (lf 2056315) (lf 2056315))) (node (node (lf 51131384569883) (lf 1080956280485314600) (lf 51131384569883) (lf 51131384569883)) (node (lf 17114325151) (lf 8043537107742221467678) (lf 17114325151) (lf 17114325151)) (node (lf 138003676356763) (lf 1157559254720086038) (lf 138003676356763) (lf 138003676356763)) (node (lf 3350935) (lf 7305649321597894688782) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92919001391241) (lf 3391797) (lf 1126010965704917012) (lf 92919001391241)) (node (lf 12416524425) (lf 1135020366734786638) (lf 12416524425) (lf 12416524425)) (node (lf 1053962173398212746) (lf 8855419035764380090414) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1990887) (lf 1098989367538040865) (lf 1990887) (lf 1990887))) (node (node (lf 927837191354310794) (lf 3457393) (lf 909811792090578970) (lf 927837191354310794)) (node (lf 8855234388183685070992) (lf 8043618164838932889616) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7583965201) (lf 9372063014101892137072) (lf 7583965201) (lf 7583965201)) (node (lf 1974385) (lf 9002749773083725561864) (lf 1974385) (lf 1974385))) (node (node (lf 31337759301653) (lf 981874339165716504) (lf 1098993765584617510) (lf 31337759301653)) (node (lf 138001394393243) (lf 7822131141761518780444) (lf 138001394393243) (lf 138001394393243)) (node (lf 972895731106496662) (lf 891790796242821134) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 9372081034555501134042) (lf 9002749775282748817420) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 86441664234464075638292494) (lf 810743601377476654) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1548449) (lf 7896017198347805163550) (lf 1548449) (lf 1548449)) (node (lf 6241820749) (lf 1157540563290570778) (lf 6241820749) (lf 6241820749)) (node (lf 3260687) (lf 1071934784022069262) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1155085) (lf 3342663) (lf 7453223278585886048278) (lf 1155085)) (node (lf 11879686309) (lf 1117024659922944112) (lf 11879686309) (lf 11879686309)) (node (lf 14027432077) (lf 8043618185729653817398) (lf 14027432077) (lf 14027432077)) (node (lf 16712081609) (lf 7305541231908302716936) (lf 16712081609) (lf 16712081609))) (node (node (lf 114910844559497) (lf 3219847) (lf 9224317877447106904090) (lf 114910844559497)) (node (lf 134153036562613) (lf 6715317487938654404632) (lf 134153036562613) (lf 134153036562613)) (node (lf 185823237144659) (lf 141296371286024) (lf 185823237144659) (lf 185823237144659)) (node (lf 8389599349) (lf 8781541966586139164680) (lf 8389599349) (lf 8389599349))) (node (node (lf 50031738740763) (lf 963859940924637212) (lf 1099009158747635754) (lf 50031738740763)) (node (lf 4094009373) (lf 7600842270470639566876) (lf 4094009373) (lf 4094009373)) (node (lf 14564384921) (lf 88520752545812) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513900345000124) (lf 9002902897670079692812) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8191210140627843104910) (lf 927840490224205876) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 47834058006599) (lf 8855364983772758523934) (lf 47834058006599) (lf 47834058006599)) (node (lf 9298154428528259072156) (lf 1098968476816801825) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3326231) (lf 9224443971639603740686) (lf 3326231) (lf 3326231)))) (node (node (node (lf 95118293082253) (lf 3162451) (lf 1098960780235456534) (lf 95118293082253)) (node (lf 61026049777679) (lf 6420169578360718196752) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858300615) (lf 8043699252721969889338) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175161517) (lf 693629111150739464) (lf 16175161517) (lf 16175161517))) (node (node (lf 46732801187861) (lf 3539327) (lf 1125990074983727140) (lf 46732801187861)) (node (lf 1515577) (lf 8043492068447412797464) (lf 1515577) (lf 1515577)) (node (lf 48933972369429) (lf 725162012774154252) (lf 48933972369429) (lf 48933972369429)) (node (lf 1135043461982617780) (lf 9224011624975863758860) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 102815008776331) (lf 963859941058854942) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228341791) (lf 9150422815860589019164) (lf 4228341791) (lf 4228341791)) (node (lf 67626072694859) (lf 725164212468531222) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056889) (lf 7305586271203111387150) (lf 1056889) (lf 1056889))) (node (node (lf 29139809902597) (lf 1116992774085738550) (lf 29139809902597) (lf 29139809902597)) (node (lf 48933166964745) (lf 7527055302971760164908) (lf 48933166964745) (lf 48933166964745)) (node (lf 14967038159) (lf 141303216980006) (lf 14967038159) (lf 14967038159)) (node (lf 3440927) (lf 1071941381091704852) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1409392645) (lf 3391789) (lf 115454224187412) (lf 1409392645)) (node (lf 26940786663461) (lf 1135017068199903304) (lf 26940786663461) (lf 26940786663461)) (node (lf 50033081294923) (lf 8855274920576303972398) (lf 50033081294923) (lf 50033081294923)) (node (lf 1826977) (lf 1157536168196784198) (lf 1826977) (lf 1826977))) (node (node (lf 113809185431691) (lf 3539297) (lf 7748371185964799000602) (lf 113809185431691)) (node (lf 7583703081) (lf 7600833256674315042832) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125265038) (lf 9298239990318203011150) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735727) (lf 693629111956094984) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 118208171548823) (lf 734172511369134104) (lf 134148203560998) (lf 118208171548823)) (node (lf 16711622809) (lf 8043744270026546003992) (lf 16711622809) (lf 16711622809)) (node (lf 6376054807) (lf 88520215658510) (lf 6376054807) (lf 6376054807)) (node (lf 69827243499579) (lf 6051225687487578062860) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 103914386186381) (lf 783720904101576748) (lf 103914386186381) (lf 103914386186381)) (node (lf 499745) (lf 7600833264370896437278) (lf 499745) (lf 499745)) (node (lf 138003407790235) (lf 88521021112346) (lf 138003407790235) (lf 138003407790235)) (node (lf 3514795) (lf 9002749776382260445198) (lf 3514795) (lf 3514795)))) (node (node (node (lf 92369178460297) (lf 3375425) (lf 1099009158747635732) (lf 92369178460297)) (node (lf 1342104577880981547) (lf 1117009266760155220) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 12249052440094493458444) (lf 9372080992216517935150) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1990819) (lf 1098993765584617505) (lf 1990819) (lf 1990819))) (node (node (lf 26939175854089) (lf 3211639) (lf 1125984577425588250) (lf 26939175854089)) (node (lf 20535787572) (lf 7600977371862391160848) (lf 20535787572) (lf 20535787572)) (node (lf 14027448465) (lf 88520082333708) (lf 14027448465) (lf 14027448465)) (node (lf 1657395039200477232) (lf 909801896485896200) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 84628054252200188107194376) (lf 1144003925751349272) (lf 1126034055449444390) (lf 84628054252200188107194376)) (node (lf 1126004373065261210) (lf 9150296715071022415900) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973401673) (lf 909815644944941070) (lf 5973401673) (lf 5973401673)) (node (lf 9372076526007534436538) (lf 909804095509151756) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 87421577519247) (lf 927837191689322542) (lf 87421577519247) (lf 87421577519247)) (node (lf 2105529) (lf 7896026205547059920926) (lf 2105529) (lf 2105529)) (node (lf 6241755165) (lf 1157559254988521498) (lf 6241755165) (lf 6241755165)) (node (lf 3440913) (lf 7748524301755060109326) (lf 3440913) (lf 3440913)))) (node (node (node (lf 42334217707533) (lf 3539273) (lf 9224110709665224228886) (lf 42334217707533)) (node (lf 11611185293) (lf 1144050655733727352) (lf 11611185293) (lf 11611185293)) (node (lf 1679501) (lf 9371846809433940754486) (lf 1679501) (lf 1679501)) (node (lf 136355549855944) (lf 9224002615577585745928) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 10403111059) (lf 3342715) (lf 90162772361252) (lf 10403111059)) (node (lf 1499191) (lf 7600761203478323494936) (lf 1499191) (lf 1499191)) (node (lf 133605092925651) (lf 909815644542287880) (lf 133605092925651) (lf 133605092925651)) (node (lf 66528305913909) (lf 9002920909869565952008) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1270064576834289691) (lf 1134996726765027356) (lf 9002920943954426413126) (lf 1270064576834289691)) (node (lf 12685107373) (lf 7379508363183486566428) (lf 12685107373) (lf 12685107373)) (node (lf 16711885001) (lf 90170758299668) (lf 16711885001) (lf 16711885001)) (node (lf 115457138711704186097745982) (lf 693632409685622798) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 270365) (lf 1080962877555081268) (lf 270365) (lf 270365)) (node (lf 179226167279687) (lf 9150566932148176764958) (lf 179226167279687) (lf 179226167279687)) (node (lf 8523604059) (lf 2818883617) (lf 8523604059) (lf 8523604059)) (node (lf 3490073) (lf 82466190835732) (lf 3490073) (lf 3490073)))) (node (node (node (lf 774704907479523466) (lf 3293523) (lf 8781541974282720559126) (lf 774704907479523466)) (node (lf 131404458745999) (lf 7895909104260166680592) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858267791) (lf 8043735281518988918842) (lf 114912858267791) (lf 114912858267791)) (node (lf 16174915757) (lf 891787497707831304) (lf 16174915757) (lf 16174915757))) (node (node (lf 10182981059645553180693) (lf 756694357259911184) (lf 9002902910864219226148) (lf 10182981059645553180693)) (node (lf 8120639543) (lf 7895981166252251250712) (lf 8120639543) (lf 8120639543)) (node (lf 12544308438262711230484) (lf 88520081588236) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 8523538487) (lf 76968364245004) (lf 8523538487) (lf 8523538487))) (node (node (lf 6862900449933387776138) (lf 1144003926154002462) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4228243487) (lf 8043699236229295472668) (lf 4228243487) (lf 4228243487)) (node (lf 104576584825608357357961242) (lf 141297310810134) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105593) (lf 9224047654872394416142) (lf 2105593) (lf 2105593))) (node (node (lf 3557138469) (lf 918836589504331834) (lf 3557138469) (lf 3557138469)) (node (lf 14564270279) (lf 9371765739143089799212) (lf 14564270279) (lf 14564270279)) (node (lf 14966972575) (lf 108856349114401) (lf 14966972575) (lf 14966972575)) (node (lf 3309861) (lf 90162772344852) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 40133852209157) (lf 3457327) (lf 909835981346619412) (lf 40133852209157)) (node (lf 31338833174537) (lf 1117004868713644108) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410416455883) (lf 9371864819434403758126) (lf 120410416455883) (lf 120410416455883)) (node (lf 1810593) (lf 1098987171535028294) (lf 1810593) (lf 1810593))) (node (node (lf 96217938911371) (lf 3244399) (lf 84665214222362) (lf 96217938911371)) (node (lf 11879702673) (lf 7600842263873569800208) (lf 11879702673) (lf 11879702673)) (node (lf 5436465225) (lf 9372026969911710318676) (lf 5436465225) (lf 5436465225)) (node (lf 131407143362735) (lf 9002704737087451774984) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 118209782210711) (lf 783715955561054232) (lf 1071965570347876390) (lf 118209782210711)) (node (lf 67624059232283) (lf 6346391615862070296604) (lf 67624059232283) (lf 67624059232283)) (node (lf 119311441649815) (lf 693632416597884942) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204713140467) (lf 9002704739286475030540) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 990895282853224602) (lf 900814494413422636) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 96718788214909369626001440) (lf 7600842271570151194654) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9224371956933029609626) (lf 141297579278362) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211529) (lf 909805195020779534) (lf 3211529) (lf 3211529)))) (node (node (node (lf 900812294652559497) (lf 3506497) (lf 693636808805924886) (lf 900812294652559497)) (node (lf 1417261) (lf 1080981569252753494) (lf 1417261) (lf 1417261)) (node (lf 14027432139) (lf 8043618184630142189620) (lf 14027432139) (lf 14027432139)) (node (lf 1958119) (lf 1157562559563251828) (lf 1958119) (lf 1958119))) (node (node (lf 82209907429036952849055752) (lf 3342711) (lf 9002902905366661087258) (lf 82209907429036952849055752)) (node (lf 3557072917) (lf 9298140877041540218896) (lf 3557072917) (lf 3557072917)) (node (lf 16174948553) (lf 1157502079175065608) (lf 16174948553) (lf 16174948553)) (node (lf 16175194321) (lf 1125974681820905480) (lf 16175194321) (lf 16175194321))) (node (node (lf 972865490711134344) (lf 783715955829489692) (lf 1098987168514752554) (lf 972865490711134344)) (node (lf 1548349) (lf 6862945485923151052828) (lf 1548349) (lf 1548349)) (node (lf 8120901717) (lf 1071934784021995534) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672658288700) (lf 891789696731267084) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122606218076303) (lf 1080959579020197934) (lf 122606218076303) (lf 122606218076303)) (node (lf 9445588753034933305504) (lf 8855274911780210950174) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980353243) (lf 1157562553523453978) (lf 16980353243) (lf 16980353243)) (node (lf 3178773) (lf 7748542316153569624078) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9887797121270329483268) (lf 3293515) (lf 945838390623125526) (lf 9887797121270329483268)) (node (lf 26941189349415) (lf 6346364587667236257808) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535523139599) (lf 9150512902146787754038) (lf 44535523139599) (lf 44535523139599)) (node (lf 136355549610152) (lf 639585916427550728) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 15944596496389) (lf 3441021) (lf 1071946878649942052) (lf 15944596496389)) (node (lf 450583) (lf 6346391613663047041048) (lf 450583) (lf 450583)) (node (lf 133605361377491) (lf 1071945231127920648) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028053) (lf 5534662810227242549260) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 120407194837147) (lf 783715955963707422) (lf 9224317901636362715206) (lf 120407194837147)) (node (lf 12685058205) (lf 9371756723147742019612) (lf 12685058205) (lf 12685058205)) (node (lf 1794139) (lf 108862456250388) (lf 1794139) (lf 1794139)) (node (lf 1153061709118554334) (lf 891790796242714638) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 1319069) (lf 837769597188259894) (lf 1319069) (lf 1319069)) (node (lf 127008023060679) (lf 9372080983420424912926) (lf 127008023060679) (lf 127008023060679)) (node (lf 6376054815) (lf 108862456250406) (lf 6376054815) (lf 6376054815)) (node (lf 3277083) (lf 1098960780235292692) (lf 3277083) (lf 3277083)))) (node (node (node (lf 918828892453732493) (lf 3539285) (lf 8781559988681230073878) (lf 918828892453732493)) (node (lf 1071961176731410574) (lf 6420178585559972954128) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 113813078204559) (lf 9298140900131284402234) (lf 113813078204559) (lf 113813078204559)) (node (lf 131957100478636) (lf 1098953083653881864) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 30238650343447) (lf 819744752043212816) (lf 9002920925262728740900) (lf 30238650343447)) (node (lf 3825541145) (lf 6862999526919656341528) (lf 3825541145) (lf 3825541145)) (node (lf 134705007206611) (lf 141296639754252) (lf 134705007206611) (lf 134705007206611)) (node (lf 205617130815542) (lf 945832893064839180) (lf 205617130815542) (lf 205617130815542))) (node (node (lf 8043618171440365453450) (lf 819747502097350696) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819325103) (lf 8855419025868775440412) (lf 12819325103) (lf 12819325103)) (node (lf 121510733439131) (lf 891795194289332246) (lf 121510733439131) (lf 121510733439131)) (node (lf 3219847) (lf 7305604285601620901902) (lf 3219847) (lf 3219847))) (node (node (lf 99517413531813) (lf 981886984287633466) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912455614601) (lf 8855364991469339918380) (lf 114912455614601) (lf 114912455614601)) (node (lf 778329) (lf 111061479538730) (lf 778329) (lf 778329)) (node (lf 3260711) (lf 1071946878649925652) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 1204363) (lf 3506473) (lf 111055640772628) (lf 1204363)) (node (lf 30239724216359) (lf 918844286085726280) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027399305) (lf 6863008546213539004462) (lf 14027399305) (lf 14027399305)) (node (lf 729121) (lf 130852689133610) (lf 729121) (lf 729121))) (node (node (lf 43433863667727) (lf 3318163) (lf 9003083047152732979222) (lf 43433863667727)) (node (lf 3288719401) (lf 7600770206279531741200) (lf 3288719401) (lf 3288719401)) (node (lf 122609439662223) (lf 9372081006510169096264) (lf 122609439662223) (lf 122609439662223)) (node (lf 69826572574767) (lf 675614713715015688) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1252047977422454807) (lf 954852740864573456) (lf 9003083054849314373668) (lf 1252047977422454807)) (node (lf 12416639129) (lf 7379517368183718068248) (lf 12416639129) (lf 12416639129)) (node (lf 1761367) (lf 945844441829752844) (lf 1761367) (lf 1761367)) (node (lf 136905641107641) (lf 675616912469835788) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 51129237069845) (lf 954855490918711336) (lf 51129237069845) (lf 51129237069845)) (node (lf 17114325175) (lf 9372080982320913285148) (lf 17114325175) (lf 17114325175)) (node (lf 122610245066907) (lf 1071945232067444758) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293443) (lf 9224065669270903930894) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9740061028098951421956) (lf 3277107) (lf 945866977925742612) (lf 9740061028098951421956)) (node (lf 12416524453) (lf 981897979403911246) (lf 12416524453) (lf 12416524453)) (node (lf 981897982156300426) (lf 9371873826633658515502) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1712289) (lf 945866983227408458) (lf 1712289) (lf 1712289))) (node (node (lf 927828394321764490) (lf 3375473) (lf 1098962979258679322) (lf 927828394321764490)) (node (lf 11879653521) (lf 7379517363785671557136) (lf 11879653521) (lf 11879653521)) (node (lf 5436448785) (lf 9372026973210245202010) (lf 5436448785) (lf 5436448785)) (node (lf 9372026984762365821102) (lf 7453223270889304653832) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 963870386419851410) (lf 927831143637172248) (lf 1098989367538040870) (lf 963870386419851410)) (node (lf 8254873627) (lf 7379409283991684235292) (lf 8254873627) (lf 8254873627)) (node (lf 999917878962176198) (lf 141296773939214) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 140204578857147) (lf 7453223273088327909388) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 52228882915351) (lf 1116987276527599660) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105535) (lf 6715425577628246376478) (lf 2105535) (lf 2105535)) (node (lf 6241869901) (lf 909815645750247450) (lf 6241869901) (lf 6241869901)) (node (lf 3326221) (lf 891790796242894862) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13624270987) (lf 3227975) (lf 738672804811276310) (lf 13624270987)) (node (lf 33538124898317) (lf 1117012565295038554) (lf 33538124898317) (lf 33538124898317)) (node (lf 14832738507) (lf 9372080995515052818484) (lf 14832738507) (lf 14832738507)) (node (lf 16175128745) (lf 6051162634893771505672) (lf 16175128745) (lf 16175128745))) (node (node (lf 114910844559503) (lf 3506553) (lf 9224281848650087874586) (lf 114910844559503)) (node (lf 134702591025317) (lf 6346382606463792283672) (lf 134702591025317) (lf 134702591025317)) (node (lf 50033618231379) (lf 725162012505718792) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315731) (lf 1098953083654062088) (lf 16846315731) (lf 16846315731))) (node (node (lf 32437673631771) (lf 918823944650850332) (lf 1126010965704917034) (lf 32437673631771)) (node (lf 4094074925) (lf 8043555121041219354652) (lf 4094074925) (lf 4094074925)) (node (lf 14564384981) (lf 1157559254183215118) (lf 14564384981) (lf 14564384981)) (node (lf 16980599005) (lf 1125976880844193804) (lf 16980599005) (lf 16980599005))) (node (node (lf 7010483411371519295630) (lf 837768497676632116) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1736904) (lf 7896125284738862252062) (lf 1736904) (lf 1736904)) (node (lf 16980353229) (lf 909817295487451172) (lf 16980353229) (lf 16980353229)) (node (lf 3211543) (lf 9002956941965119864846) (lf 3211543) (lf 3211543)))) (node (node (node (lf 95118293049483) (lf 3359055) (lf 909809593067323414) (lf 95118293049483)) (node (lf 61026049810471) (lf 7895891089861657165840) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197523471) (lf 9372062982216054931510) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943819) (lf 9002650693891923230728) (lf 16040943819) (lf 16040943819))) (node (node (lf 46732801155093) (lf 3383707) (lf 945846087204552740) (lf 46732801155093)) (node (lf 12349530262) (lf 7600770210677578252312) (lf 12349530262) (lf 12349530262)) (node (lf 1089990970819895442) (lf 725157614727577612) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 1135043461982863540) (lf 7305550241306580729868) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 120409073885339) (lf 918823944785068062) (lf 9002956974950468698186) (lf 120409073885339)) (node (lf 1564735) (lf 7822257242551085383708) (lf 1564735) (lf 1564735)) (node (lf 52232909905995) (lf 141303216979988) (lf 52232909905995) (lf 52232909905995)) (node (lf 2105473) (lf 6051207674188580175886) (lf 2105473) (lf 2105473))) (node (node (lf 29140078370853) (lf 963870386754863158) (lf 29140078370853) (lf 29140078370853)) (node (lf 126458200178887) (lf 9372026945722454507560) (lf 126458200178887) (lf 126458200178887)) (node (lf 14967070927) (lf 115459526115366) (lf 14967070927) (lf 14967070927)) (node (lf 3490077) (lf 891797393312530452) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 872488965) (lf 3260715) (lf 137447141064724) (lf 872488965)) (node (lf 161631833489447) (lf 981894680869027912) (lf 161631833489447) (lf 161631833489447)) (node (lf 14027399305) (lf 9371765740242601426990) (lf 14027399305) (lf 14027399305)) (node (lf 1827033) (lf 141304022384682) (lf 1827033) (lf 1827033))) (node (node (lf 1216014783430770703) (lf 3473761) (lf 738675004102967322) (lf 1216014783430770703)) (node (lf 3288702993) (lf 9297870661063897497616) (lf 3288702993) (lf 3288702993)) (node (lf 8191291231262545068174) (lf 9372062994310682837068) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1648379043718479918) (lf 9002686722688942260232) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 100615582834835) (lf 1116982327450206224) (lf 111055640805414) (lf 100615582834835)) (node (lf 16711622837) (lf 7896125281440327368728) (lf 16711622837) (lf 16711622837)) (node (lf 5839151127) (lf 1098966829160628236) (lf 5839151127) (lf 5839151127)) (node (lf 69827377979483) (lf 8781325796003048243212) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 85837127663781805736280084) (lf 1116985077504344104) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9371806279240076607646) (lf 6420241643651337650206) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 138003407855819) (lf 1125988427595989014) (lf 138003407855819) (lf 138003407855819)) (node (lf 3416479) (lf 7453223274187839537166) (lf 3416479) (lf 3416479)))) (node (node (node (lf 110511187435657) (lf 3359035) (lf 1071972167417741332) (lf 110511187435657)) (node (lf 828759099802157192) (lf 1144027565989544014) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1679437) (lf 9371927869829187059758) (lf 1679437) (lf 1679437)) (node (lf 1892515) (lf 1157559258209747018) (lf 1892515) (lf 1892515))) (node (node (lf 1187857) (lf 3482023) (lf 945840589646413850) (lf 1187857)) (node (lf 3959873589) (lf 9297996761853464100880) (lf 3959873589) (lf 3959873589)) (node (lf 14027448525) (lf 9372081028500401651824) (lf 14027448525) (lf 14027448525)) (node (lf 1657395039200723024) (lf 9224110701968642834440) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 48929945346069) (lf 1080953530968047640) (lf 1126015363751493670) (lf 48929945346069)) (node (lf 138001528610971) (lf 7895918118056491204636) (lf 138001528610971) (lf 138001528610971)) (node (lf 999917878962077846) (lf 891801246435426318) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 9372081034555501134010) (lf 9224110704167666089996) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 86441664369572614550798358) (lf 819750800632234030) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105533) (lf 8043591150937750011934) (lf 2105533) (lf 2105533)) (node (lf 8389369941) (lf 1071945232335880218) (lf 8389369941) (lf 8389369941)) (node (lf 3293455) (lf 1098956382188945422) (lf 3293455) (lf 3293455)))) (node (node (node (lf 24740152582149) (lf 3424585) (lf 7748371183765775745046) (lf 24740152582149)) (node (lf 11879686285) (lf 1135039058432458864) (lf 11879686285) (lf 11879686285)) (node (lf 14027432077) (lf 8855274924974350483510) (lf 14027432077) (lf 14027432077)) (node (lf 16712081577) (lf 7453115184498247565320) (lf 16712081577) (lf 16712081577))) (node (node (lf 7674638256168252850316) (lf 3244411) (lf 9003083049351756234778) (lf 7674638256168252850316)) (node (lf 134152768102564) (lf 6862891440528599253016) (lf 134152768102564) (lf 134152768102564)) (node (lf 185823505580115) (lf 88519813185544) (lf 185823505580115) (lf 185823505580115)) (node (lf 68727597867093) (lf 9224263824355973709832) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1270046982769180699) (lf 981874339434151964) (lf 1126030756914511914) (lf 1270046982769180699)) (node (lf 8389107757) (lf 8855220867485170778140) (lf 8389107757) (lf 8389107757)) (node (lf 14564368585) (lf 141297310679060) (lf 14564368585) (lf 14564368585)) (node (lf 2089087) (lf 9224263826554996965388) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140627843072142) (lf 954862087988478004) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1468220762757857351) (lf 9371873817837565493278) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1826911) (lf 1098968477689872420) (lf 1826911) (lf 1826911)) (node (lf 3375385) (lf 9224470993237368012814) (lf 3375385) (lf 3375385)))) (node (node (node (lf 112710479126669) (lf 3195219) (lf 1125982378402332694) (lf 112710479126669)) (node (lf 91277957943850287122169870) (lf 6641530507245635469328) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405666967755) (lf 9371864826031473524794) (lf 131405666967755) (lf 131405666967755)) (node (lf 16980467917) (lf 738665108095533064) (lf 16980467917) (lf 16980467917))) (node (node (lf 46732801122309) (lf 734170311808974864) (lf 7453376408669798318116) (lf 46732801122309)) (node (lf 3825655861) (lf 9150296712871999160344) (lf 3825655861) (lf 3825655861)) (node (lf 51132995624981) (lf 1157507577001721868) (lf 51132995624981) (lf 51132995624981)) (node (lf 8523817047) (lf 675616911396077580) (lf 8523817047) (lf 8523817047))) (node (node (lf 120407194820747) (lf 981874339568369694) (lf 120407194820747) (lf 120407194820747)) (node (lf 8523341883) (lf 9297996768450533867548) (lf 8523341883) (lf 8523341883)) (node (lf 50033349713947) (lf 738678859641421846) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056881) (lf 7453160223793056235534) (lf 1056881) (lf 1056881))) (node (node (lf 3557105701) (lf 1135007172595253302) (lf 3557105701) (lf 3557105701)) (node (lf 12101460473106039095304) (lf 7600842279266732589100) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 17114587351) (lf 134151224066086) (lf 17114587351) (lf 17114587351)) (node (lf 3473695) (lf 1098962979258581012) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 2483134469) (lf 3457325) (lf 130849266024468) (lf 2483134469)) (node (lf 31338833174565) (lf 1144024267454660680) (lf 31338833174565) (lf 31338833174565)) (node (lf 181424653697099) (lf 9150422825756193669166) (lf 181424653697099) (lf 181424653697099)) (node (lf 1810649) (lf 945864784204152902) (lf 1810649) (lf 1810649))) (node (node (lf 96217938927759) (lf 3391845) (lf 8781388854094412939290) (lf 96217938927759)) (node (lf 7583703057) (lf 7895981161854204739600) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092016033906830) (lf 9372026966613175435342) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507191861423) (lf 693629112224530440) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 118209782161559) (lf 734173610880778264) (lf 137447141097510) (lf 118209782161559)) (node (lf 9150418326558640242840) (lf 9372026936926361485336) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 5839052823) (lf 141296773791758) (lf 5839052823) (lf 5839052823)) (node (lf 1702429936701104218) (lf 693631310979350540) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 121506572230797) (lf 810742501865848876) (lf 121506572230797) (lf 121506572230797)) (node (lf 466993) (lf 8043555122140730982430) (lf 466993) (lf 466993)) (node (lf 9224371956933029675210) (lf 141297579245594) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3547567) (lf 9224110705267177717774) (lf 3547567) (lf 3547567)))) (node (node (node (lf 109961364504713) (lf 3408193) (lf 1126034055449444372) (lf 109961364504713)) (node (lf 163830319906859) (lf 1135023665269669972) (lf 163830319906859) (lf 163830319906859)) (node (lf 12249052440094493458444) (lf 7896026217641687826484) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 133056612319394) (lf 1126015363751493665) (lf 133056612319394) (lf 133056612319394))) (node (node (lf 44531361882121) (lf 3252619) (lf 7453376403172240179226) (lf 44531361882121)) (node (lf 20535787574) (lf 7896125277042280857616) (lf 20535787574) (lf 20535787574)) (node (lf 14027432137) (lf 88520216551438) (lf 14027432137) (lf 14027432137)) (node (lf 1974511) (lf 945830694041731080) (lf 1974511) (lf 1974511))) (node (node (lf 119307280507017) (lf 734173611149213724) (lf 909835981346619434) (lf 119307280507017)) (node (lf 1126004373065261210) (lf 9297870667660967264284) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8120901719) (lf 1157536164438687758) (lf 8120901719) (lf 8120901719)) (node (lf 2072701) (lf 945832893064986636) (lf 2072701) (lf 2072701))) (node (node (lf 105014032031895) (lf 954858789453594670) (lf 105014032031895) (lf 105014032031895)) (node (lf 1450145) (lf 7527109338470707314718) (lf 1450145) (lf 1450145)) (node (lf 8389369885) (lf 1125984577425514522) (lf 8389369885) (lf 8389369885)) (node (lf 3457297) (lf 8781541969884674048014) (lf 3457297) (lf 3457297)))) (node (node (node (lf 42333143932933) (lf 3195211) (lf 82466190966806) (lf 42333143932933)) (node (lf 12684992653) (lf 1144052854756982908) (lf 12684992653) (lf 12684992653)) (node (lf 14832738445) (lf 9371864823832450269238) (lf 14832738445) (lf 14832738445)) (node (lf 136355549855912) (lf 639585915219591176) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 14161207443) (lf 3375485) (lf 891802890870767652) (lf 14161207443)) (node (lf 3825655847) (lf 7895909108658213191704) (lf 3825655847) (lf 3825655847)) (node (lf 118211795902611) (lf 1157536164036034568) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727329169461) (lf 9003083039456151584776) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 87421711769747) (lf 1144003926019784732) (lf 9224281872839343685702) (lf 87421711769747)) (node (lf 12685107357) (lf 7600869292068403839004) (lf 12685107357) (lf 12685107357)) (node (lf 14564270233) (lf 90168610816020) (lf 14564270233) (lf 14564270233)) (node (lf 140204578824415) (lf 738668406630416398) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 270361) (lf 1116991674574110772) (lf 270361) (lf 270361)) (node (lf 179226167328839) (lf 9298140884738121613342) (lf 179226167328839) (lf 179226167328839)) (node (lf 6376087583) (lf 10804871206) (lf 6376087583) (lf 6376087583)) (node (lf 3522841) (lf 891795194289242132) (lf 3522841) (lf 3522841)))) (node (node (node (lf 918820095555379338) (lf 3342675) (lf 9002902903167637831702) (lf 918820095555379338)) (node (lf 104465417232526) (lf 8043483056850111528976) (lf 104465417232526) (lf 104465417232526)) (node (lf 131405666967695) (lf 9371909862027747311674) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980222125) (lf 909801896485748744) (lf 16980222125) (lf 16980222125))) (node (node (lf 10182981059645284720644) (lf 774708755769425936) (lf 9224263839749136498724) (lf 10182981059645284720644)) (node (lf 3825639465) (lf 8043555118842196099096) (lf 3825639465) (lf 3825639465)) (node (lf 14564368595) (lf 141296639721484) (lf 14564368595) (lf 14564368595)) (node (lf 205617131094102) (lf 76968632680460) (lf 205617131094102) (lf 205617131094102))) (node (node (lf 8043492070650799079562) (lf 774711505823563816) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8523341871) (lf 9371864809538799108124) (lf 8523341871) (lf 8523341871)) (node (lf 104576584825608357357895706) (lf 82466190925846) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105585) (lf 6051225688587089690638) (lf 2105585) (lf 2105585))) (node (node (lf 3020201989) (lf 927843788759089210) (lf 3020201989) (lf 3020201989)) (node (lf 1646791) (lf 8043618180232095678508) (lf 1646791) (lf 1646791)) (node (lf 17114587295) (lf 108862456250410) (lf 17114587295) (lf 17114587295)) (node (lf 3162407) (lf 891802890870751252) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 22541666230281) (lf 3506479) (lf 945864778902454292) (lf 22541666230281)) (node (lf 10920724719606218145800) (lf 1135019267223158860) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 113813212455051) (lf 7822347324439237607470) (lf 113813212455051) (lf 113813212455051)) (node (lf 1777873) (lf 1157559257941311558) (lf 1777873) (lf 1777873))) (node (node (lf 113810124955787) (lf 3260783) (lf 891797393312628762) (lf 113810124955787)) (node (lf 16174686383) (lf 8855220860888101011472) (lf 16174686383) (lf 16174686383)) (node (lf 7583965263) (lf 9372081013107238862932) (lf 7583965263) (lf 7583965263)) (node (lf 140203773255855) (lf 9224065665972369047560) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 819742003801809042) (lf 810737553325326360) (lf 1098987168514752550) (lf 819742003801809042)) (node (lf 4228341803) (lf 6420178592157042720796) (lf 4228341803) (lf 4228341803)) (node (lf 122609976631495) (lf 1157509776159227918) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204713140443) (lf 9224065668171392303116) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 8117414157133615939724) (lf 918828892922937388) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564861) (lf 7822203200455068467230) (lf 1564861) (lf 1564861)) (node (lf 9224362949183415074970) (lf 891797393312587802) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293449) (lf 945833992576614414) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9597722763) (lf 3522881) (lf 7453178242589612261398) (lf 9597722763)) (node (lf 26941055131685) (lf 1117010366271782998) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 9371864822732938641460) (lf 114912724082829) (lf 114912724082829)) (node (lf 1892551) (lf 5239505895649074839560) (lf 1892551) (lf 1892551))) (node (node (lf 79724190736521) (lf 3408249) (lf 9224263834251578359834) (lf 79724190736521)) (node (lf 7852171301) (lf 9371927853336512643088) (lf 7852171301) (lf 7852171301)) (node (lf 14027399313) (lf 725157614459142152) (lf 14027399313) (lf 14027399313)) (node (lf 1974481) (lf 891787497708011528) (lf 1974481) (lf 1974481))) (node (node (lf 972878685320454294) (lf 810737553593761820) (lf 1126008766681628714) (lf 972878685320454294)) (node (lf 4094124085) (lf 8043537106642709839900) (lf 4094124085) (lf 4094124085)) (node (lf 5973385241) (lf 1071945231530573838) (lf 5973385241) (lf 5973385241)) (node (lf 14020102025499227422780) (lf 909804095509184524) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 122608365592731) (lf 1116988376039227438) (lf 122608365592731) (lf 122608365592731)) (node (lf 14295867593) (lf 9150422816960100646942) (lf 14295867593) (lf 14295867593)) (node (lf 14832853149) (lf 90162503909409) (lf 14832853149) (lf 14832853149)) (node (lf 3227925) (lf 8781559984283183562766) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9887797121271134789636) (lf 3342667) (lf 1071939182068547606) (lf 9887797121271134789636)) (node (lf 26941189349391) (lf 6420151563962208682000) (lf 26941189349391) (lf 26941189349391)) (node (lf 61028197556295) (lf 9371900852629469298742) (lf 61028197556295) (lf 61028197556295)) (node (lf 1958123) (lf 639585916695986184) (lf 1958123) (lf 1958123))) (node (node (lf 29139004497941) (lf 3473789) (lf 1098968476816818212) (lf 29139004497941)) (node (lf 3691307031) (lf 6420178589958019465240) (lf 3691307031) (lf 3691307031)) (node (lf 133605361344659) (lf 1157555955245629448) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104933028021) (lf 5682236762817187397644) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 102814874558611) (lf 810737553727979550) (lf 9003083073541012045894) (lf 102814874558611)) (node (lf 16980091061) (lf 6863008536317934354460) (lf 16980091061) (lf 16980091061)) (node (lf 51133398278219) (lf 141300532297748) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153061709118554302) (lf 909805195020632078) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1319065) (lf 900819991971561526) (lf 1319065) (lf 1319065)) (node (lf 1035945575865450695) (lf 7600842277067709333544) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 8523604047) (lf 141300532297766) (lf 8523604047) (lf 8523604047)) (node (lf 3293467) (lf 1125982378402168852) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1171471) (lf 3359067) (lf 9002920917566147346454) (lf 1171471)) (node (lf 1071961176731410574) (lf 6641539514444890226704) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131406606491851) (lf 9371927876426256826426) (lf 131406606491851) (lf 131406606491851)) (node (lf 138554170245292) (lf 1125974681820758024) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 47830836387863) (lf 837759150552727568) (lf 9224281854147646013476) (lf 47830836387863)) (node (lf 8120639529) (lf 7600869289869380583448) (lf 8120639529) (lf 8120639529)) (node (lf 16443416787) (lf 891801246301208588) (lf 16443416787) (lf 16443416787)) (node (lf 2039929) (lf 1071933684510261260) (lf 2039929) (lf 2039929))) (node (node (lf 8043618172539877081226) (lf 837761900606865448) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325087) (lf 9150566931048665137180) (lf 12819325087) (lf 12819325087)) (node (lf 138003542139083) (lf 891801246972297238) (lf 138003542139083) (lf 138003542139083)) (node (lf 3227907) (lf 7453178238191565750286) (lf 3227907) (lf 3227907))) (node (node (lf 810742502202319010) (lf 1080966176089964602) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 14564270279) (lf 9371873825534146887724) (lf 14564270279) (lf 14564270279)) (node (lf 778273) (lf 141300800765994) (lf 778273) (lf 778273)) (node (lf 3309863) (lf 1098968476816801812) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 1335435) (lf 3522857) (lf 115454224154644) (lf 1335435)) (node (lf 1324087980348211239) (lf 927851485340483656) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1777865) (lf 7600878309163263246382) (lf 1777865) (lf 1777865)) (node (lf 663585) (lf 141303216980010) (lf 663585) (lf 663585))) (node (node (lf 1215997190170869775) (lf 3375457) (lf 9224443976037650251798) (lf 1215997190170869775)) (node (lf 3288719377) (lf 7822131135164449013776) (lf 3288719377) (lf 3288719377)) (node (lf 131405532684431) (lf 9371873843126332932172) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856700463) (lf 7305586267904576503816) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1252047979033067543) (lf 963859940119330832) (lf 9224443983734231646244) (lf 1252047979033067543)) (node (lf 16711622839) (lf 7896026202248525037592) (lf 16711622839) (lf 16711622839)) (node (lf 52232641470535) (lf 1157540562351046668) (lf 52232641470535) (lf 52232641470535)) (node (lf 16711884985) (lf 675616912738271244) (lf 16711884985) (lf 16711884985))) (node (node (lf 33537051025421) (lf 963862690173468712) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819226783) (lf 6420223629252828135454) (lf 12819226783) (lf 12819226783)) (node (lf 138003676356811) (lf 1157555956185153558) (lf 138003676356811) (lf 138003676356811)) (node (lf 3318163) (lf 738668406764765198) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205143287027277828) (lf 3309875) (lf 1071967769371164692) (lf 9740205143287027277828)) (node (lf 11342749833) (lf 1080977171206242382) (lf 11342749833) (lf 11342749833)) (node (lf 1053955576194228362) (lf 9150548926545760272430) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 9445732885817342951584) (lf 1071967772794011722) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 927837190414786698) (lf 3408241) (lf 1125984577425555482) (lf 927837190414786698)) (node (lf 16174686377) (lf 9371765723749927010320) (lf 16174686377) (lf 16174686377)) (node (lf 7583965257) (lf 9372063002007264231514) (lf 7583965257) (lf 7583965257)) (node (lf 9372026984762097385646) (lf 7748371176069194350600) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1253401) (lf 954852741401444376) (lf 1126010965704917030) (lf 1253401)) (node (lf 67623924883483) (lf 7526983236581629083676) (lf 67623924883483) (lf 67623924883483)) (node (lf 8191327264458147414166) (lf 88520215838734) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204578660539) (lf 7748371178268217606156) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 52228882915343) (lf 1135001675037114412) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548473) (lf 6862999530218191224862) (lf 1548473) (lf 1548473)) (node (lf 8389369947) (lf 1157536165243994138) (lf 8389369947) (lf 8389369947)) (node (lf 3211535) (lf 909805195020812302) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13624369291) (lf 3260743) (lf 738672805079711766) (lf 13624369291)) (node (lf 11068316686594672508940) (lf 1135026963804553306) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 13758980237) (lf 7600896327959819272246) (lf 13758980237) (lf 13758980237)) (node (lf 16711999689) (lf 630578717172793352) (lf 16711999689) (lf 16711999689))) (node (node (lf 97316510998665) (lf 3539321) (lf 8781596019677272358938) (lf 97316510998665)) (node (lf 103366442524836) (lf 6420169582758764707864) (lf 103366442524836) (lf 103366442524836)) (node (lf 1522266157846528083) (lf 725164211529007112) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 137455330025682) (lf 1125974681820938248) (lf 137455330025682) (lf 137455330025682))) (node (node (lf 50029859676187) (lf 927831143905607708) (lf 1071972167417741354) (lf 50029859676187)) (node (lf 4094074909) (lf 9297933718055750565916) (lf 4094074909) (lf 4094074909)) (node (lf 14564384969) (lf 1125988427059118094) (lf 14564384969) (lf 14564384969)) (node (lf 16980598973) (lf 7453376395475658784780) (lf 16980598973) (lf 16980598973))) (node (node (lf 8191075032088930599054) (lf 900818892459933748) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1736908) (lf 8043699237328807100446) (lf 1736908) (lf 1736908)) (node (lf 14832738461) (lf 1157536165915082788) (lf 14832738461) (lf 14832738461)) (node (lf 3277079) (lf 9224317870850037137422) (lf 3277079) (lf 3277079)))) (node (node (node (lf 112710479093899) (lf 3440975) (lf 945838390623158294) (lf 112710479093899)) (node (lf 34637770743823) (lf 8043465042451602014224) (lf 34637770743823) (lf 34637770743823)) (node (lf 100949364644900102929465358) (lf 9372080996614564446262) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250187) (lf 9224011622776840503304) (lf 16846250187) (lf 16846250187))) (node (node (lf 29139004465157) (lf 3473791) (lf 1071946878649974820) (lf 29139004465157)) (node (lf 104465954168982) (lf 7822131139562495524888) (lf 104465954168982) (lf 104465954168982)) (node (lf 1089990970954113170) (lf 88520081440780) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 1117027414004367540) (lf 8781289767206029213708) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 102815008776339) (lf 927831144039825438) (lf 9003083080138081812562) (lf 102815008776339)) (node (lf 4228341815) (lf 8043618171436002656284) (lf 4228341815) (lf 4228341815)) (node (lf 52232909840411) (lf 141303619682324) (lf 52232909840411) (lf 52232909840411)) (node (lf 1056895) (lf 675618011981463566) (lf 1056895) (lf 1056895))) (node (node (lf 24741763391493) (lf 981884785264377910) (lf 24741763391493) (lf 24741763391493)) (node (lf 1646665) (lf 9372062974519473537064) (lf 1646665) (lf 1646665)) (node (lf 17114587355) (lf 130849265991713) (lf 17114587355) (lf 17114587355)) (node (lf 3359007) (lf 909811792090447892) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1409359877) (lf 3309867) (lf 108856349114388) (lf 1409359877)) (node (lf 161631833538599) (lf 1080973872671359048) (lf 161631833538599) (lf 161631833538599)) (node (lf 14564270217) (lf 7600896323561772761134) (lf 14564270217) (lf 14564270217)) (node (lf 1827025) (lf 909835981346619425) (lf 1827025) (lf 1827025))) (node (node (lf 87420906365067) (lf 3490145) (lf 7305649328194964455450) (lf 87420906365067)) (node (lf 7583703085) (lf 6346436645261274316816) (lf 7583703085) (lf 7583703085)) (node (lf 8781587041621250719886) (lf 9372081008709192351820) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1648386740299874350) (lf 9224047651573859532808) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 118207768879251) (lf 1134996725959720976) (lf 115454224187430) (lf 118207768879251)) (node (lf 12416524441) (lf 7822347312344609701912) (lf 12416524441) (lf 12416524441)) (node (lf 6376054855) (lf 1157559254048997388) (lf 6376054855) (lf 6376054855)) (node (lf 69827377979451) (lf 9002686724887965515788) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 85837127663781805736280076) (lf 1134999476013858856) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516145) (lf 6862963501421172195358) (lf 516145) (lf 516145)) (node (lf 120410684874907) (lf 738675003700289562) (lf 120410684874907) (lf 120410684874907)) (node (lf 3449251) (lf 7748371179367729233934) (lf 3449251) (lf 3449251)))) (node (node (node (lf 110512261177481) (lf 3506491) (lf 1098993765584617492) (lf 110512261177481)) (node (lf 32438747504683) (lf 963886879429279828) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132458688525) (lf 9372026949020989390894) (lf 51132458688525) (lf 51132458688525)) (node (lf 1990891) (lf 1157562556744679498) (lf 1990891) (lf 1990891))) (node (node (lf 9346855575561) (lf 3506545) (lf 1071941381091835930) (lf 9346855575561)) (node (lf 168229171806260) (lf 9371783738148436525072) (lf 168229171806260) (lf 168229171806260)) (node (lf 14027448521) (lf 9372081032898448162936) (lf 14027448521) (lf 14027448521)) (node (lf 1657395039200722992) (lf 74769609572360) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 84628054252200188107210772) (lf 1116982327987077144) (lf 1099009158747635750) (lf 84628054252200188107210772)) (node (lf 104466222637210) (lf 8043492070646436053020) (lf 104466222637210) (lf 104466222637210)) (node (lf 999917328870719638) (lf 1157533965415399438) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9372081034554964132026) (lf 76968632827916) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 86441664369572614550798350) (lf 837765199141748782) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1515697) (lf 6863008537417445982238) (lf 1515697) (lf 1515697)) (node (lf 6241820701) (lf 1157555956453589018) (lf 6241820701) (lf 6241820701)) (node (lf 3375377) (lf 1125977980355821582) (lf 3375377) (lf 3375377)))) (node (node (node (lf 24740957921293) (lf 3457353) (lf 8781388851895389683734) (lf 24740957921293)) (node (lf 103915460010125) (lf 1144046257687216240) (lf 103915460010125) (lf 103915460010125)) (node (lf 1810637) (lf 9297996782744185028662) (lf 1810637) (lf 1810637)) (node (lf 16174882985) (lf 7748263089678137262088) (lf 16174882985) (lf 16174882985))) (node (node (lf 7674638256168252850312) (lf 3277179) (lf 9224443978236673507354) (lf 7674638256168252850312)) (node (lf 134153036538020) (lf 7379400274593406222360) (lf 134153036538020) (lf 134153036538020)) (node (lf 185823505596499) (lf 141296371318792) (lf 185823505596499) (lf 185823505596499)) (node (lf 68727597867061) (lf 7748542312855034740744) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1270064574955225115) (lf 1080953531236483100) (lf 7748542346939895201862) (lf 1270064574955225115)) (node (lf 8389107741) (lf 9371729701549977747484) (lf 8389107741) (lf 8389107741)) (node (lf 16711885013) (lf 88521021014036) (lf 16711885013) (lf 16711885013)) (node (lf 8523833455) (lf 7748542315054057996300) (lf 8523833455) (lf 8523833455))) (node (node (lf 1318945) (lf 963869287243235380) (lf 1318945) (lf 1318945)) (node (lf 1468220762757857351) (lf 8043744273325080887326) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6376087639) (lf 1157559255659610148) (lf 6376087639) (lf 6376087639)) (node (lf 3408153) (lf 738672804676943892) (lf 3408153) (lf 3408153)))) (node (node (node (lf 112711552868493) (lf 3227987) (lf 7453376400973216923670) (lf 112711552868493)) (node (lf 91277957943850287122137102) (lf 6862891436130552741904) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858300559) (lf 8043708259921224646714) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980517069) (lf 74769340989448) (lf 16980517069) (lf 16980517069))) (node (node (lf 10182836931263069331460) (lf 734172510832263184) (lf 7748524313849688014884) (lf 10182836931263069331460)) (node (lf 3825655849) (lf 9297870665461944008728) (lf 3825655849) (lf 3825655849)) (node (lf 64327135158293) (lf 725164211797442572) (lf 64327135158293) (lf 64327135158293)) (node (lf 8523817015) (lf 693631310173995020) (lf 8523817015) (lf 8523817015))) (node (node (lf 120409073901723) (lf 1080953531370700830) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228309039) (lf 9371783744745506291740) (lf 4228309039) (lf 4228309039)) (node (lf 67626072694811) (lf 1157515274254319638) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105599) (lf 7748308128972945932302) (lf 2105599) (lf 2105599))) (node (node (lf 2751766533) (lf 1144014371850010678) (lf 2751766533) (lf 2751766533)) (node (lf 1477229061658451976) (lf 8855220876281263800364) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 14967038111) (lf 141303619682342) (lf 14967038111) (lf 14967038111)) (node (lf 3490079) (lf 1125984577425457172) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 2483200005) (lf 3506477) (lf 134148203560980) (lf 2483200005)) (node (lf 22542605918217) (lf 981896879892283468) (lf 22542605918217) (lf 22542605918217)) (node (lf 181425459003467) (lf 9297996778346138517550) (lf 181425459003467) (lf 181425459003467)) (node (lf 1810641) (lf 1071965573770756166) (lf 1810641) (lf 1810641))) (node (node (lf 113810124972175) (lf 3457381) (lf 9002749782979330211866) (lf 113810124972175)) (node (lf 11879702701) (lf 8043555114444149587984) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 9372062995410194464846) (lf 1712209) (lf 1712209)) (node (lf 131407411798191) (lf 7305604282303086018568) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 100615985488019) (lf 756694357796782104) (lf 909835981346619430) (lf 100615985488019)) (node (lf 1531963) (lf 9372080980121890029592) (lf 1531963) (lf 1531963)) (node (lf 119311441748167) (lf 725162012908371982) (lf 119311441748167) (lf 119311441748167)) (node (lf 1702428837122097210) (lf 693631311247785996) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 846764701413228684) (lf 819749701120606252) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 466977) (lf 6641611579735509680158) (lf 466977) (lf 466977)) (node (lf 8191345281055680184474) (lf 84665214181402) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3383707) (lf 78068144455694) (lf 3383707) (lf 3383707)))) (node (node (node (lf 109962438246537) (lf 3440961) (lf 6051225692985136201750) (lf 109962438246537)) (node (lf 163831125213227) (lf 1144030864524427348) (lf 163831125213227) (lf 163831125213227)) (node (lf 1495245659191222284) (lf 9371765743541136310324) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 958501) (lf 1157559260625666158) (lf 958501) (lf 958501))) (node (node (lf 82209907429036952849072140) (lf 3277175) (lf 7748524308352129875994) (lf 82209907429036952849072140)) (node (lf 1482805) (lf 9371864802941729341456) (lf 1482805) (lf 1482805)) (node (lf 16174948557) (lf 108862456733766) (lf 16174948557) (lf 16174948557)) (node (lf 16175194321) (lf 1071931485487153160) (lf 16175194321) (lf 16175194321))) (node (node (lf 119309428007063) (lf 756694358065217564) (lf 945864778902454314) (lf 119309428007063)) (node (lf 137451571470490) (lf 9371657643955939688476) (lf 137451571470490) (lf 137451571470490)) (node (lf 5973401625) (lf 945844441963970574) (lf 5973401625) (lf 5973401625)) (node (lf 14020102025499227619420) (lf 1098955282677284876) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 122606218076311) (lf 963865988708352046) (lf 122606218076311) (lf 122606218076311)) (node (lf 2105521) (lf 7822257243650597011486) (lf 2105521) (lf 2105521)) (node (lf 14832853205) (lf 1125988427864424474) (lf 14832853205) (lf 14832853205)) (node (lf 3490065) (lf 9002902898769591320590) (lf 3490065) (lf 3490065)))) (node (node (node (lf 42334217805837) (lf 3244363) (lf 891795194289373206) (lf 42334217805837)) (node (lf 846773498580074636) (lf 5756068777307456864272) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695823) (lf 7896134305132256542774) (lf 1695823) (lf 1695823)) (node (lf 131956832010408) (lf 5534662808028219293704) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 14161240211) (lf 3391869) (lf 909817289648685092) (lf 14161240211)) (node (lf 3691307031) (lf 8043483061248158040088) (lf 3691307031) (lf 3691307031)) (node (lf 133605361361107) (lf 945844441561317384) (lf 133605361361107) (lf 133605361361107)) (node (lf 7852433461) (lf 9224443968341068857352) (lf 7852433461) (lf 7852433461))) (node (node (lf 87421711769739) (lf 756694358199435294) (lf 8781596043866528170054) (lf 87421711769739)) (node (lf 16980091067) (lf 7822230220953321111580) (lf 16980091067) (lf 16980091067)) (node (lf 16711884953) (lf 2818842644) (lf 16711884953) (lf 16711884953)) (node (lf 140204578824383) (lf 78067875872782) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 270353) (lf 1135006073083625524) (lf 270353) (lf 270353)) (node (lf 118211393167559) (lf 9371927861033094037534) (lf 118211393167559) (lf 118211393167559)) (node (lf 6376054863) (lf 17247322150) (lf 6376054863) (lf 6376054863)) (node (lf 3195163) (lf 945838390622994452) (lf 3195163) (lf 3195163)))) (node (node (node (lf 918828891648401546) (lf 3391829) (lf 9224263832052555104278) (lf 918828891648401546)) (node (lf 130854635831471) (lf 6198817656675055681552) (lf 130854635831471) (lf 130854635831471)) (node (lf 122609439695047) (lf 8855419042361449857082) (lf 122609439695047) (lf 122609439695047)) (node (lf 138554573144268) (lf 945830694041583624) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 10182981059645553156100) (lf 783715955024183312) (lf 7748542328248197529636) (lf 10182981059645553156100)) (node (lf 3825639449) (lf 7600842268271616311320) (lf 3825639449) (lf 3825639449)) (node (lf 134704738771155) (lf 76968632786956) (lf 134704738771155) (lf 134704738771155)) (node (lf 205617131094070) (lf 891789696731086860) (lf 205617131094070) (lf 205617131094070))) (node (node (lf 8043618172539944263826) (lf 783718705078321192) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 8523341855) (lf 7822347314543632957468) (lf 8523341855) (lf 8523341855)) (node (lf 121510733439179) (lf 88520752709654) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162371) (lf 693632410490978318) (lf 3162371) (lf 3162371))) (node (node (lf 3557072901) (lf 954865386523361338) (lf 3557072901) (lf 3557072901)) (node (lf 13490512009) (lf 9371783753541599313964) (lf 13490512009) (lf 13490512009)) (node (lf 9371950412022486253726) (lf 141300532297770) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3211559) (lf 909817289648668692) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 40133852274697) (lf 3162419) (lf 1071965570347876372) (lf 40133852274697)) (node (lf 10920724719606218129416) (lf 1144026466477916236) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 120410282221707) (lf 8043708253324154880046) (lf 120410282221707) (lf 120410282221707)) (node (lf 2105561) (lf 1126008769299300422) (lf 2105561) (lf 2105561))) (node (node (lf 113811198697611) (lf 3285391) (lf 909811792090546202) (lf 113811198697611)) (node (lf 11879686313) (lf 9371729694952907980816) (lf 11879686313) (lf 11879686313)) (node (lf 5436465169) (lf 8855419057754612645974) (lf 5436465169) (lf 5436465169)) (node (lf 9372026984762366017742) (lf 738665108229881864) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 963857191877664914) (lf 819744752580083736) (lf 1126008766681628710) (lf 963857191877664914)) (node (lf 67624193450027) (lf 6641539521041959993372) (lf 67624193450027) (lf 67624193450027)) (node (lf 122609976631447) (lf 738678859104550926) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204713140411) (lf 738667307253137420) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 990895282853224588) (lf 927836092177694764) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564857) (lf 8855220868584682405918) (lf 1564857) (lf 1564857)) (node (lf 9224371956382669815962) (lf 891801247240732698) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326217) (lf 1071934784022036494) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10403029131) (lf 3547567) (lf 7748326147769501958166) (lf 10403029131)) (node (lf 26941055131661) (lf 1135024764781297750) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832738507) (lf 7822347327737772490804) (lf 14832738507) (lf 14832738507)) (node (lf 16040911047) (lf 630578715964833800) (lf 16040911047) (lf 16040911047))) (node (node (lf 114908697059469) (lf 3424633) (lf 7748542322750639390746) (lf 114908697059469)) (node (lf 7852171285) (lf 9372026932528314974224) (lf 7852171285) (lf 7852171285)) (node (lf 16174948497) (lf 1157503178686709768) (lf 16174948497) (lf 16174948497)) (node (lf 1974449) (lf 909801896485928968) (lf 1974449) (lf 1974449))) (node (node (lf 7969822190145161576584) (lf 819744752848519196) (lf 945866977925742634) (lf 7969822190145161576584)) (node (lf 4094124077) (lf 6862963500321660567580) (lf 4094124077) (lf 4094124077)) (node (lf 8120901705) (lf 1157555955648282638) (lf 8120901705) (lf 8120901705)) (node (lf 14020102025498824769596) (lf 945832893065019404) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 105014031999119) (lf 1135002774548742190) (lf 105014031999119) (lf 105014031999119)) (node (lf 14228750536) (lf 9297996769550045495326) (lf 14228750536) (lf 14228750536)) (node (lf 14832804045) (lf 90168610832420) (lf 14832804045) (lf 14832804045)) (node (lf 3277077) (lf 9002920913168100835342) (lf 3277077) (lf 3277077)))) (node (node (node (lf 86321394720907) (lf 3391821) (lf 1098960780235423766) (lf 86321394720907)) (node (lf 61026184060967) (lf 6862873421732043227152) (lf 61026184060967) (lf 61026184060967)) (node (lf 43435743043599) (lf 8043744286519220420662) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056427) (lf 7305550239107557474312) (lf 2056427) (lf 2056427))) (node (node (lf 46731190542357) (lf 3506557) (lf 1125990074983694372) (lf 46731190542357)) (node (lf 104465954168982) (lf 6641539518842936737816) (lf 104465954168982) (lf 104465954168982)) (node (lf 1089990970954121427) (lf 1098966828892192776) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 136905641074869) (lf 6051171644292049518604) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 120407060603027) (lf 819744752982736926) (lf 9224444002425929318470) (lf 120407060603027)) (node (lf 12684992669) (lf 7896026204447548293148) (lf 12684992669) (lf 12684992669)) (node (lf 67626206978123) (lf 111061479538708) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153061709118423230) (lf 1071934784021889038) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1319057) (lf 918834390481076278) (lf 1319057) (lf 1319057)) (node (lf 117661570236615) (lf 7379517376979811090472) (lf 117661570236615) (lf 117661570236615)) (node (lf 6375989279) (lf 111055640772641) (lf 6375989279) (lf 6375989279)) (node (lf 3375389) (lf 738675003700232212) (lf 3375389) (lf 3375389)))) (node (node (node (lf 25840603766799) (lf 3391835) (lf 9224281846451064619030) (lf 25840603766799)) (node (lf 130854635823246) (lf 6862900443329807499280) (lf 130854635823246) (lf 130854635823246)) (node (lf 122609439694991) (lf 9372026955618059157562) (lf 122609439694991) (lf 122609439694991)) (node (lf 138554572898476) (lf 5682272789415183171592) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 47832447000599) (lf 900809545336029200) (lf 8781596025174830497828) (lf 47832447000599)) (node (lf 8120639513) (lf 7822230218754297856024) (lf 8120639513) (lf 8120639513)) (node (lf 16443449557) (lf 1157533965281181708) (lf 16443449557) (lf 16443449557)) (node (lf 13872528070710125068344) (lf 1098955282677137420) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1286173) (lf 900812295390167080) (lf 1286173) (lf 1286173)) (node (lf 17114325179) (lf 9298140883638609985564) (lf 17114325179) (lf 17114325179)) (node (lf 121510733373595) (lf 891795198249058326) (lf 121510733373595) (lf 121510733373595)) (node (lf 3252619) (lf 7748326143371455447054) (lf 3252619) (lf 3252619))) (node (node (lf 94569275629730) (lf 1116994973108994106) (lf 94569275629730) (lf 94569275629730)) (node (lf 119310502125705) (lf 9372026947921477763116) (lf 119310502125705) (lf 119310502125705)) (node (lf 761937) (lf 115454224187425) (lf 761937) (lf 761937)) (node (lf 3326247) (lf 1125990074983677972) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 1335443) (lf 3195179) (lf 130849265991700) (lf 1335443)) (node (lf 1324087980348211239) (lf 954873083104755784) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14564270217) (lf 7896026214343152943150) (lf 14564270217) (lf 14564270217)) (node (lf 106390194915959185433296928) (lf 134151224066090) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 1216014782356914191) (lf 3408225) (lf 9224470997635414523926) (lf 1216014782356914191)) (node (lf 7583703087) (lf 7895918111459421437968) (lf 7583703087) (lf 7583703087)) (node (lf 131406606491791) (lf 9371927886321861476428) (lf 131406606491791) (lf 131406606491791)) (node (lf 69826438094895) (lf 7453160220494521352200) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1252047979033116695) (lf 981874338628845584) (lf 9224471005331995918372) (lf 1252047979033116695)) (node (lf 12416622761) (lf 9371765728147973521432) (lf 12416622761) (lf 12416622761)) (node (lf 5839151175) (lf 1071945231396356108) (lf 5839151175) (lf 5839151175)) (node (lf 1153058410180837560) (lf 7305586270103599759372) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 51129237069837) (lf 981877088682983464) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325167) (lf 6862945487022662680606) (lf 17114325167) (lf 17114325167)) (node (lf 122610245001371) (lf 1098966829831716886) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326211) (lf 738668407033200654) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9740205152083120300036) (lf 3326259) (lf 1098989367538040852) (lf 9740205152083120300036)) (node (lf 11879653513) (lf 1117005968225271886) (lf 11879653513) (lf 11879653513)) (node (lf 1053962173263995018) (lf 9371909855430677545006) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1925351) (lf 1157555959674814538) (lf 1925351) (lf 1925351))) (node (node (lf 927837191354318991) (lf 3441009) (lf 891797393312661530) (lf 927837191354318991)) (node (lf 16174686353) (lf 7822257235954015617040) (lf 16174686353) (lf 16174686353)) (node (lf 5436416017) (lf 9372081016405773746266) (lf 5436416017) (lf 5436416017)) (node (lf 9372022478413690945710) (lf 8781388844198808289288) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 13745439023113) (lf 963859940656201752) (lf 1071972167417741350) (lf 13745439023113)) (node (lf 94905178124558541550600218) (lf 7600770212876601507868) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 999917878962176150) (lf 141296773971982) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 138005018534075) (lf 8781388846397831544844) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 52231030431771) (lf 1144008874291871788) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548465) (lf 7822230222052832739358) (lf 1548465) (lf 1548465)) (node (lf 6241869853) (lf 945844442769276954) (lf 6241869853) (lf 6241869853)) (node (lf 3244303) (lf 945833992576647182) (lf 3244303) (lf 3244303)))) (node (node (node (lf 909811796654784651) (lf 3293511) (lf 7305649325995941199894) (lf 909811796654784651)) (node (lf 11068316686594672459788) (lf 1144034163059310682) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1712333) (lf 7896044233139708969014) (lf 1712333) (lf 1712333)) (node (lf 15503794345) (lf 630578717441228808) (lf 15503794345) (lf 15503794345))) (node (node (lf 114908697043081) (lf 3187075) (lf 9002956948562189631514) (lf 114908697043081)) (node (lf 1098981675520925860) (lf 6641530511643681980440) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1522266157846528083) (lf 88519813152776) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 2007157) (lf 7453376393276635529224) (lf 2007157) (lf 2007157))) (node (node (lf 50031738724379) (lf 954852741669879836) (lf 1126015363751493674) (lf 50031738724379)) (node (lf 8389107765) (lf 7527055294175667142684) (lf 8389107765) (lf 8389107765)) (node (lf 16711885015) (lf 1157562552718147598) (lf 16711885015) (lf 16711885015)) (node (lf 16980549853) (lf 8781541968785162420236) (lf 16980549853) (lf 16980549853))) (node (node (lf 8191210140627843104918) (lf 918833290969448500) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630279) (lf 7896134291938117009438) (lf 1630279) (lf 1630279)) (node (lf 16980353181) (lf 945846092506480676) (lf 16980353181) (lf 16980353181)) (node (lf 3293463) (lf 9003083042754686468110) (lf 3293463) (lf 3293463)))) (node (node (node (lf 112711552835723) (lf 3457359) (lf 1071939182068580374) (lf 112711552835723)) (node (lf 61026049810447) (lf 5829873768000938803216) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929432590) (lf 8043681238323460374586) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175161549) (lf 675614712372822024) (lf 16175161549) (lf 16175161549))) (node (node (lf 46731190509573) (lf 3506559) (lf 1098968476816850980) (lf 46731190509573)) (node (lf 12752183446) (lf 7895918115857467949080) (lf 12752183446) (lf 12752183446)) (node (lf 1744981) (lf 141296639574028) (lf 1744981) (lf 1744981)) (node (lf 1135041812513849524) (lf 9002650696090946486284) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 120407194820755) (lf 954852741804097566) (lf 9224471046013926146158) (lf 120407194820755)) (node (lf 4228341807) (lf 8855274910680699322396) (lf 4228341807) (lf 4228341807)) (node (lf 67626341195803) (lf 137449758998548) (lf 67626341195803) (lf 67626341195803)) (node (lf 1056893) (lf 675618012249899022) (lf 1056893) (lf 1056893))) (node (node (lf 3020234789) (lf 1080963977066709046) (lf 3020234789) (lf 3020234789)) (node (lf 44535120453641) (lf 9372080988917983051816) (lf 44535120453641) (lf 44535120453641)) (node (lf 14967070879) (lf 130852689133606) (lf 14967070879) (lf 14967070879)) (node (lf 3408159) (lf 945840589646282772) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 2483101701) (lf 3326251) (lf 111055640805396) (lf 2483101701)) (node (lf 1384489) (lf 1117002669690388552) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 8043618181331607306286) (lf 1663051) (lf 1663051)) (node (lf 2105567) (lf 909835987185123398) (lf 2105567) (lf 2105567))) (node (node (lf 96216999387275) (lf 3514795) (lf 7453223280784909303834) (lf 96216999387275)) (node (lf 3288670225) (lf 6420241635954756255760) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092566125297806) (lf 9371927887421373104206) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203907735759) (lf 6051225685288554807304) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 100615985504407) (lf 1144003925214478352) (lf 130849266024486) (lf 100615985504407)) (node (lf 16711622825) (lf 7896134288639582126104) (lf 16711622825) (lf 16711622825)) (node (lf 52232641372183) (lf 1125988426924900364) (lf 52232641372183) (lf 52232641372183)) (node (lf 68727731871803) (lf 9224047653772882788364) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 85837127663781805736230924) (lf 1144006675268616232) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 499761) (lf 7527046288075924013086) (lf 499761) (lf 499761)) (node (lf 138003407855771) (lf 738678859909857306) (lf 138003407855771) (lf 138003407855771)) (node (lf 3482023) (lf 8781388847497343172622) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110512261243017) (lf 3350935) (lf 1126015363751493652) (lf 110512261243017)) (node (lf 1342104577880981547) (lf 1080980469741125716) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1495245659191222346) (lf 9372062977818008420398) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 1925283) (lf 1157555960211685458) (lf 1925283) (lf 1925283))) (node (node (lf 26939175854093) (lf 3539313) (lf 1098962979258712090) (lf 26939175854093)) (node (lf 20535754804) (lf 8043681215233716191248) (lf 20535754804) (lf 20535754804)) (node (lf 16174948559) (lf 88519813898248) (lf 16174948559) (lf 16174948559)) (node (lf 13577380161132323012656) (lf 891787497707978760) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 84628054252200188107210760) (lf 1134996726496591896) (lf 1126030756914511910) (lf 84628054252200188107210760)) (node (lf 137451705696443) (lf 8855148809891132719132) (lf 137451705696443) (lf 137451705696443)) (node (lf 1777753) (lf 909805195020738574) (lf 1777753) (lf 1777753)) (node (lf 9298289549712696230074) (lf 891789696731234316) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 86441664369572614550765582) (lf 900815593925050414) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1515681) (lf 7600878300367170224158) (lf 1515681) (lf 1515681)) (node (lf 8389369933) (lf 1098966830100152346) (lf 8389369933) (lf 8389369933)) (node (lf 3408145) (lf 7453376396575170412558) (lf 3408145) (lf 3408145)))) (node (node (node (lf 42333143965709) (lf 3490121) (lf 9002749780780306956310) (lf 42333143965709)) (node (lf 12684992677) (lf 1135043456478969976) (lf 12684992677) (lf 12684992677)) (node (lf 14832738445) (lf 9371783759039157452854) (lf 14832738445) (lf 14832738445)) (node (lf 16711753897) (lf 8781280757807751200776) (lf 16711753897) (lf 16711753897))) (node (node (lf 7674638256168252833928) (lf 3309947) (lf 9224470999834437779482) (lf 7674638256168252833928)) (node (lf 1098981675520925860) (lf 7526974227183351070744) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 120410953392339) (lf 1157533965012746248) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121131061) (lf 8781559980984648679432) (lf 8121131061) (lf 8121131061))) (node (node (lf 1270064576834273307) (lf 1116982328255512604) (lf 8781560015069509140550) (lf 1270064576834273307)) (node (lf 12685107381) (lf 6862999529118679597084) (lf 12685107381) (lf 12685107381)) (node (lf 14564368537) (lf 90162369667092) (lf 14564368537) (lf 14564368537)) (node (lf 8523833439) (lf 9003083041655174840332) (lf 8523833439) (lf 8523833439))) (node (node (lf 270367) (lf 981883685752750132) (lf 270367) (lf 270367)) (node (lf 179225630408775) (lf 8855419026968287068190) (lf 179225630408775) (lf 179225630408775)) (node (lf 6376087631) (lf 1125990074983677985) (lf 6376087631) (lf 6376087631)) (node (lf 3424537) (lf 82465922400276) (lf 3424537) (lf 3424537)))) (node (node (node (lf 112711552966797) (lf 3277139) (lf 7748524306153106620438) (lf 112711552966797)) (node (lf 131403519221903) (lf 7600761199080276983824) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405666967751) (lf 9371873833230728282170) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980517037) (lf 74769609424904) (lf 16980517037) (lf 16980517037))) (node (node (lf 10182981046451145187332) (lf 734173610343907344) (lf 8781541981979301953572) (lf 10182981046451145187332)) (node (lf 3825655833) (lf 7527046284777389129752) (lf 3825655833) (lf 3825655833)) (node (lf 102762974726248130400632852) (lf 738678858970333196) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8120885303) (lf 738667307118788620) (lf 8120885303) (lf 8120885303))) (node (node (lf 120409073868939) (lf 1116982328389730334) (lf 120409073868939) (lf 120409073868939)) (node (lf 4228309023) (lf 7600977378459460927516) (lf 4228309023) (lf 4228309023)) (node (lf 67626072629275) (lf 88520752676886) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105597) (lf 8781325797102559870990) (lf 2105597) (lf 2105597))) (node (node (lf 29140078338053) (lf 900822190994817082) (lf 29140078338053) (lf 29140078338053)) (node (lf 14027399367) (lf 9371729710346070769708) (lf 14027399367) (lf 14027399367)) (node (lf 17114587343) (lf 141304022384678) (lf 17114587343) (lf 17114587343)) (node (lf 3522847) (lf 90162503909396) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1122313) (lf 3359023) (lf 137447141097492) (lf 1122313)) (node (lf 26940786663433) (lf 1080976071694614604) (lf 26940786663433) (lf 26940786663433)) (node (lf 181425459019851) (lf 9371783754641110941742) (lf 181425459019851) (lf 181425459019851)) (node (lf 2105565) (lf 1157555959406379078) (lf 2105565) (lf 2105565))) (node (node (lf 113811198713999) (lf 3211631) (lf 9224110711864247484442) (lf 113811198713999)) (node (lf 11879702697) (lf 7527055287578597376016) (lf 11879702697) (lf 11879702697)) (node (lf 5436465229) (lf 9372081009808703979598) (lf 5436465229) (lf 5436465229)) (node (lf 140203773452495) (lf 7453178234893030866952) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 118208171532435) (lf 774708756306296856) (lf 945864778902454310) (lf 118208171532435)) (node (lf 4094124075) (lf 6198817663272125448220) (lf 4094124075) (lf 4094124075)) (node (lf 119311441748119) (lf 725164211931660302) (lf 119311441748119) (lf 119311441748119)) (node (lf 1702429936633724986) (lf 7305604284502109274124) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 990879889489084556) (lf 837764099630121004) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 401441) (lf 7527055295275178770462) (lf 401441) (lf 401441)) (node (lf 9224371956933029675162) (lf 88521021145114) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178761) (lf 891790796242862094) (lf 3178761) (lf 3178761)))) (node (node (node (lf 109962438312073) (lf 3473729) (lf 693636808537489430) (lf 109962438312073)) (node (lf 163831125229611) (lf 981902377450422358) (lf 163831125229611) (lf 163831125229611)) (node (lf 14027432139) (lf 7822257255745224917044) (lf 14027432139) (lf 14027432139)) (node (lf 23891705892) (lf 1157562559160598638) (lf 23891705892) (lf 23891705892))) (node (node (lf 82209907429036952849072136) (lf 3309943) (lf 8781541976481743814682) (lf 82209907429036952849072136)) (node (lf 3825639461) (lf 8043735258429244735504) (lf 3825639461) (lf 3825639461)) (node (lf 14027432081) (lf 725156514947497992) (lf 14027432081) (lf 14027432081)) (node (lf 16175194289) (lf 1098953083654029320) (lf 16175194289) (lf 16175194289))) (node (node (lf 828750302635278472) (lf 774708756574732316) (lf 1071965570347876394) (lf 828750302635278472)) (node (lf 137451705688218) (lf 6346436651858344083484) (lf 137451705688218) (lf 137451705688218)) (node (lf 5973385289) (lf 1157540562485264398) (lf 5973385289) (lf 5973385289)) (node (lf 14020102025499227619388) (lf 1125976880844161036) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 105014032031887) (lf 981880387217866798) (lf 105014032031887) (lf 105014032031887)) (node (lf 2105505) (lf 8043618172535514284062) (lf 2105505) (lf 2105505)) (node (lf 14832853197) (lf 1125984577896005658) (lf 14832853197) (lf 14832853197)) (node (lf 3522833) (lf 9224263827654508593166) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9887652997286160605188) (lf 3260747) (lf 909809593067290646) (lf 9887652997286160605188)) (node (lf 1433647) (lf 5829855753602429288464) (lf 1433647) (lf 1433647)) (node (lf 44535523139655) (lf 8855364996966898057270) (lf 44535523139655) (lf 44535523139655)) (node (lf 136354878521512) (lf 6051171642093026263048) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 115459056910483) (lf 3416479) (lf 945846087204519972) (lf 115459056910483)) (node (lf 450599) (lf 6198817661073102192664) (lf 450599) (lf 450599)) (node (lf 120410819158163) (lf 1157540562082611208) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905641320661) (lf 639588114242846732) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 102815008792731) (lf 774708756708950046) (lf 9002956972751445442630) (lf 102815008792731)) (node (lf 12685058221) (lf 8043591149838238384156) (lf 12685058221) (lf 12685058221)) (node (lf 9150562459341049888920) (lf 10804871188) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 140204578693311) (lf 78068144308238) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1319071) (lf 1144013272338382900) (lf 1319071) (lf 1319071)) (node (lf 127007486189767) (lf 9372026940224896368670) (lf 127007486189767) (lf 127007486189767)) (node (lf 8523604055) (lf 108856349081633) (lf 8523604055) (lf 8523604055)) (node (lf 3244315) (lf 1071939182068416532) (lf 3244315) (lf 3244315)))) (node (node (node (lf 918828892453707914) (lf 3424597) (lf 7748542320551616135190) (lf 918828892453707914)) (node (lf 130853696299150) (lf 6346391609265000529936) (lf 130853696299150) (lf 130853696299150)) (node (lf 131405532717255) (lf 9150566947541339553850) (lf 131405532717255) (lf 131405532717255)) (node (lf 138554573144236) (lf 1071931485487005704) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 1237015) (lf 810737552788455440) (lf 8781559996377811468324) (lf 1237015)) (node (lf 8120639541) (lf 6715425574329711493144) (lf 8120639541) (lf 8120639541)) (node (lf 14832804051) (lf 88520081621004) (lf 14832804051) (lf 14832804051)) (node (lf 205616728162358) (lf 909804095509004300) (lf 205616728162358) (lf 205616728162358))) (node (node (lf 8043618172539944263818) (lf 810740302842593320) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325111) (lf 8043735265026314502172) (lf 12819325111) (lf 12819325111)) (node (lf 138003542139091) (lf 141297310842902) (lf 138003542139091) (lf 138003542139091)) (node (lf 3195139) (lf 693632410759413774) (lf 3195139) (lf 3195139))) (node (node (lf 10773132750418941878276) (lf 963872585778118714) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 14027399367) (lf 7600977387255553949740) (lf 14027399367) (lf 14027399367)) (node (lf 778333) (lf 111055640805409) (lf 778333) (lf 778333)) (node (lf 3227943) (lf 945846087204503572) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 40134926016521) (lf 3195187) (lf 1098987168514752532) (lf 40134926016521)) (node (lf 11879653541) (lf 954876381639639118) (lf 11879653541) (lf 11879653541)) (node (lf 129207314800843) (lf 9150512897748741242926) (lf 129207314800843) (lf 129207314800843)) (node (lf 1777825) (lf 1157562556476244038) (lf 1777825) (lf 1777825))) (node (node (lf 113811198828687) (lf 3309935) (lf 945840589646381082) (lf 113811198828687)) (node (lf 11879686289) (lf 6862999522521609830416) (lf 11879686289) (lf 11879686289)) (node (lf 5436448841) (lf 9372026971011221946454) (lf 5436448841) (lf 5436448841)) (node (lf 9372026984762366017710) (lf 738665108498317320) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 963870386017198226) (lf 837759151089598488) (lf 945866977925742630) (lf 963870386017198226)) (node (lf 3959775259) (lf 6715326497336932417564) (lf 3959775259) (lf 3959775259)) (node (lf 118211661586583) (lf 738668412871671822) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067229403) (lf 738667307521572876) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 1302559) (lf 963864889196724268) (lf 1302559) (lf 1302559)) (node (lf 1564849) (lf 9297942726354516951070) (lf 1564849) (lf 1564849)) (node (lf 1810525) (lf 1157533966220705818) (lf 1810525) (lf 1810525)) (node (lf 3178765) (lf 1098956382188912654) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13624254603) (lf 3162439) (lf 8781343815899115896854) (lf 13624254603)) (node (lf 33538124898341) (lf 1144031964036055126) (lf 33538124898341) (lf 33538124898341)) (node (lf 1679563) (lf 8855401024664405458996) (lf 1679563) (lf 1679563)) (node (lf 16712081639) (lf 5534653800828964536328) (lf 16712081639) (lf 16712081639))) (node (node (lf 97316511015049) (lf 3449251) (lf 8781559990880253329434) (lf 97316511015049)) (node (lf 64324987297813) (lf 9372080975723843518480) (lf 64324987297813) (lf 64324987297813)) (node (lf 8855378520966094717072) (lf 88519813005320) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16846332147) (lf 945830694041763848) (lf 16846332147) (lf 16846332147))) (node (node (lf 972878685320454280) (lf 837759151358033948) (lf 1071967769371164714) (lf 972878685320454280)) (node (lf 4094124061) (lf 7600833263271384809500) (lf 4094124061) (lf 4094124061)) (node (lf 5973286937) (lf 1098966829294845966) (lf 5973286937) (lf 5973286937)) (node (lf 16980599029) (lf 1071933684510441484) (lf 16980599029) (lf 16980599029))) (node (node (lf 122606218043535) (lf 1144009973803499566) (lf 122606218043535) (lf 122606218043535)) (node (lf 14228750536) (lf 9371783745845017919518) (lf 14228750536) (lf 14228750536)) (node (lf 16980353237) (lf 90162772344865) (lf 16980353237) (lf 16980353237)) (node (lf 3293461) (lf 9224281842053018107918) (lf 3293461) (lf 3293461)))) (node (node (node (lf 95117487743115) (lf 3457357) (lf 1125982378402299926) (lf 95117487743115)) (node (lf 34637770743847) (lf 7526956208386795044880) (lf 34637770743847) (lf 34637770743847)) (node (lf 52232104534031) (lf 9150666024534118629430) (lf 52232104534031) (lf 52232104534031)) (node (lf 1925323) (lf 7453124191697502322696) (lf 1925323) (lf 1925323))) (node (node (lf 29138736029701) (lf 3539325) (lf 891802890870800420) (lf 29138736029701)) (node (lf 12752191671) (lf 6862900447727854010392) (lf 12752191671) (lf 12752191671)) (node (lf 981902380739747986) (lf 1125988426656464904) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 139104664330421) (lf 639588115450806284) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 102814874558603) (lf 837759151492251678) (lf 9224471024023693590598) (lf 102814874558603)) (node (lf 16980091053) (lf 9371765730346996776988) (lf 16980091053) (lf 16980091053)) (node (lf 51133398212635) (lf 115459526115348) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445881521099197104318) (lf 1098956382188765198) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1351843) (lf 927841589735833654) (lf 1351843) (lf 1351843)) (node (lf 126457663258823) (lf 9371765736944066543656) (lf 126457663258823) (lf 126457663258823)) (node (lf 8523603999) (lf 111061479538726) (lf 8523603999) (lf 8523603999)) (node (lf 3391773) (lf 84664945688596) (lf 3391773) (lf 3391773)))) (node (node (node (lf 43432789811215) (lf 3490139) (lf 8781596017478249103382) (lf 43432789811215)) (node (lf 1450033) (lf 7379409277394614468624) (lf 1450033) (lf 1450033)) (node (lf 131405532717199) (lf 9372062984415078187066) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 6051207670890045292552) (lf 1957999) (lf 1957999))) (node (node (lf 47832447049751) (lf 918823943845543952) (lf 9002956954059747770404) (lf 47832447049751)) (node (lf 12416639157) (lf 7896017195049270280216) (lf 12416639157) (lf 12416639157)) (node (lf 16443482325) (lf 909815644810723340) (lf 16443482325) (lf 16443482325)) (node (lf 16712114393) (lf 1125976880844013580) (lf 16712114393) (lf 16712114393))) (node (node (lf 15944730714125) (lf 918826693899681832) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819292335) (lf 9371927859933582409756) (lf 12819292335) (lf 12819292335)) (node (lf 122610245066955) (lf 909815645481811990) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260675) (lf 8781343811501069385742) (lf 3260675) (lf 3260675))) (node (node (lf 98967322140834) (lf 1135009371618508858) (lf 98967322140834) (lf 98967322140834)) (node (lf 13490512009) (lf 9372080991117006307372) (lf 13490512009) (lf 13490512009)) (node (lf 761889) (lf 115459526115370) (lf 761889) (lf 761889)) (node (lf 3424553) (lf 2818883604) (lf 3424553) (lf 3424553)))))))
set_option maxRecDepth 524288 in
private def p41487 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18e445e8ded1c6a1e3445386b104ba09d460546478ee61dbc12386770eda1dc46318c6513da0ec41d583a317e2191c31986c3247630d43668e39256d2fc636086470c6520463c987d2848f091c31691a71b99091e3b6877118c61dbc63286c918a607843b6877318c21dbc6328763009209445f8828d0696091c40888130f161e3c45288db0e7a17f43584c539a1a18b4313876d0ee21dcc630876f18ca1d8c30b83b7075606745af85b3069a1cf446a878b114a350c3709181077619f462981f909422f7c14886b09a870eac1d882c89a1b18b43b6877118c61dbc6328617076e0eac61a86e30d9a4acc6b28d0d033a350c5af92ad02fe36c295bc32f189d4ad60a3870f1b7138e671c83211c114ace3b9876f1b9a4ac612884510cf937363b6877118c61dbc63283b107560b3c61a86cd1b9a0ae46b246a591b61e3c42f84348d471a9431386a29a871db41d58617076e06745af8d0d1aca05fc6a18db0a55f06745af52ad8eda18741db83b107560344164813b1aca30d406d8b069a871db44f680091bda1db41da83a3008238246a1827304c2302a955c6c323e54aa670f845b1c6d4a9e19091baa54b01040bd52a38ee61dbc32d8674a5430cbc0bd529f899a21be000886f113a1dfa463c63d07c51fce01387f30f2f231c3cb51f38ede1db4394858f231d1ff63fe91f307a14a7616a91aca537147c1f1529981aa010400452978ad2132a94ac76d0bde1892949c37b02d20722948c29d03f208aa5a2d29106820cf45a25291967a0d2c5b5528f8ed214cc2e6860682bf0e8c30781c882b7057c0ad8008a51b00f403a528b86b24a260ec8198a50f12ac1e052518c0e4944278528586b207640ae8198a50705740b08008a50307641a98377077149fe9358594a4fb0eb493dc39d04e549e635f8632a4ef21041e852058a9614020bbc261240905d60bb800302e949862569260a4eb152c1e252638c1e18441dc52618bc649cc93192610a961892939c5b50b6e0f12938c833073149be40791f3079d49b61308208a4c712b49318624a4d7137c27086c30b31492e9258398a4d3077c115526785b22c12932c43f084d498e1f8848aa4c310641e2525f807a01c292ec321056546d63c9889097cb1d943b48be48f8746d43e1525b8f1a22f292cc6070fbe235c44352578b8249562e283c4a4a707642e2806f03354946443887591ae21d2446c791111a181a927c56f0f0149361a588158b5e091c21a881510c3223c430524b9062238647188e0a49323243e14829a20215ac87d42c185820e6441488d71065491e0a8924590da1f5e45987d6a487197433d4aeb95da1b3457552418cba19e291fc29d06ae07e412a523d83b648a430e83b8a47707e41ab82c6826f076c09b41c383ae070a91cc65d0c6548de0338008a46b374c6ea83b8a46700fc2208072a4630ddc196521d8cc248728edd1db0f8548be44e880aa45b00347fa522b8856104a8c6c413231a08d209ec1db0aa604f2914c1db0279489e8ed87f4a44b1054911d1b310d9488620b8209243f45c442951df8a12477c1e8521d8c7a18ca90bc34d242d486e04587f70f4f22cc3d35219879e1de6420877910a6104a415c8e310551df63d3877d0fee082290bc7670b660e640c78833242b235c3ef52138ed61abc908c399115222ac41b520b85aa482a3c0c1510fb21e04907c857082d483643688cb9166232a905c1010f8b1f143c087f904154826451886391c6218a903d18d082945fe130917f046548168bf91fca4071fe4900c89d0f8932463b9876f0eda325c3418c90a3ff098c1348d2682cf185c30783b70746059c2cb80d3038d47b68f683ce908f220c42351fd84c208da8ccc011239600048cc87d68f131e244074785901a1e0e00087850f0547ee20b91f9a31a08da8fbc7890ff947d63fe83d323e71e2442447a591921e928f8c2d7235b46b48ec51ef8ee61dc4328865307ca083c1e7820923db211c44187faa3d718e432851e989ce0f128bcd179079d479e8ee83d2a3cb18e431951e38a0e47861e991df899a477642091db919221aa8d9c8b310a9463e3b7876d0cba46cc8c7872ca3b30b5c15951d78a02316a8eac3f307c146ce30b860f2366165432e91bca3a711041e251d184aa19da8e7c7730ede110433a51cd82fe004402d47b9918e1ee28e5c17f029d315e343868318ad472616b85072375471e15891b9099521c64418870a38b22744374c5f883219d262cc7730ee21db46318c5f0d0231628e1c3f30ca14706107820aa37f098c11951bd8ee61dbc21f8674a377133415991b990e2220c41251b784d208328dac8c9103d46ce32e876f0eda1b0c8c7872aa36305fc00880f4a35f082c3fa8779103e0aca8d6c20d22e2207a8d5c2af103e1de43fa820aa35318ec24451a78ee21dbc1d883ab234b0b1437151a385760ac23cfc8c70f3d46863b9876f0ce9467e44e8822a33b10548cdc00110aa4666459877aa32f02ec8cac03b0149464e3788c2ea323462c20b518f87560e8c196518d901a462e4418858a313116c8c3c41707a645ec4295185847208ca8c1c20f041146063b987710ca145fe40387790fea08228bec03b001145ee4648840901322cc404517987ca19428bbc26322da45d61069173900e45c646487f4a2df116c1e9516d84c608da8b5c263041945a625282910d5d) (q (ReplayFast.packedGroup 6 0x30b404c929282130edc1d8861d027e005c3b687710ee632a429988870f5e1dbc65585b303a229343b1802f1902129c303928f016e1764651807b17ae04240af816b001102c63b6877310661dbc655834d03a21dc465487630222044c5eb824705e20dbc1cc876d0ee602bc62087710c3a0edc1d8813f01620e3455e80290cb10e363c887730eda0a3c1458be3247e2ff2058c7730eda00ac0178abd051e2f8a057c8330fce1f343b7876d0ee632ac1a681d10f221dc465487630c420edc1da82f7257a2c4c62885f90a6614f464f8c81257604440898bd7048e0dbc1cc81af00f6032c55e80b10ee61db430e83b1071a0a3c0578be3035e00bc5eb8111245102c63b687730ee232a4628853d190214cc64f85f90f9a4af458982f710661f9c3b78cab069a07443c8876319d604440898bd7048e0dbc1cc81af051e02c45f1802f197131463b687730ee232a417b876f19561b3462852bd85ee07442a080db0259200645588008c8f1dc43b7864698c7034461dc03d00111f3e45f87ce96b30b843efc11500111e463b9876d149a1dc46548c63257e00243c88bd7022a045c95e47918eda1dcc6318a4d257e00243c88b1316b21b1c3b88ca905fa15043b187df0f1630ea3efc76f0eda1dcc65583ab18c6293495f800901a2185c1db819917020d342d9879116262d6436380d303a601243b1860f0fbe23540c68739028a1c242cb8ca2a57f1dcc3b7876d076e0ed41d1803b007a4b3c139815f185a2f5c03e8abd00c2017c33e4b598ede1db43b98cab0ee232a430e8617076e0ec41d580d301a20b242808199188232645ac86cd1ac9318e3b687730f222c4c52683b107564b1496692cf0012318c16487730ee21dbc3b6861d0c1e0ec41d192bf05ba1b8412380fd193e134c2934c638ee61dc43b7876d18824b443b7876d0ee632ac3b88ca90d9a318a968c6e3257f1dcc3b6861d0c1e0ec41d186c105ca149c95f52cf8ede1db43b98cab0c2e183c1d583a3007600f401f918f066616646a38c7d0e1e328a966d2c50eda1dcc3c88b130c1e0edc1d883a300f6072c5eb92c381f24b0a965c6c705914b2632d869ca58f196c34f52c59ae20ec41d182dd18314b0e1728246a58318e432947b18f9e22fc3d852bf993e03f41234791a5761e44086c7730eda1dc4654810d02164af664f86ef048d1e4695d80f700921dcc3b68a4d076e0eac1d18009007600f401f8c5b02be2e045eb92bd2582091c0898c9f0bb24afc3c8479584ce37a23c8c76f0eda1dcc655834d0b6607443b183ab074606343ee87e30f2a1e443f288dd03561ce41b48709066631f2960c76f0eda1dcc655834d0b6607443b186170c1e0dbc960818d0fba1f8c3ca87910fca23740d587390ba61c242cc8ca2a5831db43b983ab07464afe0a1832d18f94af63b687730ede32ac3b88ca907620eac36386cd0592310262dc617076e0eac62d52bb876e0ec430e813aa4b307440a285d324b2063295cc8c3256f223c3e852b39bb637d41318e16a55f010c0044d89869a063a1c9c6cd0725318e6f683b10746362416e8c6297bf1dcc3b88bdea55b181c05a878f11151ece8eb88848f1f1e3c3d9523b9146475e47187e4a34f18e434f51818df2207c458c8c9116138e62648e35a3720aba6e6c7f9233e0aba6d8c7710ede18c43714d0d8c561942645c569254d07fe0ef81fe99131dc43b7876d195a1bbc6504c878c0e1bf492d8888990b1dcc3b8865898d710241e04c6385aa091a630c7930f6d316e01e8198906b0e6441a878d117a1bf2628c763187722ec37e4c3585be306616b8246956b306455a876f0ee619f43b88c3503f219d4313865298331dbc3b687711916323461d8c510d9a4a8c71a8e090eda0ed41d182751bda098c60c4c358ede1dcc61a867c98a31dcc3b8876f0dc618b433a4b738fbe235c3e64ab58ee21db4645876f191a2ad43668c5118752ad63b787730cfa01243b68c890ec6188430783b5074619d4951865d0cbe316c5b98069156a075414984a90d6222b43c887b5016a01ec13c848f183202046424c5b8eda1dbc64687630c2e183c1d583a303a216cc1a6873d11ba1e443f1818d02820ccc2cc8c6b028e321a629c78f115131463b787730cfa09441d883ab0d8e0b3a61ac3b5075609525efc6510ee61dbc3138676909b1bf41f688c1115621325acc0e301ba2d625afc8a70f1a212c1f648058f26201212ec1f9059d091e123876d0ee2318c3b9876f0cea30d412e4b07852612a43584393868e1cf212ec25d0ee61dbc12386750cee1db430b83b70756314c1c98b5f00de06721c9c76d0ee2318c3b98c610ede31943b1861d076e0ec42d9834d0e7a2fc446a839305f60bf43c58bdf160e229409f86b1005e12946284c538eda1dc4631876f18ca187430b86c70d96475a5f8c34d0b661bf439e88bb154b235c46a425d8ee61dbc12386750cee1db43b88c6318c231943b18617076e0eac12e8bdf05f60a445f88c530dfa22ec45e878b0f1a235445386b10bfa12a439e8aa5069a01b49574c538ee61dbc12386750eda1dc46318c358a7214f462d83bb18a12fc63b7876d0ee2318c3648c6484bb1dbc3b8825d0c8f1b0427d86e084bb1db432387730ede091c33b83b104ba48ec61a425d8eda1dc46318c510a7a1dcc63084a50ede31943b183b507461b3417b86fd0ca2) (ReplayFast.packedGroup 6 0x325c66d86990ca506662a084a90526075400e80b907da1edc41e885082bb1dbc3b68a5302ba316c004415d8ede1db45eb8c830c420ed41db82bf019a2afc058876f0eda294c1db861d0c2e183c1d883ab027e066458a8c6301aa057400e85010a4a329c66b8c9b098632825ebc2bf0c3a2f543b6876f076e294c30b860f07620eac1d1813f03322c5463181cb1a962f6407c82dd18c92f56058876f0eda294c1db861d0c2e0ec41d5813f03322c5401e800901aa48141648c9b01c6310a167c0d5187507e6058876f0eda0ec41d58b8301ba036c64d8c4307760b3c0fc8078857f102415f4bbf8ede1db4310860f0cfe118c2488c96857f1db43b782bf162a1dc43b9865900522afc3e9d1eb094b188430783b507462efa15fc2bf01ee1dbc3b68771195a320c29e80af094a005c0e982fd025e1f4c41e885107d9213662186d119351f462c68522857f1db43b792bb162a320c00b87730ee2196411287d10ede1db43b88cad05fa02c4057876307620eac1678c43057e21323e8c76d0ede4aec58a860f07460edc0e58bd90fa235b215fc76f0eda183c1d183b703962f6415f8d4b0fa31dbc3b6861d0c1e1f425dfc49104f61dbc3b68c97015e30c4342876f0eda325c3b98c310d46020469e4b7f915a22f644787b488630a4c25480b4816302c420484308fa303ec2958ca0886302c43b787710ee60ec41d586590ca2089431491a481631dbc3b68771195a0edc1d8861d027e2c542a082fd0d8e1d8c37e88c3111e1f440e98bbf01ee04bc5ea88bd117e222445d88d710ba188430b83b50756191c5bf83bb191a10c40ce80cf17062afc95e801b18862f9c91f80b0886302bc250876f0eda294c3b183b70c2e183c1d5804918c606645c185b10c0e10c42078595194e158c2b28da896ff1dbc3b687630d8e0edc1d8861d027e2c543b88cad177e03dc58986170756326c1e280dd170606640ce806501a22dfa5dfcbd507e6191c5df48158ede1db440a4bd58ede1dc41d887730cb2194431486e325222f7a426c4a50a7a21325dfc76f0eda18743078525102b20546448c64970316cc6c48ab50e79147e28f811c96ff00241d883ab03be0b146d84b4d87ea0f02589c1d305fa150409692b90df92af62d9834d0e7a062c55ac8dd0fc7223c3f148d58c760f8a43bc3f5006d1e363c68b7f16da052459a478d8f1a2efc0a28c7a8f5f1ebc191831f1c151fbe0a48db88f271e4c3f747af9b320c846dc4791a4221ac23c6c14702862f523c5c63b07e60f7a396c65f237914463b68511169917e66f78d931baa14ce19282348a231dbc3b68c3118564ad460b438d828e36e212ec3f3078502be3b9876d0c2e0edc1d58791015e06745c0410d8cba1cb2057c7910eda1dcc31083b7076a0ec41d583a3015e03dc08680cf247a2af4589825d156a013c65c812719cd09763b687710ee632a41da83a307560ec405780f7021a48f45898621076e1e440678abd0ede32ac1c685110d961b3464c8c4107763204642801d1972013412e8bfc8a231db43b8877319520ed41d183ab076202bc07b810d247a2c4c17e85410ede32ac3b18bf0871b18843c8876d0ee21dcc65483b507460eac1d880af01ee043491e8b130a820edc0678abd0ede32ac1a685b303a21d8c30e860f0d8e191c39e88d50f16221c2938c9f0a1614446828cd70166181a086c76f0eda1dcc655877119521d8c2998b130a820bf408686c717e104363b7876d0ee632ac2d9834d002e0e3464c810d0a662c4c3b88ca90a820bf42fc80db1a8631022fcc1d10f5d043605780f70ee61db430e860f076e0ec41d18141038e2f5c0a2810d19450e362fc80af01ee1dbc3b6877319560d342d9877119521d8c30e86170c1e0edc1d883a30d9614e46168141038e2f5c0a28ca30b32165438484c10e7223643c6887709de03741c64c2d8eda1dc43b98ca90ede32ac05780f7069a16cc30e83b707620e345b9c53903a20bf406e87af82622dcc0c545f98f5e1dcc3b68c2d1946011405785f90ee61db462845f98b2203dc3b9876d0c3a0edc1d883a302ce04ec2fc8bd698a329340044c2d8ab21ebc5f1c0451067197c932481587620e8c17047af815e03dc3b9876d0c1e0edc1d883a3038e2f5c29985f9a5862c4a299c0af01ee4aea086c10d071b04ec589410d8eda1dcc1d1860f015e03dc1db81c717ae187408642fb8f1a21dc278410d81f6327c084c4cf0a4d02c63b9876f0cf902be057878b11aa1dbc3b6877319560d342d9877119521d8c1d883ab07261cf49658c40815f1dbc3b6877319560d340e887910ee232a431083b7076a1f3445d80af188202c4589854105fa04bc096801701ba033c64c8abd003600745f18c81021207840fc8bfd009a0a2c1dd8ab509462052084c76307620eac29940b18c3a0edc1d8813b0f221db43b887730c420edc1da80b1157a033c014802b0cb102c63b687710ee632a40588c9f015e31041c6810d05f604245f1410d8eda1dcc0578c410162327c41981d10ede1db43b98cab069a1d8c1c68399110e04240864533859e1b1c37e410d876e0ec430e813f01561db43b98a4d006a14cc08680088a671db43b88773195214cc3b78cab0b6607443b186210c1e17e45eb85d906e2181c61684a3093a2ad4649809d08360fd424545f98ee61db430783b7021e091c1b2836d18fa))) (q (ReplayFast.packedGroup 6 0x188430791a882df2d2c3b68c910e1a323a04dc25707560e8c19986270ee61dbc31c809b0cea19dc21592530472320442c8883101a08d463282630bf1026e71382631bc1011e0238c43231d011e42a8c251812011c0228e270136099c716807b17960ed41db8621007a032c1d182790eda183c0b7874d18462a741c6807f25262e821c6c76d016230ac3878c1682df0114716807b076a0edc310803d01961dcc3b786170c1e05bc2c9816b0c8e38ac1c6815f18421c34606438d8ee21db405886c9185d011e31387730ede011c33b415f8d022a6c03f8b9c815f2fb43408bea808f026c03d86270ee61dbc023841b1795011e20e83ab07460ccc1db809b00f6057c1da8c0904f221543b78617008e00fc0cd80af0a221fbc1c68bc9184230743518c0c8fdf1dbc71b8c6517cd0e362888773071a1a0461440af9812026c3f78854808f0eac1d18333076a026c03d8c0904f2309442a8e27008e018c057441d8c4e1dcc3b786170c1e166420e86749813026c03d86270ee61dbc616841b1811309631387730ede19dc04d807b081e30b442a86270ee61dbc11c867508563144612841298a3026c03d840f185a118422e863b1c2d309642c8883101a08cc3f7c26704c237a2351c70d0fdd026e6288041231e3144021803b0c2e0eac02086a3184a36941db819b01361db430783a306661664716878d0c721d347134c518d46309431387730ede34cc20dc41b0ce93096310860f081e18e48d44bcb8c42183c616848e8d47189c3b9876f1796314433b8043008208e4351918f0086389c0208da50c2e0eac1db803b033621543b6860f07460ccc2cc8e2d015e026461240af9b4a38b419286170c1e16643a680ae97cf303c3858c14815f1db405785110d0a31ba351c8550ee61db43518de104ae463c5f38e2c98a32f2c6048d3d1a66011468d83b702be185c1d5803f033618a431387730ede1db41d18675083a1ca46a3833318492f2e31387730ede19dc628803d231e314401d803d1a3618e420788550c2e183c1d583a3066616646a38bcb064a15bc6364c518c7208e442a86290c4e1dcc3b7876d0cea10ac6288c7d0e561ca418a85591907481c11a4c7d876a18e41d182750c2e01041d583a306660edc0cd87730ede189c33a842b0c7208e464088591106203463e4c81881e185c3078599082a104c640838d871a2d2e3438685015d0e363b985110d0230445a58711071932066d6856f1c6d31f642a87af046931966d683251c6d314669e8c510826316e22d863b1a59314642a8859110620341198c41a3fe348a54bca971562020c5404c258e9a1e325e5c76d076a0e8c69e8d1b1a8e15bc13d874d015e1a146154bc98ee61db45e58bc90d062e6242ac6290c4e1dcc3b8876f0c42183c6128675087e10ac6fd86391c0a31046938047091e11842098855116621b46218e0b18a2382432386e11c02139c94b4c518e9a1dc43b680b10d923252621c6290c4e1dbc3b6872b02de1ca2620c61707560edc6128041033636643b9876f0c4e19d421f8dfb0c72381430783b50746463c13a8e0b066616642b7874d00821db405785110f1a1a1404d8c8e984b0ed41d883ab074600fc01d8c2d04f23092616c6210c1e302431e848a984b48d4702876d0c42183c01f803b007a37ec2478d2723fe463c2308c230e9a382a604c7730eda0ed41d182730d452ffe14f80ca913f1a2c209918b113d2ff6604919318492f9e16b8321041a2f7e8b982308fcb12f415380cc871f06b43f288e30f5a1f7405a838f03192f6625985b70c492f5e3b586ae97ab12ec0654bbf8dbe16fc3a4419d83b206725c1c34d0e752c568eb87ca909b044c181815c902b15142f484ad0c491f4e32d86a68f6f192432580348f6b127c21a47b38c0e1ecc0d745ab83aa013c2d8818e89a707441a4804d031d12963b385ab0da61cf20fcc03f084505762a4813a8163057403d876f0eda02bc3b987710ec60edc310861d0c2e0ed41d883ab03f200ec020819b1706074425280cf157e0a4c2548b07115a223c3da80b70862013c64680b1027e2c5400e80dd19060eec64d44a58812196432882250c4e4742058c15d03f200ec67380b11aca1dbc3b6861700820eac1db819b17061dc465686210c3a0ed41d880cf027e330455f8b1500360074027804d17ce320c6468bff077648fc42641f98ede1db452981f900110afe3fe820a83f30afc058876f0eda1dc465683b1075635940fc8c9b0da20b2462142bf8ede1db41db861d0c2e0ec41d582bf081204fc58a81f9193603745c18bd5033907e6058861d0c2e07e215fc0b10c3a185c1e181f98a02134c069881482bb05741f981f883330fcc0cc41f982ba06663b987710c7619420aec76f0eda0edc310861d0c2e0ed41d883ab057e033455f815d027e067458a8b830332037464d81f907764a8c25241f98eda1dbc31083b5076e0afc0668abf0ee61dc43e9419999ce33040568d1282bb1dbc3b68a53076e183c1d1815d17b2072c63181c882bb1dbc3b6815d009218841da83b7057e033455f8771195a02bc30e860f076204fc58a819919061edc00d8be703f2344c6ad807d00fe2efc6188c971ac6122c34a91ce8f6f0afc3b6876f0c420ed41db80cd157e057430e80af0ee232b402483b1027e2c540cc8c830ee632f46678cc100fa01fc5df81f91862) (q (ReplayFast.packedGroup 6 0x7542184b078ed62c1a622c1d72525033e0ee80ce819b077406640cb83ba032a0cbc1d9032d06560ec8194833707640cd41cb83ae072a0e3c1d7038d310e3b59168827f076c09f413983b604e209dc1db02751d863b687608e0f1dc438341fd83be07f20fdc1df03f508060ef8200838b075c0e241c983ae07223afc76d0ebd1d763b6875c8eb71db43ad47598eda1d623a4c76f0e911f960ee87e4909b076c4264c418b764a1261ac35d24a51ffe45f87fe985f0acc411823490770e6430391b5107520c64188398907b0e6441e883a985b0acc615c237104748bc4114c298362028a613c63d090a0f8a612c03b017601d2611c0d103624a9260ec4151833132c21591e88fdf01043f74c13882e304691184cc8927141c2b491e0891b09a4133910884fb124c306848c84ef09dc1cf827c981b1b04319481791c6205a604c3e507a1301e3648dec915312a4303888b115622a45834bed8d8618ca466cbe708b634ca3bfc77f000105be058816e916b02b404447f5a2f6207a3d7c04723dd1eae2b684ca8667220c3d5427b8a260f4a04dc56d0999011e31d804704f618a431391f2808f026c31c87950c1e188403d8491076a0e8c139827b008e189c1d88333119a2f9c45a433387560e8c197809b0c721e54307862100f612441da82730ee21db43d78c0d1826305c376809b0f2a2fb410687f51192201c1998e1f08c638da199cc0907560e8c1998c0718ca0c942318d9e981337d42318e04980f1e541da83a300f609cc3b9876d1822305c34082371c091dee3bd8000916b0b7c45a48cd8b1a10a245acc050ee21db461186ed183d215644e88b48c3b2274466427b8c76026c03d861d0c1e0ed41d883a30a460b7c31c827b0f2a21525f6cddb08c637a25f3cbed17ce385a3cac79504c209a470247958f2a3752601c3d317fb45ec4034bed88c2118c7084be788ba389a5e5c0d50b2522661e9868b1132210a5e4d1ed04192266459889897431b2470d4a9d8ad223468cd8416912f15ac8f147d18e9a1c5a357c56f082d191e3a688b311321a32288c20d048f1e0c3fd409b8136091c693863b0eda18a4313876f231e1ca42c880470c722f2220ec2410469106e000823710121dea12cc5090ec5091e04d82590c76189c3b686290ede1cac39485590c72107402383b5074609d43b986210c1e0ec41d582df065a164424487ef0836091c62b8ba0883b0c541d883a31bd2463c9558e2f05be0b5c8dd85030a160e346c2441b85ae0b646b842598eda18a4313876f01361ca42ac872b062a0ed41d883a304e6348c8c792ab0b2234dc6998bcb185a0b7c69e82d72376098c28886eb18b1026e31c809b1c0a382c3a68be682cf1c5c90684cc8137106c31c809b008e18ac31383b507620e8c12c827505be10743238479085202a40b380088c8f0e8c1d882df1a7a348c3a68c18883b011c313861d0c1e351c54e847910aa10a43f7858d0a4d0e3606881b10245096604d863908360eac1d1832f076a09d420e864707620b7c12c861d0c1e1d3442a87d1071909661d183b105be0ed431c827507560cbc20d809b081e011c131874d1a461abc123832105b209646b8841901a206c40bd441d9a8e2a7430e860f07620e8c16f88550a46163420e46479c6e0ec41d182df112e1874307852b0c8d21062898762901f203c38b882f11a1106e1da83a30c7209d41d583330136103c023862b0ee21db430e860f07620b7c3d7863b17da096420d8de90e9a31fc12386ef05b231cc6b8852301a600223b1c3d30e9f000442088c90eed1abe31391a088370e8c1d882df0c4e1dcc3b782d718be106a12cc3a307620b7c3b686af04b237a43a68b4b18dd1abe3b8876d182e304c3768c0284b30e8c1d882df0ee61d8c131825905ae091c6258c450e9e126c357920908c92fb66f78a9d23e12fae46492768bf300b4051409b813617e46938639008e18ec5e44be7876a0e8c1d883ab186a48d25e4c3b5074609d41d883ab246a38146fd86210c3a183c6fa848908b61fbc6bb852b05ca0b6c2898c548bf3026c2fc8d330c72389c6f08263076a0e8c13a80470c762e86310861d0c1e0ec41d184890fde14ac1728854973b1dbc3b68c2318421c3438591fa953b38dc1318dee95371d34346489781a2011c42cc62b001121563b8876d112d191e42a8e168bf3026c31c85f9008e1dc43b686210c3a183c1da83b1074609d4323863b09121fbc29582e510b2225e5fe88970dda1bac60348978eda1dc45fe82470dde309a42cc3b10746011c1da82750fde0b94307861d0a564acc3b683ab07460cbc42a8b4b0e9a0c8463748559bd2361416b83210a26311a3f7c1b101511a8e46488968c8f1dc43b686210c1e38dc6f782630c76122470f92a9183e308c37686eb0c2f47d410645f9876a0e8c6a38bcb1a7a09e43a68c410a231db462d8c22883b011c314861d0c1e0354272817b036214aa20dc76f048e31243858c4c81631c4438780b0876f06c4172409b8c2e183c1da83ab07460ccc2cc809b076e382c31c841b1c090ede30b860f0b320eac1d183330c720edc7168e27076a0e8c20dc2750e9a0e321dbc63907560e8c19986270ee61dbc1da86750cee10ac929823904662034441885904ea320204dc6170c1e16641d583a30666026c7058dfb1b3215bc31c8e0516960edc0b78c6c876f) (ReplayFast.packedGroup 6 0x20240138233046e08e40288677082a197405892a88f2b1e543d74cd39bea4acc5ce8e1e91271dc43b980470ca61944204879d8ee61dbc1da83b1256208aa057c7710ee6011c329820f0ca20f9431092c70c1e1cb424483b5075638446fd91d11b8a02bc12a88931696099c6999197232a334c055800f004e0f3c3ce884891270eac39691d1076a02bc12a8e110c424b1c3078489112637825fecbfd0465224e3b88773008e194c1da83b10f5e08ac8cb8892815f1cb48e88dc51bf61dcc31092c70c1e12243b7867d015e09042288d00815f1dcc3b680aea3a337ec3b88773008e194c107876f044a3784669826304121fec3fb8809230a19f42288d0117f7002c3c148e598a623925fcc7730ede0ed41d581df0c5e47425f7c65d16e502be5fc80af17dd2fe65a587730eda2fe43418bfaa607197c980c03f088a109297fc321185d4b1e02387730eda4b1a97ec65f08494bee34d8760a5f316d42cc52f78a8e194297ac38503914bce017830d027d4bc6361858f01aa138a3a7c74f079d4bbe1f28654a5db0dfc975c30305bd4ba600592a2a5cf02a405192e58532033a971c6fb0ded4b8622d8412a5bf098c96d52dd83fa07fc11c82b523514b6e18f8d4aa5b317bc244420784c6081a3d1c7a310b54b5e3c28234a5ab1e843bd52d384c246b2968c37b06594b3e33091e4a59b140c965c58f01aa3822962c1df0c654b0e16c82b2995b08e4656414d8efe1f640a652bf8b1e1cc295dc1c701514ae631e83de9b5336a46d383b8a56b1afc36f872ea523083c94852ab85ae0aba103c2d7040e1fdc3fc8809233e08cc62a82aea5471e141195293857a326a948c1ff03fa0ad411c82af104608ca947c513245d4a1618492778a9e04ea932c2b503fd496e16b91a1063e207c6179171047232b4105525990aa1fe2929d25b0df9492e28582db020d48fe28383d0a47b492c3a8522f85b63282912c6a1054e0292161c223058607fa90bc4b717fd484665c920d901a209462c52098a060f82903c2df023547fe21583c49b27364c42d51f385b232828f7c31f185947b631d83dea3d7116c13d51e984ae08da8e7d19f0efd46f61828706a36b11bc6bb4beb88ba2faa8d4c235234b208c1584c0989ba140c173cc0907850b8e173839d05c52fae5f583cea3430c7c8ec519384ae08328c7c4fb078545a61f983c09c6f15642818e089c5f036c0984e2d8caa1944715c30f0e0d160611487068aef15dc2c086249c4f001c3194e1ba4560f02705c4fb0789382636184e49c0b00343bf4e0188b6104c429917b22dd37b61f283bc9bab105c6dcd223099536c633092789b5b139c6cf419382e607640c986249b4b13b42644c7d8ad631f2199c3331019367e43784c89b3310241e14d938f1208ca6c4c3f50785361617e883a9aef0fbc1ef4d7187e60ef26b6c2670465359631d91d48797116c1e54d63801e1e0a6adc2db0419352e16b8c2c9823304420a4d478fda0e626a1c455033e02a2416c7ed105934de130820c9a5b45d4119488790ce221a693c3c30782150c2de86249a47151c3834d1b862a308a689c2df1a0b0c0c08e4ceb8992339e1f28cd789ce0f0a660c0110f0532f61308232997321c48c58c1d8ad63072656c20f03f932ae1e083c507ca139c654c3d1194747742644ca1824e003464fc10524021dfa64dc783104a0aba64cc787192f216c2094c95801a1e1a647c329191d324e35f86610e621cbc3aa87410771324615780e30991323e19583b8991b171c644c3610339113e22783c4990b00343c14c818a0e142c8234c7f882e140c22a83e298fb105c91188cc98e715ac91288cc98df13b415e8e3898cb095c1194c5f815a002c3bd87a100b1316e18f8c2e98b30c7c62bc2b1046a315615a823904013146330863d16e5312e0ef8c62988f1fd41e84bf1808203440044beb88262e0e1f2842b07812e065f5877696e7077c93c4b1381d6038455ec2af0f860412471c3f50065235e2b5831f082e0acc413885a8de71d2c37948cd8ad61332464c45d07a522fe5eb8c53110d22ce01580cc871f07441c7415f8d0e057a455c1d1170122763b38bf0912b169c92c48938cfe23322d6c5ad16e522460e88abc911f074490b488b8ed22c4a3dac5a90f69220e3b38b8287271da41c9487f86020b7237ec7690df906360e8818c831707440c5418f83a2063a3a8c7650ea11cde3b387368173075405c40b583aa02d2356c76b0d591aae3b586aa8d631dac358413183a604c2096c1d3025904be0e9812e8e731d9c39c473d8ece1cf239ac7670e691cee3b3873a909f223c43f482f911e213a3f6c88f0fd91e1e4178786904f20bc41347c9905e1f223d1c82f0f451e76417879c8fb7220c3ed47c791061f1a3dfc8830f7d1e6e441879a8c6f22ac31b48679156219a42fc8ab10bd20664558818902722ac409484b917e212a444c8d7111121f646b887c90bb235c42e487b91c621ea3ecc89d0fb11ef644e87bc8f4322cc3d0479991921e6231bc8950c6d222644986368c0f224430348879116181a442c8890c0d20e64438606906f2214303439990720e623bac837073100063ba80008f0f1e1c00047778eee00020d4c1cf035106ae0e781aa835b073c0d640b783aa02da0d7c1cf035d2efe3b78bbe97ff07745ff4bd583ba2f520aec1db02b912961a384a48863)))) (q (q (ReplayFast.packedGroup 6 0x764388870d17cd4f0e0eb81d90e16364e6c98bbc9b4b1104980842726b218941e047798a0e36921e5c45b07860f141f2842b0ef20f2a9e0d35f066d4efe2dd9288a60f16ec9834b2383a207540e78a6700562c8a9dec54f027d4eee133868a991316fc64453b98b76066a9dbc75d25d21d829dac1190bda071a9d9c03701994ec6037933a89ff13f427f8336a75f231c99492b8a75b0f8425683e2a7570d5c16253a986be0a5412a4333866608da923c09b0ada491a9d3c427095610a29d2c65d0d7e1cfc39753a38d824b129d0c3f507c14e7e23088d0a73b17cc3ae53438b6e0f0c2599342a73718b427253998882108a9cbc3f107854e5627983c2a727198c2145391a4ca4e3e2f18426a71b0da4193882d03594e2e31d83f30ca94e261d781d70742076c903538783ba075c05151bb8a1646ea9c2c1d703b62b8c07e8bc6a707142416a8c6ea703142416a91baa6ff0f941078656a6fb07740eb847901454dee1f28032a6f30ae4158451f83ae076c069851ea6ef177c1ba81aca6eb0d3439c4bdd83ba076c107801b007232da581c45501452a8e0ee81db17ba2c0c00d8aa2a6e70284671534d89624d329b8c251040133ce2da85e119e54dbe2dd819c87ff0ffc1ef536d9bbe0b6c6bf536b88ba1d8a9b4c0370062151425d8336a6cf0a4c2548bd68f630e142f986910ec114b617e8541025e1ec405b45298a5a182c2945365894616a444253638be6072a9b0c44107814d7e2a5854307c10926127824906694d761c185eb0ec14d6e1ad8bbea6b3010c23c8424a6af198c23f8424a6ab142426453538bc612429a8c12701d94d3e1c485f303914d3614c809701954d2e14d8676a6931794392875ca68f15449a2c54d07854bee1c392faa687178419b93418a8a150c1e1533f878a109c1e0854b0bc616d42568336a65317849944dd58ad2375299ec63d0d414cee2e2819ca67317040ce533784020c1c0fe4221844207fa99ac56909994cce014813ea66317bc3af52fb8bde4bea997c5e30bd21392996c5e50eb94cae2c58e08a65315145ec532786a6058c9445325887a0fc419b5323870204642f681caa64317c42f986a6a63f115405580a4a63b0a741a88334a63735240bf8d68a63314248f04b0f865e05c2573c1dd03ae076c5878a6300fe2b9a98bc6770cf20d6c2e18748a62b17b40e25313820e0f4c988c7c910914c3e2f48336a61b162c213530b86f6179c0b681c68c1f0b543075309807602ec6128073260f0d7494453058d3a025c34f52fd8086199421341098a860422974c6610c7249e2963c0db0a6a04b2959c5b300aa4ac60c68ab50e754aa62f5928187061d72932c43f25f949862aa8311027d486615380cea3f315142a9811ea3a3155409d5195880a195a8c8c62b0ca5387e22883c09c2f18e435986510db619da708c6b30c7237d46fdc3870d3937d631c86b30d4137be2db85bd09c537a603b8073053e0332649c6b30cf1011e0238c929a4f011c6934193808e064a2bbc0470aed323e0238c8e97b3011c5ec4815808e2052312c04724c10ee60239280866f011c3124335808e0ee2166c33507360cda165c2cd074a0b2a6f0c133199d376e378868c9763068416c8bb09b8b156422a842897cf2f9c5e94d93828a2daa118ccad0461305e8e782b2982b305460b870b181d34f641382b09a6711046354d0988f210a2680c3750ea133f6702920102012c7e59580f915a52b2658f80fb159133e606a858f02e52e4e58c8b93028e2e32679c4cf0b29336e03f807d1695334e31786310e5205b43954ccf817600ca666c17d0f7203d2664c325046d30a65eb8b7f016d30862898c1f85b60afa608c2d5055d301e1f283ce97f301046144be798f2050c5be47af864230b23b9c56f064a47ea3b8c19f04ae02a20b3c74d02cd1dbe022858d084d0cce199808a8edb0f941dac45d24310ec60ce8170850b1e4c3034199850a06621d5c2d70c2d0e8e8fc8412833306b405b878f0fd502be2158b4a808f02bc12b80470ee61dc43b783b507460664328840917ce19dc33a823908a209d43b68455075637d466792e919f90eae1da83b107560e8c3d7923519e64ba46644be7815e0ed41d1865b04e91db602387730eda4b225d0c20f24c92e7632d86329697364c209480f901e08da449c269041120fe4df868113711e7655288388f2f2c1c5bf84308f2b464440640af833202ba0b7c4190b2502be3b88773008e194c328816f081202bc9638d0919b6002c6f4820f0e5b0b5c30746218ad23042307c247041505be05792c70e5a385c6f4816f1a7a1dc43b980470ca618843078489232e1e720b7cbe70f2902c622d9218815f1dcc02387710ca21cb44498409015e194c10783e50c424b1c307848901622d2c5ce816f04c60f3c6668cf91092002c3c3416f8ee61dbc1da83b107560e8c91a8cf31992002c1e7883f10861e5c40491b3004e104c20b842b00a2156433a82350cba05bc6f74b9d96964b1c3b980470ee219441f28653041e02bc449872d081202c45fc86210c1e12243b783b507620eac1d18c21183e1ebc91a8b9d1bde197493c8c0696974b1c3b980470ee219441f28653041e02bc449872d081202c45fc86210c1e12243b792b319a6308460f865d24f22e82058c7730ede2d2c22d8df51bb6333c67e800b04121fec3fb879b2316) (q (ReplayFast.packedGroup 6 0x4e940c34aaf83ae07645bc8143179d061e0eb81d9034a18441d0875d0f1a4f1c0ee81db0d66192c3248039030e2f9c00d8021155d061e0eb81d91676050c5c44185951a4e940d281d703b20e3c3c68185181e31d20c2c1d7176e07640d28a8d274a0e3c3c685df0eca4edc0ee8aa903b62c245b281cd052612a458388ad115e22f40c28be10c9e319c00e853f0172061c446418580360be405c81851079303e0ee8aa903b62c24359864b0c922f845fac03900362f9e66f874d19b12dee0d28b7b18ed20063ba880104392f460d281d703b22f9a5dfc75d0f192e36204926896db141c2b5929e912f116c44b4a8d96da06941d783a105be37ac16b8a8d063e381a5b6c3af0c3e1c1c1d482c9034a075c0ec8b6d171a051c0a48b1d0d9e2cc25c6c1d703b22dec3678bab02862d5a5bdc1d703b22dea5b6c1a516da31dc3678c3896db075c0ec8b690d9e2e940a28b4e951b06940eb81d918922eb40a28b5a8d930b5c4ec466b892210820d2c1a5274a075c0ec8175151a33b46d781dd0cd61b2403c466b83ae07640ba8a8d0cd51b2612886c896d700fc2134b378a0e32aa54ac65d16d52a3654681d703b205d46c881a5274a36bc32e86351b1e10fc2108d9708aa2cdc5b64a8d83ae07640ba8d91034a4e9430f83af1b46365c5468a950826214c42d917b22e21e245df8b4b171a32f41318d171b56121435986391b3a1c1c8bc4bbf8cba08e41208d8f03be07f4107820904ae098c6d586b323ca2afc38c8676952b075c0ec81751b46365c6c881a5152a08e41208d8f08aa19741d983a1177e09d435986390d3a19dc38c92c4977f11540ee81d7014e37d468b84611b552a560eb81d902ea11545df81a5274a36bc5c6880722e218d46c78a95230607f25dfc1dd03ae095c1308bd0971b07740eb8cbd0466345c12b80a6952b075c0ec8175034a4e9432e861f075e0ea41d983a1152a19cc338872f0c521b0c6d4870705ae194c328820f07ca0fcc6ce8507057d2a560ef84550cba2e32546c1d703b205d46d18d970092069432e83a9076610ac59b8a8d08aa104454a825503be2e361e083f31b3a116c6d586b30c72479433a87190d392cde11c82410cf2363c0fe864d07812a362158c6b198a365c6c88049075e07740ec83a907662db46c782550456085459b804f15192db632e81df07820f941f98d9d079e210c404823304ae098c6d58b6b8d66479455f87190ce92a560ee81d9152a013c5a141a583ae07640ba81a51b2d2ad631a8dae834b2ad40d2861107422cf63ae8abf8cb61acc8d346c98c6a363a0d2cab503ae07640ba8db50c220ea430c83a10ebe06943a486c903ae07640ba8dab0e9a2afc60a870f18612afe0eb81d902ea36ac1318d908d93075c0ec81751b5e36ac30f83af0e0e1d3465286c9194d2ade23f9392956b075c0ec81751b6a0c841c781a503ae07640ba8daf04ae30ac15882bd1a990e3e30883a10eb9069e0ee81d7000a028a0d2c1a503ae07640ba8db503b61b1c1c78ab50c5218b41908bb7161231ec0d383750bbe1d3463a8dab09522ae434f88a304ae475c0d580f918592ad60eb81d902ea36d40d286c7071e2adc1908ab495770ecc1d0827295730a4c5eb4ab583ae2edc63d85df06ea069c63a829309522ad40d687eb18a61ac255ac1d7176e0ecc1d0807b00fe01f46368c0f0d3209e20d3c1d916ca069c5f9866f0ce231e463485b3069a013c55a41a783b22d940eb8175034e0d24026866d18f216cc55ac73d156a063255bc38f034a075c0ec8175157227e455b86330cce19a40d38bf29573075c0ec8175064236d255bc1d703b205d44fc8c7b18ea18cc32f865b1b4636ac341868123f522fe14984a9117d2ab632d91e4955715046c24a9f89f6138a1ecc74d0df10e3e0eb81d902ea36d40d2832107b20e3c11a88091a9a00443bd438f8642075c0ec817519da0e3c1288a9f1b1d2a9e32f8aa1807e11142134a9f864208d4405919f26f235321c7cced03ba075c0ec8bf5167a2e3403c85df06ea169c21584451b46463466d849d071d0f660eb81d902ea36d419081a5034e0f64335c45119d90f660eb81d902ea069c120804d1b1e2db438583d916d5069e11c81dd03b201e46768051009a2d820d2c1d703b205d46da81a703ba075c0ec817503b60c8452e8a6d034a2a7a0d3c3a903ae07640ba8db503ba19ac55581db177e0c8452e8a6d034e2a9a335c1d703b205d46da81dd0752076c5398a6515522aec3868ab90cd62efc0d38ab68cd7076c0ee8a6503b229cc0eb8175034a2a821ecc66b07b210fc6d143d983ae07640ba861f0c220ebc1d483b3074215a46d484fb27461b0426e84e307860f64069852a95572aac387870b15592aae5558711157d1f7643d87dca7a316943878572a79f08940fe53cd8a0e328e65183d2a797095c0504d0188c2099c5a54bd1814e345a0d3c0dd1a99069606d8d4c8347177c6804183834612a4149883b0732060c0c388bd256e10c40d0812c83470a4c0d381a503460e6445e92b717a14ede4fc81d7176e07641ba836f0f1a312430f861107424edc8de4bbb8d8e1bf25b4c1d703b22eec0a28b689b27075c0ec8d92a793075c0ec81db1596051456f4bd1886205fc0964b7b96f6050c5e84bd3828616cc5e953c783ae07640ed8ae902862b52177c0f905de351c0d753c583ae) (ReplayFast.packedGroup 6 0x2f863ae869c84a7094c125833497a715ac18f91c697a315ac20a4bcfa3b604125e2c47708524ebc2124bbf864a45b25dcc2631f4d2ede2da85bd084d2eae15d8c1097270aec955443b807e11ac21d842497130f4c6e284cc96fb15ac8ce4b7b863e473c8d14b798b2e02ca5bbc3230ada471a5b8d32908512da62c58aa696cf15241ed4b65853609ca5b1c60b0b2d2d862848d9e96af05f411c8076968b21bc2654aab83a62aaa177c1d305dd22fe0ea88be9687196c70b4193807a064a18cc36506312cee01f8da496730fbc9924b33a67e1092023c0b3008d22ae1a688aa8e6b18e439a4b3189561c8a2cdc2930b350bee14382fa965b10fc9c84b2985ea4b1a58ec34b256522463b38890961316cc9ba4b07880a4e5255cc03f27312abe32d8df4821317840844aa98cb63842550c66526192a3631e91b4910716cc441487f86fe21fa539c381276929b61ae93b09153010c9be43ff8c760ffa44ec389273921e61c4936290bb151c8de4835897a4862409c31123a11f361be93488f23154c979478d801200cc0688775861a04ea39bc4b101951cd635986528e4712b41e045af88c609a430b459d873e0eb416e459b895202d45bf8ab88acf1674304859a8ac3144c1e844ef8b721d22251c29504e50e3e12881fc86330cec175877485f71a145eb4245852e06961bf827283130eb41d382c4830f189c21b83c1095a10920c2c0b30c220e84391875c830704c427888750f9906063e7812e816706940ee81d7039a07640ed8a8d0d8e4e94059818516f61da40c38245176e2c24554838f0a821e342ef818306920d140c48181069a2fcc61c8c790dbe19cc6388c6905f64d920c1c18503ae09145db81d9034a2a349d2838f0f1a0dd40598b7b03b62c2417e854103ba2aa43b486c7039a060c5f9828b1069060e0c28245039a06940eb8bb703ba2aa40c381db161202cc5bd876905fa076454693a5071e1e341ba8541030631d42ef86c70cde19c45e88c690b661cf4251879c848b061c059818516f62a3436381a5278e150417e8245113a2f42122c1a5030a07340598b7b030e0cfc9e382fd03ba075c0a18a8903b22a349d2838f0f1a0dac18c8aaf0ed219b43378bc5172601e4027828b1a1e1dd4192881304890c663b4829309521e420c3c0b3030a2dec3b48a8d274a1b1c0d281dd03ae07340ec81db16ca29cc56a8b2d0a820bf41c7878d0bbe061c19e834106762d0c5be8b570ce61b7c5b88b7724a64d920c3c31903ae07640c28b2d034a2a349d2838f0f1a177c5b2836901662dec0ed8ad505fa15040ee8a730ed21b1c0e684ef05160a4c0c38b43155e2f44338873716e22a9425185af107113be3b481cd10690c660eb81d9034a2a349d28185071e1e345b28b2d06d202cc5bd81db15aa0bf42a087690d8e073418c93c5106a061e0ec81dd14e62d940d2828b05262d0c3378aae830b2a349d281a50c22075c0ec83a1030a061c3888bbe830f06940c2814703ae076c0ec8149158202cc59882fd0a821da40ee8a67151a4e943638611039a0e840c38b250946168c37e88c11186314c4468b070ba22cbc3c686b30ebd061e0eb81db03b22b0459882fd0a821b1c37e81d903ba075c53388bb11822a946298561166619b45838b2e830b02cc54686c7034a07740ec93c916d2150417e818514da061c2778b610dfa22ec4608aa518a62c1c5b3866d1b2615862d2873489df075c0ec8b210ba6077453693c905fa15043b481cd0946168c643418783ae07640c28b210ba6077453681a5279202cc5b482fd0a821da454686c7039a15840c38b610946321a0c3c1a50ac2075c0ec81851642174c0ee8a6d279202cc5b485410ed22a3436381cd030e22ec4618aa5111a12a45b3866d0ce2364c5a2873c830f06949e480b316d20bf42a08bbb151906160d293c901662da417e85410ed207740eb81cd028a169c53e81851b26061c2b7856709de2ecc33688a9177113be251804f10722174219418783ae077453e8a8d274a1b1c0d281d90dfa23046298b07177219b4337807917662e4c0288d0e830b06949e480b316d20bf42a08a8d0d8e2272059ca8d274a06940eb81d9030a061c9e484ef028a0e3c3c680b3278621e45da80dd1acd21e60eb86dd174a036c6b340b383ae07640d293a5030e13bc0a2838f0f1a17443b281dd14fa169c9e486c7039a1b6436d8bb5174a14ec06e82f5016513be0d2818727924e9436381dd03ae07340ec8a6d16420e3c2e9878d0eca2c7436c86db16c62d3c2d0853b05ea038c059cd670ade15b46ae84ef0cbe2a8443c887519ca204441c80b302612c760eb81d916420dd42e981dd14da4f240ed8d932786169439a88d311b6238462987510cfe2c1c5b3864b0c922fd459c4187a74a1b1c0d281dd03ae07640ed81470292299c560838f0f1a1c442e8836b030e2ccc1a0873711a6236c4708c530ea219fc5838b2f0c9619245fa8b16830f075c0ed81d915821b6436d8b29163a038c6b34185951a4e940d2861103ba075c0ec83a1030a4f1c0c38aaf0ed61d743c6836b175629cc1498b07167622bc4528aa517120d0419d8b7916f92eae3b581a5278e1b1c0ee81d7039a050c19f8a8905262c1c45788a5107a2a9417a8bab0db62f445e9873c97131b1c0e681d90e6e20f45be82f516f31b6c5ab4b3b864606920c3c185151a))) (q (ReplayFast.packedGroup 6 0x1334639886d2132232c0bd83150e29529e39f94a2a94b473c15854a383be434431a9110a9434ca421e88150851527e2f58730a93b0c54318862f0e661c3c3979112a9370f1499484e2a9330c8c8895497800e0bfc184811f27de2792a4ac44d0789524e2f284e4a9230f0c00381df0c56153c2a69195023e194415283010455523e31583070616195aa46c9c513920f244e64e2d8c5638b2a45c26104ce449a45ac7a7116952261908e9a962b2c540d65487808a422a177c36f05dd22fe3b588be96e3010c5b85343a6860f12455c76711550bee24d82fa965b197c5965363808a4d8a703c0451c0d10ee331843aa90b18ec9d0485980862162a41caa917c10b06285929e8433086410b82c096cf154c5b3548186120b1aa3fc2e3135551f613093aea8f7161c214542f840250bc0fe529d84c24a72a3cc351065951de39f872890b321649f4547588ee231aa39c2d518b551c618f91fca8df199493c546d83be48e2a35c22503fd4fa6021847927d151a62f08596a8cf11e41f152438e7e490aa32c2d71a6d518e35986509bc310346f04c4180063102a30c56b0a0e461aa2fc63520e5517639f8676a8b70b240ff545988aa328a633c8451092467c8fb92ab18ce4762a18d17b22e20f3ca188208a8af10a4390869ca83f1afca0f53638cca4d8a703c6651c0d515639f86e2a8a70b6c69b4bdf8a0e2f7c264886b10e645c44138c67255520ae4158326a8a3417c06890a4a89f42ec0689074a89b1bdc1f286fb0cad4706131823081df07440774c67856a0aac8e040ef83a603ba5efc50718ce4762118cbdf056a0ac440f882122e22024118820897bf07fc100820f04722f7c104544ba11a03448235449a0da03448595447839e074c08053d985aa4f62a22c559154d510e2838166a88306fc05153b7a33e187415893b70e2946ee16c91baa87f15ac8a1543d8ada454aa1dc7fb112550e639f86748e271d3438954378ad6105a620caa7088a09446209370a86b0a8c0665433a39e4682a18c20f25dd50be15a820f235536e62158db8a85b0c0416f542b87121d82a14c31f182d509e16c850b1c7150960038db0a847410c0689088a843197493c51b7848e46daa0fc73f0dcd507616b91b6a837091c69b51c1a38207faa0cc257155d505e0938104a82b193433e5413862a4e92a08c7830ff620949ec540f8b2a02caa06c5031b3d502e40e82aea8132074079451185aa098c2884db98ad636e45e84c1785aa305aa03c267046d501616a9176a807140c94f54018642305a9ffc6870e2d45de19091768f0b0c843c253fd84c64fee190841aa7f346cc20b4b79874218641d4833116f14e7e2b4939ea7ef15ac89253f5857a2dda98bd31704014fce19291fca7e317ac3af53ef85b2414a9f6d05b01a24282817d02f01aa3fb2815d02b01aa3fa29f5c1a127cf4f9c3bf53e987be2dc41f14151834205443bf53e7a402041a664c26719914f962de8de98b8237a29f1c66508514f86133841aa7bf399c0688e68a7bb414c0689098a7b7142c63392c291d31e4c4744b71915211e45b89358a7b3082c5d082aea7af098c1198cad04114f562b78414a7a720344128c56a7930c8485253c788f20ffa9e2c37d0ec12f163318bc4a76f1ccc9db53c3863e0c8c8744bed8cca2fb29dbc2b50dcd4ed618f82d522ed4ec61ae8194a75f0b5428853a3857a43c234dc3870d364cc29ced10d01a6414a3c2c78523f94e6618a82b2a72b0af49c8c2d519354df61a782c8a6eb0af4157445386a60652225c44b08a54d961d2813a88e3120c23883368f1b1e3401a4c658472319263fc56b10e6216c63f88cca6c716442134deb8f0637aa9a4c267254505463ec8150a2db0c7c8b6533f85aa46da992c32322750f6616c83d8a61f13b426547a38f461052986c45d11a1461e22e9186a06b4c3406a80d320694c3684880d120954be62158c24a5e73f3c0699004a58f401406a8fdea56743d406a908ea4c70c8411b5219a04603547f251e781aa3fda64bc78708ba325a8eec85b25c1476e2f881c6a3a317140cb4fa79f4e1cea8decc8723ba4d5240ec7b9103937d63c1831f1be946d61518736a34f00c45ea8036909f213c46e48119022237a8cbceeb01a23bb28c1c2b91df946062769354a2f30aec15c90149f4f234c43d85729c2f1f6c4124c31857a30c2653c003194e10a2708c46304ce06841994e078b2210a26fac80d04692ec62898bb09bd7203465e4dc5a3721332346c74b0d1936d618f82349b530b541054b89909221cc5c44da5824a03ca6cbc20f0061364e82680d12125361616c91809acf0af40794d0f8176343a6a6c56b1689343e66787758eea00d2653c0030176329c2f380a299db0a6419a4ca78006329a66fc2632545331628491e726a9329e05d9197014632961c281c6898f15ac3c38873098d321e28483d098f704dc09d8553006931e603880750b8a4a2263bc33524c6187c292445388a60cda63ac5e325f131c621484250bc216dc2cb4c6d83b207740384c69869e0b1a633d1b90991310662080769873102c01a4c3386a64a22618c31f0561304621493a7261d2e8e1c286a695ef30cc5d180fb15ed2ea62f381c495ff30445d480f915fd30ae7b3831f1ec13056181813a982303fc07e8adc981f0e140e54bf5853203325f9c2bb05723d7a5f3c3870ebd) (q (ReplayFast.packedGroup 6 0x19e168806681db0b4415a80679aaa019c6b981d3039e1f0a033c1d303a20754069940b01e203b42738015002236fc67a81df078a0f0c004806700ca01840fe802f14a9312e00a80111b7e312c67a4aeb83a6073c5758adca9a70d640ce44f989f2525aa68c371035953360088776a34b0c7c8d28db4a993098c104540989da0af4a049374a98f1cfc32e93a50e5617942da8594a7eb0c7c40688251b6a2bfe0f882b0953713b49fa471795361d3438b47c3855e1f0c0804af795fe2bdaa5fc5b50bca0cdaa5ecf7d1f7215bc7e248299052425c8488569211d20a6414856f0ada43d29e0d3c1092152ee89790a10ade44829fbd3f72256427c2b7911ea7ef4fdc2b6856921394fde9fb90a48dbf2edc36f54b78b6e10642cc489ba142068482d47178e2e187444d4b638b6a2d8c28054b588aa4992a59d2730b2d52be29485270a8a0f7a8edc0a123b60292a51c33b294552b62e09288a95317140cd54a385e620c2a4dc2a70195525e36084e2a8ab0abc40f9413a2f615829f7c37f05360cd29edc127001a03ca9bcc6b3256b19e433a835f0b7e1d2254fc6c109f6138236fc543182103d6666861b0c1a1b7ca51862b09f62cc407a8d770a4503d6a5b86df294613ec8868fff01ea156427384cb10e6209c15782d103be434400a88690f7203cc0928007153d333636f84e7296e03d42ac94a31ba6077c8688007141633342f384fb1ffe443400a84cb10d21ee40798125023a4fba666c6df2946374c27f4a0b8b6a150c2f083368dbf03d46e986df141617846664e35a97a1b8269ed49b0785282e50586df01ea374c666c3c317b20f12505c0070c62138488694b701ea156431585e30bce0f8c88493ef0a0e048c26682d11c691c0e25786508dbf528c318800703be1b7c37086e506b60b1417f8309141644343818a9f823e4fba381c63129461b7c37281df0dc20d6c38182c4941718c4a5186df0dca077c370835b058a001c27087038a8a523a36fd4a30c62001c2a3870309c252ca07acfff199a444ca51941301ea1efc41281df26f2434207ac1df21a2005415c93db09ce03d4a5193db03be434415c8ccd2226282c95a817d153e374c3188007000a18bc69e86df069e1ca41be832d02e617cc1e0840109fd34f666691131a7a528c3189454a56b18bc95a89c2941705f45058007000a0c540a394ac999b4f6ca5180050c5e2a7c213910b141615a427d910c94174f6c27394a303be43447ff82b9002a282c88984fb221a132c8e38869199a52ba505d4a327b6077c8688fff0572273c36f8a9f09ce18bc6e98631256a1ca418a834f238e0b148868309292e0c1c27c84f5125217ac9b48987066e3ab40108a0b097219d29edca9f078934f654f83c5153e528c0ef90d10dba4f6c69e89c6a7b7528c36e86d927b63ffc002862f153e109c88594a31ba6077c8688631000e0ae44e78411139212b4a54910d0ad2444c39485ef09fd52a627284f910294f6e1e08a9fa946374c3188007153e139488694a927b64fbca5f910b29765324a638337096652d4a6694cf8db20f0aa66cdd3153e18c400384e5221a4fbca5d94a9297e442ca6494c7066e532e25a84b31a195326a5f910b153e18c400384e5221a4fbc002862f0246047418182df07060ddc0bd87312132444c2b5832313f1531e31585f1037e0f8c7ca910908ba141c51054bba976528aa5fca9f0c62001c272910d27de528ca5f94bb8dfe001c31594bb023e47e4a62c133026a530e32b94c18ca20a9493454bf800a18bc21493a7153e18c400384e5221a4fbca548dd3293a0cdc2f8847508f6048c08e9109221e0c0c28382df147e0ddc3a68731222552eea51863103be52ec37086e505fe52f61ad82c4a97713f4a5147038e06155408f811d29730e0416f54b783be34f486854b5947a18ac25984ab275a2844a5b8a28a93b4e9c94a8428a7b718c400380050c5e1ccc9ed8315293a1cbc88983230e1a4264a5a8a46a96f0f2488453db8e6618c40038a9f09ca4434002862f27b61cbc4fc91130ada1c2c84c8a01296b22740bd53dba96a1ccc9ed91130c6218bc394837d29522a7ca5194b705be0bfc18286e2a96f0df4a518631000e077c091811f0be652dc371834f06120b12a5bcdd30c5e18ac2aa8311066e12cc25a8655263a19daa5ac631000e2a7c27294b3a21a4fbe82982e327de52ca9edc631000e2a7c272910d000a1c2416693db02e60d4c197837702464fbc82994b38a16278a9edc709059a52a43188007153e139488694a31ba618bc1bd832f069e0d4437386e309ce153433b84b5066e06d49ed9052a9630b34197837b02e552be0038005062a0c8ca56c179213152a62de9494953f10ac3188007153e17142de8def0b8652a421e910aa95318c4a5186e10dce0c2c886850303be52a4a55c34f058952a6003800502f231cc84c4a9f83be434454f8d3d85723ffa54fcd3d153e443428194a303be434400380050c5e0f0c7ff84e7002a132443488730f72209c07a82b102fa0c540bc90990646051c88992b5139d2a7ea518631000e2a7aa53c6dd0cad34f61dd80050c5e374c40a8429221612cc2a283370bd6140ca518631000e138c88694a70dce1ca415a91130ad213345238a4510e61c3469e54a7800a18bc6e988150852442c2598545066e17b4281842b000e1ccca5391130ad2) (ReplayFast.packedGroup 6 0xdfc0e6819d26764fbc19a85c7052a19f204ec063008e015c0ea81cf017e03bc53f802f013903be0ce85c1267637b205fc35d06a629dc1168a7c813b073c0ea884d150e23bc18181410bfe0e442fd815b18f629f4085822d013a29dc0b0835d151206742e085c7150a2a2c261870f0ae221ec469873a80df04ec032c54f0785018e023830300c6019402b81d5039e01bc4778c6302b631ec53e887f045a29e2037c0470606018c0328191039a00ac062806b07720cd41bf81cf00ae00f4181806f01de153c09d810b18c61f14116895880df139c1df406583aa073c53b8957005601ac6318b8480c7011c18181d5039e01bc03488ef18c604ec2a9854f077d011e0ea81cf008e018c03280bf084602ec0508a7704ae0a541ae80f08847018c03280bf0606073c0ca819706ba184c4ab940c817f01940e981d5039e295c56c806927610196023823900ca0d6494481950b8a3092032c063008e074c0ea81cf00ca02ec4778a57013a0c0c085927709bd01960328196813b07540e780be80cb17142e0861300ca0c0c03181d5039e04ec085809d017f23bc004409d80560efa032c063008e015c0e981d5039e295c56e80bf08a62b7c1168adb06fe4d3403281970b8217145728ae1039e074c1b08aed094a236c42f8197039e074c57186050bfe16ec5748411085d01960e781d315c6075452b81cd1ba24ee40cd833515c2108c57485c10b8e0c1420886e915d638a2031c04700ae074c0ea81cf007601940318a57011e2b6c116845315bd018e023803b00c602720fdc5c1077d03be5da822d17350276023803b03aa073c04e91d1150102760e781d5008e019402b803b032a0d4c53e822d14f202745418043109a065c54385c10b762a140778a89098610447104065808e00ec0ea81cf00ca4ec453b4065a9aa011c01d81d3039e2b64031c02b23a20f02023cdbf008e00ac01480630606015c0e7806500920174062806b077229d40fd839b2512184c09d810b0f8a08b44ab80088f8b257c00441fb86060ee43028397039a073c19a836106b207ec1168bb3170e2ef43e28ba483f70c0c0e781fa94eb011c032806b018a01746df802b00c60c0c0e780f106b229d40fdc95703f52e1693b83be94eb011c0328dbf00ba031453a80f1860607340e79289066a184c1bf813b12b203c253acdbf008e00a4032806b018a01243028397039e0e6c1b08273172e2e145ca8b9f0f8b078c92641fb877e153ca064065832a065c1d386150195011e0318dbf0606015c0ea81cf14ee01944268195032e2a1c1cd83a706a60d841ac85c10b7629f45458a7b150a03bc544822d0da6130c3878a791c6638c4023827880cb07540e781fb150201942e2806314ee015c63c8c3307360e9c53e822d04e629e20fdc1d5039e07ec3e28a7c83f7018c6df8057039e075453b822d14f2091453a83031b2a0d6453d81fb1b19365621581cd27de365494440639b7e0c0c0ea81cf06ba4b54477819500c64a24309940d81e204ea6dfc1d303aa073c52b8dbf25ab0d740348bff0c2a066a6dfc1d5039e074c52b805715b21f1456f822d1b7e2b6a929c29904e536360f1831f1b1937f61a9832c97ff01a45ff4df7845a2b6a6e8c06b295136fe14c81a49b2b171c33e4d738c12065a67ac0bb19e9355601883010f8133d61c087df03852f6692988d894db171c0ce422185fe08823e1c38105c11eee25e949a89bf0c0c1e1802b005e31ec078c10b001103be4268303032e184c2dd813b0216137a076c1e31051019e1ac82c480af07540e780671bfa03b46b9805709ce03bc078884d021e0f0c1e283e500562c8c4778a870b8a00242618065151205840cb40f180ce37f40768d7300ae139c07781d303a207341e183c50806101c078838102321eec56984c315aa179c5ec47bb83a607340ea85c5066e06d40cb806b11d63652078c1d303a207540e78ac114ae17140358a6d005a534c0fe8ad915ae2b740f18dbe81df074c0e881d5039e034408a810b1582295c1e285c500d6065a02bc0ed1ae6074c0e881cf1ba2015c068811502162b9456085c1032d015e6e88cf500ce37f402b8dbf002603bc42680f081df03b46b98dd119ea015c6df801300ce37f4077811901e31f0c6cf40efa81a047202bc1d303a20b4402b82b5055e03c46aa40579ba233d40e881d5040208e46aa801101de015c3d087ba9b2b074c0ea81cf14ae0024631917d007e36540e48df70bce15ac5324dd181da35cc0e881d5039e0b446e894d70216043c6aa92d51b7e077c004942f00be018c53354d79ba203b46b981d303a2073c16894d71aaa4b546df81df285e01a402f87df1581535e0e981d5039e295c018940b870250b23e0c35d066a0a743e052d5802a0ae4a0580ee9be3111c1e04c4b82ae1f161a9923081e320943df80f08f87141ca428df08f830a7c01840ed80ce37f41688d55288e1f0490087b9108a1f0c07680ee8f87511c90088450f821ee40e981d1002a36fc3e282b501e203b627383c307ca0fd46438df080cf0b4407680670f8635cc6aa82b91b7e1f160ff8dd1041e1f14a2347c380ce03b40e881d51aaa0ae46df81df040208e43e18c4b059e33d496a80568f87019c6aa82b91b7e034c0ef800901da088410081ff03a607440ea81cf0f8653545338029158153561ae806303291f0e0e683810491))))) (q (q (q (ReplayFast.packedGroup 6 0x14ac17286051ad618d46c346058342181233ecab51b1d18160eb9385175d180e2048e1e8bff118c2b98e0e8bf707740ec800300e515ce22d84611a5515c621786110c321b0c0cac5950329137e3ca823288cf08ac32a442f8c2218642cc839488470ecc1d4845104a90fb6196940e87d718d469f43b78456195a1cbc22500710e56059839187520e8419742798ab20c5405942218c22075c0ec86190b2a164c3938170832b187c30881d70752188c1d080b303260cb20b4c3a9074205a20b5c16b1a763484131845b169505ae22e8d01169609846f3416981aa136c0b2c32d0165056e2de850082ab040409d4153a6220f4208ac54d0e0d042e2a684e0820315242a784e081e30a8c06740c59f323e7422d8f968133150c2df8336812300f401f8598811f0e741cd82c480c70e0408f81c480bf047c0e3405d80ba42cca1e914c80bb01748ac856f216901762b585692175015e20885a3107221f42b9404780ba0efc02f805d0606011c0e881d5039e299c499805706fe023c004810b05c1015e0e88047039e01740ea8a6700522c5c02f80bb005624cc591830300ae18143018397072a17ec00b8b1b013221940628063164e0244004810b00dd0316499807b06060fac42888050436087413181e108ce2c9c048800902160b941cd8377013a2c841168b188133011c00b805d1646212c302860307d9018e18183c91656044c0ae405f80ba011c02b8605072e07440ea81cf002e017c0318a67164600a43dd8b17165e02645938737269a0a7c58d8b19018a1ffc45386b0818b0e5c1ca821b043a09841208ce0813307540e781d114ce18143018099166a0e0c06282fb18862c6c33f829904f103161c18303115a20bc1f583c91656044c17240998c0a180c1cb868116be2f5a030c8e50ea1017e02e805f00c20e0408785f1039501860e88047039e01740ea8a67005203140158b2300ae005c03081a5163609841318d39011b1acc31c8654810b00fc004406183a2073c58b86050c060e5c1ca821b100620bc1f6405f80be07440e7804700ba01844268b2a80bf140c02f805d008e07440e7806316462c9c1e48d2900ae075402381cf03a2023449982d1010a1ea490087d90132318c6cd831f029502660e981cf020235e2046c2611bad018e02e80618702043c03181ca80bf0174181804707ba0f94591838107210176171804700ba07440e981cf15824c8c56983811222075452a811500120184561829f00be032c39b8bd50c1a12dc56883dd159a072456783c9008a05ac706841115a901860e981d1008e24440e78ac1022a015c02e800903aa295404684bb00c2032c1d38299158a08b45658169246101860e881d303aa011c52a8911039e2b0408a805700ba00241c082d118c6018401f81c9159e179c2f88ad515a210446978da123de09846ee408d83a607440238911039e2b0408a805700ba4c8c569800903aa2954566803705460914562822d1596311430685e70be2032c56a8ad107ba018401f83c9159e1044706405d83a2074c023891103aa29540e78ac1011a1f7c0e881d3008e073c560838105c207440e9804703aa29540e78ac101262b1402b805d158608b4565808d12220e949188165001101760e881d303aa011c52a80bb00ba0e94110405d83a2074c02381cf0f862b02023c0470702017404c811502a6108a04cc05d008e0e0433e80f101320edc0ca409981e2137c217804700ae074c0ea835302aa23ac2b880990011055626f842f008e17fc02b40f189be10bc02e805703a607540aa83a706a60d840d280f10ae10556023867d09be10bc02e838100ae074c0e686e9032a0cd40aa80ef02b60a6414b80308cfb137c217805d008e015c1d683a50602469c33e86e982ae065233ec0310bff024c04681d30b8b03bc0adc15b001115c652d8a59045a297226fc42f00ba011c1c081cd06ba08843e044538c4e19d2110c3ad04420952217c047077f0e041df44239ae6071a02ec047070201741dfc3030723043c16e4063821e182c60a405d808e0e040e981d500ba02ec01d803111d60c045ac405d808e0e0402b81d3039a018c034805d018a312c1df833503220e421dfc057008e018c625805d00d2074c1df815301de002493e815a877f03141c0805703a60e460e18115034a03bc67a815b922e08b448c40ef923e0022031c0470702015c0e981cd03aa35540188a59048a296c1168c4b14b9011e0e98063039e075452b80ef00d22b6406280bb008e244c02b815b15be08b40d28ada81df073c0e9806301de2b641ae842281df073c0e980631226011c02b80ef02b62b7c2178df681df08e40fe81cf03a6018c489804700ae0e441df8ad908460d4c1ac8adf15ba08b456d842f01de2b5a217c24517e221fa211c19d267617041e243bf86ba09521c8c1d5039e074c0318a5700ae0a7c14c8ad915b608b456f8047039e074c031891302b507ee14e825482c30dfc67640f181961eec25b867c813b0a7c12a4063860602fc04e802b00c6067499d81fa81df4a0c0f18d4f057a0c846e493a51b9d02fe1cd82de813b018c4268303008e07540e78a87013a29e405f83a706a60d841ac8a7d01de153c09d81cf03aa0dfc4778bf104e503be0e781d514f62a2c47781410bfe0e4454286d325062a2438780ef109e1ce2077c5ff0bf61c3c2618570817f) (q (ReplayFast.packedGroup 6 0xcbc022817087db49e433283ec8c0b18445bc40f3875e0e849c480d11b4e357c16f83f31bc60b5c0ed81dd11c633541e184e701e6083c10587f9233e46846ff40f3801a2a8c30282af103e20948b887bf041600840794605856a0ae40ff8dc68bff083c01c45af801a004465b457380221e1a1dac1dd03ae0ed42b985af00aa29dc0418a8e8b5f07740eb81d914d2020c533457383ae0764028807f009e2c621dac3eb009e0ed21f5c1dd03b22a4402a8a6e844333440938d5c82d3345465d8ca11a21057e110815f0c22188c1d0863902d2128c2458aae82d305a41f58041085e19a41f6451f88ba348226cc42b190508860b4815f047208821edc2611c050886110800303ae076c26c811d07b6140c6ef8dd31bce3764464842317f913660ee81d70c22188c24483b3074209d405382210a3e13642b985af04c2099c6f345af83ba075c0ed823315ea2a645cc880722f60f3c1e983e5003a03ec0198cc28ae70ecc1d0827503b2076c70a848d1ab22d2457a80d92691147e28f8e0f0ae6385228fc45d08c6389226cc3b3074209d430886230912075c0ec81db1bf2380c6f98d751aae11742118b4915ea2e6406c80fb0ec50f6e0eb81db023604741688503045e380c2d78df2845f32f48b98d36844307740eb86110c4612241d983a104ea029c6908d3b09b234920b5c4170ae634ea0b4c16b03ba075c110816901424e1c34c869508aa095c302815f075e07641d483b30742076c11783db0bfe0fb408d811d02e205cc1688503062a15648fd92350c2e37ca0b4c15f044208e40b48dd31ade147c6c8831f1b6a1cde405919f2585147e6b78dd91ba607740eb86e91bc60b646178315016615645819318845f10bc374872082d3057c0b48d7b045e36746f9823928e508be0af81691af637cc11c83af03b20ea41d983a103b60b7437482d518ee384c617850b062a2c145ae80b30ab2147c94f4169844218140b581dd03ae07641d483a10142028c12b869908aa1a540b4822f01661c9e0b9832c845f184430c822f085e16541edc6c307b508be2ac81d703b205c418a91fb1aea1ba418a8559270237fa0b4c22103ba075c050816b01461a5422a869904ae18141f58611075e0ea430c83db02d208bc05985590b262dcc16481ff041e4882117c3af075208840ee81d7014205ac05186950d320f6c0b4845504ae0fac11c83150e422dcc16481ff041e08243fd87f7108e20241e9822f0a0e37fa302c22103ba075c9e586048cfb3254424827a8c0b377c6fc9185100e20348b88209041e35740ee81db190a00c4668451f81b235621dac1d703b22d2403e8b268443057c308862309160e842518aaf02d7057c1f58611075e07740ec83a90c460ecc1d081db091209d49c3825102d637e470192351be6349467b857304d22d2454c80ad009e332c9bd83b482d70fac12886110c46057c244938707660e8413a823903ba0764110816b0a3e38546f38d3b1a0e117413086048a3f05ac1d983a104ea07740ec85730a3e348467182630c0b2d240278a988a3f0ecc1d0827503ba07640ed842304662d2457a8a99100e013c8bd917119e233ec1048c0717b90886308862309120884712416b82d634ac6808e14844307640ed8e0f1bbe34c423182691bd62d2457a80d91ab9057e110842f02be0fac11c83ed0d8651b431e8e031bce36ac16b8c5a8443057c11c851f0442380c6f382610466201c8b8946484430e8428f807b09460fac308863d0442196c96286c31679088630f86110442000c9c485271ac9088631e83eb0c3e184411080d10a4e475228fc15f07d6181428f867c8e4318441d4861907420cbc2c980b28a3f18f40ef82390a3e1ba40208d251a42345416a865b25fe18cc3618d448cfb057c302863d07d6077c11c83a10cfa000c0209389094634946908d150cb60b543198c2f25fe0c546a280b30e422afa33ec15f0c0a0fac33e8d251a6219f469a8d210c7a34448ea850305ae322c6378d4518a234fa33ec1dd03ae1214051460583ba075c1d983a104ea34ec02080a087db18441d4861907420fb20afc63b0cfa057c11c8605000601049c48d251a42345413182d51a59181611c8604844318440eb81d90c3205cc2c9822128d918161d983a10cfe09d40ee81d70c091ba60eb81d907520e8406a8cf9161d19f61d083eb0c220ea430c832d016616642ca86698d8651b2302c0a11a4a348426ccd1104c608cc4039171101a07740ed8c852992365c65d41958006184430c803d03290f6e96283ea82bf1844311867f00f6123c1f5861f075e0ea4302815f0c7619a496284d90d7e1b0c29383db0c9a516a26cc611075218641d0832f0166164c26c83e28c0b147c9c485ff8c220ea430c83a101a20fb20afc3a10c2219fc3b084230c4601ec24783b304ea0ebc0eb81db05ca057c57a8b99180a03e42b8c2d71add108e1d783a907660e8439343eb83ba07641d483b304aa108c2fd8e1f00e6001401e803b085e15c430183f307d5057e1d783a105ca07740eb846102be4db460543eb87660ebc32e863304562aec30886230916190455684530e7e0fac2ff8e251c06336470a8de708ba098437445ff87d61844311848b0bfe18121f5c3eb1a39181633e83af03ae0e840ed92070c091c9e133826924691ba60ee81db15ea2a6400d8bda8c0b187c30883af0742) (ReplayFast.packedGroup 6 0x29520a6c0010efe1f640a647a983ba07640af80788e431ea4390482f83b2076c56781dd03b62bbc0268a5e84f300046ae8d3102fe05360d0814b04f205323d4c1dd03ae07643d48b25009a2a023d4c1dd03ae076402a805114cd1e7e02193568e4307740eb81d9171e2c640278a768cd3020c20d464383ba07645588bf7009a2dba2fdc559263115c60ee81d703b6020c0408a56829b06840a6442f8f06209496143ed8c22075c0ec861901662f2c0b840d9916a1dea02dc015253d000607980d91b0e0004215805b1c1636041e284e707520e8406b83ed09961564059832f26c6057c92143ed81e60004215805b0bf633a453f886e80b703cc06c8d8700b60004215815f2486382c390405b81e6000421580d91b0e382c07980d91b0e24cc6748a7f1b0210bc68a805b0efe47142b8866907d915c6000842b0c4e15c427384cb0ab202cc41784268ae347fc000442f81e636044998ce914fe00042158043115235ec2178627084e10943bf87870ab211548e2884909960f3c2738dec885f03cc06c8d87126633a400081dd03b20ea41d086691ad20fb41968a7d11f6013c49f405b80f603cc67483a907660e840ef8d751ad609546b78273048209844c8400181e610bc674805b000209046ba409181aa1ea202dc0f31ad6000411c80f31ade15c4a17400181e6190c68a842f19d229fc0ee81db1516330c4718d7b0f0e000442488730f3e016c0488d8114ea2a3e675923e812303cc06c8d87085e33a40488d7f0d8213ec604858d26352a2e079842f18be33a2321c0f3012235fc4548d7b085e33a43218a7f81e600446a446438f061fec0798d6f03ba075c53f8455014e095c3214a7f81e603646c3874f0ec60f948c78a748c8715c4106442f81e602444998d7e812303cc06c8d87081e057c048842f1516508421780f31aea103c0af81dd03b2190c636925f007635a468a8a7f0826216c3c4863901e6345430881d703b2188c6c1848f04ce2e645a48143046d2a2e0028c6c8c87057c55d803b18d910be321842f01e63454207815f1aea07740eb83b3074235bc1398261151e336c5c54643885e03cc6ba81dd03ae190c0598559082a320c42d831f0f1235a411980412795190e0ee81d707520e8418a832d231a0104581442f81e633a40488d75081e057c06c8d87048235ac0ef865d0e7e190c33b409187520e840488391865e02ca048c40f085e03cc30881d703b218642ac8593082a035442d839102e2024467480f30ae63522198c599066202ca542c4fb292d29fe079845d08c235ec31e8d828c8749e43218a7a94fb03cc18f8d7494f7057c0fe466983ae0764022866902e5036606c86c7075e0ea416447a983ae076454546958b1610fc97e40d981e6352415e80d881c316345f140d981b2139c0798a7d1b02352434a80e119d11a56079801100021e0c3dc882523620ac46b483150166163c6c583211ae9038653d81d903ba48cc0af820081b303cc53e8d811a9203643d482bd1a2a038454b8d9919861a5412e8a7e8d2b03cc0ee81d92466163467486951ad129fe0798d7b1a2a18440ec862303b635fc245845d15f603745a947a981b203cc53e8d811a92075c0ec81db057a038454987a901ba2b7454c8af88f5307645a780f31aea214418f8d6881c307640ed80e701c22b1a06cc0f314fa36046a481d903b629fc68a8a8516aa2bf406c87a903ae2e9c0ec8b5501e630dc54cc1431ad203540208170950b03cc15e8d4894ff03cc6a48a8504ba29fa54bc0b315270c54548c2bd29492a160798a7d1b0235240ee81d703b248cc6748a8502fe35a406a8a8b8b1a01140b94a8581e635240ec82bd16a929fe0798d7b00f618440ec862303b635fc245845d161a2dd406d8c3c94fb03cc6a484ed0c321b1c30f84c10a02076c15e8afd03b22d5406c82bd09da21bc26585590f5202ca53dc6351ad529e636192388ae303cc2b84a7581e6141c2898d8094e303cc2898d688fe708543f9820a94d7139c5a247fd8ffa0832123c247041129a621f8c6a94bb10ac5be4a5b8026090496b44239b3a35640bf8cfa87b7108c1ed493383ba076491948e594e22a4c02a8ab290fb07740eb81d9076a2a5c43e8be9009a2d1a43ec07d01022f0243dc559082a105c22a83b490cb47fc20a46698b1a164433446e987520e842c580b3065a20bc374485180821ba228fc51f1bbd213e15c8c9a9097098496d482f87520e84022832c8f871f0c65f480387520e8405984e30d860cba079c0f301a64e223efc43f07811f0e0058ce48efb1df404447a9862a5292302d1a3001e473a090d29f0f0615644129399016503ce07983c7024103ce090938901a2001c079863b07d904861d781d70742076c30282df0241181630f86110a450fb61f6860481e7187c30c850101e609746ac40f381e603449c4479581661a662ac929e81e70ea41d782c90c32187c28080f303b2076c34c8daf057a13b45aa8afd01b20ea41d0832d01661cee2ac8b448d3303cc34c82bd1c32186430f850104b91a661d483af0592186430f850103ba07640ed869909da38644718cdd0e762b1c535801d07e62d4239dc61103ba075c0ec861903b603740bf8add1a160514919859516011a660eb81d916aa2e9c0a28143238d03ce0798e128d2b07740ec80ad02fe29aa334c60503ae07641d483a10e42))) (q (ReplayFast.packedGroup 6 0x2b4c0278b0a87670e5c00080fb0f0e21241e6419581e6187c308862302be122c390819500fe14ac1d4c0010e420ea407d81dd03b223921d0c0a7072e07740eb81d903b60f1c47181030ab205d418a83b307420ed41ed841b0ab20ebc0af8721072e000466580ad07ad0f6e1e381030ab20ebc0af8721072e000403e83d7875203ec07c8120876b0e5c3c1880d03ae076405383c7020615640ba831519ee47f467843a187660f1c081855903ae07640538175062a0e5c1d08cf70836098467843a187660f1c081855903ae07640538175062a076c0ee88e3072e0ed41d08ccb0836098466343a1878e040c2ac83af02be0ecc0eb81d9014e05d418a8397000202b41d481271aae0e8420d43a983ba076c417893311690e861d983c7020615641d7815f04ae21f40eb81d9014e05d40c983a907420cbc0eb81d9078e040c2ac80a701aa05cc3088623091e0014361921c876b0f1c081855903ae07640538175062a0e5c6ff841b04c2378a1d9c3c7020615641d781db03ba238c0c98ce319760e441988d34875f029c9b1839487230e5c3c18825101a32cc69281d703b2029c2ac8175062a05040e68d3102be158c390841b046a0a041b894d10486475c41882b105d60aca198c0a7000207740ed809102be34440938a5483270e5c3c18825014e075c0ec819302ea0b8618a92c30001069e053804103ba075c0518455072e0964000419583b2190c1f58051009e2cfa0c9c5590002040c0538041270e11541cb884082d307740ec92331152338a081c10302d2140c0c98e130a1600020c9cd59014e000407983af03ae0ea41d081db01aa2a7c70c82c905c2295a084c397233604220b4c5031ac905361eb83c08213105c67f4103814e040c04881dd0002076c08488e3029a05a40c98127034d064e1cb8c9f000105a616c80008213040c053809102d1040e08480a7072e07740eb81d90206010467c878710b6028c22a929f082e388a0b4c397253e384a081c1090206069c05383970002163c0598315085d040e08480a7072e03cc30f861102064a7c709852b2595040e00080f303ba076c471810305b205a2081c1db03ba238c000810323e6332a081c1db03ba238c0af80a702060c5405983310b1e06546364103872e1e1c42d80a703ba075c08180d50b1e064c1c88417083602045444193800208840c94103872e00043bb9249029a049c0818391253e388a1c8c78710b619a420b4331872e1e1c42d815f014e0ecc1d080b30b1e0cc47118d0304e621ea198c397253d05361cb929f19a904261cb861103ba0764311814d0212383c70e848b1a561e1c42d84150856057c6f9807919f60ed412b833082130ea41d0810907210cc61cb93fa8327029c30f861103ba075c0ec862303b6064c56a8a6515e6013467f42e783ba07640ed8ad314c62bc4573804d19c505360a68851014d053630886190b260532172c397253e34d20d3c397253e357a0a6c00101e6187c30883af03ae0e840ed852716222f3407c82e118b9029e30883a90c320e84053814d066105962b4929e829b07640ee9233034e0e5c3bd880902ca053402180a70c22186421f88331c16165a0b2c165014e069c70e82e5075218643a4865f087e19ec11c85331be5069e00083970a26069a172c1651b3a29c41cb81a797020f943ef40a7834e05946ce8001014e0e5c3748da707b61dfc1f291c519ae4d520d3c0a7034e010c000839705ca059405381a70dd2010c0008e130a16384c1cb929f0ab220ca172c513296a1d8a0d3c0a703b20774919814d0002069c1cb851305b24faa0d3c001014e187c079861102ca14ac1cb8d2b0a261ddc3bf876322f6471422a81a71a6a1324273800104f3144c17341a78cca4cac2c580030851029e2d780a682d7117420940a782ca0e5c000816b0d86069c6ce8da30a261d8c3bb845d22f6029c68b41a7872e05ac172877722f61e0c3fd86c3034e000467b8cf128a6029c67141a785ca03cc0b5839700021ddc8bd877b0fae1e0c3fd86c303ba076c289856104f6029c1f2851f04f20b6c6d488c90bfe05a2053c00103ba075c1d983a104f611540d380a7259e09d2172c3af01e6059400081d703b20e840ed8423098e0b946ec82db1591131e0b2861f01e618442958001075e075c0ec83a103b62c7c1728b5c82d705ac2738165072e00042ca8e131b3a383c28584c68b2b000428986110c3216540598315072e1e0c3bb877f101a45ec8e287c309920e5c0ee81d70ec611544648d35014e47a46ff47c38992388a0b5c16b01660ea41d0832c87b70e5c00094130eed05360b283971b3a108c0a68d2a82d7187c079861102ca14ac30c927f000e16543618559072e000431187830ef62ab43fd91b3091205ac16d87c282cb0ea41d08165021303cc6b2810904b905ae0ee81d707660e8413a80a70f8608341ed816b1a611f0e0ee81d707660e8413a80a70f863482357c45b0d5d2a061cb9351000129fe21f865f0ce929f62b4841494ef23e410188f494bf35742308d608f8700041d781d707520ecc1d08ddf1b2248d46f384610342099c5cc439783b207741cb87a9a46616be22887a8872f0e5c2d78011002635422d7c39719de00546724397872e16bc3e1439783ba076c204839694af0af457b4a55905e22d4027893380aa296245ac1dd03b2076c4178ac300a2) (q (ReplayFast.packedGroup 6 0x220c4c988dd0e421f8c024818c82ff21ec0bf94950b7a16d415c86590b3e18c400380050c5e275449d89cf069a1cf446e87e3031a012412089930e420d4439789c302f21c3c852417f90f61964318814105720c7c49d89c302fe22a4373844f1e6922a616686310c5e16f42da872906fa0cb4448c3510cf521f60d289b690f718d432c86150c1218c480482e50dcd21464c6889112691ade35b86a08cb3113432c483b83be42c41209096905f50fc8a34815a15215a48554747800e00141a794b08cb31d1c32c88038c5e19ea3e1c321063e3c6a3e0c1df00cd0fb61f690aa8f5327fc4fe86cb13e91e560a390cf064242ba3b8d0c1218e15a4867474783be1d1c165402f805e49a236fc04d009e266a32cc6df0e8e0d5c32c863103be1b8418582c48edb18ac32a47218c5e077c33a82a104a91ba600b812e8dbf077c1654699865e03ba334c0950d1e123a02bc5cf092e015a32cc6150c12077c17282ca8313077c0c446439fb20b5480440b7852602da312d2a90d4d188e2f181848c3f001490e46198342486a011c11d0246153c0114611836204722ffc17306a60cba2e3c2d5041a480c08345af903e21ac64845a78a0e207c412917b10e22a3a2cad1d32602139ca2c442387e61e2c6b285e9084515de2e38361251115c62938ea9057a39aa293c2bb057239e228fc401078113fe2f483c109560762263c00f0f0d11c62708c7509c911663a386e688971b0421dc4fb0001108e1e08417889207621f6c32121910cce130833287d7246444589ba87b7277c00443d78cca4fa2000c00109c10f361e283c308561db2104d1f504110ed621d857b030900060008d3c82c300040b04099800202621d9c00127dd0ebe00086de87530004a4e43a1800230421cbc001297d0e560008a0a87230004a50434980024f0219bc0010f810cd6000844a8663000423842e780022f12129c00104a50b9600084fe85c3000459d424980020922132c00126d1090e0009328847b00049a1422180024c720eec0011671076e0008b3283b3000469341d7800215da0e6c001191d069e0008814832b0004312419380024a520c2c001066d05d6000833482d70fbc0b4c4370781057e000804307ba282c214412b887e35c2094cd5b244e1322090d24b0ee2356a084c30324ed040e0218ab681e707f40ff83c1078619c432c854d0dba0c2c38340b380862cb2053d35b2829024602081b925cd022e08e8023860604fa000c1d903ba1ea405380b3008201140af8091072e00040ee81db0206022c6fc8d3101e6383c4718cd1044202b452c877704821e646e18023041e29ea079c397014e02cc0208787109201143088623078e122c081808b02be0004079861f03ba076c29585130ac20b9c1f280330441022e08480a70166010469283970f0e216c0458003085603cc30f8611082a104c2ac845508c211747018df32572231c1dd88030a4d04261cb80a7016601043c3885b0f062034045804502be0244215800103ba075c0ec81db082a104c2ac8175062a08d411b8243048208f40848d1d040229ec15a820f024232ec47180331a56147c1f28c2082430e5c3bb87990efe1ef40488001024e2a0402680228213173c00081dd03ae07340ec81db08b211741328083010215c45338129024e04ac2d3883b196a238c65741038116029c059804500820014215839703ae07646ab8d5d1a221e1c3c1885b101a1054209855908aa117452f81751ab2196c18a863d046e18cc12b81850d4d02ce1cb8783104a0b840818001016614241cb87948167022c08483970f0e216c21580a702420c5405983ed0ab2163c20a8e228207029c0eb81d9020615640ba831502430e5c2178000821310fc0454091814e0e5c0eb81d919ee042467f8091020633ec2ac816902ea0e5418a8e07083611dc1338d068123029c0848cff00020244681839701e6187c30881d703b2076c1e385090a4a1e0c412816b0b2205d418a8b6102420ac467280e9163d05ae0488d03000214241cb869907290426045842b014e0e5c084804119c61e1c1da885b02d633ea084ccf7014e0e5c0ee81d703b204240818cfb0ab205d418a841b076a095c9b941098002024468183970a124dac0d38ce28123029c0488cff01aa022c215839710a2338c3c3885b082a104c2ac845508ba11844018cfb1a0e0eec95c408b83260e840458ce302120cc46358cba821334ac1cb800101e6187c3088d350a4a14243c3885b02120ebc2ac82e4821307640af8d3107220ea420a8051009e2d02045c3a103260e5c000819519f6022c0848d030a120f349b58cfe821333ec67b8cb1014e0e5c000861103ba075c0ec862303b602442458cff19ca117408487830f0e1564406885b02ea104c18a841b046a01f45308a6f076604ac1a4849f1129022e1d0819519f633dc6588193014e05041cb80010c2207740eb81cd03b2188c0ed83d70122057c2458cff19ca11745e08b9102122a0c593877b05160d242d187a7031a022c57187e304ca04a41cc43d78742065467d8193000203cc30f861103ae188c68185250a120f342458cff08ba2f1a1e6c3a119f6000428483970d320eba0cac3a10326029c079861f0c2207740eb81d9032a011404883af0a4a1564081926508aa0f3453a8bc31656013c54343cd87820f940ee81db076629d453181d903b6) (ReplayFast.packedGroup 6 0x280e1e4805c938f25e401089da934b17b429149a392f203f44c2498d931a278c07c8968931b03ec07e895c928f038c06d894692e7025c93e40ed83be25e449a80ed13c9254682a850720b1250648a8203123124d64ca8069127924ce180887a925f013c2a486b9030924463b58291106123962ec85df147d238e0ef82c48bff001c00282cd06f217fa46ec2d51355236e5b2869c91b30c8ca5247958c62001c3ca48c3857246aa45dc04f0c560f8428c8330912306240ef808f04e9220e181887b87060b7a42fc9e30792276a428c29704e5200e2a394628fc31c6c33a47958a961514270473d809e18ac1f092b90bd211bc0c246ad88a20f12352c007023a4bb40914669880a061232cc631000e13842f084e28a3718c4003862b0a360f8c2f184e48c03085400782468b93090400992a28b87007400d89c50c9e25da2e0c0e901c624422daca4f14661b444ea45ab8c62077c16583091c6914e6003800513f205143e244978c56154c18694c087270a749344211944e0f24507406380c607220c5c007000a06e40b980a902e216241bc8355065d013e31794950b7a16fc027818b0cf5013ea4a85bf0b6a013c318862f03be1cbc29c849704220e4c2b793c313f10e4e00394950b6a13e43178005176e0e4a108c007292a16d429c84f90c6218bc2df872f0422013c0ef859f9ffa0af4883456594021a1c4d64497800e52542da853909f200142e081790422013c0ef8433a12a0af47ee418b8c5e0014a4a8bb70b8216fc2de85b504221854304859f0c62001c1a8818b0cea1c843848729009201cc1be832d028205cc2b28669086625144a889430822173c1a38fa688671594a4a85bf0b7a08442cf8345031a1f843f1885f11ba220c50d8a290822125c2194565a92a17042df85b50422167c522894b068e4ac229cc62f000a52545db85c10b7e16d40278631000e077c0bc872f0a7227e4293c57b0aca0c8c84543938422013c0ef90f9057a3fd2108c5270726084492a821124e611342e4457b864215960ef93c3212d084602786590c62001c002862f03be16d42e08211138605e4397831f0642425a108c6590b8224ec2de85b50c5e084229cc631000e001431781df02f21cbc41444d38d1e4cc2252c56f064a27e222cc57b084d013e22c804f0726185430482e522f11166027839322f2196431884588727525432c862f0b7a16fc2e085b512760e4c108c2110cf50e4e4e7893b13aa18c400380050c5e270c3978179028e1c3c858404fa4ae013a109c2b9204d05fe40687db029d013e027873d0a4e05fc32c86310c5e52542de85b50cea19ec10882130c961b8a108c6310c5e0d440c5872906fa0842109c659009e1cf4293862f292a16d44e780050c62001c4e1872f02f218d43ca40f183be0a74078413183be03c61a88254809f149c0bf86590c6218bc02786750b7a1b9c15c86130c1218c400380050c5e077c33a86770b7a37bc2db833508860a7412a83510e5e05e435683210b8627fc4fa89f90da61dc2027c73d0a4e05fc152804f01e20c340179269142200a43258a4f0a7a0ae417b890d068a167c15d86fd117648542d584d3143619c44d240f18e7a149c027817f054a24bc17a80db01e249a400b864b149e150409892b7118618d437e40f18e7a013c293892f01b619640bf863106020c3c4f586e30c6a0b5c804404f8ece05fc152873d068a149c2cf864b0c9a0e4c50785390426236446d88dd0f9e217c3f1804f143216f4518867101d2268c120818e809f1f8c1a281d10c2a167c24f888d009e10cc0c687b50aca28c42da8a42809f0124027890b01e2005c014892d05ea38ba109c62f094a220c51887090b7a16d4521870f042627f229cc73d0a4e05fc30a859f0c0214c429b853f147628c449683950b7a0c345218a1924d200a4485853911061c2438789fd10060d440c54539809e1a921c9c3450b3e0e4c42888dd0a7a150429c87e31242281c18685bd24d2280c01488fd057216aa39ec17f0cb2167c49d873d0a4e2544325864d129e250429e885185ee0e4c3668bd88e7b196449d817f0c2618243188007000a18bc0ef852712a219d433b85bd1bde16dc2218335053a1b9c4a3894b04aa1b4c1a8872f02f224fc18f877082ff149c0bf46ad857640ca2e1c32113f215bc2b690228a4f16fc2e183c4842722440c54211865a050443d417f82fe149c2da85bd0c5e19ec3188007000a18bc1a8818b0e520df419681730c5e19d430486b32855062e0038005296105fe293817f0cb2062c4bb82b9057621420c5c213042219642cf86ad03d6275449d89c3069a0c6c3b381d124e22a9490a8883064a062a356c6590d5a084c10885b50cb21d9c39e81d1069a0ae44e189cf0e1e220c46f831b107922ae24b841108c91cf632c82b912751ab615c89d48a4f18d40bf86591156149c4bb893501d2260a293c6590422084c29386ad13aa03a451946ad83a219642cf8767069a1cf446d88df18a620f41b1825f11c618bc3568275118e4d2a471c9a901d226ca463c29504e91ab633f86b30d5a27440748a2e8a4f085432c86310dce24ec6cc8526916b1acc33a48ab82fe214432c86310dce08546cc8e7890a3077c4c6893510a222ac0a0831f009209044bd897311530d44196839f04a905fe31a817e90f719644e389d5069a167c3848329163a)))) (q (q (ReplayFast.packedGroup 6 0x6fc0dc85e70c920f8c196842909ca1cc450882db13be276c4f18a0313c90dce18c830524fa29dc182831924fa0dcc188830f0062007c38081df0616170c4e089ab0102398c15d8e568b87077c2b88a0486e7277c10189b081db250448e401f88ca0c64027830f060a0c44382818501da0dcc48e892311d6007c49086491256181493e89410b851816002862f0c560eb41ce80a5014609d42f9869c8b8718bc315927d0d42221434280811f390dce232804f0e0a06140768319000e18bc31583050622006c50c88f91202192448483730bd617b4302869d121e046c477927d0d0203e4442820320b50dce00d88f90c62001c002862b07c6047c48280fd0de2243c2f285f309ca028c4a8927d04062212076c3ad08ca005c06685c30632001c002862f0c560c3c182831105d20e941ce89610d5203b448e892309360dcc054891304ea073c33f869d111e1d4c34c488f85220d9419d921286e717cc52b40ed875a119400b80cd12c21aa430283190522033c2e18701009e18c400380050c5e077c187830505d20e941ce88950be606e42f38093065a10a427287310e9203b41b98a370de2291a1b9d3f7042a20a2076c04913da26ac4f580ed06e6036c44748958d52181418c82910ed6172c03d80490e02013c3188007000a18bc315830f060a0ba41d283ad073a02a413a867f0d3a1d4c2f28749065e10a4272817b14c2298c4ef89e312ba2794076849b0a6a2252531c1d30ed6001c00282ef12ca1f1424d83652425298619d834713fd25861d68465002e0334002830f060a0c441d2839d12c224744958a6114ae298c0544a578c62001c002862f0bda06e42f38093065a10a4272892912821cc49fb4961875a119400b80cd06320c3c18283110042295c32489c714ca03f407c8a090bda2582532c62b07be18c4003800514ca02a44d785ed037e179c1018a0909ca2542532c3ad073a298e359827494c300141d6839d0be602a4348c69104e9295e31880070c56279c30283e3023e28e407e86f114c229322e1c01708ca0c64027830b060a0c441d6891b0b86008447b89c5019a15440c28a570c92274252bc5cb1392246c4e080070c5e18ac1d6839d0d520a4424d8605023e273407e8a5713521a84101868520b5295e03d8275012619fc4ad8bd706de268e91d81ae8c0b0014317862b075a0e742f585ed0d3a09d4054446586320c2c18884650c0a246c2e1802111ee12ec4e24465861e18ac4d18465097a1952232c31106160c3c4be846513460c144e08319075a0e74502888d04e9268e188830b061e25f423283051382125418c84bb097223dc4e8828f1346281647b89c9000a26a40528203010239624d1c3ad073a49f413a807b0cfe30a24bec031097600da302c4010c0a0c3c446c62b0d721952442c919003623d2433cf850c6a3e7a302c311061e0c641d6839d04ea0c1444288670c1a1c04002862f03be1d844be83e5097612cc1fb80a5084a2234502890f11ea1a1c155912d0c0a4362446c01b1246223448c497d800a18bc315865507be12f425a8a19014a1094491891911d6223604080c4910b24744e3801b097623e2433c9410406008400d89af097623d23e5c62f0c561ae4350455f9d6e0aec74e44658e02077c2b8442d8c5e18ac35c869c86331c0402781df061e0c2c1828311075a0e744bb846510ce295c4c0855f0c1a10b418c826504ea1d844ba898f0d0e2234753455f861e295c4c0870110ce1194188891503a60c2c4bb830512f2013c00380050c5e077c17481850b96298c32489890ed6126c532811f130a268c29a812f0de21f2c3e7898f23ae22142f285f30852261c4aa897d0abe0dbc0d54a659312260448a8979000e18bc31585eb0bda263c34e811b12aa1a0407c8a5894c7077c01b857094af219c187862b060a295452b486788ca0c2c18789770e020c1418885470aa200dc4334a55895a28ce257865492fb41ec15d9048911b0aec7694867922a001c0ef811f1346218e73f82bb1d1511961878311122a219c52a89810c1a1c141858977060a25e4380862b075a0e7418c82750ec225d44c7868708ca19544be84bd146511964ba8981000a12ec47880a501020b5c7ce4319885a183448a81d312f2001c317862b074a0e7433f8a8d0d721a8429589891c5a49f408d876b097606c4478832d05264d9c4bd8c53063110b64c0860d092a24540e989790c5e18ac1ce89850baa14d4378898f0ec219fc35c86a1131238b493e876b097612cc03d88f112fe0a4c9b388a3115a218c45e888d08ca10b405a48678e0a0c3c1888915060a25e40278631000e18ac0c28a5710ce0f8c08f898513461bc44c78a618bca139452fc2d712a1219e382830f06220c1452b8981009e06142e5891512f2001c317862b075a0e742f685eb0bc2046c4aa898f130e03e41b7886712fa19244c4869d0d02296616b905a90cf1d944aa8981002e074c002862b07ca14fc00e84990caa23c43f2807b015206bc13a87eb23ae1fb433f8867106e239c0d1855d08c9295e4bc804f030a064c2f4898f0de2261252ac4b1095a23c4527c01d12f9281650284bb1201291600f8920948727944e782ab13f128ce00e88f0945f0c8c18f8ec4943726044be83c91309286600d802111f928467468e871d06129473e4a0f8bd61ca2505c51b0309281e4ba81e31321) (q (ReplayFast.packedGroup 6 0x2e5610186851f392e4639785e50e552e3e1bb82de96eb30ac5ba4b8b871202a259ec5d5154a2cf25c3c19f0a06263407f891c967b07542988b3c970b1acc3b04b7f8b6e17840c24b7d8a162de616d89e296eb3dac7b78f651ed2157c7b346bd8aaa204c09185e7030918fe921865d0e7e19dc25a86bf0dc2507c18586bd0b6e2dd40c285e50e560d3c31f8b7296eb1cfc35f86ff0dc12dce5f782c48d7b0c2c59093a506fa0d3c35e817496df19942c5842096bf10fc93a87de96672ccc15e82bb1ddd2d76299832502fd2d666358d9908124f3ca35822500da00e6942803896ab08e49e74b53807e077c620800896a3116c3a74137861a04da079c225081203ca449c89322e635b25a7c2d704152d2631d83f30ca2153412e4b0b87e62c2a5a3c0a3194a02925a2c00308952d0615e90fe940b28147e94b3fa09e0af47e6416f8c16184c0b74b3d894e20e2502c5071fa91b6e1ad86da8b53036c06e89ca893f127c2d48a0496771d9491e4b3984c609a47b34b359fee0aec8164b33a3063ca236dc30b0db60b1a20bc2430bc2105a401c54510052cbe2f58b20965712d40c24b278cca1082592c43703092b2e332930126c2474c2568aca9647178c2f380a896431afc32e9476963f18e44024b1d8166010c172846d24c92c6e27b8184963301cc98380748c5b18b4372453b8c521b920c1c53b030504a62858128962f12b425d80a2962300547374b0f8c2a4f92586c46d08492c2e1f08b0389fe0f7a580c4b707811fce00787f295fb11e43c54ac389622b0a57dc50709912be628a818495ef15648c34af38342493a578c5e10b312bbe19091a895db01e433d928d0aed2bae3f280cd15d312dc33c421f843e07f2573c6c3259d2b962b6856f22792b8e423918b17d51c061f18d770e012b860cf850302452b7e0218d088097012c0444add85120d0c1cc4adb8aa6019256cc5e30956061256bc5510e0d2b562f481d895a752146cc8b4d07fe150c2de85e915a32cc40c24acf89ce36e2566c52108ea0f72565c66505ca0eec2c28426903b0abc40e93da8feb0e6c1d3827284f709ec3fa92c2959306842849246958f0024315935f07852b166b6846324dd2b0e04b8bf495832a9c98185e3088a1f7c59883c50a9649cc0c24abb852e49ec1154ab785fe0b7c1cd82c680df01bc01b4ab5887e1e7a559c40b00652ac60b9893102f12a8e96690fa95330e9c1d682c687fb14641fe83e0952f115470343af875e138a549c5e30afa11b40c24a8f87c64eb40c94a8b8b16138a42ac00b0efd0f6613d8513108a21541ec492187122482544c577251216ec08645fda3ae06aa2fbd46d04a911663328458833301f41b885f70bfa0662543c09510f1268e186822a85f70bec041837113452a0e16b82d91f9d2a061c3875c94f70ae415e909494ef3c541908f1a94eb13dc1e24a718cea4ea433c4a6fa6ee48ec9b34a67842a299616b88c294c70b5c64d461f8c3e0b9a530c5450309295e1aa817494ab17942c944c590e21312522d36716fe02da50cc30f02e9281629b92508dfb10141e142f785ee1bf2501c6ff030925ce1dd8c6a92c30da40d649418db21c1a49ac13f030a0c0c2f4812286230c442aa922892630dec0e549218be6071a487c4b3030922be01d8c2506ba01ca453c55506221c1a1b5c76b06d61a0438685db247902de25480b68353173407d81a8912b03ec09748639f36522c886471584d2098c7d6461da33e471430e82b109961b4c38a48058d664b223ffd265106606543ef47e3830e1df627981848e03474c1ca8ab88b630654213455f88b6098c8fd449b85b6144c08243459b0a4b0a18cc46304d21df2182c56906423754265886d1012232c9ff8236803f0c3c18583050622001c31887010632007c1a2860d0c16178c2f885ef0bd21a64272849b0b6224744e386490abd16c62d8898d122603fc49345b18b621f8c00d89310de2249a3f1c90f0de224122d8c017009e0eb44b980cd066216c41018705937e170e37889b48b63077c4a8904320ba0aec4e6455f802e18ac027862f03be0eb448e89ed13c6279c4c6801b11f225cc066930513560cc43418951042a413224dc3450e020c1400f85e906221a642f8830f061624840ef849b05ae157c57b8e808937077c48e89c1131a218a232c55106e712b40c24345803e013c315830f0e0a29540c2421b94322914475418f857644b200fc01f0e02077c187830b060a0c4410d818f0c9200dc16b821d8ae227020c7c21b05ae0eb4232837306220c1418587010632007c382821d019a033c027818505d20e9448e89c113be279c0c78093112908762048e2c831f077c4e089e713560a4417d88ad115e1f8c402821d03c6265412a806d009224d44ee834501b616c40c7421b803e0c6438081df061e0c2c182831105d20eb41ce85c31382277c2af80370c92279c148849b04361ffc4538bd705f619fc13a89aa8b870dcc232804f0e0a061400f830f060a0c441d685c31243102401b488f936228943418a2a8b8b001c00285c48d33001c08d85ed023d170e00380cd05b23a040df811a86e711940278705030a007c18c8701000a077c187830b060a0c4401883730abe270450282d924fa5104740437386220c3c0188465009e1c140c2801f0c62001c002862f0c560c141d2839d06e6028c30285ed0be6) (ReplayFast.packedGroup 6 0xc9c2fe825b0e72001c091874b009e18c4002862f0c561bec9a38a8f030a064c2e585e50eae1d4c27283a912a20b5c4ae86f513be279445c891d23ee209c0d489db0c92279c17d89ab050b09d413b8299014506a60e782d7093214c41e48d7d20de41848368d372342156c14281a89023001c704879503ad1ce65c3898d122517f600385fd06061bae08e82e28d23256407d89188bfb21ec19344978aa653121a3c4970cad096e193800704b60ce6091888302390a4631586570972464212dc25b05c60b644f1425b8522096c17189e313ee25a40038005055627343e081711292050c184c2d7206d0a464b4825b13ee0da40e783270c560e741d682e9003e28ec184892706722734183898505220d1c19e8341133e28f4337865285230a0c14889b50d2228e21a3c5410ed2077c41e88c517760b2a19cc2e304b627dc15589e28613096c4fb83030612278c15589cc84b70c9c38e8a3d0bfa096c171898d124e0ce400f830910590ce62fe83270e3a28f412d82e3131a249c3638bb3139a1b4c93b8a2c84b723944b4832706fa1c9451b88110ba61c7451e85a50e120ce451d801f05ba278c1b786eb139a0d1c175825a8dd70d3c471433991ca17f44b4832706fa1c9451b88110ba61c7451e85a50e120b8c4f1898d06de0bc4493895304b60ce41a388e31399096e3b381cf0e72234c46f91d7107a06b413f807b04b61baa4a9c767039e0c2418689cd130a0d1c39c88d311be475c41e81ad05060a2403d89b50946267a4a7c2db01e9239607a85fd05c62de2416ca3b0d9a2732408c141028a0cb41a989488bfb0c9c4b482e30bfa278a375c1750fea26d22fec36f000e18c439284e50e3a28f418a81df05ae410c82c85fd20ba0aec8d189cd104a2ecc438801f09921b2c51d45fd800e18c439284e520b228dc2e9871d147a169418a804f000a18bc31587090d8e17f415a83470dce1b8c39c84e70a9a234c2648a8f0752475c435905520ae06bc8bd88c88bfb0ac441288710992139c31f43278c62001c31781df0bfa28fc19382e313c60b5c16c86ed1476007c37589cd0db61cac39483151766156436e84e120b2371415846eb85c6278c16c81df0c470b5c60a4327864e2f142fe8a3f06ea239431880070c5e1c2407b86a5024604744da8303171e1cac4fb831f045a06ac4cf87ed0cde239c51c86830ea10c9e5e285fd147e0dd44728631000e18bc38480f505ae278c17180f7023a0c0c5c782df0e6227dc1cd8623139a0cec193814102864efc4a4462386060b7c1cd88e28bfb2f1431880070c5e1c242fe862305c604741818b8f05be1cac3988363073620445e18007023a2f6407b88e516821bac4718c1106760c9c0a093be864f06ac41683268dd72d04003800502e229440a189530dd6253a5a0ca010dd627f2528d0a70a0e42aa415c82b1061204631182e3000e302a311c5fd01ea0b5c5e2804f0c62001c317812317ee2fd400f8a510a9a1c1c4a086dd0e561ca44e0862316522044965815518662e1c48e893d01b63f42594c5070a164182528c631000e13844f088110a0e142c26190610c462792408d0650a262e1c5e391348bfb2f142fe82e317ee2fd45a08a510e7e0b8c5fb8bf518421bc461282b514a21b1c00f804f0c6218bc38487290dce27ac2a6813b264e2e1c48e893d161220445944c258de22fdc5fa801f03be52ac4e04c2185c62fdc5fa801f0c62001c31781df13da0b5c16c8c2113ae2ecc36d86dd0e52138431189509843077c60acbcb20852d062fe82e317ee2fd4318862f03be1cac36d8b4113da280415589d6968317f41718bf717ea18bc31887310c46077c39586db178a001c3788a510db213844098a0495af475ca514a0585c627844e08b87123a038c5024a51803e1c1c56b93448bfb18c4003862f024604741818b8f0e561cfc0038123023a0c0c16f839f06c62e3c35280f7178a23940e781df114e2adc6088b41045629443b286eb13fa26ec4c5831f0bf929460e78a01137e29444c7831f0ed217f614185fd29452d06003811d114e048c0ef8ab718220c0c3178631171e1cc45ec8b41166a141c5fecbfd05720aec80f4bfda7463fca5a0c007023a04cc5fe4b3583be2cd45a081df05722cd2608c9d70dd6274a605c11d060618bc3188b8f0e6204045fecbfd03ad301e4c786eb13152ff6318800709c2008c201c4031be12fde37586ef13d92fd652886f113d1188e31583e10aa2188a5f7c55107852fa625e869c97c7013c6194bd98c562f6251aca3f146a130c5234bdd8f064fd25edc0ff05aa27dc18f80f497b30f842a9862297af2f5c0914bcb85722a0a311c04f0c564eb431183e2978b2f145e54bd79a0a2e3a5e5c97112d218c4317872b1796007c5c786f112b92f2e5e58968978b25a44b88bc517971bac4b74bc592e2001c4b486f1178a25725e3d48506212f16171811d17871cfc4534bc188d611b413b4bbd842a3e725dac1631bf9223e447883f907e1a1c3428a4c9767077c6344baf881649822c4c58903092e9e23981848a7314e40a3814312d52e963b5876914912e7e002862f09224e3c13e4b9b8ea2068c2eb896891273c2c7828ed911263c0a5ccc38706f21caa5cbc5e706f605b40e44b738bd64f1231fc73f0cba1afc370863f0c6619141e1463f8e7e1afc370941f0c7e0d5c185862b16e5))) (q (ReplayFast.packedGroup 6 0x6142f988c4921b017c18689508437086c4788a4f1229017e4868181073a001c1d292d11336017c1808055009e24da486c0550302013c58489530e7e18fc486854b0be606124a9c1df059628b400f80550302013c1898953126f24dc0c249838cda4642492c9251306006c4814b7d83be40c45bcc2b922052c2600f8a3d145b007c1808b091189190e33686508b83001c08f8a3b13c628b44e686d10b82190a584c0070602047c00f830725960e7402a8181009e17cc3b08879030a309c584854b0c7e24b459e8a3b13c628b44e686d101c6190a59ec1d113d227044f086d101c6407c2898fd8965311fc703492d924e24b4377891c961306042f9839d0c56007ca318760954b18ac1f181a89497152c3284a3d8c56195a502c0952765266e318862f0bce17cc39849478b82251c4924953836a0b8a4a8c62b1293007c32b49438a96195a49bc01f0c56465248bc9cd03522702486c3a5073a18c4317872b0e5205b419640558d760152479c1df2901030e318862f0e560dec061421191be15da061c631000a18bc395872902da2e5c96880a5074e09d202ac1810186084400f861b0c5e01544798677120b1cfc38348f38c6218bc339872b0e520dec0b6947891df18c43178221053a1cac1af817480ab084400f861b11ca1c1a028c05100aa266a476c3930ca92396317943891bf18c4317815902ae1cc2108c0c3030208441df88c491a7027c13b48c5918a2fd451d42118c561b7c0618181000e4644a05811f1566183431781df0c561944256869d0f6e08440e5839d073e08aa462cbf7147e1bb44f147b7870a1eda108c0050c5608440524057931623c448a897f130e150402b48ab872619e2445c007000a1c6c38e81788a5b006c29640db926e264c06d891680ab014402a89368dbf12ec328405180a2013436f405191da01444a1405783aa015a43dc005107b186c306833500e916ce318862f02b216ca36fc8ff00ab1b7c02a88f2905b0a743b6479d91e6007448b402983be0a8c014822a8ed7007c31583a724d219523b3d2690521175614d82748b67055c3974295861a0a42061c60d030250ac35a80c283a303f452f40c38186007c31584010ca1030e3068181285619fc1c480070e120b7c35c888b11721b1c14a934f00be01ec23980c302ea20f43a088c50c5612540ef84b30caa08ac00b81d1186a18bc33b41d190f61d9c48488ed121a240447e876b03a216cc58485d50a621e723b3ca45129a292c5128a0d0b662c243b38b3c852b18340c0942b07121ae4445862b0c5e0a5425584b329961a8432a829704e606c441642958c1a0604a1588b907121ae431788ab052a05d43a08674852b0a5414e87cb095a2232462cbaf097d22ae3068181115650aa45cc6b90c3618bc31587071c5a4b0441e84ad052e1a82455c6b9114b18bc33c488b8c5e18ac258888b01261a82445c62f0c5612c492986a0910f22ac2d18886910711cc002862f0c56029425e86a0818711cc002826f0186029243dca39120a28f49b38949114a2a94584483d8d72077c31592c10ca2102c115482d83be18ac32a822b102600ca408c9ab01fe25623dbc29704e91d5e7b38f6504c63dba3a9c75312b202044774753810601fc47a45fda0ae11747b2433983be416c82682151d110c9e25e87b68533001405084b101510846256865083030c9c003833903020c9c00382111c121c6c223862f0d7619d212dc62f095612bc33a421185c618ac0c093ad04b60c9c002862f03be0bec16b895d053208442838b290bfa277c3a980a3015212dc25e80bd14e11d4e7b4826100fe26ac47c838724a517f6171800525f612c44d580a104c23da2108c2fb05c60014832906f0422276c1e489df25f612c44d580a104c23db2108c95d000a2c5c25d84ad04223db214cc95d0c5606049d6825b000a2df4289844707822c5c25d84ad1f62084647c807f13bd06060c0821100ca0a622d5c20f118512662d586e4853318ac10883e1000e17f4091825b064e013c31881850bca139414c82fb92a2142c289911685330c9c02781930bfa0b5c4ae89df000a013c1938193030a1d5c3a9828501521794003863109ca18ac10883e10bfa048c12d82d713b626ac14c83c901062df47d842118302001c2fe812304b60c9c02780050c5e18ac2a98811151e06140c985e50eae1d4c1d48285015206a44ae89df1356020c062829916fa144c7d841a985b2297a0c0c327009e18ac0c083e107f62a3a0c0c25b03021bbc0c081a90c560bec32883270bfa096c39c800702460b5c4a8905504224cac34792d8830306a412d85fd0e72001c09183270c62077c48e89e903023824270871b03ae27ac27a82cb13822cfc36682b9111506062fe891d035227a417e825b0a6a25742ec82fb13b618ac32b8651054a0c9c39c80070246077c4a882990c16155c24c89df25f61a3c4d5876109220dc41ce807b045606bc00b81810fd112660ef83c9208e18d427e90728533013c0c2819305310bee193804f05f6179433442fb84b617f439c8327000e048c40881a9009e0014317849905f60ea224cc951009e00140ef862b05ae257424c819325f617bc96c868f0916152c20686530142281418382a3045512664a8804f053219a217dc54b0df90a664ef895d000a1d5c3a98285135602a40418b391edd0a1600282848353) (q (ReplayFast.packedGroup 6 0x26439787410ecf007c69147418c561aec328472f80aa036c2f685b301320d84061804f0db20674002872f299601d2397c62b0cde194238dc0db0aee16ce06d80c30b66015402786310c5e065c619872f082e0f0206dc0c3000a036c03980710ce20fde41683f688cf007c47641818c62077c37082ca82d305a467940db8302036c06183f78066077c3158d0d003e119a0c0c0c300aa17b402781810a86061425a83c08303030c1e140db80aa17b41d680db0472030c2cd80551a4600cc31594c281b7030c31580db07ee0a74150865481b7030c0c080550bda26542cd81df0596036a2cdc055009e18bc39f863f248619dc2a18b2a81b726643ce803301b60b5c73643f7818600cc02a85ed0c6218bc0ef862b0bee04c41cd83a50e8a08ac395872f07ee348c51e43f780aa18fc3b0888d07290c4e2a3801f120908461c98676818701542f6804f000e00143178545030a12e4259893b0422030c18983f702f219e4078829087ef030c10880550bda013c2a28185097224ec3178005034e12cc31881df07ee4b44398934f14e202921fbc5ed009e15140c283a7074a1d043b343138422013c0cb88ef0339030e02a862f009e17b42a28185096612e43f080c28497133c90240c380aa17b40278545030a12cc25c862f0cf2013c02a81a70c5e18ac2f68545030a12e434e80c3042224ec318835f0bee0a74148421180aa18bc002804f0bda15140c284b3097201cc33a8211000a01542f6804f0a8a06142598075049612e4317867500e60d74024893b174a1ec41fb8111149612540d3818107121c6c0ba831312a2072403d80a50f6e19fc4cd88eb0b3629244958a25133e285a475ca4b121623ac48088ff133f15042e788869337241c2cd8a4092a30e2431785ed0c5606c425186a10ec1253e143829311e9251e00f890d00a924ee00f8055009e17b42a28185096612e4486c8e51a4520ae4ce89a10d02269a3d8c055009e17b42a28185096612e40ef88e5059516a64a385a912751d062a2840b03090fde02a85ed009e15140c283f70a55171602a85ed0c6218bc0e2887912624afa0e8c38504e9060602a811905c5015e4c08be500ad017e317862b12422e8c0e3405580aa013c486818500be06041b281d08b8318aca604365800e18aca5c899a83a306040e88921121a071c1c0805512a10d5e4ef89ab0d0e27b20e8c90d03020d5c46f83890ec206041ab88df0712017c0e8835d02ea0a742d9866f00aa013c48681850c560d942a8865486cb06041ab88df0712017c0e8835d02ea0a742d9866f25810d5e02a804f121a061402f8181000e0d941ab85510b8252e408f88791189170602a804f121a06141ab854b0aa2017c0e881df06ca4eac0c081b703620b742e08c270ec223121abc36500be0604003835703662cd21abc1d100be0d941ab81810c560f842e2809500660e4c0db890d0caa2cf4516436580aa013c48681850aa60d922e6c62b2989074602a804f121a061431581d10b9a155424b45cd800e06040e881b300be2cd20e8c055009e24340c2862b03a20fec1f045578c62077c2e641d183a20154027890d030a017c31881df0aae154c2a8854b0b82173616582c50e821b822e0c05f030217140db82dd259618c437285c08aaf0154027890d030a4d142ab45c586ae243402a8007000a122c2c88ab08aaf06042ab805f297223122abc90d03020d5c3158389168512a62aa862b068d0d9602a804f121a01940c241d180aa013c486818515b6060446f8a3b00aa013c48681850aae152c2a8818111be0e2402f88ef02ea09fc0ab815906ae4b2c0a087090362025404f82dd0ec2309c34787b1174a292c0e885c5124d074617e84a903a2267c4fb89b5067a0d94116882a8953278c4ca89d91356279c4f288f913c20cf41b385cd0b4212a455545c5923a17144a78a5e9497075452545578302237c1ab8055009e24340c28557071218ac2a68b438ec21ade34786508aaf0154027890d030a1adc2ab4b3d8d1e1d82525c1d311d528ee02f8181000e21e44a9d4b9023d23be1b085b286af0d5c35bc055009e243448a435783021adc1ab873f19a50d5e1ab86b70c6206044a981b700be0154027890d030a1d8444581750e821b8c370854b16850d5e35b86310302254c0db805f121a23bc3b0888b02ea0d7c1ab86e291df18ac0c08953036e017c4778a2d0ca51ade0c08953036e017c0d882dd0d6e2312516c6310c5e19bc15081cd0e551ade0ef82cb0d6d1ec651d81a913d11ade3d8890d0c56015402781850d6e24b62a986508d6f254c0c0890d036e18ac02f81b105ba1d8435b85b307c64b2c02a804f030a292c2e0c5c112591ec60c08953036e24343b087b1155d170659e85c091170014317862b04de489235bc62f0c56222c1b0817504de1ada4a9c055009e24340c2818112a621e45be810f14592df60c0895310f20e2402f8007166b0b7c08f4b0984d2099c07a4a2784ee2c24513892313621b440718b7d202a099c7af4b0983be2cd45fe8a4f16fa13b415d8ff8949f077c231845b17e63e2a2d4c9470b52246a516c62b000e266e08f91f90aaa53124a9c18100aa243402f94b912a3231449bc04f122b4d1c0c2490d80be0604318862f0c16179c2f9899b0e520dec1aa832d036a0b7448288c480bf01540c0804f003e017c181890d0aa6) (ReplayFast.packedGroup 6 0xdbc1b6828905e208ec17482eb17660ed2144c0f1132209fc144828d039a25d44dc82290fc90db606189b1135a1d4c7038055009e077c315846308c20db43cb829f07be237c875436d81861d4c00280a903be1c7444787e507fe0b2c5fe83b485e326440ef834305db0b2c1da423b818625642ee81cf00aa1c2459d8b73137d068e06184df0ea6014470380f100aa013c0ef862b0e122c241b6823b05e225944ab82810346255410182ed01ea379489090d908ba117c11f911916760f7c4b885eb053d068e07880c312ae1d4c02a870905460734174801f061a0c1c4b78913076a1da40e98343106223840d18b7312e10bc658480c309be1d4c0288005015203c43158083133a0bc42ab81cd003e464411486df0199155e584875303be0a8c54c8981076a080c0f190d885e3030c003862b0fca0a9c0e6801f0452195c4c0802b0406046c49180f920b508ee2e2895e80a3001406180a900aa013c315805100ee0bc411d875309be12f43f2829f030a150c2a386570452155c1da82ab12be26b42e2c08313e508ee0288005018602a4078804f0ce21714336899112b226c44d585dd055626a411d8f7702864a2c49c423b86de073c19e81df063e3dd47b98d19035a0b4c11d8d468cdb19b418f82631ee919b60ef866c8b8b077c4d685c504c619b67d586351f0d17160ef886685e3014400280c3015203c40ef866d0e421a142e287b105e226744d889df045a0aac07a89c904060c1c4c0468580a219b43908005018602a407881df0e8a1ec4178899d136225944ef822d05563ddc4e48143058e0d644a242f1974a1a144b68a491342279c4dc81cf0bba0dbc178833d050208b41cc80f50fda0b540d7468583be1a144d582ab059626a23d8c9fb135a1a144f9474581e218bc0ef8f7f1f523e3c7e3831f0576270c33b8745058d1c863b380548cdb01543b3862b009e0154028807701861d4c328829f8a8a12ec0c2407780aa18c431785e1293d014606180f10c5e0a7c33c80050152077c5f180770f761d4c0288ee70c6a3b7214fc29f00aa1c842f587970cda223a390c29f0186015402780070e4206142a1854902361ec41ab888d065a0e745d992890fc122361a783530fc316a454147b196e60152390c4b5278a223a150c549023652ba14fc2a1053e001406180a900aa19c43a984b70e421e5c0ec4721800a02a4338875306aa0cb41cf8e1f01950ed64d489c90106256a150c005018602a4078862f0cf22f8c03b87bb05410a7e07880c3053e0e9c1aa83530e420ed214fc055062a030c078832d073a0e7c5d9829e8ce3077c2e2429f8a8a00140548503009e001c3179289076a10ac2598243077606141d086590ce21d4c066802b023616a414f46719efe3eec6398fc0876b0014054807717aa0a863a980511dc90a7e80390131fae4a747ae40f1818601540278631000e001431780f105420a7c0368069076a069c2a284bb030a17842f587970e6205cc1af832d06f202a463580cc8cdf0b5c2fbc2d920b5137e4ae89df010626aa1dac0f1054201b41e042a181e20154002862b0542182c2a385490a8a00cc1da86570ca20e4c3378671073a01cc3b085f68947396c1318e58876b015415083138c56200a150c0f10472030c02a8503009e18c4002862f0c560a8433783130e521ec412b84a3070e2aa41bc873f08aa069c2f487310e7a19542ac83b5041e1f84446820911be137c31a913891bf18d48a8488d81ea137c416c63522451f860ef87e1041203d426f90d48fc3077c87584df21bd1ec602a804f0c5e18ac350869f034e064c71684ab11c91cbe7c382631f0916ce7d582631f3d0c4e02a82a10cde18ac02785b3034e0c4c32845b38186001405182770ea60a84337872f111e077c7c780f100921cfc7e382bb059616ca397c2a10cde015402785eb030a1cbc33984be8e5f013c02a82a10bd60614337840b09661cbc1ce87608e5f01541c9890d23211ca60518487174d068e0d1896f0dda2572150c04f0f2e061435d8797054203c22fbc6310c5e1ca45da872a854318bc19a867481e3030c0278631000a18bc31582a10ce219cc3cb80f10e5e17dc0c2825b01461a845cc84a28e5f17dc397472180aa1514390479780aa18c431785e1141d03c62fb82a10ce61c84078862b0ce21952078c1df054219cc318862f01e20a745c8872b04aa0e6c3b0472f854219cc02786310c5e0a7c25b813117220612233c4671a191c8602a804f0c6218bc2598243141e06122fbc2a10ce21e5c02a42a18bee19bc150872102620e6c31786310e562e445c245f7818601543188007000a18bc315867506be17dc1cf872f0bc217ac398832d02e632241e247538ea62594480807d13611cbe02a804f0e5e06143cbc5470a8a3432397c8e50c6218ac317867506be17dc39780548e83257c47d807d13591cbe14e83ad1a460a4238dcb09136117167e386351f1d14965de8e6081b7036c33a40c3818601542f6804f0a4a061425b84bb097a251c6864525a682015206dc1df06be0272061c71b00aa17b402780db0a92061408880c3000a18ac3288291095e1ae41ef87b70a4a02942e2471b80aa036c08888128b6723dc3cb89d081b7036c06180550bda013c315871b11be16cc978872f0e82061440185ed28551cbe1c485ed0a8e1d8439e89a48b6716cc06180550bda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24630680908b371014a48455781ee320229ac65b26f10d2e314834a814f029c100428d89ce0a3224fc53511290a2e1ba828a88e718e4401416f82de0d6222fc6c3151510662a6894087ff0344308438f8c72518a1b7c5e3296d0db624292b886b316dc56c4219842a08621a5c66328ad0d0e068811c84a3387c2288251071e4dc43269241014d0ab618f82ac867b12ec0169434814f07f41e280a707810cb631d8b0a858f000c05480a3058e2c049724291a2f60a441e842f18a8e061200cc87300321e1a175c3e51c3d0b1e0018b1725cd0a8615c8f8e852345c492481050042082a00cc86b0a1249248bd83d105b2006408242818b6e178c20c859301aa52da13ac38506fe046a125c62b006602d4349865082ff0c7c0bf823682d336642048168839b0de45b241a3858a1b920b4c6d90cad03c6317862b0d4212f43a940778bd217ac35340559612077c0e6404d809a015403b85e1165d030e18f841a80ef0134078859a809b068c0b4804d01860154317862b049601dc14086b30511092e13a80548347068c0b4804d018601540278007000a18bc31585eb0eaa24cc3b3824b075a0e9418682a102360614148854325124bc4178424b80aa01342f5862b1006092a146c28d0b6a1b2c4e9424b809e22e40c241a382d2013406180550c62001c31582eb0496068c2f58725058e24cc2a185470a8a046c27182f18d6e52ba0d1c16900aa030c02682eb03460c4c140c04f000a18bc315818505de08ec14042ef88e62fa4394424b85d605a402680c300aa013c002862f0c56152418682c726661ca40d1892f0d3e08ee1bc885083470154317862b0bd2068c125823a858f05a402680c300aa013c2f58755058e0612175c05505d601dc13ac313009901de03b804f04ea0612175c05500ee013c061804d02d21d54163831303090ba627194ae858f0a841d688b88543186ca16804f000e001431788b9061a046c148873d0a550a460d38545053e061429580a3097209cc99e4169809a0154027862b02d2069c14885eb10090a46027805502d215140c2862f000a069c25c862b009a030c58b86a124fa22e2146c6d30b690a262f485eb0d390a0634f84af0d4d09d602680f10c5e18ac35a869d04cb12ac33c423b8186015400380050bc208ea125c3790d4d068e3cb835500ed05a6046804c817f12bc68640578e7a1464171404d80aa013c315804d10ba02fc180816900ae1e5c0c285450cad015e0b480bf075a0e7413a804d06060c041d2805510ba03c4061804f000a18bc31580570346195c0d380a918d62baa121c9c90d0e26a20d1c27501e2030c02a804f000e001431781a301522bac06593b304ca01ac121823b8e4e01da0d1c04f0345015e05f804d0602015442e8983018602fc1d6839d04ea0014050804d06020c0c0188169074a01549ae885d009e18ac3848657034e15143a981850bc201dc196814100ae08ec14088848477077c72b86351cc505a605f804d0602015442e8290817f0154026935d017e0e7c16f40bf817e013c3178631009a05d41bb872b0e6201dc1bf828900aa217407880c303be18ac384884d02d22a240ce81410b22163c125867915da12f414f80990cae49a405d848f07fe08ec5138bfd1366287c4b38a4f051a020c7ae428d857a2de211dc9a9076a08ea125c62b049505a642e804f000e0014315817102d20f14125c2430c8505a6125816907290a2e2ef81ae817f02fc026428983be2ada05ac09704ed01360278055009a069c05a83c0847f077c14b822b073a09d20e6d0e504c243620d1c1a7147902d602a804d009e069c2558ad4809b03c40618055009e18c400380050c5e077c315804d04ee0a14051839b073a0de41c38b99058e01dc398829f00a206141ca85470542163c9448643009e06142a485a9000e046c2a3829f150625744ef89c113da276c4f089e913ba073c2ee87650da2127a028c4bd15d1013607880c3000a077c05480510282068c0e68289132225644d889ab11ea073c1b785dd093a0a2c0d687eb23ae1e3c05a804d12720a3411f89a906860bac4188d410576347a146c9ab12b2001c08d891905e203e41208f668513068c061800501520a0211dc9c31392256c11d8992847f0d6447941cd8346014400280c30152015400381cd02e201dc11f828185120bb211fc04f053e077c4d589ad055626a41ac948f058d08ee2ee833d045a4e320e6c005018602a402881a30282001c19481cd05d2007c140823b11e6046c178823f051318d4146423f800a030c054800702360bc4078899112b226c44d58289137624642ee876901f20bbc11f8f6685e3077c7c282ed11ba3d8a140c1cd003e001406180a90346077c1408f9105da1b3c4dd4281839a007c0d18051000a030c05480f1050226444ac89b113560a244dd8a07068617743b4830d05de2462140c2bb051908ee00280c3015203c44d489c912b627044c989d305da073c1b785dd05021da4a6887eb23ae2064418834b047e2754135871d0d0e275a0e6c1a300a2050400280c3015203c45d981cd05460a9c11d828d05da0aec4e889c913822e544bb42ed83be1cbc7c7428d8b663f1a11dc99112b226c44d589a912ea26e40e7836f0bba0bac1a1891123ae06b20d1c0c309be077c0d182ab05d9068e06184df0ea6014400280a901e2068c4ac89b1135a) (q (ReplayFast.packedGroup 6 0x118c6154a55809a0b3451d908520ce0c8413089ac949f013489780f521424464893905b06422b22524c98d05aa1ce45824a3b809a3ecc7e48fc11ede3ea47ce8321270128b600287fe944f223c3a98e609307086c72a485f90be277a1e4c62b0f2a0f7c317800508520134166800703be27bc07789f3144e0b2c4c189c3079227dc26789f505c6038c54189d8944f01341668631000e13d427089f50a8e0b8c37089d90aee2a0c06ec0dd127d287e0028b22943327d407189c2909b00140ef91db00662132509c005073e0a9c8ed410b82160612507cb4113ed275617188c493a728fc1e48a12816b18ac32886570d2608fc05a803293a3133c00047558782001431784ad0ea9269e4d889b5079226ba496c555125926961c4934f08fe4cc24d0c04d04822a9c34243af8c62001c002862f075e13924cfc9bf136e1c444d6499d809a013c2f185989337150c9438184932727cc515870d1451243e02783c3078a1514487498383be0b2c02682cd11c225c65fe89c292df114498449678f2e1ffa30ec61d241d257e12e89578856139c20a8951a4464a5a029c053029d251e0da8184928300fc58c493b81aa4e6c3b7493389721f7a497c323056113be32f8a7f106613bc33c492b88020ef2489c65f2569190e2368642922319b48be44ef86be13ba486c90d04d2099c885490d9f32098c7d2490b8cfe218c1348bb8920b12f40524901807e1ffa479c6090c1614022bac4f70aea0614213885d00061392477c04d15cd1df6a458fc08117022c09145bd8b7a1df2476c1850a8e153493548eb89e615d2472cadf0c4e519a470c8e1264a429a470c8b911bb0c8485d48c989f61b0426e481d812a00ca3eec2d510391696100933726f90d361a685a5028e4f443ee818c91730c8c18f913a915f150c58d414d834e4d82042c14d010921361ce822a8b7316e43704591830a113e27b844e86170c2c691415f8cca05ac0218adf08f24d645b8815f0bc21644980884d1b12219a1b9c7e309ee2dbc1b983c0912b0fcc8c7488d968a382c1c8918e90cf2d1c06792e5073e4aea221c04d0c7649e21eac65f088610e45bf83a08257197c095843f02d60e5421083d50fbd21762f085e9084121560218b0c90a34d642db8ade909b11e4566843707ba20c628c8184904713ec31f444d889a29d2402cb0703ae147e223851e83af1b0c0c281d70a3a13923e1c63b275a1f0c1f048038022004c0058e6a90031d7413986a68aeb15fc2ba47e388862c923f0c32125391ef616d87bd1ab51f267f780131de11ef692c86f88e33087c0ba461f87be0f8c290890e88ef11dc331863b155e2c7c35987bd1502187c38c86750872110c8f687c387f606123dec663051251d23ddc26322ea46fa1b6c3f306d91ec605d88ae8f2f010c21f8b5f10660f149398b1d0a010c660568318825f0bf4097478f8786056c1e0429d853a28620fec1fd03fe08e415a8aee8ed3010c3cf810308fe16dc3f780a9037e165a3b3c50711911d565db854b03091d162318c03280d1cf6006872f8a0e13b46cf472b88ba124a393c2d706424b4a392c50717111c8654f8a850a062bda30cc2690c324cfa38ec509020d01e605580788e0315648cc46718bda04440e345bb8a922dfa2d8c37914ad01b603692168b5f17740d54573808202a229dc3010ce11366557841f08aa48aa20fc65b19250fbe130824680e301c4039823909b10a0e230826723f507e644e817102f616ec52a414d800611048e99361050607e45a6814d26be0fbc23c84751bd20612141c2e10c4e107c38041878c4e000c0c3828326c21104980866d0b610a0e19685730fbe16bc273828309da14ec20483e50c4e000c2838b890e3a3254721471d80222e0229dcf2121a643c432284090a763a8415a8855233e4aaa141c2830c723fbc7fc92df1fe116be141832d0e3a434c31c85ae8e3b1f7c1f285730da3141c654466d8006474c9b093010cd32edc2a5864388fa06122b9c57321ae189c001864323a6110426b84268c870cb42b990d301a63fbc8218f1d05b2144c6608011170220941f29375078613ec86d45afa1de4b7c86f4573850615cc31c90fd25be438a2b9c6290c4e000c0c38573078a0f0c21e839109ba15fc334457380062cb43214283865a0a0c81a871d0c7203548499089211a3f7416d85730ff61fe4423919f0ac20abc1f2918f14f50a0e313832d00060a0c8468639212642242838b8923ee15ce16b820d04c6422a141c0d1065a320431c828321de434c7f9904705ae437c131820d0cda45c42d7428381a20cb464086390c4e000c1418fef17121654179c5731e390a0e068832d1902189c00182d7171247dc10682831b26098c8224283904e476416b82af067647dc5a782f306ce0a0c3e4924b288e126c39082631ff21b443c347219fe23704a0b88008e3b18a4313832d000e40d4876909123ca43f486b851305b6438ca02826322022a5c30b46df862a09ea369c5af0209071698a81c50be20f8a368c0df01f20aba365d16d104630c235bce050f7a4f6a2bac57503091ad62f88062872f152c1cb45d18ba21d42342c7c314ee0c8c7a1406180c24d9a338c297045519b6082920304190dae9d083f516050d061a0836a8c8713dc3f14611a98e18fa184c2d90611171601f8aca8b670bcc56e43f187e22b1a0afc47902bd) (ReplayFast.packedGroup 6 0x634027862b0642297c7c190c308ba1184470862507c6146415bca8d03090636027804d145a166404181df144617f42168a57105220541f6831b062e0c8452f8db31f06430c6db80f704c2158c2ad89b10b9209dc97a867f12ca06ac3f387ed242a239c0c68751128a28ac9458387139209cc15b827f073110b6027804d145a16642fe8a23010601fc318800709c61394080818512d242c47c190a504c226c413b85dd085925a60268007000a1c443878a2b14524aa49ad83db055627222feca23145a020c03f831f02922054510896487672aac7d641c593a61a1c4d341c3809a0b340038123034a144c4f1830917b625a2041c07f000a18bc0e184250852020c21c85ba81070134166807f13e6070c002862f084a10a40e289ad076627dc31583e3000e15fc2f285e70d4e15943e280831f66141c7e045bb809a013c31880070b2e04040c243b3800a15241ea41c58c5e00140e18429084a01fc315827707661a740e284b50b750ece003804d009e18c42f2859702021f8a0e2c04d059a27dc1d98a0083870134166804f038a166438d85e513ee28040e183b38766282a0e1c1c5009e01342cc85e50e36159c0038005059a070c3e289f30c5e18ac4d686a70aca020c1768635153e3f1a0e2c04d00fe28dc0e285eb0bfa1d6402785490f9606122fec5eb0bbb013454041c580fe28dc2a4804d059a27e44f98007000a070c3e285dd140207141ba827724fa0ecc33f89d90832239c3f685fd0275106602682cd13f218c400387510e160b5c37689ff27ee27f420c84e28bfb03dc3fa8375009a0b3402785af028a17f251bc07f000e070c31884e510fa048c1818005009a0b343e286a505be0e0c0e241c3809a0b3403f8ab71442295c51b81c307021b2251bc04d059a01fc9a78a010222043c50589f6944318c40038a370222139203fc04d059a001c002862f0c5628b403f8ab11532236c3538a2113e61f144d68565156e27e4a5d8ac7229644fc2b790ac958f013416682611efe3eec2528fc8956f013402785e70b31236e003862f0c5609dc13a88da944301fc54c8a2d0c5e18ac51086a70c492a660268007269e0474521d2a9023528860268a4301ea2a6419191431f5a1c545104ab180fe28b402680070c5e18ac0cf811d02361c6c95483b30d4e07143128a43152e0c8c54cd0a91eee2c245104a9781ea01348588715029226da521c04d063e0c8486190a51f06098c510c461136118960268a99063e0c8486643b38c5e18ac13b87f524fa0ecc34e41c5809a0b344f9862f0c5626b4353856501063dfc7dd8fc9094a3ea203fca2d009a0b340278007000a18bc31581c5146e01fc07789f30f8a18944fc85990e36146c2f289f7140203ec51089ad0d4e020c5ba4a219516282e37889d893bb3d9c830845d20c518960038005009a0b3451b87c513e627744d680830c4a3eb47bb856f1f49189602682cd13e6001c0028a370f8a27744d680830c621564272862505c6276407c8309094a3daa312c9f3135a020c026862f0c563dc47d080f904c627643128fc893bb156402682cd146e013c3fa8a8b13b20c2429c85fda51224fa047c04d20c640e42b7906a80ff071451b8a2d009a023c0d285fd151601fc07a82d513be25740a490a91eee42c422e871111c227b428d8a8080ff001c318855909ca138c2a1804d009e0c7c19090c31f06429416a89df12ba104422e807f13ba238447c84b7141517f60d28a37009a288418f83211f06429416a85fc9443069400386310ab2139451b804d0c5e18ac07a82d514420c8c3888f7709be4aa435389bf161242b2510c1a501ea0b5451b804d1f5a17f617184de834b01340d2831f064641aa0d2c04d20720c84820408f838a28dc51681a5185617f438d8a2312d601fc483808f010626da047c62f0c5609dc0478dfb24a5023e93e87f5009a0b340ef829b076609cc0478a428e3701340278af08bfb30ac0e28a2d009a013c31880070c5e18ac27283e30b3223842f2871b04ee1fd493e869d076628842fe845d20c61c9c83e4a21800e001451083db0de228aa38dc62f0c561a9c54484630e352a2602690850642419a0d2c1c5146e28b4026804f0c5e18ac54485990c1a146c2f285e111c22a5c6668a490b3a0694353869115321c541348aab86463dda54cc04d215a0c8c8a546918d2226d254bc1c5146e28b4026831f0642430c7c190a504c2117452489b1151716740d24a89838a28dc494896b01f2295617189e4946f18c40038ba9262a13920e2ca2d009a18bc315856714ae21f40e29315269e070c1c083850d4e2a2452f88151252279451b80fd14a92a2652b804d0ace0b34003800513f203bc4fb89d9135a205407e82610ead21f652b804d0ace0b34003800510fa27e43e2881514ea29dc2b7856d20ee1f847dc4a7794ee15ac7e281a1210129de7df81a120f929d602682cd0ace27e440a8a5714ea410494e8f8294eb29d47be87e1207929d62b4903b253a3dea40ac04d105e2054858482f95ca0134417487d809a159c52f887d0646450c8a3906b1f5a15ac0d0896a90fb297c52b804d0ace0fb4858903921523ddc2b482d5144625ac4f280830b3a21f252fca57009a0c7c190857b20823e0ca3e80151fd9295e0268567059a4fdc07a89f9063e4f2252ac04d059a18bc31586a714aa2ce44d889ad11c2))) (q (ReplayFast.packedGroup 6 0x61428c854704eb0e3c248422f80fe013c0d38061045e12c425780330eda0c04934839f285908be03f804f034e2b52047c06103be18ac01983b680af018402b808f0c1a4bd413a807f133a018404784ad096200cc02b81df1576086c1f4860d25ea2a2c11783170a0629221f4c04d059a03d475c8e91094a3ac213ad27d000e09d4903431780fe015c13b808f08de12b42588257133a018422a804d059a2a2c11782d513b2185c470408f80ae09dc03f8693009e18ac04781a70bd24bdc0c2408f811e295c026807f00ae01841668007062e17c408e8a8b149206943644317809a01fc02b869b00c2013c003862b0916018c1f086a505c606ae23288c480af018403f804f000e06ac0478a5700ae0c5c1d4c6b502390c5e2f488310915023e03f804d009e18c4003808308e22be42454057835601fc4ce804d059a013c04782d5069a0ea40d385e909160614247851500ae0c5a1d4c04d059a01fc04782d5069a2674318800708e2297c40a8a54869b0b8c4ec40fb93ee03ec3e2408f80fe267402682cd034a26b44fc808f04c23dac7b0856f1ee10c5e4f28a5f102908be019804d059a001c00281a5142206b607789ef003a23ea0d5cb3100fd05860b0870e81e303d403f8455009a0c8c31281a50c323eb2030c06100fe17c40278b310bf90186078807f00c206b40d58f771662013485880f5059a013c002862f085a2b6c1d4818508f642b4134899e835b018403f804f0c5609dc5e0869308f624b40c241ab80c203c403f804d009e18c4003822f035a1c3c0b0895903560404041851a83570c6c026857b0e1e103c002862f07f210b421389a1136e26442e98673186a26f449c93d1069a2204009879328fa06aa0d6c04d059a013c4d6874104c22c2425890a1085a11ec1d789f9030a427c2a4854f035908be078807f009a0b340278f831eea0c844d682631efe11ec235842d030a0ebc4fc85490a9e3df40d6c9f7098627d2030c0f100fe0134166804f0c62001c002899d00c208bc3e289f9135a073c2e98371062e12047bd8f83035a3dd468c85690aba475c13194bd1efe020c23884350bba069c7bc8495096212bc4f7883711f627ec1f48a4489030c5c030804d059a08bc4d6807f0e8209842588a570106177218bc04d059a01fc4ce822f13f201840788f77102a1d0404184b10bb908be030807f01e214e4387807f133a0134041831711c21204312822f1eee205413489b6845f013403f870f010617a400383210af6297c7c1812305a2506c0f9822e862f01fc04185e903860b4425083e5062d1286387807f08aa01345e483cf02c2210c854881527f10c5e026807f01060fb422a82458786139c9e64161864209847c1406181e201fc22a804d0c56095c13b869302c210d4470870f00c217742f481c305a209149778bc880c3013413b867f00fe1a4c34d899d096212ac25088ff142a258c50e8a17062e0da42e980608e1f01349e480f4894310ac391807e886b120423785dc862f0134318800703be0c84388870f2116205452984e326b60c5c4eb416184ee19fc03f8693009a2674166862f03be27e44fd87510856168c250816111f64d9c4568861086a1df60248a708ea30134166807f133a27e412b80f108aa001c4f884ab0bba17a40418a5714ea205409183a305a24b4c7bd4161809a1a6c500927d0fea12c40b085dd13b217a40c6c6f113ed03c60c6807f01e214e659885dc831b013403f804f01e218c4003818d0202146e0c284ad075e0e661b783c0831b03c402783f90bf903c6078831f00fe0134166804f000a18bc2f185f10a7224fc0c684270882065a15bc90b0ef9063602682cd063e01fc2f189f90106295c0c684a50ada212c7dc418d80fe020c52b8007000a0134166831f0be21f142f189f90bd229dc09182d125a63efc2b594bc81e301fc02682cd009e0e6428d899d031a20bc4fc8323166217742f8853912964a2c07882b68bbb013c3158185091615242a983e08a370e6403f804f07f210b428d83230bba17f656d81848bbb01347d6807f0be211ec13b862516122a5c4ac451b80fe0e641fc842d01ea0134166804f13f22b6c0c2847b04ee26b428d856d0e2a452a28dc90b228910b62f185ba87f3013402780050c5e18342cb93a6873301fc0278631000e04040418ad0856f270c4ad8149139d063602682cd03be4f0c87490e10ade27e2041c631000e4cba03fc04d009e077c0418a2d031a01fc9e1831f064617f455b89650286251494589c901e30ae480b407f831a03c4516807f009a0adc1cc8567102a288a1ccc04d2162077c84582cd0c62001c32c831713924d6c94289930a3a524a18bc2b91fc10ade0c68083009a0c842bd8f83214a09844d887f524fa01340ef82c51fda0ae44e4418d810601340c688e1145a0adc18b83211f06117486143179eee117485442b7809a0c7c191914308ba3eb20c6c0f1145a18ac28d83e30bda148443e40f1945a020c03f804d009e18ac0c680f1063e0c8c8a18fad08ba118415b88b881e30634027804d145a1664041807f0c62001c3158317020228840c2839906423e0c07890c2873328b4041807f009a18ac7bb90a901e3117423088e10c4a0f7c94d83f901e249f409e4317831a28b4041807f009a013c31583171eee42a422e846111c20ade3128b67056d0c5e041804d145a) (q (ReplayFast.packedGroup 6 0x15c04f89f3012623ec24e81d50bb60174317862b0d3a1d9433f807b000a12e425a89ef084a27c455b89f9110e1bc429f89f70222247a078c04d059a018444e8a010bda0632030c04d059a013c31880070c56018450080f115020e1c30585eb0bca2a3c4fb80630d4a13940d489d881e3013416680611402001c00287c500ba015c02789ad0152028414c847f090e1a3c0c9899d25021d744fd852f13f227641ce839f050e174c16c804d059a27644d6837100ba19fc02b807b000e00140ef81af0fd21fac3e7881904da0b4c101897b005208ac37480ee80c3001c002804d059a017402b804f0e9601844ec82e301e202a414c8487030a03f44fb811d0aaa2d0207ec04f00ba015c24380fb834e0762078c007000a013416687c500ae01ec03089d905c603dc14587e90f9e1fb41ba8765039e01740ef837f0d4a09bc16f942d02260e9400f82ff12f603bc4fe89c30a8204bc2d992bd0036265c49f88fb00d20952030c007000a013416687c506ea177c3a5805d0cfe015c03d804f0c5e18ac16c86f10dda0a2c4fb89fd0fda151c00f88e701361ca41778097030a17849c9841880bb015c02682cd00c227dc02e80f10eb2280407d807f141503ee02682cd01e21d64500806113ee2d04378801f29722762078c05d009a0b3403089f700ae03ec4ec80fd01e103fe0f981f515dd03f602680050be61d6c1c380a881f7015c03f81bf05c503e602680050ebe2f9c5c5405d809a0b3402e89d900c227dc06e80f18de2280206ec5ef0eb1017602682cd00c227dc02e838126620b7c05bc01f16810176030805d00c7001c68982e280bb0134166806113ee001c00287c50bb2018c02b807b0c6218ac1b1839d07060dfc0d78a01135a0a6405087ed11ce0b8c08e842d005213944fc805d0aa6155432b405d80ae013402786430662295c40a805d04c6141c5cd90c50ade4582031c04d059a03dc03182d5069901fe00280a906fe0a12031c0f7009a0b3403089f700ae013c3188007000a18bc031807f016e139406e8425168e12dc0c285bb0791037603080070c6203dc03180b7009a0b344fb8057009e0014321810101de03f41a640b780ae018402682cd13ee001c317885905f501fe003862f10b2001423e84290afe0bea031c04d059a01844fb8057009e18c4003800514ae11c42728599156e287c3e2828501fe0dfc4ec4061809a0b340278631000e00143178061135a018c30585e90bc217b41d087c5050a0e741bf89d900fe03dc07c82d5123e055452b407f809a0b3403185e113f2182c317804f000a0e8403f8a570a3a40dc82f856f20ad01fe02682cd00c617b42f48061135a0a141bf86c880c701341668061135a015c027862b011e061403184bd0976030411f865480c70134166806313e601844d68be71402015c03d8007000a2d1c05188fb037a1edc08885d512f603bc4fd801b0d022912031c04f011e061424a804d059a01844d68be714021d9402b807b000e001432181a7096212bc25588d30b3227bc47d89fb13e21f144fc81d50526168c2ef8063123e01fc95684310a7a1eb44fe91d7003e0a2c07b815c80ff18bc0ef877c80c7075429f801d0c0e318405b406180ae01ec02682cd009e001c002862f04ae01849548a73140202a414c80a10f8a026c0d385e90a5e15242a1854701de27d44fe82fd00c60e6c17180f71176145c14584890b2e1fa421387cf1ba2037409640638a8e013c0d3862b285a195a030c25700ae0134166804f00c6247c2a48061013617b43388185071201fa04dc04f000a02a414c85e90309018602682cd00c6247c4ec825700ae001416a820300c225ec088830d00520282031c04d059a276402b804f000e0494031811b0d3206f49f8808f030a0b5c03f4063809a0b344ec804f000e001403180f905aa1f1449085ed00fe0614047c543121d01fe02682cd1402095c02b804f00fe16644fc94bb0aca1a0c4f984af13f501fe002862f10aa11b425b80a480c7140c02681df00c240dc82f904300fe0ac4412863510e2417404d806320b101fe0ef904305723f3a030c1df00c2098c822863520d2018c026906b20720b3402790650ada51a44fc40638c62001c21d406183be413481f906727ea1e0c00a8fd680af01341668007000a01840478063262a015c07787c500fe276407c80fb04ee26b43ab8b090692226a03fc08f05c5015e0318503011e015c03f8455009a00140d280f1063e058438782d50c2e2384173827728fd03c604781a501ea0b5407880fb04ee1894134947e81f701fc0278063034e015c2358ad481e301341d94063811e015c030807f00c617c423d827701f606940e4869102c203c47bb40fb80fe015c031847b04ee11d404185f1011e018402682cd01f626b43ab8b09149e0d26130906680c7015c03f804d0c62001c03183af09c20dbc3aa4161809a0c7c0b0422f809a0fb418f8323228d03ee003800501f603ba031c04d045e001c0308063011e0b341718317034a27640d489f6862f263439c8926845f015c03f804f0c5651d42348349272e06120e4c277011e01840d2862516121a42047c06100fe001c1d4807f009e0c5c0d3862b14660c5c03f85e900c2001c117811b03920e7c1ce804f034e06145028547011d0c5e03f85e900c2001c117811b03920e7c1ce804f034e077c11580330962) (ReplayFast.packedGroup 6 0x2ec0d2819b05aa0c5c49e891d13d225742a1833f028616b44f0402d80be017402b804f000e001431580dd00fe0a14051839d00c208fc014811b018200b40d281850ca2151c18b406180c2015c07c805d0c4a023c04d4061809a01742bd805f01ba0a141ce800500ae028c03f862502c2001c030823f0052046c05d81a50d0a0b54077c2410f75018602b804f000a18ac3298655016e018206ec05701f20174312805f02c2013431783850f6e231c0e3882b0136023c18f83210af620ec10a86850cf23a6c6f08334811f058402e804d009e18ac04782150ca619542a88185081628bc749409b9312263c340898080bf017402b80050c5e18ac02f809b01521a84077862501f2223a04dc05d00ae013402780070c5e055404d80dd01f6165c4db8815028e21644704147809e015c0aa80dd0136013407d8597136e2054321805d045e115402f8161075618ac26189b30a96153432840fb81ba026c0aa8057143e11f440a89b681bb026c02e8155045e015c02680dd0bd2120c4da850711c1037602e80dd009a15ec04d8155009e00143178597028e238407d85c9084e1104342414780ae013c003800507e20cc207dc04d00ba058418f83210af60f1c300848908063a6a06ec09b00ba05540b08057009a013c0ef8883090e11fc0c28597136e2054414831f0642430c30080fb080e3a6a04dc05d02aa08bc22a814700ae01ec026804f06ce0a1c04d867f090a121c23f88e10b2e06f413588151036205c98c91e10fda228c28281af12d602549b38906813701740aa822f028e0584026804f0c4a1a0c13181970382165c04d84ad030a152c06e8a34811f017402681df011d07060aa8057143e070204dc05d009a18ac1f088e1045e115402b83c107860dbc2738cc5034a026c0e0c5ef08fa2054523409b878212ac1e1862b07c20134027800703be061424482e50a9e0b2c04d811d134a275a0cbc04f034e13fa0aac04d009e18c4003808302aa013402b804f0381051e02b804d009e07540a381970383190c1d787950731065e02681d5028e020c0278631000e05564ce847109c6069c4cd414783aa017c4dc816100ba015c02680070c5e051c4708859090a267431281551481051e0ea805f1372015c0de81c100be26e40de81d50392073c026804f0b2e290440a81470eb229320a3c05d009a013c38890b1028e25349b0819683ab017c02e8057000a18bc31580a90d422894077862501f220fa0e7c05f00ba08bc02781a70a0e28e20e0ca1f08fa07020e4c057009a013c243847f0b2e070640a8a40837b058402f805d00ae0134027862f0c560c7c190857b04c6189444186a10d3e115423f8193218603ec1f284070e9e003c74d40fb88aa013402e857b06420c7c1e0842b1fda005464c409b80ba01340ef9179011f4f0c845405f80ba03ec31581bd000a015c05280a900be069402780f1013606140479195026b001ca05811f026a00a20dec00500ae03ec05282a700ba017c0d280a9037a013c078809b030a023c026862f0c5615142a18a73113a1a9c31283570cae0aac07e830702ea04061ad818081fb090c4eb40fb81fa015c02e805f034a03c404d808f01f604020c6c11f281628f2080c62b009e061424b804f00ae02540c28007023e502c018859a81f7015c02780f1013603ea02fc04f00ae03c404d8185011e0174026862b01ee284c02f8455020223841fd87c30cae1524426809501f9017e0b082d501ee017402b80050152017c49081c70c4a0e041ab410182c20b5407b804f00ae03c404d818500ba18c40038005031a140c284822f02021e540e082e307b5070602b80f71426023c31582e30cae0c5c04a884c831b058416a9313033e03f20b0c05d01ea0c7c38740fd80ae03c4047809b000a02a405080fd009e03ea0aac263102904be347875881fb013c0c2805d0c62001c07e8101023a0694096c2e3062d03f6315804f030a017402b804d000e03f424288e10386018c171839d023a154c089c0290cad03f6027804d0b2e061402e80070f86238424481c3154e0b8c41a81330239026e047805701e20174026804f000e0014315860b01de02a4050809b090623840e1806305c60e7408e80290cae00ac49a40ef80ae287c02e8631000e0014317862b264217b40df85f30be2189427281a505c6044a047c05d00ae18c400380050c5e007c047862501de03f42f68a1f038206fc2f985f109ca0b740d2811386ae10a416a8a5681fb015c49b80f1800a12bc48240ef80ba015c026804f0c62001c00280a908aa192405b809b0c860cc423888e1048a08ba05bc05d009a013c003860b0a8e15543e1811d11c20b8c0e1408f80ba015c026804f000e0014441808f0152121424388e1030a151c2aa86eb0385023e02b8883009e18bc31593211229018658b818480bb01341668061113a01744ec8a73297202dc4fb405d85ae01341668061113a280402e862b0c5e023c353805708fe220c990804f000e295c37688ed13f9023e030805d00ae01341668631000e0e1404780f705c6071c4ec85ed0bce0b544fb8c2709ca0bea047c04d059a018402b809f13e6024c47d849d00f6001c002808f077e52e4a0580ef003e25ec4fe828f0a59023e02682cd00c2015c04f8093113a2804027800513b203c45a380fd030a023c0c640fd809a0b34030889d1402)))) (q (q (ReplayFast.packedGroup 6 0x69c0268465030a2314377875d131601860ef839d073e019202ec01d095a013c0d3804d03be017451f85ef032611943ae812f0eb20e741cf8061130a0196206822a80c3083c960405d809e00740d389e3009a18bc315874b00ba01844c288c508ca19242f880b5147217fc4da869f04061a0c2fb4061809e00740d3874b0c9e231202ec04f003a069c3a585e30355007600e805d061a04ec032801c80bb28f4409801c805f155451e401d80c200742f7837d00ad007603081df005e025c00e82a30456009c0278007000a01fc2f185f102e60d4c02e8ccf03390176030805d09fe01fc2f8804d0bc617fc0028027000e05cc315801d096200bc1f0862f236a01ac5cf869f0c96231203fc01d0962013c0c2806100ba13fc9a288c480c3025c01781df003a0a8c1158061004e013400380050c5e02dc17180c102ea01fc40e817b02e205bc19b83610cf501fe05a82a3039646d4139807e818302dc00e84b1016a025c01781df054608ac31584ff07c2009c17180c1049619441c581b701bb1acc24840c1809e007425880b5268a061205bc01d00c2009c0268007000a2a1c0bd816f0781015e026875c803b025c017803324d20e7c02683a7065e02d42ce82a504fe015c3ae80b70312007205bc033000e001405b805f055606b205bca4b1356276c48e89d913da23e44f384a705ea0d9c19d86832425025e01784ff009a0e7400f8301006202d43ae88c4803b00cc4e089c5123623dc00e805e80c318ac06087030c5618c427f802f012e0c0418380b7000e1394013858d09c2020c1f0804f03be122c0c284f500c2017c10e406180620e94013804f000e001403040978182001c27f863109ca009c2c68083005e18ac1f085c1006619442588096818300bc27f862f003e192c06e84ab096200cc45540b789fe00bc3178017016e007c32580dd0726099205bc00709fe18c427280270b1a020c31583e10ca212bc04bc6b3091100be17184ff016e00bc04a8097096201ec01b862b07c2195c060809b01ba06a4010c985124e008450440dd809e18c400380830215030618b8e851d0203b47408e83004e050402f89791356278c4ae850d05f2097c58a849e805f02dc01b84ff08aa0134002862b0436195c32a80c101420c5c12b802f0d263a0c74685591d120c8438b40c1895e009c02781df0372030205bc037016e086c31584ff009a1db425782e30cae037418b8e831d1a3a043938e5481bb013c0ef85f10183061437f805f0596087205bc62b09fe0f84026862f09622b0c06687e5073e0e9c19780b509221d7434f40b5804e001c00285e30be205ea03fc027000e00140b8838b00fd027e4d78919003a23d204dc9c7123901fe0c8817480c3207466783b080bf0b5c16c8e8080bb00c41bb82dc80af077c14b80b5003e08aa017c09f004e001c01792a4806301341ce83a5065d00be026809f0bfd00b6381818480530134830832120e9009e026804f00ae01740b0805f04ae009c22a80970052069416a802f0062140c30b88e106621524171803311f2276c48e801d005900c6017816100ba00a40d282d500ae017c0138097013e115412b804d009e18c4003862b07c2238430b8509045e020c23884e10c86153c018887f062d00be0b0805d0052069416a805f00ae009c04f845504ae013402783e5034e2f2447083310aa604b2014c05f00ae009c04f845504ae058402e804d009e001c01483e5034e048c08e82d10aa62f2419888e08053015c02f8027012e1154030825702c2017402688bb11c200a42818209041e085401a802c8053015c02f8027013e1a92013c05f0c56009c014837f285a252416f402982c20174026862b004e0f7c47080290b96017c12b805700f60014317802f034a0b544ef885f0a0617ac2f085c713da10a44f283690e2205244b090c30fda116c47385d0805f017402680270052172c030805f04ae058402b807b000e001431780f7037e048c28185eb0a3a17841178c71005e0b5c106895d13da27943fd87f906d206bc388814910e2467c3f390c309920abc43a855b0a6e0aec15c84f0805f058416b89da804f01840b08027042a102401640278052017c02b800503be01fc013887f0a7606fc2fc402780fe026c01382290059009e04d816100ba01fc02f8297005e00a434c81a505aa095c10287fb0f360f940308057001e193401380ab0c09026e03f805f052e2e32017c30d005d01fe0b082d7000a015c01480b7014602ac04d807f07ca182c030805f04ae058402e804d009e001c31589790182069430f88e10ffa1fcc281802d00560472060c0f705c502de0b0805d00ae06fc0d282e305aa25e204dc05f02c20dfc047c2d712f101fe030805f04ae058402e804d00fe026c191808f202d026e030805f04ae05847f0808f802a091a03fc97f000a18bc21289810052172c02f805d00ae01ec026831b063e0c848618411130e1c6c55b85e5050a25544c7867f12c223a45cd406180ba01340ef8526806300c4016821b00ba0134027854b0f2a249411785970986261c494801b120d00b602e804d145e5224749402980be015c01482710d660134317862b17c100a602f805d00ae013402780050c5600b414d85d503a20e6c1ce837f014612f40c280b70052195c1fd829f03862382014c05f02c2017402b804f000e08fc01480170236) (q (ReplayFast.packedGroup 6 0x17941cb875d073a0b1437180cf005225c2067c01d03be217ca468bcb167d026601383430c62001c270809905c603e4067802702c60134003800523a607e204cc02706860b8c02680f926de0e6c04c40f9804e001c00280c182e21f344624099a65a231203ec5e114c1018600e8631000e18ac2a182e8805f17b4462402d805e00b402b85f30bca0182016c07d013200b42f6890e805b00b406088c481330304016807d01322312060c07d005e00b4013804f05be0c0406082e3036a06142a58a3c813317b404c40c1809a013c31883a505fe1b943a4407d805e00b4060807d0132243c03e40c1805e018401685e100fb018c4624061804e0134003800502e605ec1b0832e805f00b4027802f00c201f40c280cd018103b605c82d90ead033e013834313a903360138007000a17941be817a81830e7c1ce839b004e001c00280c106ee05ec2f0834305c5030600e8027000e00140ef862b0d3223142f0817b0b620b143e980b715060b5c16c904320b60ae407e40b7803a001405481df13820d5c26f80b6817326fc4dd86ed135501f6030804f009a0e6c3a4802d003a009c00380050c1601f42a184f501824c0c2c980b902f50306030802700fa150c027839b005a001c002819d02e202e61bb837d118901f6027804d07361d241ce802d0c62077c0d14061870200b41c488c5009e009c0dd804d07361d241ce802d0c62077c04c81a2805f013c026839b0e9200b4013802f037601840c2402f809e01341cd8749005a009c0038005005e01840c2807d017205c203ec39d00fa49dc1cd8027000e00141bb81230bc205cc05cc60314d901f6027804d07361d24318849880c318c42a78498805f0e7c1ce804f03be08ac03081850aa600ba030c39d0c1604fa023c027036a01340038005018100b602780610aa206140268047005a1b640138007000a01f42f381bb065e05e41e2845114d901f601686d9008e013c02680610c9e15440c280b50cb2192400f801d004e001c002862b01720cbc0ba81f902e24b24536828504a601f415440b981da01840278551030a02d401686d90cb2192400e81df073e2aa405c80cd012a09dc3a9888f1f3a3e3c7ae82d70a4a230a066c0ed009e01842a881850c92007401380cd019e01f40c540ed80c200b4327862b02d1030619782df02f6178409140b9804e0134003800506fa07e205bc2a11eb902d600e8027000a18bca3d40978c5600741ef805f10be3a1204ac01d004e00140dc80a280fb18bc03580690cf10186a67802c808f00b4013804f000e00141b0835502e205e42f38a02805b009c026804f000e00143a4836106aa05c40bc85e712290076013804f000e0074016801f00c2011c04a8097166206142a3807c812b02d40308047009e02542f4802d0a8e06142588033095e1daa05ac061008e013c04a85e9005a151c0c284b1006612ac25780050c5606742338074812b0184023802d003e0074013800700fb254c1a14061805a013c0d3806108c9011e27f802d0aaa013c023818500c302d40308353012d011e06080b7096200d425584af092a007400b802d01ee009c0a080070c5e096c33c809506c2323414e804906c606cc35281230706011c05c8a39149a28344b689b9121214c43b285d700fa06643d940b9929e1ac445688bd10c202e447e89030f6a23fa060c0b7096200d425584af000a18bc0ef807304b619e41af81fa816f49840164097803a009c0038005036a178c0b94095895612bc016804d0c5e096c36c92b480c30074013804d000e06d405a812306ee0cba016c0b7005a0074315809507fa0184305861b004e025c0d8827480ff0a3403f89ca817f0fac7af82612011025e00e8061004e13fc1a14095817e025c030801d000e1f9404a811b147a0c042e040bf805a182c30d8061003a009c00380bf0a92146401980c10b820c0408d81b106261242060c061147902fe030801d004e001c05b818d068502de01680610b9a007204bc0611a1900b600e862b00c2013c0138097036a00b204bc061009e025c01880b5017e061204bc061009e18ac04b80b50059025e030804f0c56025c2f4802c81430e7c1d3832e812f00740038b8f0245018600e8027009e001c0d384ad00c206140da8bd70169018602781a7003a009c003855323f20d0c0d9942d003a001c8fc854b03be018417f81010589020e026834f065d0186003801d23f201840188b8e80c3152c31886e5003a009c02781a70aa60d0c0d9800723f201348c884d329720e943a4805d80ba01fc0308c07130901fe14685b50d9a28c2030c6310dca01940308a0e80cb077c80a82b921cd018602681df064207ac883405d9822273200ec2e3003a013c0d3804d0c560184107805d0c161544462812f0ca5017602e801d095a013c0d3804d000a18bc3158193030a23142f185f1010602d400f86490bfe1a7c03285130a161ce4408813d00562f1c05082b722690196027801d095a064c315862f034e23143248185016a17c402685e30bfe1a7c041806100ba01944f389ed13561a0c19c907f290a141c8384065816a17c402685e30bfe020c37889bf148e080c17d905f20b2416c23a84830ad22432030c01d009e069c03289790c9e2314256804d009e17bc0c980610eb9019602e804f003a069c03285ef118a1bc4327898e80cb017400e84ad009e) (ReplayFast.packedGroup 6 0x44c05140298062008400e8027009a013c2aa8185037215cc2ff8b8f009e008400386bc804300b431781df0052007c03280210c960174115864f005e333c0988676805f077c014801f0042019402e801d0c96009c0278007000a18bc315823b0d4200bc2a3809d030a17b42f58173111e0d4c1dc806a805f017c00e862b07c600a4010864b0c5e019411d86a1005e009c027837d06f60ddc034888f06860c5c0c286ff2105017e0328029003e0084325862f005a088433b405d809a0282010c065005e00a4016801d009e0014033805f030a151c2a6805d00ee02a4010407780ba00dc013804d06f217fc04181630131017601b8027009a055c0b68747013100860038029009e017c0c2854700ca007c5c7811f0a9a01740338037003a24c418b809700422a9404d405f80ce00dc315801d07be0194014801f0c5e2e3c34c8655012207343f2821b00be277c47c89ab0102128c72e8e6100ee217a048c0650052007c5c7869900ce00dc315801d07be009c026804f037215cc2ff809d0b060c5c04b80210352026a034c065003a18bc315837d06f60de4353888f00d217d2033c0290c92013c2a8818500ca007c00e804d0c5e077c3158067065e0df41bd837706f21a74447806b8d320b1433780b680d31a64014801d004e013c2ac809d0b0628ec18b8a5909bd019e016862f06a219da032c029003e00b4013804f000e0014032817b00ce01ac9a38185037606e42f982dd012200dc3248068812300a40328067268e007c0038027000a05ec0278185037206ec0bc864f044e00cc0ba8191019501ae0338007004e0014032817b0052013c0da81850aa2151c0198135006d019e0038027000a01940bd801d0052007c02780670c9e192c9348393052e0a8c052806b036a2452035c62b003a18bc350800508520f7c1cf8007004e05ec02686310b3a21e40e5888f0bda139433789ed13ca27644f1885f00d61c44285915880cf001c013800500ca05ec00e8029003e00b4026804f0c56019c0c281b5037606e42f985ed05ba0f8c03486490fca086c02f89ed13ca276442f87111d9501a600e862f0c561a7413b888f0cde277c48e89eb13da27644bc89e71356074c17c82870681019e9a3802880cb00a400f804f013a01942f3818506ca009c03281590052013c2f381850a9a1544017802d012201a4607809311221edc019821b00cd01a60168029005e013c032802702b2179c0c280910a9a154400e804d03be01a401b86ff0c960b2c44e85a9111e40c2034c02d005200bc027809d00ca009c0ac85e7030a18bc00f80690c960842034c54d0aa2077c03480998c62077c37385a900ce030480482151ff5024600e862b009a18bc048889d0d4d02462a68551003e00740ef8c0f0126222c019822b0436019c034c6ff0595019e31886e70b5239e2032c04f0052027400f801d004e001c002862f0c5605c41a1806505ba019c03485e50d4e1a74325829b0c9200dc0ba809903220242034c04f122a00a2033c04f005224540028065009e00a404e8027003e001c0b8802d0c62077c30585e50b061c1c03480670dcd01ae00e89df135627644ca822d13b901a601383430052007c16e862b003a0a141f183170dba245c0ef8623016d01960138005000e05c400e802d0c5e0e6c03280a300d201ac9b74065873e009c0278029013a0d0c00e804d0c5e18ac03285e507060e1c0c283170aa21d64350864b276600dc3a9898280cb0e7c013804f005202741a1801d0c560f8c317806506fe09dc04c869c813b178417840998052192c18b8649276600dc10d809680cb0e7c0028007004e05c4016801d0c5e01943a98bff019601ae035867a80cb00a4013804f00ca161c48a406587160074315862f0d4e0e7c2ac8029004e01340328fa91f3a3f247d9832123920b8c7e08343099e0172032c01d005200b4026888f0c96192401b93b30436399472e8e5f08b6264a030c01d03be3e3c1768f8b1f12116c4d8402f80521b1c0178029003e2fbc383405d804e013c318800709c6160c17884e0805f007c08a4029805e0b8c0278027005206d40c2802f023200b4026862b113a502ca5c803105fe250c02e402f805200b400e8027009a013c31880070c5e077c315802f01ee06d40d8811f030a150c370889d0596236c03f86a700c2055c04c80cf01720194898871522cd02660269015201240cc3938f5e80c3077c31886e1059601fc2d480bf202900be0308029005e009c0ac930b005a013444e88c5072a16a404c4061805200bc2f3802d03be0b2c1728180805f00a403085f3005d0186014804f030a013444e8061118901a60ef835d00d20272014c02d004e01343188007000a00a40b9817b0bfe00c41a987c1065e1b8c1be837702360074315862f0d4e001405480b9016e03b416b83b500aa2c240c7402980520e5411e406581f6077c16582d7064201944e040fb864203d2067ca19123d026631881df0dc20b2c026809905ae27a44f589d913da2704366870d2065026631886e1009a03d4804900b06421ea2014c0270686026401482e3019e231207cc2b92949033e013804d000e00143e685e502e21d741cd93388053009c1a182e3005103060ef82cb003a18ac1f1897714362ff2014c027000e0014060862b0c620c5c0168099004e0d0c00e83e3009a077c0b18191118a))) (q (ReplayFast.packedGroup 6 0xb600290bd0d820cb485984fb168a366411e80091fca3a5c60480d3108a40ec900802b824e126a014c6352181009ea0b8fe480430e3c58f86fb0de5007e22a85fa803b13ec70583c308560f94058401b8eea00ca003c54f0a9600ca002c0050042006c25984b70066001c30d8774803700b400e862f000a00842058029097d001601080050d7200bc002c021003a009c002862f0c5600b400f8655097612cc00d8277014606dc46386788037001400e8021005a18ac00f86550976018c00d860d009a25d4052888500c200c200fc02d00c6008411f802b0976007a015c01b1372001c010860d003a009c0a0804d000a017c47a80a503961d7c4ac8753111e29bc4df401b803600840028257003a0294078802a8037095c00380210c1a007402687cb00ba018c032803100ce013c02a80690976006c3a98215126203d4897832100a101a603180070042183400e8069003e1d4c02f81ca803f008431584bd0546194400f926880d300843158655097a086a00dc0070042183400e80050c5e12ec2598753084a072c02f801a809f019402e801d04ae00843e582ed0a4a013a033c021003a18ac6bb4065803a095c01087cb0c1a0134016806080c7001c010861b24520c4414a405d80421aec0158021081618ac32a820f003a095c3e5860d009a00cc092805d00c31d64447405d803a095c01087cb000e1834026804f0ea6067c49880511512482c07a8321225d014600e89f3010223ea027c01d04ae00843e58007009a1d5c7ce8fc91f520b5419091ae8063001c0268e611d6a3b0476a87e11d11001e01086bb000d006e00d88f0800f001c015c62f004218ac25d81df0caa1944151801f045600a60638051004212dc31780da800f00ac010800708020fda00dc01d003626c44ba88851d921174767401b803a0204491898100363ad41308ec0800f0074017802717f209dc003888f005600c40278277009a077c3158029006619447308eb51d823b5400f8261064208ac02e89ac80530084317802880bf00841ce839f156649a2003c0210c1a01343af8389000d013e0ef802f003a009c5fc827700560084447804f1f523e3c02f8ee504821e74200899880bf21ec010404f803a00bc0138bf904ee223c0ef8031002e00ac0108005114a532c00f822b074e20f4030804d009e18bc0ef86770db61d2436c819d00be16a4130901280c309dc010862f0052027a018c02b004218bc0188029043500c6015802112fa00bc00e802717f209dc01881b3000e289a018c2770042183400e804d03be1d7c4478e611d6a3a9c7608ed5064209844d68a07010626a2003c02b004e01340038a43068500ae0108403005600b601084b509720f02015c02b004200c430d84b3005a009c003800500c605ec1ea806080c7077c315805d13461952018c02b0042186c00e8027000e0014317842500c205ec018813e80c30084016860d009a013c318800713a2164a017c0210c1a0074026862f0c56520a016c0070056008430d808a8057008430d802b005a0eb409f402d804e06cc0d882730056077c4d1801d0c5604441f1810f0042013444e802d005e01847ce8fa11f2e1d344478a2b09720712030c0270362043c088802b03be268c0d98273009a2274016802f00c2017a017c02f00c2018c130805505ae3b0410a897880c726fc2e189aa80c300741ab8b090e0900be00e802f05ae0d5a017c1df1cc23e3c10a808e805700743158111004e06cc08781b1004200ac0178273005a2314193840b111e1954107805f003a18ac1f181df00c243bc532901c80c3007416b885e80bf01340ef80f5200e43648978057802a0ae4023c321294900be01080c9044e30e2015c0210c1a015a014c4b30cf10086013804f000e0084015802f008e00a40918133128d00a60148021009e018443c85fd0c164d9402f40618056011c01088131189017e013804d000e001406685e52541011e1718021005e009c0278007000a043c023839b06ee05c4301819c808f4bac010402f8042011c0179229027a12a2017c021008e0c44171802b073a00c401788c4808f00ac0038021004e013c0238553030a06d404540478c560084027805f073e0e9c1d68047030a15541a3405f8042077c4d19261147900b600e8027009a18bc31581b503662002015c02b009e00842a481850bc217b40038027000a05ec0b983531c3e0672015c04f004215240c285e10bda01340038027000a05ec2ff805d0052007401588b30ea500ae02780210a9206142f085ed000e009c002817b006204fc014804f004215240c2802b0a420074315862f0bd617842f6804d000e009c002817b0bfe1a9c05a806112e6001c013804f004215240c285ed000a17840bd803102e60d4c471801d0c5618bc2f5804d0bfe1a9c014802d0c621b9c4538bf300fe03f47e3402b8042001c013804f0a9206142f680050bc205ec018815c8053008400e8027009a013c0038005005215240c285ed0bc215cc2ff817a80530084013804f000e00a42a9818503720254015808b027100a6010801d004e013c0148555030a06e42b986a5102500a600e8027000a00a402f81b70151017e014837f070e2312014c029004200bc46283032972018a017c027009a001c002889d0eba17940bd40298042009c0278029037217f2014c01d0c5600a40188021000a) (q (ReplayFast.packedGroup 6 0x1a609a850700d2432205ad0ad2156029485840958c76429c31c8132810301f401380210c7218ec3138081012a426c84f81470a0e18d4851809f9b5a18fa04ac0270042189c31c863b00fa020404a809f016a43142838635219618fc2738fe9002a367a05ac263004e116c3148635026a141c8638611062a157c11b8559100e2c84351868c813f42b48558a5122de21148e28635215e18fc2738afa812b009c01086270c7218ec03e8081214e18ec04a863b0c7242dc13186290c223f8c18a801508350206844908b21224234849850708b6098c700916f113210ac42186a90cf2202411c91be80fb009c01086390c7602d40b4809f2142426c7ef845b002a210481b80d300fa020204fc027004218e431d80b502d2027c09890cd1fd20b5c00a94008263009c31c863b02da116c13186350262463c1f282d71791027e0138021016a18e431d816902da42b48588fe108b60f6416b90391186034c10a809f00fb18a427d918f150a2a7c20086450b7201f20b6d0a7216e098c46e8d4a82d342248459097211a424c034c2d700d102d631c8169016a18d441190a2816b18e40b48635104602d404f4169a112422c8498fdd04c6208c16b8a7b1b9a08320b2d09721224234052909282c71aec22940b79fda02dc7f1416188b6328c27383ca82bb2e0c8ef41598a164cd20abc41f18ca04020aac7631c6e23420a4c2d91935051e009800f1e26180c7484143802a1e0a09ec3c309fa343a09dc215001e183a09cc015272104d6131845b025a07b41044133a16e3f8c00a812c8263433c7f590cb215e04be00a93fc825b1ddc66f917103ce5322092c86f252d048e15c82ae823f1e1c8ee4005800a2442042c005010904760028c0c82370014a374119800a36c2089c005246d044600291e4821f0014957410b800a2fb2080c005152903f6002878c81f7001455640f5800a4ba2078c005059d03b60029298819f001461d40b9800a2fc2049c00524f1020e0028c6280a300148be4009800a0022010c051004e020c7488ad30812366484d84e70172427c2838093214a4fdc24980a5098a115485088b7004102e602880831d221024844918f0101020e0289089004e020c84f8093214a4fdc00780b921360336283929e81730fcc43780ce8127422431a805f2145020e0289089001e020c84d8005004e18d485186c1231e2e741f28b512141020e0289089112a020631a90a280ff29ac1de4051812601fc0418081004e0cb402880cd0172141c03081650026005477640cd800a083c07681eb019a10246cc8c6b0cae195436b86670c65033606691b9255503b610a800f0172036e2838164817329947f14051a1760b5c28380b91d36366427380511fd9033e9049334819b3a542839334810313042b380270c6a433c3b880cd2172124c28380a508aa115c8658b1f1552196c55786b30e9622743ae825705121ef404090ae819b2b4c1f98e99001e500c1f040c9885631aa063cd9912ae31aa060c507005902de0528fe8810701fc0498083016e027e31a8e990c060b5c78c8013013e3faa041c08305ae02fc7f340838d8213ec6cc80831cd20b5c05fc015109d020e10a80b9000a2ab416b8b4f11861fdc7f08fe91012020a05cc21514ca3fb205bc635016b08545328fea812b18d485c407f8126025484b8027211615a4190807f23924232058d38b23862d2471540a588b6124a04ec00517390256013809305ae424484b809521160b5c04e8f111fba004404fca7b1935027684b8e1f08a20fcc1e2908d0a6a01a48494095800a1b045ce909322ee422a049c0950126017c04e809e814702342c0838e8143141c030409f8c6a42e428380611e32004c016409d95a618d474c809b842a003c39640938126017c31a90c6813315642819188812f001491c4033916200ca04ac09321220b5c02f9095012a42342838c6f1fb9025616b8ad307e63a3c70f8f11001610cc64d4093800a29e2048c1eb1935023e28181648107098c9314081901e32745e6831d0d5648ec2d7407f85ae0c846458727185a140c7b98263184e424a034c26300d101de11c84d880d7095c1078abf0e6a1d2c37d86f480d3083422d86470fed00ce971803280bb10ac02e4067841e0232032c8690f724f6a031c50900c31144655405f800a508202ec239083d01562848c1e8063142416a8e38804f009c079803080a30ae471c4027a11e00c40138d9915a6139c8598afb10e61e1c00a8fe480630144018404f98ce013a028ce9700a2430419690b31fca1cf40134051a13a009c028820f169e1fec423804f065a42ca028d09d004e07fc15a92ab103e45ec02790b307e6097431d94a6809f2f7c673923e8063427474b8031211d00b66cf8ce7170100a616b9410804f00a4079909d00523a5c19690b305ae00b481d85130522207c9ec87fb0f8e009a016c2d71d2e00b485e80d3153e43047f2804d801a4a4a014d08f005200b419690b3217a2a7c8c78fe501a60f9415c903b005f0b64a2a402d865a42cc84e8503005a430416b804d0c7242fc7f29375103e45ec8b888b1005d013619690b3005a430416b8635211e140c02681ff0402083c111823921520afc69187bb07ca0e3c85f404d865a42cc01690c105ae140c1858033103e4dd47f24033a2f645c41e8937f041500c65338fe4805f1be41e986870419) (ReplayFast.packedGroup 6 0x8d2104c1eb0415080e22d82630c2d07de155820a834f09043c18c9b0fe2172410181f6833f095c0cf85728003024400a8013034e073c10486c3000213ec02886351df9082600a801300a23be2102c635104645020fdc82322b5069e002805b039e02440fd81a7065a003c00981ad00a239220fdc091000a073c009801500a23bda0fccaaf18ca107a0f3c1892049077e0c48ec0839f02440ef81cf03be024400a80131dad077e04881af03bb00540098ef30c0607660078b1083af1e0c3fd946483ab18fc76141cf801e00540e741d38cba490ca2e842b0d52227a02ec45d0d6618e41309431100e214c119805d0825074635493ba839f180c72941cd88b6047c0e5cb830e9d0726196901c838f183c0f58a62838b169c95541c38f0e070642d884917d506f60d68e708377118420940958d86100c226800109e602520aac45b02a902463bb917105ae02445a741b985724e420dbc197201d069e28381a7119906d60f981f52349032618f80c9074506ce0648412835f07cc0f6917e835b31ac5678d98834f21cc413886b22e22d3c0f492aa832b45a4567825c831f44cc5698ebc8313198408841718ad64c320b7c63522c504c66a684e714ba0f1205bc6bf0c21001600281310d86162c332818709ca02dc271416988c61d8a098c13102e205ba098c16f02d204c40028f250312424459490fd04c6043c81a91e700224eba0c4c00502623c940b48ff702f70044a19416f826200140b781a3212105be00281311f1a212c0b4c131000a438a0afc0111fed001600280430cca057c3cb800482bf162c3618aa108524e9c23e85bd02d100160bd81a3000a057c0b781891db505be002815f031206b20afc005026242ac78a815f0026162c332903902de0b548bc8c9a82bf1b0c2c580d309ca138c28b818e82632b040984133832a4d82098c1a3034e04cc788813100223f72098c787109221cc0af81a7026606cc0d78131211a2ca487780b904c6411c08093ae835f068c0d381331ee6423478881af08ee051c84941b3834604cc0d3908a835f002c5698e8e834f069c2608796834f068c0d381331db63c540d6c2610c0229a47204189802609040c48783101a46fc7bf80f50c6a3e020d3c1910266068c0d341a981a200220d3c32d1e2e3de40098783101a429c1208cbc834710fc9b1413389821e5c33281a3034e1104980813316d5069e0d3800503523b740088f528357118c3a28ae1066506a642581a7000a06020d3c0c1034705ec00281a302022b4c0cc41a3800a068c00287830ff620348b6941d1f0d068e0d28783101a51c40d141a59f1211dc7c741a3a1be11dc872419d828e3e1a0b8c66502e1066e79380111ff106664018e43001a3bba0c3c1871c4d060678f80111fe1040679080111fe501fe05d8006800b01fc3329301166200140bd807e8137329c028407f8136040403f81990086060400a94328333199479e858b02de18d47a0407f80fe026c021819390664994099c55908aa478a080c1330136064c00980430202065e15c8a62820304048084193813601fc009866500861e1c392418182023be208dc84710e2057a080c43f1541026e04d811b03024b7c0808ee48303026c08d8133802650ca08dcee100261e0c41282d7055e0ae47ab409b909601fc534809b0236391c79e813311de3cfa08dca690026046c3618ebf042a1cb208dca690cca044408d858b02de060204dca690326026c723419380fe064600980c082031994080418f8a3a0dca08dcebf042a046a0c6c013002a3bca0c5c0151c7905b6439884902bf48fc6738afa82373cf418c914480ff01fc08d86650c760f5c0b9411b80fe046c007801500262b4c71e411b80fe057c1eb811b08ee1994049812d02da2dec7e3416d8cca024c13086350b923d3a08dc07f02be0f5c23b816d0236060631a8ec31f5604cc8a4416d95a601fa0afc63b00fd04c63328adf0b0a214423c935902be07741ee40b58026062203fc07f001e00540098ef51a6639c204bc44110aa19b203fc07f016a19940498097154e111438f86750d6618d489c92df22b501fe03f8665016a024c04b816d0262010c359847f069505b6332816d020310fc3598a71020102d60c080b50026003c5348e48816b01fc0c080b4831309046f540b58c7244dc7a382410312010c05a41898c7244dc120818924ca10fc22c86430c6a10148ad8b1d0779062631c9137016b37ac7d9407f831202d40219265087e20cc22c85590c86101403f4189825a3e8c21f813318d63aea0c0c66502e205ee332817282f337ac0f383ee82eb05c40b9d36108824c040ca8b6a82e300fc9b091d326022cc433440b5816a18ec0b280b50c72455496f913482df2234464416d9f66212c89b416987860e4426e41658b160594001883282cb1994995845f016f150c05b41318c6a456a05bc43f10ba0dca05ac665016e024c08581310169051e16b91b682630f5c332809305c204c431a8fc2826304c409ac7fb283904ce10a8d63287504c63c18d6300260dac72640b78cca024c08580b708ee18d48b240b78cca024c05ac63522ad02660698050812b034c0eb4081802a03e203ec5070c7e139c6514069953e0264542405b804218ec31c802700fa02040b2805b2142426c84f80a52149016e31c863b012a02d403490cd218a15a4283805b016d))))) (q (q (q (ReplayFast.packedGroup 6 0x98c87a80c900b5021e04f90e321ae008c87a8ea5010e3e345718134810f098c04380c30172016a04fc09f05d90bbe0d6805a858b0b1475541618a120582176c02305c243820e2c0b908a200ec05d87b1038902b613380ad01120ba63d387a51086214c5f541cb83963262173cae3101a501a04fc09f05c3141c0b041678ad2187204fc02302ce141c0308f23013e3fd20b3d0fb0642141c0b38295014a1d14414904901723e2a162c00d1ff906f621f8b36805b0c8c1624023804600b421f8193166e43f2016c023037a3fbc32f8193005906f6011800505c210fc0c98b372201008e01181bd21b2440c7fc8005220a0c8415e82b1104a10fc6358c851d4d06f601181bd21b63fbc138843f18d63a74006804721ba4d8c84482dfa39e30c20dec02304c6001421f8c6b05be0b847fe86cb212e011493282051582115435481bd1e550b86011843f18d6098c1908ac10316106a16fc263000a441c7fd8ea9280a003482780c3019a42520dec68b0d465332066c0450351008e868802303260332011d0e7000a10fc63590e9078e3fc415e81bd21c60b749c18a9b09da4114845948724ca20cc596820508aa15f44998ca30922008c0c241bd887e31ac74f800d0cbe1dbc46c908a82eb0b546438509037900b686b81751e3a141c016402383621014281802307790b76001896685a71d3434487130d521ccc53f4193887e382a04fc507059e004404f90f8819b438c0668192859f0044397402d802200b2162c56d2331033601f800521d2521c0c0856d01990afe0088f28856f4b945fc40ab81564a32154d2970ad20a9e273886484bb0974273916908561e1c6cf885b0a06104c22a88d4854b09048d442a1842a183a111c2670b91081e0438ea48123088c04841a18642090416b8c2e82970c8415c91a8810f00347fb407988561dec3eb87a7034205440a5841102fa01e4043419984c6066207ec0fd2839066616b9291040d03f690f81ba800f001c07e401b87ea13f400d84b703310a7e15c942684db0c84136429d85ae322a0c7c2d70a1607240c7426d85aa09b214dc2d905ae416214cc59f14c50a5e2b78325239509d65578a81163d09c613882b904e90a563a68344852700447f74291863e4f82147c2b920050a367c590e121f60a2e19093e0850f3e640008f8a850b4124000905684cb0a1400680111c9d097e132825e850b3bec0058e7684ff3bc40058e6c8333032c1d682a324ee21da0c5c1991006003c0c54275857a436a138cfef05764022137c261046109b66178239285d09ae1358e57002a394a135c00f001a3d4a134c269001e004c71d42699cae002c76e4265801a004471f425f9cce002c775425b9d02002c78142559d72002c79b42539cfe00347e6422385ae088a125ce9d001a3fba123cf2b00163aaa122c7fb101a4f5a121c60f17424e4211fc6b3016108f65318ba1169d08ee6f58cad07dd01ae16d8d5b00d636a2117c825101a0c8462b422d8d66196c20f8675049e1d22115c4f30ae908860698804842710fc4894205887e13ba04ac0d3012902c631d80b083f7163449d41f7887a0f12000c1e10001079e31a908683bb03542bc84f883ab068422e8332839f142c0e4cb131c72132406f8bce838b0f14a568072837b21148bd92010da5063e28582d52722327c0718d9e82df139c6d24143a39e0ab2096c1b517b903be12091a480ff211c8c58142800300040e780050122004c00a800f00fe03bc0da805b01aa03440e240ef83ba024203fc091001e00540098001039e001407781b500b601fc16a822280ff000c8cb93df01763664204807f01f903be048800f002a004c09680ef0002073c002816f00b603440ea818f1de505be00781ad03a904b600081cf000a05bc02d80d1065a04b40098015001e08840c78ef4837301fc687412d80020cb4002816f00b603440dc812d01ea2ff49c8945e825b04b49c8851105720722096c32d025905be00081cf037a034c477832d160e079c0098015001e08840b78ef483cf06e431a80c304c607ea0dcd061037240320dec0ef037a0cb489a863522ae03d496f9154837b0cb40988015001e06f20e2cef91cea063e05d8d990812001c687416f8812343a0a1c45b25c22e0c1e7412d825a41c2077c14301de0004002818f00b603540b7418f831e4684a19881f22e207b45a7418f840a44f20a1c0ef000a0cb446f85a7038a2e4c10940ef831e000407a800505ae03bc0a1805b2432035446182151d99050e0f3822928660812077c2d7031e000407a8003039e00146cc8409028613ec27e805b22c244f407e80ef01763d320a1c1e701a607dc96f91a1204a050c41241f7a01e418c00a81b883cf458496f913c831f08ac0028001031e130436381c50572403c0fb821503cd08ae0028001031e03d46cc84e7038a0b5c57d82b910d6403c812917122d5063e0c7832d1d8e0b5c10a88c32031063e00b818f01ea0cb46cc914f09ce098c96f8129289108a600a800f1ce5089e31a9068844707b40fa91aa83ef3b3431a822283ab18d40ea41e7a04e1afc31f81e709ce07dca6442239da203d476782630b92141c0308e4a844300540efc32d1ce1075676181d50d7e139c0ef845b279900060e78001043b0104004421ba01a299c75d42118a1200b20fbd22715f5069e3c1880d0ff6085412081a703ee) (q (ReplayFast.packedGroup 6 0x3a65fe810114c5032e19693b50d96411c87880d30895030e011832d0096030c7c4814721a5030e044832d0046001c86f832d0096434c13180c30a22423420d90470b1e346a044c08915a6008c06590eb011203a47c490d301fb31ac21580fc81d3008c86f80cb21d643b404481ad1b32102484690d3043a02e4a2581b902021442065c023000e001486940aba40a0f12044c32d000e032c0118ea11f12012c044908d0522437a044d0df0f0e1e0c3bb885b101a1e946b6823921be099c0d190eb08c206ec04f8089085602ac79040cb804643b402590df21a6098c0618511211a1e0c20d90470ff60c541068c2305a21564a01838c803713b46b3400780460cb4003908d21be0cb496f90d2800f008c00380d500360cb47c490f321be0c84a03880b233e0ac42258bfc803703b4003c32d000e008c7f990f321da423400d80cb1f12437c2b68cc904ce2034405817f10e2467c26580e9125d032e84690ed0f2e06b4875401b8046012c003908d21be006c1488f888037008c7f990f321da001c84690df003643ac18284e701961ab479040cb804643cc01690ec8037008c7f990f321da001c846856d0646010c00d8f21239649943ea87db08aa1a8c46782d28037008c87990ed000e42342b6832323a6139c13e87aa800f008c00380cb00360cb4025419d9fe2003474f40cb95a643cc87690df0ad20c841418f89008206a48dd904680370cb400d408f811e359200dc02304b243ca003c023003605ac0ce80cb000e34cc080419d8282032c08793c704ee43ca0b5d0eb1fea2b4c0068ea28197062c042804b9fe60034750401b8046080c14682950096001e022816b03520fd404283c30782001c00d80cb0f1e0a8c2a788768097008c14a804b033a4342025c045009602141454295a1e6437c86987851f1104ae0958d64851743a47c98eab1e56099ca5a809e84fb21b446587d084ef437c8699405289509ae15b87ee84b3437c9fe90d28407008c101832d21d5080e16e821c826b04d4753418789b6061a0eac0d3021d01a619180688367182c2f485f10115007e419801f24c906ae0058f22833700447fe40e78ada0c8ca2140cf89ce0f32043c0e70f5501a6289829480970c841458f8504c647c2012c3210529008e011806921ee4394043804b01aa034c02d904d063e009475390d903aa3e3c067819b0193113c4b7402581a641347fc8003001a049c70280c30eee467c12b87991862440c27d8e0b078610ac1f28c971932009498f8f8e8097021c03490e50046032487b804b0356016c0048b45220643dc7fc819b186201444128f8f231611740d941aba1ee012c7fc805b00122d1416f9102809703b4025415d896e0d645fc40cf863e10ba064c0691d4e021c87280230192016c86c80cf10963e3a067c0511e4e00245fd8b45104a440c6188ff8819301a4043802321ee033c79380ed1f1e117417f8ff8810f01a401190f721fa03240ae904d0a12021c7538ff91b32436427382d503922d820aec06921fa008c87b80c9010e3a9c07b81ad1b25021e0ae80871ff105767fc8d9302ab0034098411f8a1215a40ae862082131174130809e819301a487e802321ee43940648109035a424a084c21d00973e3c067845d1e4e31ac86c842b04c23264174804b1695032603490fd21ca008c87b810921260c7c08f8f27019241342848c7d08ba01447c740c98ad60c7c0288f8f08ba235c60980c90f01047e2b591991ff1042603490fd004643dc08490fd209a3a9c08f8259026b00347fc411f88ba08747c7410980d23a9c01180cf1e4e002c3c3884921ee1d9c05c8f8e81bf00340e5409588b60bfa043c00d042101a6011809500d243842048c6b0856047c70f818080d30254011808700d2411474f90e108b619f47f840699d3e438406990d100d2439c7f8800d01b30af45314095810e008c06c809501be016c084807f003a2034412916d1862436a084cfcd276a3fba06fc09501b2116c0438023078e0354076827d00d20b2c13b815504c6300459f82d5280a301409a845b039a03ac06f8c1b02122bd20aac2cb1f0a09c417c413582aa080a04ac0d9010e008c06982ab00b60c7c09a826b00a202547a982ed1fdd02560698009168a0c7c04a82630d9630b40d58f90812b034c0048b4521b630c4412918b012a1abc86e426b81a600245a2845b039609ac7f782630ee60bc2135c0111e3a1b2c794413580b60c7c069813500a2116c0e582e704d50aae011808701b2034c22d83c7001203b40418b4504fa09dc16582fd08b60aac17fc01103950bf61658edd16660be61338c0085573d4c7f7826718022b8c3fd880d22d60aaca0342f1812a3ff20aac50325963ff209ac05b08b6062c468874f0efe05542b783e5233e463c7fe8c31220d036604384c10046435406c904905aa50149da916b21f6016c95987f90b1e467c7fa8a8526ea43e206cc023010e435406981351f16036404a90fb06420bb696981ab85a206aa06cc023010e435409a8f8b1d460364013922d0521057e39390fa81b33a8c7c5846301b104d6069800901da2d1401390f90d963fd206cd22d05162a8c3b140c985a22b8204fc00b01b1021e011809f21ea435c871845b04c6021c82582d522d62f243fd83e52316386a043c09f21c6008c87a845b21ae021c06480831e4a116c0af81ca8193) (ReplayFast.packedGroup 6 0x2c77c40dd865a04440b5824504e6059421f8b5f078a1404479861524e61d0c59380dd14fd09ce0b582450d2a1e5a122c16b052600a4006800b1dee3bd40d58265009e23bc77c41d7955e06f42454199955e2aa40eb83ad04e5063602181da82d70a4c0b58199001606320ccc783048608ec122822f241a06620b5c111069600a4006800b1dea3bfc77b816b04da0aaa178c32115210b16930838f0f221cd2088c32d02210a4e1498028854f118404f418d801a09940c68efe852700340058ef2833342147e480b921990446153811110460a4c79c804f1e79044632e86bf022200a40cc8264854f0a4c1538ef3001a00a20edc65f087e076a153c2a7001a3bfc190826d04de0aae12f8ed70172496c77642a78f062094406824318b208ec1178f1b1dd202e47874293801600a2143d4331d2909d64a88a7c84d70c848ec426991de393a124c65f008a0924212426184d612dc5fc425d88fe09d2124c43904d5091e16a91ae84431dfc3bd8321233e202462b421f8d664c5a0fbc7fb2325075e124821f04e505ae0e091f70f1205ac93641cf84921c620decaaf0bde2afa0d5c07f0489069e42b81a586464eda0cec00b0421063619091c080df0894204806e8303462c43882a682ef2fec906416b995a32f20b3c44d0441057630d815c82bf1974a1c413585b2073a099c18d030104061558100812f025c099410989ee07da03ec013034d0176003805d1f1a01f4361810882531b0407d407d80fa001c02e8f8d0d82042619683451f11020e331811080fb001c7c38007065a3e24011807d06963e2a03ec0071f26001c7c2832d1f12008c19082d724ba30bc8d688250472095c178405d800e01747c4808300fa141c31f8f5309ce1b446cf83e50022387c76e407d800e01747c48f911ea60b3c03e4083800e01747c48083037a3e2a041c0071ea63e4c02e8f890ad2141c94f801100fb028476e405d800e3e1402e8005050e2b4c12e83f31c3e09a202ec0071f260f1c06581a5019e3e2a003c349000e0174033c32d21d9001e02e800701964364869863d00ce0dac1254067a1a6032c86c847704ba4352003c05d00fa019c04180f5000d020e879872721bd019e0418067000a032c06390f680cf020c03382de810701f407a805d010611dc87090fb02d61e12041c4770c7a020c02d8ad304ba0b140ce93f30f1231fa041cad306162b4c12e82c5033a020c3f0825280fb017419690df04c201f400290eb21e2075c7f9810117fa13b45e9908d010604a482340c795a604d412e40c38ad2031a03ec07d0186042416f863d06d60ccc123825c821301f406180cf8ad2257c8b440c380fa0174003833321e243cc061856910e64c3c7f9407d80ba01f4875823f05f101f6095805d0696001a033cad3019604d43c290e480bb0d2402e80670212435c880872721c5019e067845d00ce01f402e406780ce033c39590dc819f019c86a85070046198c2ca8f1d05260302033c0cf00ce0174084c6bf069d019e0de815e80bb019c01183490212435c00290f500ba438a084c109037a033c86a41098142019c00280cf0669019e011834900ce435c871834b00ba43d2033c35300ce434486e90db21aa0c8422e816680cf008c19980230212019c874805d21f5019e011872b21c20c840bb840900cd04260d5835521d243ec79581091d550d56395878521c106ae0d5872b048d0d4e1a5802286930d241a9832d0d861974088800686a70d2419690f321be0cb41a4872721a50d261a4816500460d241a8c193069710fc198434986960d1c1a4434f8312008a1a4c34902bf057c8704349869e0d248738ff105ae4dd45718824869f13ec1e6434b8046434486a8ae3104a0d2c190834d91de43721a5c45d04f60ac4821827101a61c821a4c05d00450d1e361834581f6008a1a1c32d208d0d06065904c8457064c32f843f078a244c499822a80f308e403c40af84ae02ba19fc23926910ce62898c472585066e0cd8f2a819f117428380cf19450cde23d87e2866b3c8c7fa82cf21f10cce22883318a6a0f1207ec40501f90cbe22e8a9c864f01143ff427d8ada0c8c13e431d901a209415881f104690c6e19083198f064b5c4128afe862f1e1c439885b054f0a9c94b41fb86420a920a6c4410b1a07ec227814d1571074e1908a5a83a31974230826703a608e46b68d01100e10ac35181d128710c4e00a800f1ce10c4637d8734861b358c406430b8316097209ac0cb026904ce0019301088204cc21341ab83563a8a183c257013d0c160078e7a8607008c8774301960e164217ec0cb21c90be606590f685cb197435f863f0e7e2e4417242f1a3161362176c56b27ea462c4388c1917a10ba606590fc854715bc9ea842b05450b9e00a81cc85bf032c88242d3a5f21052168c2b1238e2094273918b10c90b1e068805a856f139c35642ab8026005477a42a380060c942998b57029d0a5600980151dfd0a46190841c851b18d48af428b8046001a141c12719f909f60bf8e17239509de00a8bdc84b3144c4208d4327cd080e0938b0482ff0ae44974007800e43ba0a9c513289a15820a3c153282d03f627e83bc8117182430985230115032e33f8006818704043c3408988f24f1c04282c6800f0cb401180891f12030c00390d3000a03f4875408981120cb401190d31fe603b484680cb21bd))) (q (ReplayFast.packedGroup 6 0x3ac2182c1fb1d620bf4798800b065a030488a42fd85fa447c35684e71c3e0f9421186d122290bf627d86ac85bf382c228828f826a442a0fdd10b0c0607ec07990d483f72b4c88a81fb223e064479841fb905a208c8928f31051e07ea09ad0031e6203cc758800b044244940b3882320ae448c15e814881c704d416c850916c2326c0718c9e8553089496e42a5865a4452143c52924cd07f6246911881b7008c86940c581460a940fe8f9b01b63e8407a865d0c7e110c2738f97018a4f3206dc2a51f3207f47cd80cf1eaa0a1c72c800d054a3e640fe8f9b01b63e5a152c1fd1f36076c01f8edf050e396400580c1065a3e5a143cad318d60aa4143843f054a3e62143c0f501470a1c05142a99f4207f47cd8a6901863e62152cf9703fa3e6c1708f9c850f0a1c72c863505f90a1e0fe8f9b1eaa0cb439e8f9683af144c16c81468147028c0148f9e81470a1c7e1832d1f6a01747af80150392075c6cc840909e607340518fc683af01747cf8e630c02095c1968fb500ba3d7c00a81c9081e147c0e681d71f8d0a1e7cf805d1ebe00540e4878710b621cc00082a91f9507267de81c91f8624047738f5f0cbe10fc3b78f81198220340858fcb06963f1c7d58bbf1f3d099616c8abc839307247e582db1f3d0816095843f24ca0814257828683931c2426081c883fb0a94132805d03fa2d4c76f8f7514d239640bb8f94854b03840fe426583fa18d40c98f9e83fb07f47cf826504a23b7c1528e59001607f47cf810b1f423d5415e94a506423e52152cedf03fa3e7c0858fa11eaa0af47ca8321054a0bf20fec6c103fa3dd406a8f99065a3e5c5428a9f0ab2140c8c480fb1f3907f67aa810b1f420c8c040805d1f2a088400682df03f90bf6079805c85bf089472c410b85b61b0c1968f9705be000c0698f6505fa19942c593a727c6115408584910bde0c12085c4550216162c332832d05b63e5c3618697060b1b7c39842fd91de0b6c7cc8f9d05be035416d8f551eea0cb47cb807f003a20947cf8c311f290b7e16d82df1f3e03d47ce832d1f2e13ec00e845f1f310b7e16d832d1f2e1b0c0c48f5502ca031431a805d04a23b7c0b3801110823d9216dc02900020172167c31f0646450a14ac31f293109b614a910882b7108426a815a84bb3c4c84d909f059e3f7a11dc017001a09fa010c6390041082621f823a83bb39b47598eaf1d6e0b3c7224005805200120aec0cb21b104ce019881e823b040c2bf825c82333664204838f0a9a028a06cc02905aa017410482ae813300a402e8ff104da438c08c85030a2641140698099153e04cc06c90e6823300a413690e300460464874840f0c7200a47f882d700ba0f1c019881f23b20abc9ba8323056a439c02d86c1023a077427d80d50c5a1384271854702b909b616b8119005243a401185690a0e18e4266803310d50466014800104da008c16d90e30c720b5c28381191fe231bc87342db800200a41a3826d8e120a54000802905fa00a4000826c85a700540008304857f00a48ec91bb104a32e4a25415b8a02056c93984208557060411742958052437c000913a85270cb482a4289802a402a143c42726a61092139d123273e44c20ddd19b037506062b481808177446c31f911c80e3078400a87c8807702ec01d856f064a01c2137c02905bd09b61b6805c84d301447ac42658c6a017212cc1af02f105f60988001002a0c4c061902080e301c40be814f16ba1f6411c885705a50916107815283f31acc32d8639048906ae54e87870f06115442d880d035607e2122c4730512148a121c02900b508f616283fe80db02f406980d50006040c23f879f09ae15fc21b806c83ef0b6c3c181f704b105762f081850a560574495423b89e60ef2118c2bf1ff5066e07d828a821f0a540cd4075807e11049b0833d00e9026e331847f0135021e2b687db10e2021c0a7406d821e219a01ac409044a4f3c635806d006902f68e984f3029a04242208643157223ac05e894080530944014411396b24f3c63580d3022506fe00680111c9101ce039833d0781044608881bf1ce9087e30d84010f1d072609581c883bf39c40058ef4815702ac1e041d58006076a0e4c1db008a197c1a5843f0a3e1e5c1e288f316c619aa0dfc111002239320d5c42b14f901962768065230105ae32d821e821f0f141e184070fc500e611293cf28d610246358d9900da00e2014c0f30051037602281da80a70b5428481c8809f529462a92d68053037402980291cde391c008804f10460364761404f865a3afc0278eba8053014c06e810f065a05940148e491c9606ac1344029865a059401480111ce239cc0d588ef04c9043e06e810f1c9a013c1968e48821f043c0088e750022013c0ef410f865a043c0278243050e050411d81179d0a3a5405c8e5c821f045c73a405381ba014c7238e6f002200a2029c0dd021e014c728832104de38ec1368e3f0172496c720405382d6004473d832104da08bc137825f0fb6462c72980ed03aa39a4739856f00a64f520b5c2211cf6045ea6691710479043e06e816a8113043c04480b9037e045ca5988e482d700a40b580111ca23934190826d045e09bc11891c11c7e462c4388e3b04ae099405c87691c823074725416b9cea39ec190826d045e09bc11891c104be462c4388e5304ae099405c87691cd230747394111801a) (q (ReplayFast.packedGroup 6 0xa2a02cc65d0e1200a402c832d003a1b0c978858f2596007c055826d20020af405187310bd6147c45740ab80b200a40d181fb01da00e202cc51f00b20b94194832b0586073a02cc05908560cb401481a304a207ec00f80cb01e602ac06080ad815a09fa055d00502220af464d829b193202e422e80c480b319741e2805901ea02ac2df88b4819700a4065911680b3147c1e283c10a960164196802904a2197404980ab11e616fc33d8675049e193407981ff056a0b241ce8761021a0c540ee823b2949024e32e80930c82057a066c1bf03bd032e00f9001057a13b426081a304a23cbc065942720aa03cc10f80b91d5e03140cc848b08aa0c1c0de40cba002007c15e84ed019602e482a86b70175032e88c910904a23cbc0b180c5019a02ee0798eae81470c542d28239235100e600e80a3003e1b0c19681890176401c31a828b01e609440b38e6d1de23f3c054803881771b0c0c4801d0146007c196863503820a2c3c380f304a202b600680111c8900e6887816502c63ffc0e6801100720034722403982ca058c00e80a301ee00e463580cb085600540dd40a988b602b200ec4fb1b32382c21581930152140c00e86c109f60cb4073802908960f0c06980d507ca07ec05d80df2135039e705842b032602a400e87090d8213ec07380f10896112420b82cd00b6034c18083230bd617b417180bb02c60b5c6248bad189e05143858b5b0aee313205dc56f0175039e00e8e0b0856064c05485030d8213ec0c580e701f203ec8ce816320c6403c9178ebc81f7156427180d500b615bc1918163182e418a07cc0e70316382c21581930152007438486c101a6147428b8a851bde0d642ac859904c201743bd91b3082a06dc0b140e7803a0c840c583190d820cb40cd40a9832613ec36083c5119216dc2ac801d0e122a7c14080d501a6463c1f28b45065a16642f380e702c6009c3848029059e069440580f927e608dc12b80a900ba02047ad40f9a2660ce483140e7953e035400e84fb0d820f14464842b0ab202ec02d8029213210548c5822e8177069c9ea401d817600740c98162803b02ec411832d223a1b0400e80fb225d037e81b83091fbe051c74840cf8572400205dc32d005202ec00088ef051500be0148a63005e094a05dc32d005202ec879902109f636645338eca8177033c05d84fb1b3239ec1698196819f02ec01484fb1b323aaa05dc0bb002e13ec16981931c160f0c21583e51702140c4648559233a299c81440bb8d8203ec13740b38f06483488640b1a79e3aca052d0d714b63cca044c089003d027e0008024811318d406d4085802a03e400a801f062a0c8488e80bb274a139c39d4059a4e61622012c635003f009486d809f065a446c01290db04a2007c8988f3500160884888401f9e6a002c00f912d018223bc8944025804a3adc007801f225a444402c88ef063644c202cc01f225a44a40128eb7001e07848888085018a2ad40b1808922361dec3bf87a1101246cc8e286b3035644c40ab81f90856114480482cb04e2141c57d84151e6a13a42758c3f0ac6090445f80588113007c1b6912c810b009475b800f003e44b4042816308ee030488d4085803e44b43598787109202c40594025803e0464896401f814a446c00f8163004a021479a4025814a446c00f81632222009486d822315fa031200fc0a52236007c04481952251029601290db019e003c75b80892252007c0d680a518d5033e04480c12251022601290db01123cd4009832d2236029c0e6816281130cb488d802521b6029c0b1845b0c063adc00781ca803f009486d90a301be417400f86ad1c3e180c27383e507e63adc88d800f237a44a40a680e6803f037c82e90a3003e3cd401290db0026068c0b1877722f647ac044401f9e6a009486d91312222090400980df20ba428c084912926920314020801f223604ac0678162803f058400f81628213009486d8013065a029c88d80e782c6116c42040df81be428c06281a9004a436c8888045007a058c79a82411a0210ac1e083e5158a022206fc0b9214500960128088819b099c15340a5887e058a012c025013f03cc75b4025804a44a4804800d01810096012816502c6402422d80de804b44c404f80c5004a44a4196911b014e058c22d80a51d6e037c80440a5a222029c0b1832d223603b485186af064a15bc42b87d92012472c01d8f34804b00940b19131014a0226196911a804b027c06291310982009404480cd2236039c8514025a262444482e850b0049027e08491290226027c0b14113865a446c2319009039600340088eb702263cd20adc33f279d042603d9131222203cc75b810904e64f84192832721450426006900881671d9c88d40a782ca027e1a8865f087e1dbc5348193065a029c05980c5040a08ac00187df16be0f141f2821309a2056c4998455092206cc2f882e3013e416c88c8bb12141027e04f8eaf1d720f64740409f8016027c3a781fc8167197c21f810910aa02cc0c284050411029e147865f087e1dbc53481931e6a39147898f2d04763cdc19292d70c6a08e40538f1c851f02f4480416383f6435441681fb21aa058c88541fb854a07ec128828e83f707ec8919003223e03cc39e8eb083f70b7c182911e82c707ec40682fd1e62090411a83150522449402fc2e500be1cfc223816283f70bf479881fb17f6) (ReplayFast.packedGroup 6 0x1ae1969001065a434c06a832d2136442418f920d25ba32141128eae807300bc06a803901963f7a01cc03901963ffa01cc02f063e01ac01c8071063100e601c816300f202f406240798072058c18f802d1c2201e4a22815080f3005404b8663200d00e618f802d012a031422e8079002a2bcc01c900a80f30c7c0168df500f2325a04ac0d517ba0054007844f12de39b2035c31f065a0204800406783e630ba017c06700d60254017832d222d025601680f701ae401401491e680d7019c065832d2035019e035809500ce00b407b80d70122479a035c0cb005a03dc06b8067012a0b5402c82e922020324159881f22e222c4035409580ce401406590d680cf00a48028067224e0b7412881fb012a3cca033c02d05b2019c07a912b005a03dc161910d00de3acc006940080cf00b407b80d700b2007c89582bd221a011c577800d047202c2017c0cb005700ac016802f00520ba431c80f701ae0164362809c805700b416a8029019600bc17480f522020324159881f116245c48bd863900563a941b590ed048a082a015c0cb0052019c01682d50566207c924802a81930c84871409f801a0b546508283182e183c287896106d2085c56b402f80520cb400e802f17fa0af401480d500ba0074016800303ee4a3c11880c90ae100be014832d0516007401680f7013e004400681191d42390c175802e81970ae400a8149005900de2048d9902de00da04fd391005b027c06982dd0059021e759800d016500b6016809f01a2034c04380cb0052016c7fb805d21c603aca198011038a3c92075c029013e034c01682072865032e04f80d3005a021c86b939d013e034c01692f301a2427c059800d1d6600b404f80d301a2427c05bc31f0551021e04f80d103c2016c0488163005a4bcc00a809f01a60cb488b81cd0efe449c8cf817f019644aa016c32d005a02dc043810d02c63ffc0d681551d5903969de813f0aa60f0a016c08701e2043406f8001016e03948079143059e0ae42b6802d238e0adc79d40e5810e03c408680df016e04c40d681d881bf00a404cc09921c102de06f93dd010f027c069808703c202dc16e82c7013d02de04380f101ca04341768162810f0434078808701e203940b19211055651440758111013e034418a80d3016d044604f80d101a6007c128825c81d74f4c07880e52422027c06882ab28a23f7c438807f27da18e4a128779003d021e072816328463fbc011831f0ad60b4413880f5010e04c2072c0df063e169c8ec4087810e0394075814f248a132a043c2b105a2209404390fa82130c7c2b591c881bf00a404f80d101a6037a078c11100520434078810902263fcc0be9018822700a413b90eb0ad60c7c15f4111821a03c4084831f222a40042b5921105a20ae4869410d813e034c16e4109813e034c08440f1813e034c078810985ba027c0688243213503c604f80d305ba44cc050910902fa437a050c0292211027e04f8293014200a41a08001013e0cb48388fd320ea04bc830409f8142027c0ea80f120f241f40b1906304c60c848f840f181e20284011810920ce0b9c7e8410981e20284011809f02120c8418e808100fe3f5a084d08505ce3f6a078c0f1013f075404f828503aa02ae01481fa813f042405580a1013e008a084c0a100520944079825b039a416a07dc05901ad02ae02c801d01ad02860ea80a101f6016416d81090156044402d810d0509044608480a101f60b6c02c81d503f640dc086cf6528c24162084c0a101f60b6c14940fb81420754078805d02120074048829320ae417c07d8f6482130284078805d004a0284078809100b903ee39590588143028407d80f184a200a40ea81fb20a6417c781822f05561f6c078829725e503ee050802903aa01640fd9053206e48444779058814302841a180a1052603e403d832d01ae01640a081d520da41bc7e9944f0186299c08b40f9865a0074a2f8342814302848218fcf002a03ea050c0f901224114050904b206a113c06a943312de094a07cc0f91e02024478140f981f2410c00980fb8182031c82c40f985ae03e40488fcd2096004400e8b3f193503e616b850702361fec45b820b0dee083c18840f1a06e035482c40e785ba058a06fc2dd00b5023629a83bb071e02341878114812709448698e1f08a2037c049802481bf447407380df04a2434c00791171582058c35684e70249039e12880c721a5037e3018eae818f007401240a3804a434a032c6d5001a052202cc0590c6a0164063832d00ca028c88b9109010b021480040cb81ea009202cc0c700ca016486980cb02b9031e03280a300b2068c00080df01ce0a2c06382e881cf03d4000806500b2039c11f8ff281cf0164051806501ea000416d80e7047e43c2073c2d700ce063c6378503184e411c08c823c81bf000487582f9019703d411f406580ca01641e380010516028c07a86390196037c019c7770a0e0b5c01940df878e0a2c05081190315032e07a80011fee43fc15e8119040e298a032c0650196007c31f84e701be017c18a8afb10da21cc404882705620ae40f882351ffd037e065801f014603d403281a302c6449c802910d002a0ae40e88149018a02e482c40cb8c6a019602c80a3078e017486b80db01ea07e408c801f04e23fbc1628e9d00ca0ffc82140ab85b600e40b140a380b2007419688ef013e)))) (q (q (ReplayFast.packedGroup 6 0x4d202ac055005201ac037825104b608840278011063e016481b406f81e60152035c05500d300a48294055881e01540208057803a089a02ac05100aa01a402b8023025201ac477905080d7413c1908a910232094a02bc0010c6a007402b908680ab0154034c0c7208501567e680011fb60c8407f831880a30a4c01480910685011601490330c6a3ff2020c32d00d6434201cc43f01f900de02c80108063046474e40038006022a017c00304d100b6001821c805718d400f801d15823cca008c02d003a007c01580f3000600440b1802d065a447401b80c500a2095400e801f201618d401890dc805b015401690dd0022058c079912b006e00e4062905f00a602e412a8131214900b60088163065a447401b80c500a63cdc805802d22260904020402da25600440b1832d223a00dc062803920be3ae402280b9214900460178f37201600440168787014e05b4895402f80d2402c017806d80a60312034cb5321b9018e981824880970c4c025406181560a12017c02f00ab0cb488e402f805e00dc0b1402f802a04ac88e80c7005d014e0018050808b003c263885b286e11543c58b6d22390106001840f043a31ac85293f708561e8c8e64037a016117401b82ff1e6d00de22e8041039500c600e801f057a03cc196801d006e00c4a52829521490106128828921b900e601c80631e6d00e6020803921b901060ce80528073067475c8509002636b46cc4037a23a076c0b18037039a44ba01bd11302c6094479b8eb9223a05ac11c8bfb006e203422a9419046500c675c832d223a00f4020804522263cdc12a80c502c61174054912f006205ac11c851f0332122c30481bd015e08b201bc031193210ac1984031803a00be060912a8013000c004402d82564472015c63521b9006e02c909a800700c40014019835a058a001c02f0056130407380390056030c0018039006e00bc01580551d39000e0178039005613040168019005e0cb4800802f0006007c01c802b098200b4006812709da006c3dc8869252e039a001c32d005e00ac260802d01ee018400b8003058603940349001024e0b8c17d828680d300ac260802d00c200e401780198a12006499a80e6800700e401b832d005e00ac01690d301b600640014061807200dc196802f005a03dc03090d301b6017474e8003081221cc09e82f31fdd018601c802f005600b407b82c300de07540b1805585563ab2029c0f31d7100e60178039005a00ac19680e3223900e6017900a806f00dc017802b005a00e4029935509ce366475c83c307ca075c8054053805e00dc01c802b005a006475c8d9909ce0a7c8054003805a00ac284802f00064d5499a84cd09ce058c2ac83c50dfa0cdc9c94037805a00ac01c8509006e00bc26082dd02c64cd400c80c31d5900e6196802f00561304016911d05ba024c0b18f2f0ad2004c1604037805e00ac26082dd02c60cb401b911d0ad20c8406782d0806f00bc01584c105ba058c0168509023e084403080131e6d00c601584c1005a03dc07d402f8056014c016802f02ea0cb416a84c10062000409180150572230c412820f042a1efc43880371d960b740ac8ec6806300ac029802d005e05d41968029098200e47508409006100e6014832d051600ac029802d005e05d416a8127001a502487880f521e6155c01682d50052505c924881f24ba437a017c0530056130401680f701ae0b54014802f0a1200e402a83d123be21142d09201233e511c38e8105055e0acc1b482f50daa07ac19d81831aa60862017c02b098200b419680291fe60b7401784091ce20c4c1504053805613041f2803185ba00be01584c1005a03dc06b83c309ce00e419682d5005200bc80c90eb0246005415c88250fba1efc76385ab006d00be196802f006100e601682d5005614249aa8cc510d621cc22a924922e2209c083820d033e0362018c3c108560f0c273802b005a00a40018275007200c49aa8cc5042221ac22a81f5249245c4090805c807300a47f98001204100be1e0842b0786139c196802d05aa00a401580f704ea00bc01c8c9b002a012c08081b900b900e615c8bfd051603d4879402f805600b40298210805700e4014802f065a01a4145805d0056040c3318186805701a4015803900520cb4035c09921bd01a60488038805701ac01780d5007200a4015806923423f72035c02f01aa00e4014802b00d23f7401682d5063e30b412b88251042462c4048db5047200e4014805d005e0cb4145806d09b23fd2034c039005a0b54034806b00f20ab440f882122e2202410581e51b6901e616a81ef03d236d48b9820a80d700b416a8df50286078c3074069807200040158029005e0354016805b205e50143f0902b00da3d42015c0cb005600e201dc01d202900e6017803900d600b4001803b258e3fbc03c900b064601a4803807f04f611549c984db010501fe03c900b03f6025403f82211ffd0256191802d1ffe48343ed918b0e6e0a8a03fc0f3015901a603c900b00d200b203cc8ef200e05940fd807f241a3ffa01dc02f007203541968079012a0a2c74e834d00ba422401680f7064600ec0b1809b02061c0478e403b864601742b791991e3a00ec8684095812e027404a80b701630944056409d812a1e0c906809781e63ab204ac0d501e63a4203cc02f003a007c15e801d003e00b4032c0650d6d) (q (ReplayFast.packedGroup 6 0x11c0014005802e078400280a48013006c00480710f062f7418e80051e250026000806d081e07840048171065e009a004c40f03c206d402d803d0011006e1208013081e078452d8df50035009e01b805a8037016c002c321006d000e00180108003005c00d80050002442436390d3010a445a00dc0050002028a001c31500bd00060028001000643cc00d80f50515006e0028001004e03a2001c0170002001401390df000643b408081ab0515000e0008005000643aa000c0270036000401880390006074c8a94039802e009c00d80310482000401c91590296406a01cc005004e006c018807d016a000420781a11f6e00ec76540318082005c13691350ad2009c00d8013062d009e00b8039226a009c13685690062403400a8a6b0d5900e600b8031004e00e4190803f0102406a01fc32103020c7201cc09300620004810801502f2014c7db4031800a0182013c0930062001400190eb226608a40bc80531f5d006e79c80051e5e3c840008f4b0642020477a400580720284002802902c6484400d80268073005c0149116804f005c0508029004e445a002c029000a037484d40058142103c018818d063e050496e804f019a00fc22091d300ea01cc587824d2511000e0188029008201140018ab50515000e022800500060c844708043000a18d48af9265106600e45494003802e012c10a82470c6a296c0078bdd008a2b047a48f171e0e06c403180390006190a025c0051d9606845608e48808b00a402e800504b23edc190865f14b605cc7714041806200a410d90de806301040c68031005a44cc055805b21d603bc15c9018808300d402e8c6b087e44cc0b182591f5d00ee01682ee8063014c7a240278556004200ec0df02c5005e00e8091002d00760638017865a009c00b801d01e6434a00ec027003a0cb401481190515005e013801d002e00a408c8022802f009c0798027003a005c0188022804f009c1968045007601048698011221240040498321037e013a020c32d003a00a487980411fe643c402582f0808b0cb4053843f005201743cf828a80770074013803b0052037c02e805303161e0c412826b00520a6201dc01d004e007c0b18011008a0944056804d1ffe3ab415e94a500760a540769098809b02b411040458082092c1388046804f059c013403b818a070c0068ffe805f1e0c45b851305b2052437b8c9f0a821b3c17b86371181009e013804500a200ec032802f065a0132017c027008a014401d8065005e50a400e832d0c6a197c21f876f217100be017805480cb0014014832d21be017487994050606040c3cf858d211a50a4220805480af017408180228077011402880271582019402b8635038e00540fa81f315de00ea02bc0050052015a032c0050052043c0e3805d156a008a02bc05d023a008a028c0a7008b009c196804500a2015c03290d300ce0cb405d832d00d2426c797800b0f06209402c801106424b0a034c32d1e5e05dc1968eaf063e0b645aa8c2e80cf0114196805700ca0944869406580ae019419681e1003a0222032c0570252009202bc051008a009c16a805700ca00bc000832d28020074146402f80020cb400a802f0fc24082032c05700520186029805c80af009c16a802900a2011419680550f061444412925d00ae4dd45d58ff280af00a41968057000243c4094830280af0cb48af812922b90156014832d02010146022832d22120cb401490df009b18d400e9138808b011402a8041009a014404b4055818e01460138045003a037c31a803b22f204e2022c04d004e014400e8029008a008c477805502323aaa02ac029008a008c31c82d506424974123881f041e45ec4588152808b0b5402a8001017e011202ac32100ce5002028c01d009a014402a8031044223bc00840318062007a02ac051003a007c0268057006318d40184051803a007c0b1805100aa015e07980b080ab18d401140518c6a015c011404d803a0144013804d0052007c02a8fff057a019202ac02700a2013402a8057001a002c01482511de1015e0148783044200440e68059241a428202ac029004e23bc008822f108e23bc0468278809b013400f86350082008c477833300223c7416c800b2801013616a813b01be0154026813b01be008c16a88ef008a1ebc92e832104ae2094617918b00ed015609d80071b9637247fd82d5001a326ca14809e80a3009c055816305aa007402882150c6a230c8134051a1f23fd40069394804f015401380ab209218d400e907a804f01440138057003a2b0412f878300c20c8411792d7294a017412082bb1e19018601380511582097c02b806b00c200a40bc805c80c3059482f4057804e3a0c0b2906b01c240e41918057001a3f4202bc01d20d22a447e8405180a2040c2bf879f160e1f8a028c0a70d2a007402880290046015c0f3801d064218d452d80bd1e19009e013806102520462030c061209a18d400e908280c300a482d4027865a19fc013906100d2015c0114027804e0184014829280c303e4013c67f00aa009c037802303e607d40f68aef00f2018483e407980260634449806b16d206bc82f406f80aa02ac0c6803480d7042c7b84027804e01ac0ad8029018901ae33f80550982008c035817904ce058c2e4802a80d7007402a86350391009e33f805300aa06340768f09004e37d412080230052) (ReplayFast.packedGroup 4 0x2ac22080ac8017002c0068029166e401c17080ab08823bc2004c005002e00a41e38009056a07fc1008239018240147599127010e4d2484f80c501720bec171852920b20a6c09b82028013030400b8029078e40147598087213e002405c82fb20b2049c1324009802e449c062878710c605a423188a11bb6326a003c0290315001600b80050006438c014910c800b005c0018007065a000400490d1018a03cc12887971d5a3cb400e800b0262084400240098002000c01480df031a0172003c003000e00a403d80351d5a0944796832d00160022002c00f2131000e0488005000600b4062400f8172414a001c003000a0164008801300f60054756800f0036058c047872b0001006e0958008802b030c19381628027005c0094005802e0014009d10d00070cb4001400583c20014009805b21322b0421f80031e262d34148830d1d21004e09680131e5a09f47ff40138d5a139c7ff82b916ed0016008801302c60784002802480270784207805b065a00040018635003e03d444b910e8013030400040058b8a0022001c001000600140b18ac10026064477840138572005456081e10c6a007c00480470021002621f936300be22a4921400582c60014024802a800b005c7998013048237d4002909e8007002400b9005002a18d415c8081003e))) (q (ReplayFast.packedGroup 3 0xb4010801921ad001e00b80050012002c00680071d4a39ac16b850718de3aa407a8eab053a4a9c751855900ad001e0028017001a002c02e8007001e00547fb928f2866004c8254015800e002400686390065004e05c82428023005c002863921ea3fd428382d718de43e407a90fb02664972007c00b00ba2ad4004400d8016001c74e801721ae141c6dd8dbd253e367c5c087630b42173c29b83e71fde20e439e88888017005c0038029018202cc84f800b018a070c19380aa8017005c05c802f20b1001e005805d0496014c003400b805202c2004c017004600a4004800b1d660034802400b8052002c75a8b3705c2) (q (ReplayFast.packedGroup 1 0x1a002c017000a008c02e800700a600b40c680210012002c7fb817b1e49002e002802300ba001c0c68009002200b408480208013005c011805d031a) (ReplayFast.packedGroup 0 0x18005065a0002002c00501e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41487 : (runProg 6 (evenMask 217) (s41487,get4 s41487 0) p41487).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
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
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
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
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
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
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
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
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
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
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h25 h50 h59 h66 h67 h74 h83 h85 h89 h98 h116 h118 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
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
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s41487 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3512,(R (R Z7218 u74 74) u83 83),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R Z934 u66 66) u114 114),Z4550,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R u116 (R u98 Z1856 98) 116),Z5513,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u48 Z2465 48),(R Z6468 u85 85),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z310,Z3741,Z7382,Z310⟩,⟨(R u32 Z1203 32),Z4775,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2020,Z5785,Z2020,Z2020⟩,⟨Z2795,(R Z6766 u83 83),Z2795,Z2795⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4018,Z7551,(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),Z4986,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2185 u74 74),Z6072,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u116 Z3093 116),Z6918,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z677,Z4282,Z677,Z677⟩,⟨(R u96 Z1604 96),Z5189,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2333,Z6266,Z2333,Z2333⟩,⟨Z3324,Z7079,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z161,Z3557,(R Z7264 u74 74),Z161⟩,⟨Z1029,Z4626,Z1029,Z1029⟩,⟨(R Z1918 u97 97),Z5564,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u112 Z2484 112),Z6601,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z347 u67 67),Z3825,(R Z7419 u83 83),(R Z347 u67 67)⟩,⟨(R u96 Z1242 96),Z4833,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2044 48),Z5862,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2836,Z6797,Z2836,Z2836⟩⟩,⟨⟨(R Z563 u67 67),Z4082,(R Z7608 u83 83),(R Z563 u67 67)⟩,⟨(R u25 Z1484 25),Z5062,(R u25 Z1484 25),(R u25 Z1484 25)⟩,⟨Z2233,(R Z6118 u83 83),Z2233,Z2233⟩,⟨Z3143,Z6950,Z3143,Z3143⟩⟩,⟨⟨Z735,Z4354,Z735,Z735⟩,⟨(R u96 Z1646 96),Z5234,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2349 48),Z6317,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3375,(R Z7106 u83 83),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3644,Z7306,(R u65 Z231 65)⟩,⟨Z1101,Z4694,Z1101,Z1101⟩,⟨(R u98 Z1957 98),Z5649,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u116 Z2660 116),Z6716,(R u116 Z2660 116),(R u116 Z2660 116)⟩⟩,⟨⟨Z386,Z3862,Z7465,Z386⟩,⟨Z1333,Z4904,Z1333,Z1333⟩,⟨Z2083,(R Z5964 u74 74),Z2083,Z2083⟩,⟨(R u113 Z2927 113),(R Z6825 u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z618,Z4150,(R Z7664 u85 85),Z618⟩,⟨(R u32 Z1523 32),Z5096,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2261 48),Z6159,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3191,(R Z6979 u85 85),Z3191,Z3191⟩⟩,⟨⟨Z770,Z4422,Z770,Z770⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5277,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2387 112),(R Z6355 u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3422,Z7154,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z277,Z3677,(R Z7334 u85 85),Z277⟩,⟨Z1160,Z4743,Z1160,Z1160⟩,⟨Z1993,Z5704,Z1993,Z1993⟩,⟨(R u113 Z2718 113),Z6744,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z474,Z3880,(R Z7504 u85 85),Z474⟩,⟨(R (R Z1409 u89 89) u123 123),Z4928,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨(R Z2133 u97 97),Z6029,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z2993 u114 114),(R Z6889 u85 85),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z653,Z4214,Z7799,Z653⟩,⟨(R u96 Z1561 96),Z5139,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2305,(R Z6218 u74 74),Z2305,Z2305⟩,⟨(R Z3262 u123 123),Z7053,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z883,Z4486,Z883,Z883⟩,⟨(R (R Z1815 u67 67) u97 97),Z5368,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2428 112),(R Z6420 u83 83),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3455,(R (R Z7190 u74 74) u85 85),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z3521,(R (R Z7224 u74 74) u83 83),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4566,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u116 (R u98 Z1860 98) 116),Z5529,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u112 Z2472 112),(R Z6484 u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3760,(R Z7398 u83 83),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1212 32),Z4779,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2024,Z5813,Z2024,Z2024⟩,⟨(R (R Z2808 u51 51) u53 53),Z6775,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z539,Z4034,(R (R Z7569 u83 83) u85 85),Z539⟩,⟨(R u96 Z1451 96),Z5007,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2204,Z6088,Z2204,Z2204⟩,⟨Z3105,Z6924,Z3105,Z3105⟩⟩,⟨⟨Z681,Z4298,Z681,Z681⟩,⟨(R u96 Z1608 96),Z5203,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2337,Z6284,Z2337,Z2337⟩,⟨Z3328,Z7086,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z184,Z3564,(R Z7271 u74 74),Z184⟩,⟨(R u116 Z1035 116),Z4642,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z1923 u97 97),Z5577,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2512 113),Z6617,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z352 u67 67),Z3829,(R Z7426 u85 85),(R Z352 u67 67)⟩,⟨Z1250,Z4854,Z1250,Z1250⟩,⟨(R u48 Z2050 48),Z5870,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2840,Z6803,Z2840,Z2840⟩⟩,⟨⟨Z568,Z4102,(R Z7615 u83 83),Z568⟩,⟨Z1502,Z5066,Z1502,Z1502⟩,⟨(R Z2239 u123 123),Z6133,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3152,Z6956,Z3152,Z3152⟩⟩,⟨⟨Z746,Z4370,Z746,Z746⟩,⟨(R u96 Z1650 96),Z5241,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2359 48),Z6324,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3386,(R Z7114 u85 85),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z247,Z3651,Z7312,Z247⟩,⟨(R u118 Z1134 118),Z4710,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u98 Z1963 98),Z5658,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u116 Z2671 116),Z6722,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z398,Z3868,Z7473,Z398⟩,⟨(R (R Z1356 u74 74) u89 89),Z4909,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z5980 u83 83),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u50 Z2957 50),Z6852,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z634,Z4166,(R Z7682 u85 85),Z634⟩,⟨(R u32 Z1533 32),Z5107,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2275 112),(R Z6170 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3207,Z7006,Z3207,Z3207⟩⟩,⟨⟨Z774,Z4438,Z774,Z774⟩,⟨Z1770,Z5288,Z1770,Z1770⟩,⟨Z2399,Z6389,Z2399,Z2399⟩,⟨Z3430,Z7169,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z287,Z3697,(R Z7340 u85 85),Z287⟩,⟨Z1167,Z4754,Z1167,Z1167⟩,⟨Z2004,Z5720,Z2004,Z2004⟩,⟨(R u118 Z2764 118),(R Z6749 u74 74),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z478,Z3886,(R Z7511 u85 85),Z478⟩,⟨Z1413,Z4932,Z1413,Z1413⟩,⟨Z2140,Z6038,Z2140,Z2140⟩,⟨(R Z2998 u114 114),Z6900,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z658,Z4230,Z658,Z658⟩,⟨(R u32 Z1575 32),Z5145,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2312,Z6234,Z2312,Z2312⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7059,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z897,Z4502,Z897,Z897⟩,⟨Z1827,Z5422,Z1827,Z1827⟩,⟨(R u112 Z2432 112),(R Z6436 u83 83),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3463,(R Z7198 u74 74),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3528,(R (R Z7231 u74 74) u85 85),(R u1 Z40 1)⟩,⟨Z990,Z4582,Z990,Z990⟩,⟨Z1873,Z5538,Z1873,Z1873⟩,⟨(R u112 Z2476 112),Z6572,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z330,Z3764,Z7404,Z330⟩,⟨(R u32 Z1219 32),Z4805,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2028,Z5833,Z2028,Z2028⟩,⟨Z2822,(R Z6780 u83 83),Z2822,Z2822⟩⟩,⟨⟨Z545,Z4050,(R (R Z7575 u83 83) u85 85),Z545⟩,⟨(R u96 Z1458 96),Z5042,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u59 Z2208 59),(R Z6102 u74 74),(R u59 Z2208 59),(R u59 Z2208 59)⟩,⟨Z3121,Z6932,Z3121,Z3121⟩⟩,⟨⟨Z705,Z4314,Z705,Z705⟩,⟨(R u32 Z1634 32),Z5214,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2341,(R Z6298 u83 83),Z2341,Z2341⟩,⟨Z3337,Z7092,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3614,(R Z7287 u74 74),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1064 u17 17) u53 53),Z4662,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R Z1946 u34 34),Z5586,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u113 Z2519 113),Z6641,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z359,Z3852,(R Z7433 u85 85),Z359⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z4868,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R u112 Z2065 112),Z5879,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2866 u52 52) u54 54),(R Z6810 u83 83),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z591,Z4118,(R Z7631 u83 83),Z591⟩,⟨(R Z1515 u89 89),Z5070,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2247 48),Z6138,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3157,(R Z6963 u83 83),Z3157,Z3157⟩⟩,⟨⟨Z761,Z4390,Z761,Z761⟩,⟨(R u96 Z1654 96),Z5252,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2363 48),Z6340,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3394,Z7138,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z263,Z3660,Z7319,Z263⟩,⟨(R u118 Z1140 118),Z4726,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 (R u98 Z1969 98) 118),Z5671,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨(R u116 (R Z2675 u114 114) 116),Z6730,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3872,(R (R Z7489 u83 83) u85 85),(R u65 Z443 65)⟩,⟨Z1360,Z4913,Z1360,Z1360⟩,⟨Z2112,Z5998,Z2112,Z2112⟩,⟨Z2962,Z6860,Z2962,Z2962⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4182,Z7773,(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1547 96),Z5117,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2285 112),(R Z6178 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3235,(R Z7038 u74 74),Z3235,Z3235⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4454,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5304,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2404 48),(R (R Z6401 u83 83) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3437,(R (R Z7176 u74 74) u85 85),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3704,Z7366,(R Z294 u66 66)⟩,⟨Z1194,Z4762,Z1194,Z1194⟩,⟨Z2010,Z5733,Z2010,Z2010⟩,⟨(R u118 Z2776 118),(R Z6755 u74 74),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R Z482 u9 9),Z3986,Z7536,(R Z482 u9 9)⟩,⟨(R u32 Z1420 32),Z4960,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2162 u34 34),(R Z6050 u83 83),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u59 Z3018 59),(R (R Z6904 u74 74) u83 83),(R u59 Z3018 59),(R u59 Z3018 59)⟩⟩,⟨⟨Z665,Z4250,Z665,Z665⟩,⟨(R u32 Z1580 32),Z5160,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2318,(R Z6244 u83 83),Z2318,Z2318⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7067,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u50 Z901 50),Z4518,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u98 Z1846 98),Z5453,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u112 Z2436 112),(R Z6457 u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3495,(R (R Z7203 u74 74) u85 85),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨Z156,Z3540,(R Z7257 u74 74),Z156⟩,⟨Z997,Z4610,Z997,Z997⟩,⟨Z1899,Z5558,Z1899,Z1899⟩,⟨(R u112 Z2480 112),Z6590,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z340,Z3821,(R (R Z7411 u83 83) u85 85),Z340⟩,⟨(R u96 Z1235 96),Z4818,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2035 48),Z5849,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2832,Z6790,Z2832,Z2832⟩⟩,⟨⟨Z557,Z4066,(R Z7601 u83 83),Z557⟩,⟨Z1476,Z5058,Z1476,Z1476⟩,⟨Z2224,Z6111,Z2224,Z2224⟩,⟨Z3132,Z6943,Z3132,Z3132⟩⟩,⟨⟨(R Z720 u74 74),Z4330,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1642 32),Z5227,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2345,(R Z6304 u85 85),Z2345,Z2345⟩,⟨Z3352,(R Z7099 u83 83),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3618,(R Z7295 u85 85),(R Z193 u66 66)⟩,⟨Z1095,Z4678,Z1095,Z1095⟩,⟨(R u118 Z1953 118),Z5603,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u116 (R u113 Z2602 113) 116),Z6708,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨Z379,Z3857,Z7458,Z379⟩,⟨(R u25 Z1315 25),Z4896,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨(R u112 Z2073 112),Z5956,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u116 Z2872 116),(R Z6817 u83 83),(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨(R Z613 u74 74),Z4134,(R Z7657 u85 85),(R Z613 u74 74)⟩,⟨Z1519,Z5077,Z1519,Z1519⟩,⟨(R u48 Z2254 48),Z6153,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3181,(R Z6973 u85 85),Z3181,Z3181⟩⟩,⟨⟨Z765,Z4406,Z765,Z765⟩,⟨(R u96 Z1658 96),Z5264,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2377 112),Z6348,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3412,Z7145,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3668,(R Z7325 u83 83),(R Z270 u5 5)⟩,⟨Z1149,Z4736,Z1149,Z1149⟩,⟨Z1981,Z5684,Z1981,Z1981⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z6735 u83 83),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z470,Z3876,(R Z7497 u83 83),Z470⟩,⟨(R u59 (R u25 Z1376 25) 59),Z4922,(R u59 (R u25 Z1376 25) 59),(R u59 (R u25 Z1376 25) 59)⟩,⟨Z2121,Z6014,Z2121,Z2121⟩,⟨Z2984,Z6885,Z2984,Z2984⟩⟩,⟨⟨Z648,Z4198,Z7781,Z648⟩,⟨(R u96 Z1557 96),Z5126,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2295,(R Z6198 u74 74),Z2295,Z2295⟩,⟨(R Z3258 u123 123),(R Z7044 u74 74),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4470,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1799,Z5312,Z1799,Z1799⟩,⟨(R u48 Z2408 48),(R Z6414 u83 83),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3446,(R Z7185 u74 74),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3715,Z7373,(R Z299 u66 66)⟩,⟨(R Z1198 u85 85),Z4770,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2016,Z5745,Z2016,Z2016⟩,⟨(R u118 (R Z2783 u114 114) 118),(R Z6761 u74 74),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z518,Z4002,Z7543,Z518⟩,⟨(R u32 Z1430 32),Z4980,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2168,(R Z6056 u85 85),Z2168,Z2168⟩,⟨(R u59 (R (R Z3025 u51 51) u57 57) 59),(R Z6910 u74 74),(R u59 (R (R Z3025 u51 51) u57 57) 59),(R u59 (R (R Z3025 u51 51) u57 57) 59)⟩⟩,⟨⟨Z669,Z4266,Z669,Z669⟩,⟨(R u96 Z1600 96),Z5183,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2328,Z6257,Z2328,Z2328⟩,⟨Z3320,Z7073,Z3320,Z3320⟩⟩,⟨⟨Z920,Z4534,Z920,Z920⟩,⟨Z1851,Z5484,Z1851,Z1851⟩,⟨(R u48 Z2457 48),(R Z6462 u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3503,(R Z7211 u74 74),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3514,(R (R Z7219 u74 74) u83 83),(R u65 Z28 65)⟩,⟨Z941,Z4554,Z941,Z941⟩,⟨(R u98 Z1857 98),Z5521,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u48 Z2467 48),(R Z6478 u85 85),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z320,Z3756,Z7392,Z320⟩,⟨(R u32 Z1206 32),Z4776,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2021,Z5788,Z2021,Z2021⟩,⟨Z2796,(R Z6767 u85 85),Z2796,Z2796⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4022,Z7561,(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),Z4992,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2189,Z6074,Z2189,Z2189⟩,⟨Z3094,(R Z6919 u83 83),Z3094,Z3094⟩⟩,⟨⟨Z678,Z4286,Z678,Z678⟩,⟨(R u96 Z1605 96),Z5192,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2334,Z6278,Z2334,Z2334⟩,⟨Z3325,Z7081,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3559,(R Z7265 u74 74),(R Z162 u3 3)⟩,⟨(R u116 Z1030 116),Z4630,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1919 u97 97),Z5565,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u112 Z2485 112),Z6602,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z348 u67 67),Z3826,(R Z7420 u83 83),(R Z348 u67 67)⟩,⟨(R u96 Z1244 96),Z4839,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2045 48),Z5865,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2837,Z6798,Z2837,Z2837⟩⟩,⟨⟨(R Z564 u67 67),Z4090,(R Z7609 u83 83),(R Z564 u67 67)⟩,⟨(R u25 Z1485 25),Z5063,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨(R Z2236 u123 123),(R Z6120 u83 83),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3144,Z6951,Z3144,Z3144⟩⟩,⟨⟨Z737,Z4358,Z737,Z737⟩,⟨(R u96 Z1647 96),Z5235,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2350 48),Z6318,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3380,(R Z7109 u85 85),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3645,(R Z7307 u83 83),(R u65 Z233 65)⟩,⟨Z1103,Z4698,Z1103,Z1103⟩,⟨(R u118 Z1958 118),Z5652,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u116 Z2661 116),Z6717,(R u116 Z2661 116),(R u116 Z2661 116)⟩⟩,⟨⟨Z389,Z3863,Z7467,Z389⟩,⟨Z1348,Z4906,Z1348,Z1348⟩,⟨Z2084,Z5966,Z2084,Z2084⟩,⟨(R u113 Z2936 113),(R Z6826 u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z621,Z4154,(R Z7666 u85 85),Z621⟩,⟨(R u32 Z1530 32),Z5097,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2269 112),Z6160,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u118 Z3192 118),(R Z6981 u85 85),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z771,Z4426,Z771,Z771⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5279,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2388 112),Z6370,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3424,Z7155,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z281,Z3680,(R Z7335 u85 85),Z281⟩,⟨Z1161,Z4745,Z1161,Z1161⟩,⟨Z1996,Z5706,Z1996,Z1996⟩,⟨(R u113 Z2719 113),Z6745,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z475,Z3881,(R Z7505 u85 85),Z475⟩,⟨(R (R (R Z1410 u83 83) u89 89) u123 123),Z4929,(R (R (R Z1410 u83 83) u89 89) u123 123),(R (R (R Z1410 u83 83) u89 89) u123 123)⟩,⟨(R Z2134 u97 97),Z6030,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R Z2994 u114 114),Z6892,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z654,Z4218,Z7800,Z654⟩,⟨Z1572,Z5141,Z1572,Z1572⟩,⟨Z2306,(R Z6220 u74 74),Z2306,Z2306⟩,⟨Z3264,Z7054,Z3264,Z3264⟩⟩,⟨⟨Z894,Z4490,Z894,Z894⟩,⟨(R (R Z1817 u67 67) u97 97),Z5414,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u112 Z2429 112),(R Z6422 u83 83),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3456,(R Z7193 u74 74),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3522,(R (R Z7226 u74 74) u83 83),(R u1 Z36 1)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4570,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u116 Z1863 116),Z5531,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2473 112),(R Z6492 u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3761,(R Z7399 u85 85),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1215 32),Z4782,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2025,Z5815,Z2025,Z2025⟩,⟨(R (R Z2810 u51 51) u53 53),Z6776,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z541,Z4038,(R (R Z7570 u83 83) u85 85),Z541⟩,⟨(R u96 Z1452 96),Z5023,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u59 Z2205 59),Z6090,(R u59 Z2205 59),(R u59 Z2205 59)⟩,⟨Z3108,Z6928,Z3108,Z3108⟩⟩,⟨⟨Z694,Z4302,Z694,Z694⟩,⟨Z1624,Z5208,Z1624,Z1624⟩,⟨Z2338,Z6290,Z2338,Z2338⟩,⟨Z3331,Z7087,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z185,Z3589,(R Z7274 u74 74),Z185⟩,⟨(R Z1036 u83 83),Z4646,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z1924,Z5580,Z1924,Z1924⟩,⟨(R u113 Z2514 113),Z6620,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z353,Z3830,(R Z7427 u85 85),Z353⟩,⟨(R u25 Z1255 25),Z4857,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R u112 Z2058 112),Z5871,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2861 u52 52) u54 54),Z6805,(R (R Z2861 u52 52) u54 54),(R (R Z2861 u52 52) u54 54)⟩⟩,⟨⟨Z569,Z4106,(R Z7617 u83 83),Z569⟩,⟨Z1508,Z5067,Z1508,Z1508⟩,⟨(R Z2240 u123 123),Z6134,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3153,Z6958,Z3153,Z3153⟩⟩,⟨⟨Z747,Z4374,Z747,Z747⟩,⟨(R u96 Z1651 96),Z5242,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2360 48),Z6334,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3388,(R Z7115 u85 85),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z259,Z3654,Z7313,Z259⟩,⟨(R u118 Z1137 118),Z4714,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 Z1966 118),Z5659,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u116 Z2672 116),Z6723,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z403,Z3869,Z7483,Z403⟩,⟨(R (R Z1357 u74 74) u89 89),Z4910,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z5982 u85 85),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2958,Z6855,Z2958,Z2958⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4170,(R Z7684 u85 85),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1534 32),Z5111,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2279 112),(R Z6172 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3211,Z7008,Z3211,Z3211⟩⟩,⟨⟨Z775,Z4442,Z775,Z775⟩,⟨(R (R Z1786 u33 33) u51 51),Z5291,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2401,Z6391,Z2401,Z2401⟩,⟨Z3432,Z7171,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z288,Z3699,(R Z7342 u85 85),Z288⟩,⟨Z1172,Z4755,Z1172,Z1172⟩,⟨Z2006,Z5724,Z2006,Z2006⟩,⟨(R u118 Z2768 118),(R Z6750 u74 74),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z479,Z3974,Z7531,Z479⟩,⟨(R u32 Z1414 32),Z4934,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2143,Z6040,Z2143,Z2143⟩,⟨(R u59 Z3005 59),(R Z6901 u74 74),(R u59 Z3005 59),(R u59 Z3005 59)⟩⟩,⟨⟨Z659,Z4234,Z659,Z659⟩,⟨(R u32 Z1576 32),Z5146,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2313,Z6238,Z2313,Z2313⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7060,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u50 Z898 50),Z4506,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R Z1843 u52 52),Z5423,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2433 112),(R Z6438 u83 83),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3464,(R Z7199 u74 74),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3531,(R (R Z7234 u74 74) u85 85),(R u1 Z41 1)⟩,⟨Z991,Z4586,Z991,Z991⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5539,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2477 112),Z6574,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z334,Z3776,Z7407,Z334⟩,⟨(R u32 Z1221 32),Z4807,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2029,Z5834,Z2029,Z2029⟩,⟨Z2823,(R Z6781 u85 85),Z2823,Z2823⟩⟩,⟨⟨Z548,Z4054,(R (R Z7577 u83 83) u85 85),Z548⟩,⟨Z1463,Z5053,Z1463,Z1463⟩,⟨(R u59 Z2209 59),(R Z6104 u74 74),(R u59 Z2209 59),(R u59 Z2209 59)⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z6933 u83 83),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z706,Z4318,Z706,Z706⟩,⟨(R u32 Z1636 32),Z5217,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2342,(R Z6300 u83 83),Z2342,Z2342⟩,⟨Z3339,Z7094,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3615,(R Z7291 u74 74),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4666,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R Z1948 u54 54),Z5592,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),Z6649,(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩⟩,⟨⟨Z366,Z3854,Z7453,Z366⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z4870,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R u112 Z2067 112),Z5883,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u118 (R u116 Z2867 116) 118),(R Z6811 u83 83),(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩⟩,⟨⟨Z600,Z4122,(R Z7652 u85 85),Z600⟩,⟨(R Z1516 u85 85),Z5071,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2248 48),Z6140,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3158,(R Z6964 u83 83),Z3158,Z3158⟩⟩,⟨⟨Z762,Z4394,Z762,Z762⟩,⟨(R u96 Z1655 96),Z5259,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2364 48),Z6345,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3395,Z7141,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z265,Z3663,(R (R Z7320 u83 83) u85 85),Z265⟩,⟨(R u118 Z1141 118),Z4730,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u118 Z1970 118),Z5679,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u116 (R Z2676 u114 114) 116),(R Z6731 u74 74),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3873,(R Z7492 u83 83),(R u65 Z447 65)⟩,⟨(R u25 Z1362 25),Z4915,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨Z2113,Z6000,Z2113,Z2113⟩,⟨Z2965,Z6878,Z2965,Z2965⟩⟩,⟨⟨Z645,Z4186,Z7775,Z645⟩,⟨(R u96 Z1548 96),Z5119,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2286 112),(R Z6179 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3251,(R Z7039 u74 74),Z3251,Z3251⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4458,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5305,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2405 48),(R (R Z6402 u83 83) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3439,(R Z7179 u74 74),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3706,Z7367,(R Z295 u66 66)⟩,⟨(R (R Z1195 u83 83) u85 85),Z4763,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2013,Z5742,Z2013,Z2013⟩,⟨(R u118 Z2780 118),(R Z6756 u74 74),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R Z483 u9 9),Z3990,Z7538,(R Z483 u9 9)⟩,⟨(R u32 Z1424 32),Z4961,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u98 Z2164 98),(R Z6052 u83 83),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u59 (R (R Z3020 u51 51) u57 57) 59),(R (R Z6905 u74 74) u85 85),(R u59 (R (R Z3020 u51 51) u57 57) 59),(R u59 (R (R Z3020 u51 51) u57 57) 59)⟩⟩,⟨⟨Z666,Z4254,Z666,Z666⟩,⟨(R u32 Z1581 32),Z5164,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2319,(R Z6245 u85 85),Z2319,Z2319⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7068,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u50 Z902 50),Z4522,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u116 (R u98 Z1847 98) 116),Z5459,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u112 Z2437 112),(R Z6458 u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3498,(R Z7206 u74 74),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3542,(R Z7258 u74 74),Z158⟩,⟨(R Z1014 u52 52),Z4614,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1901,Z5559,Z1901,Z1901⟩,⟨(R u112 Z2481 112),Z6592,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z341,Z3822,(R Z7414 u83 83),Z341⟩,⟨(R u96 Z1236 96),Z4822,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2038 48),Z5852,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2833,Z6792,Z2833,Z2833⟩⟩,⟨⟨(R Z559 u67 67),Z4070,(R Z7602 u83 83),(R Z559 u67 67)⟩,⟨(R u25 Z1477 25),Z5059,(R u25 Z1477 25),(R u25 Z1477 25)⟩,⟨Z2226,Z6112,Z2226,Z2226⟩,⟨Z3134,Z6945,Z3134,Z3134⟩⟩,⟨⟨Z721,Z4334,Z721,Z721⟩,⟨(R u96 Z1643 96),Z5228,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2346,Z6313,Z2346,Z2346⟩,⟨Z3357,(R Z7100 u83 83),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3619,Z7299,(R u65 Z221 65)⟩,⟨Z1096,Z4682,Z1096,Z1096⟩,⟨Z1954,Z5624,Z1954,Z1954⟩,⟨(R u116 (R u113 Z2604 113) 116),Z6713,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨Z380,Z3859,Z7460,Z380⟩,⟨(R u25 Z1316 25),Z4897,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨(R u112 Z2074 112),Z5958,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u118 (R u116 Z2878 116) 118),(R Z6820 u85 85),(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨(R Z614 u74 74),Z4138,(R Z7659 u85 85),(R Z614 u74 74)⟩,⟨(R u32 Z1520 32),Z5083,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2255 48),Z6154,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3182 u54 54),(R Z6974 u85 85),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z766,Z4410,Z766,Z766⟩,⟨(R u98 Z1749 98),Z5265,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2378 112),(R Z6349 u83 83),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3415,Z7148,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3670,(R Z7328 u83 83),(R Z272 u5 5)⟩,⟨Z1151,Z4737,Z1151,Z1151⟩,⟨Z1989,Z5692,Z1989,Z1989⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z6736 u85 85),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z471,Z3877,(R Z7498 u83 83),Z471⟩,⟨(R u59 Z1380 59),Z4923,(R u59 Z1380 59),(R u59 Z1380 59)⟩,⟨Z2128,Z6016,Z2128,Z2128⟩,⟨Z2985,Z6886,Z2985,Z2985⟩⟩,⟨⟨Z650,Z4202,Z7791,Z650⟩,⟨(R u96 Z1558 96),Z5127,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2300,(R Z6200 u74 74),Z2300,Z2300⟩,⟨(R Z3259 u123 123),(R Z7045 u74 74),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4474,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1812 u97 97),Z5332,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u48 Z2409 48),(R Z6416 u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3447,(R Z7187 u74 74),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z300,Z3733,Z7374,Z300⟩,⟨(R Z1199 u83 83),Z4771,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z2017,Z5746,Z2017,Z2017⟩,⟨(R u118 (R Z2785 u114 114) 118),(R Z6763 u74 74),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z519,Z4006,Z7545,Z519⟩,⟨(R u32 Z1431 32),Z4983,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u98 Z2170 98),Z6066,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3052,(R Z6913 u74 74),Z3052,Z3052⟩⟩,⟨⟨Z670,Z4270,Z670,Z670⟩,⟨(R u96 Z1601 96),Z5184,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2329,Z6258,Z2329,Z2329⟩,⟨Z3321,Z7074,Z3321,Z3321⟩⟩,⟨⟨(R Z931 u114 114),Z4538,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u116 Z1852 116),Z5487,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u48 Z2460 48),(R Z6464 u85 85),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3505,(R Z7212 u74 74),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3515,(R (R Z7220 u74 74) u83 83),(R u65 Z29 65)⟩,⟨(R (R Z957 u3 3) u17 17),Z4558,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u116 (R u98 Z1858 98) 116),Z5524,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨(R u48 Z2469 48),(R Z6480 u85 85),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3758,Z7394,(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1209 32),Z4777,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2022,Z5795,Z2022,Z2022⟩,⟨Z2797,Z6770,Z2797,Z2797⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4026,Z7563,(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1446 96),Z4996,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2200,Z6076,Z2200,Z2200⟩,⟨(R u116 Z3098 116),(R Z6920 u85 85),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z679,Z4290,Z679,Z679⟩,⟨(R u96 Z1606 96),Z5194,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2335,Z6280,Z2335,Z2335⟩,⟨Z3326,(R Z7082 u83 83),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3560,(R Z7268 u74 74),(R Z163 u3 3)⟩,⟨(R u116 Z1031 116),Z4634,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1920 u97 97),Z5574,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u112 Z2487 112),Z6614,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R Z349 u67 67),Z3827,(R Z7422 u83 83),(R Z349 u67 67)⟩,⟨(R u96 Z1245 96),Z4848,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2047 48),Z5867,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2838,Z6799,Z2838,Z2838⟩⟩,⟨⟨Z565,Z4094,(R Z7611 u83 83),Z565⟩,⟨Z1486,Z5064,Z1486,Z1486⟩,⟨Z2237,(R Z6122 u85 85),Z2237,Z2237⟩,⟨Z3147,Z6952,Z3147,Z3147⟩⟩,⟨⟨Z739,Z4362,Z739,Z739⟩,⟨(R u96 Z1648 96),Z5236,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2351 48),Z6320,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3384,(R Z7110 u85 85),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3647,(R Z7308 u85 85),(R u65 Z238 65)⟩,⟨(R Z1119 u54 54),Z4702,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u118 Z1960 118),Z5655,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u116 Z2662 116),(R Z6718 u83 83),(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨Z391,Z3864,Z7470,Z391⟩,⟨(R (R Z1354 u74 74) u89 89),Z4907,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R (R Z2104 u33 33) u57 57),Z5970,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R (R Z2942 u89 89) u123 123),(R Z6828 u85 85),(R (R Z2942 u89 89) u123 123),(R (R Z2942 u89 89) u123 123)⟩⟩,⟨⟨Z622,Z4158,(R Z7669 u85 85),Z622⟩,⟨(R u32 Z1531 32),Z5100,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2273 112),Z6166,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u118 Z3193 118),Z7001,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z772,Z4430,Z772,Z772⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5280,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2389 112),Z6372,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3427,Z7157,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z282,Z3683,(R Z7336 u85 85),Z282⟩,⟨Z1162,Z4746,Z1162,Z1162⟩,⟨Z2001,Z5707,Z2001,Z2001⟩,⟨(R u113 Z2724 113),Z6747,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z476,Z3884,(R Z7508 u85 85),Z476⟩,⟨(R (R Z1411 u83 83) u123 123),Z4930,(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨(R Z2135 u97 97),(R Z6034 u74 74),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R Z2996 u114 114),Z6897,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z656,Z4222,Z7827,Z656⟩,⟨(R u32 Z1573 32),Z5143,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2310,(R Z6224 u74 74),Z2310,Z2310⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7055 u83 83),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z895,Z4494,Z895,Z895⟩,⟨Z1818,Z5416,Z1818,Z1818⟩,⟨(R u112 Z2430 112),(R Z6433 u83 83),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3460,(R Z7194 u74 74),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3524,(R (R Z7229 u74 74) u85 85),(R u1 Z37 1)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4574,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u116 Z1864 116),Z5534,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2474 112),Z6569,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z328,Z3762,Z7402,Z328⟩,⟨(R u32 Z1216 32),Z4784,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2026,Z5816,Z2026,Z2026⟩,⟨(R (R Z2813 u51 51) u53 53),Z6778,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z542,Z4042,(R (R Z7571 u83 83) u85 85),Z542⟩,⟨(R u96 Z1456 96),Z5029,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u59 Z2206 59),Z6092,(R u59 Z2206 59),(R u59 Z2206 59)⟩,⟨Z3109,Z6929,Z3109,Z3109⟩⟩,⟨⟨Z695,Z4306,Z695,Z695⟩,⟨(R u32 Z1629 32),Z5211,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2339,Z6293,Z2339,Z2339⟩,⟨Z3333,Z7088,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z186,Z3595,(R Z7275 u74 74),Z186⟩,⟨Z1044,Z4650,Z1044,Z1044⟩,⟨Z1933,Z5583,Z1933,Z1933⟩,⟨(R u113 Z2515 113),Z6628,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z354,Z3831,(R Z7430 u85 85),Z354⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z4858,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨(R u112 Z2061 112),Z5872,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2862 u52 52) u54 54),(R (R Z6806 u83 83) u85 85),(R (R Z2862 u52 52) u54 54),(R (R Z2862 u52 52) u54 54)⟩⟩,⟨⟨Z588,Z4110,(R Z7627 u83 83),Z588⟩,⟨(R (R Z1513 u85 85) u89 89),Z5068,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R Z2241 u123 123),Z6136,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3155,(R (R Z6959 u83 83) u85 85),Z3155,Z3155⟩⟩,⟨⟨Z748,Z4378,Z748,Z748⟩,⟨(R u96 Z1652 96),Z5247,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2361 48),Z6336,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3392,(R Z7117 u85 85),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z261,Z3656,Z7316,Z261⟩,⟨Z1138,Z4718,Z1138,Z1138⟩,⟨(R u118 (R u98 Z1967 98) 118),Z5661,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨(R u116 Z2673 116),Z6724,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z404,Z3870,Z7485,Z404⟩,⟨(R (R Z1358 u74 74) u89 89),Z4911,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z5984 u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2959,Z6856,Z2959,Z2959⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4174,Z7769,(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1535 32),Z5114,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2280 112),(R Z6174 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u59 Z3222 59),Z7009,(R u59 Z3222 59),(R u59 Z3222 59)⟩⟩,⟨⟨Z777,Z4446,Z777,Z777⟩,⟨(R (R Z1787 u3 3) u33 33),Z5298,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2402 48),Z6392,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3433,(R Z7174 u74 74),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z289,Z3701,Z7362,Z289⟩,⟨Z1173,Z4757,Z1173,Z1173⟩,⟨Z2007,Z5727,Z2007,Z2007⟩,⟨(R u118 Z2774 118),(R (R Z6751 u74 74) u83 83),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R Z480 u9 9),Z3978,Z7532,(R Z480 u9 9)⟩,⟨(R u32 Z1418 32),Z4935,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2146,Z6042,Z2146,Z2146⟩,⟨(R u59 Z3006 59),(R Z6902 u74 74),(R u59 Z3006 59),(R u59 Z3006 59)⟩⟩,⟨⟨Z660,Z4238,Z660,Z660⟩,⟨(R u32 Z1577 32),Z5147,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2314,Z6240,Z2314,Z2314⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7061,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u50 Z899 50),Z4510,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R (R Z1844 u34 34) u52 52),Z5427,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u112 Z2434 112),(R Z6440 u83 83),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3465,(R Z7201 u74 74),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3533,(R (R Z7235 u74 74) u85 85),(R u1 Z43 1)⟩,⟨Z992,Z4602,Z992,Z992⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5540,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2478 112),Z6586,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z335,Z3780,Z7408,Z335⟩,⟨(R u96 Z1229 96),Z4808,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2030,Z5836,Z2030,Z2030⟩,⟨Z2829,Z6784,Z2829,Z2829⟩⟩,⟨⟨Z550,Z4058,(R Z7597 u83 83),Z550⟩,⟨Z1466,Z5056,Z1466,Z1466⟩,⟨Z2217,Z6106,Z2217,Z2217⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6934 u85 85),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z718 u74 74),Z4322,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1637 32),Z5222,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2343,(R Z6301 u85 85),Z2343,Z2343⟩,⟨Z3341,(R (R Z7095 u83 83) u85 85),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3616,Z7293,(R (R Z190 u66 66) u67 67)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4670,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1950 u34 34) u54 54),Z5597,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6692,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z377,Z3855,Z7454,Z377⟩,⟨Z1307,Z4875,Z1307,Z1307⟩,⟨(R u112 Z2070 112),Z5919,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u118 Z2869 118),(R Z6814 u83 83),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z601,Z4126,(R Z7653 u85 85),Z601⟩,⟨(R (R Z1517 u85 85) u89 89),Z5072,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2249 48),Z6142,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3179 u54 54),(R Z6968 u83 83),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z763,Z4398,Z763,Z763⟩,⟨(R u96 Z1656 96),Z5261,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2375 112),Z6346,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3397,Z7142,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z267,Z3665,(R Z7323 u83 83),Z267⟩,⟨(R Z1142 u85 85),Z4733,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1977,Z5681,Z1977,Z1977⟩,⟨(R u116 (R Z2677 u114 114) 116),Z6732,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3874,(R Z7493 u83 83),(R u65 Z450 65)⟩,⟨(R u25 Z1374 25),Z4916,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨Z2115,Z6002,Z2115,Z2115⟩,⟨(R u50 Z2966 50),Z6880,(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z646,Z4190,Z7778,Z646⟩,⟨(R u96 Z1549 96),Z5120,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2287 112),(R (R Z6185 u74 74) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3252,(R (R Z7040 u74 74) u83 83),Z3252,Z3252⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4462,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1796,Z5306,Z1796,Z1796⟩,⟨(R u48 Z2406 48),(R (R Z6404 u83 83) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3443,(R Z7181 u74 74),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3708,Z7369,(R Z296 u66 66)⟩,⟨(R (R Z1196 u83 83) u85 85),Z4768,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2014,Z5743,Z2014,Z2014⟩,⟨(R u118 (R Z2781 u114 114) 118),(R Z6757 u74 74),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨(R Z484 u9 9),Z3994,Z7539,(R Z484 u9 9)⟩,⟨(R u32 Z1425 32),Z4971,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2165,(R Z6053 u85 85),Z2165,Z2165⟩,⟨(R u59 (R (R Z3021 u51 51) u57 57) 59),(R Z6908 u74 74),(R u59 (R (R Z3021 u51 51) u57 57) 59),(R u59 (R (R Z3021 u51 51) u57 57) 59)⟩⟩,⟨⟨Z667,Z4258,Z667,Z667⟩,⟨(R u32 Z1582 32),Z5165,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2326,(R Z6246 u85 85),Z2326,Z2326⟩,⟨Z3317,(R Z7069 u83 83),Z3317,Z3317⟩⟩,⟨⟨(R u50 Z903 50),Z4526,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u98 Z1848 98),Z5463,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2453,(R Z6460 u85 85),Z2453,Z2453⟩,⟨Z3500,(R Z7207 u74 74),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3553,(R Z7261 u74 74),Z159⟩,⟨(R Z1015 u52 52),Z4618,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1906,Z5561,Z1906,Z1906⟩,⟨(R u112 Z2482 112),Z6598,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z342,Z3823,(R Z7415 u83 83),Z342⟩,⟨(R u96 Z1238 96),Z4825,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2039 48),Z5853,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2834,(R Z6793 u83 83),Z2834,Z2834⟩⟩,⟨⟨(R Z560 u67 67),Z4074,(R Z7604 u83 83),(R Z560 u67 67)⟩,⟨Z1481,Z5060,Z1481,Z1481⟩,⟨Z2228,Z6114,Z2228,Z2228⟩,⟨Z3135,(R Z6946 u83 83),Z3135,Z3135⟩⟩,⟨⟨(R Z723 u74 74),Z4338,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1644 96),Z5231,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2347,Z6314,Z2347,Z2347⟩,⟨Z3359,(R Z7103 u83 83),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3620,Z7300,(R u65 Z225 65)⟩,⟨Z1098,Z4686,Z1098,Z1098⟩,⟨(R u98 Z1955 98),Z5625,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u113 Z2613 113),(R Z6714 u74 74),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z383,Z3860,Z7461,Z383⟩,⟨(R u25 Z1317 25),Z4900,(R u25 Z1317 25),(R u25 Z1317 25)⟩,⟨(R u112 Z2076 112),Z5960,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u118 (R u116 Z2879 116) 118),(R Z6821 u85 85),(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨Z616,Z4142,(R Z7660 u85 85),Z616⟩,⟨(R u32 Z1521 32),Z5091,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2259 48),Z6156,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3184 u54 54),(R Z6975 u85 85),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z767,Z4414,Z767,Z767⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5266,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2385 112),(R Z6351 u83 83),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3417,Z7149,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z275,Z3672,(R Z7329 u83 83),Z275⟩,⟨Z1155,Z4740,Z1155,Z1155⟩,⟨Z1990,Z5693,Z1990,Z1990⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6739,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z472,Z3878,(R Z7500 u83 83),Z472⟩,⟨(R (R Z1407 u83 83) u89 89),Z4924,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R Z2130 u97 97),Z6018,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2988,Z6887,Z2988,Z2988⟩⟩,⟨⟨Z651,Z4206,Z7793,Z651⟩,⟨(R u96 Z1559 96),Z5132,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2303,(R Z6202 u74 74),Z2303,Z2303⟩,⟨(R Z3260 u123 123),(R Z7049 u74 74),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4478,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5353,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u48 Z2410 48),(R Z6417 u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3451,(R Z7188 u74 74),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z308,Z3735,Z7376,Z308⟩,⟨(R (R Z1200 u83 83) u85 85),Z4773,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2018,Z5749,Z2018,Z2018⟩,⟨(R u118 (R Z2786 u114 114) 118),Z6764,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z522,Z4010,Z7548,Z522⟩,⟨(R u32 Z1432 32),Z4984,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u98 Z2176 98),Z6068,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R Z3078 u52 52),(R Z6914 u74 74),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z671,Z4274,Z671,Z671⟩,⟨(R u96 Z1602 96),Z5185,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2330,Z6259,Z2330,Z2330⟩,⟨Z3322,Z7075,Z3322,Z3322⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4542,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1853,Z5505,Z1853,Z1853⟩,⟨(R u48 Z2462 48),(R Z6465 u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3506,(R Z7214 u74 74),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3519,(R (R Z7223 u74 74) u83 83),(R u65 Z31 65)⟩,⟨(R (R Z958 u17 17) u51 51),Z4562,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u98 Z1859 98),Z5526,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u48 Z2471 48),(R Z6482 u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3759,Z7396,(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1210 32),Z4778,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2023,Z5810,Z2023,Z2023⟩,⟨Z2807,Z6771,Z2807,Z2807⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4030,Z7565,(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1450 96),Z5001,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u59 Z2203 59),Z6086,(R u59 Z2203 59),(R u59 Z2203 59)⟩,⟨(R Z3101 u123 123),Z6923,(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z680,Z4294,Z680,Z680⟩,⟨(R u96 Z1607 96),Z5197,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2336,Z6282,Z2336,Z2336⟩,⟨Z3327,(R Z7083 u85 85),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3561,(R Z7269 u74 74),(R Z164 u3 3)⟩,⟨(R u116 Z1034 116),Z4638,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z1922 u97 97),Z5576,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u113 Z2511 113),Z6616,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z351 u67 67),Z3828,(R Z7425 u85 85),(R Z351 u67 67)⟩,⟨(R u96 Z1247 96),Z4852,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2048 48),Z5868,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2839,Z6802,Z2839,Z2839⟩⟩,⟨⟨Z567,Z4098,(R Z7614 u83 83),Z567⟩,⟨Z1490,Z5065,Z1490,Z1490⟩,⟨(R Z2238 u123 123),(R Z6124 u85 85),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3150,Z6955,Z3150,Z3150⟩⟩,⟨⟨Z740,Z4366,Z740,Z740⟩,⟨(R u96 Z1649 96),Z5240,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2352 48),Z6322,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3385,(R Z7111 u85 85),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3649,Z7311,(R Z244 u85 85)⟩,⟨(R Z1121 u54 54),Z4706,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u118 (R u98 Z1962 98) 118),Z5657,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨(R u116 Z2664 116),(R Z6719 u85 85),(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨Z392,Z3866,Z7471,Z392⟩,⟨(R Z1355 u89 89),Z4908,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z5978 u83 83),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2946,Z6848,Z2946,Z2946⟩⟩,⟨⟨Z628,Z4162,(R Z7672 u85 85),Z628⟩,⟨(R u32 Z1532 32),Z5106,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2274 112),Z6168,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u118 Z3201 118),Z7005,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z773,Z4434,Z773,Z773⟩,⟨Z1765,Z5286,Z1765,Z1765⟩,⟨(R u112 Z2390 112),Z6374,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3428,Z7167,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z283,Z3684,(R Z7339 u85 85),Z283⟩,⟨Z1164,Z4751,Z1164,Z1164⟩,⟨Z2002,Z5712,Z2002,Z2002⟩,⟨(R u118 Z2763 118),(R Z6748 u74 74),(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z477,Z3885,(R Z7509 u85 85),Z477⟩,⟨(R (R (R Z1412 u83 83) u89 89) u123 123),Z4931,(R (R (R Z1412 u83 83) u89 89) u123 123),(R (R (R Z1412 u83 83) u89 89) u123 123)⟩,⟨Z2136,(R Z6036 u74 74),Z2136,Z2136⟩,⟨(R Z2997 u114 114),Z6898,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z657,Z4226,Z7850,Z657⟩,⟨(R u32 Z1574 32),Z5144,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2311,(R Z6230 u74 74),Z2311,Z2311⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7056 u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u50 Z896 50),Z4498,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z1825,Z5417,Z1825,Z1825⟩,⟨(R u112 Z2431 112),(R Z6434 u83 83),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3462,(R Z7195 u74 74),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3525,(R (R Z7230 u74 74) u85 85),(R u1 Z38 1)⟩,⟨Z989,Z4578,Z989,Z989⟩,⟨Z1871,Z5537,Z1871,Z1871⟩,⟨(R u112 Z2475 112),Z6570,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z329,Z3763,Z7403,Z329⟩,⟨(R u32 Z1218 32),Z4799,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2027,Z5831,Z2027,Z2027⟩,⟨Z2821,Z6779,Z2821,Z2821⟩⟩,⟨⟨Z544,Z4046,(R (R Z7574 u83 83) u85 85),Z544⟩,⟨(R u96 Z1457 96),Z5030,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2207,Z6098,Z2207,Z2207⟩,⟨Z3115,Z6931,Z3115,Z3115⟩⟩,⟨⟨Z697,Z4310,Z697,Z697⟩,⟨(R u32 Z1633 32),Z5213,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2340,Z6294,Z2340,Z2340⟩,⟨Z3335,Z7091,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z187,Z3613,(R Z7277 u74 74),Z187⟩,⟨(R (R Z1063 u5 5) u17 17),Z4658,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R Z1945 u34 34) u54 54),Z5585,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨(R u113 Z2517 113),Z6640,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z356,Z3832,(R Z7431 u85 85),Z356⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z4863,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R u112 Z2064 112),Z5875,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2865 u52 52),(R Z6809 u83 83),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z590,Z4114,(R Z7629 u83 83),Z590⟩,⟨(R (R Z1514 u85 85) u89 89),Z5069,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2242,Z6137,Z2242,Z2242⟩,⟨Z3156,(R Z6962 u83 83),Z3156,Z3156⟩⟩,⟨⟨Z749,Z4382,Z749,Z749⟩,⟨(R u96 Z1653 96),Z5250,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2362 48),Z6338,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3393,Z7137,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z262,Z3658,Z7317,Z262⟩,⟨(R u118 Z1139 118),Z4722,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u98 Z1968 98),Z5662,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u116 Z2674 116),Z6727,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z405,Z3871,Z7487,Z405⟩,⟨(R Z1359 u74 74),Z4912,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2110,Z5996,Z2110,Z2110⟩,⟨(R u50 Z2961 50),Z6859,(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4178,Z7772,(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1546 96),Z5116,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2281 112),(R Z6177 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u59 Z3223 59),Z7031,(R u59 Z3223 59),(R u59 Z3223 59)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4450,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5303,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2403 48),Z6397,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3434,(R (R Z7175 u74 74) u83 83),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z293,Z3703,Z7363,Z293⟩,⟨Z1184,Z4760,Z1184,Z1184⟩,⟨Z2009,Z5731,Z2009,Z2009⟩,⟨(R u118 Z2775 118),(R (R Z6752 u74 74) u85 85),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R Z481 u9 9),Z3982,Z7535,(R Z481 u9 9)⟩,⟨(R u32 Z1419 32),Z4957,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2159,Z6046,Z2159,Z2159⟩,⟨(R u59 Z3009 59),(R Z6903 u74 74),(R u59 Z3009 59),(R u59 Z3009 59)⟩⟩,⟨⟨Z664,Z4242,Z664,Z664⟩,⟨(R u32 Z1578 32),Z5157,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2315,(R Z6242 u83 83),Z2315,Z2315⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7064,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z900,Z4514,Z900,Z900⟩,⟨(R u98 Z1845 98),Z5430,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u112 Z2435 112),(R Z6448 u83 83),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3467,(R (R Z7202 u74 74) u83 83),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3536,(R (R Z7237 u74 74) u85 85),Z141⟩,⟨Z995,Z4606,Z995,Z995⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5541,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2479 112),Z6588,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z336,Z3820,Z7410,Z336⟩,⟨(R u96 Z1232 96),Z4817,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2032 48),Z5837,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2830,Z6785,Z2830,Z2830⟩⟩,⟨⟨Z551,Z4062,(R Z7598 u83 83),Z551⟩,⟨(R u25 Z1471 25),Z5057,(R u25 Z1471 25),(R u25 Z1471 25)⟩,⟨Z2219,Z6110,Z2219,Z2219⟩,⟨(R (R Z3131 u53 53) u57 57),Z6937,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z719 u74 74),Z4326,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u32 Z1639 32),Z5226,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2344,(R Z6302 u85 85),Z2344,Z2344⟩,⟨Z3351,(R Z7098 u83 83),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3617,(R Z7294 u83 83),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4674,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u98 Z1951 98),Z5601,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54),Z6700,(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54),(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54)⟩⟩,⟨⟨Z378,Z3856,Z7457,Z378⟩,⟨(R u25 Z1309 25),Z4884,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨(R u112 Z2071 112),Z5954,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u118 Z2870 118),(R Z6815 u83 83),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨(R Z612 u74 74),Z4130,(R Z7656 u85 85),(R Z612 u74 74)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5073,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2253 48),Z6144,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3180 u54 54),(R Z6970 u83 83),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z764,Z4402,Z764,Z764⟩,⟨(R u96 Z1657 96),Z5263,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2376 112),Z6347,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3399,Z7144,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3666,(R Z7324 u83 83),(R Z268 u5 5)⟩,⟨Z1148,Z4734,Z1148,Z1148⟩,⟨Z1978,Z5683,Z1978,Z1978⟩,⟨(R u116 (R Z2678 u114 114) 116),Z6734,(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3875,(R Z7494 u83 83),(R (R Z455 u74 74) u89 89)⟩,⟨(R u59 (R u25 Z1375 25) 59),Z4921,(R u59 (R u25 Z1375 25) 59),(R u59 (R u25 Z1375 25) 59)⟩,⟨Z2116,Z6004,Z2116,Z2116⟩,⟨Z2975,(R Z6884 u74 74),Z2975,Z2975⟩⟩,⟨⟨Z647,Z4194,Z7779,Z647⟩,⟨(R u96 Z1556 96),Z5122,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2292,(R (R Z6186 u74 74) u85 85),Z2292,Z2292⟩,⟨Z3253,(R (R Z7041 u74 74) u85 85),Z3253,Z3253⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4466,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1797,Z5309,Z1797,Z1797⟩,⟨(R u48 Z2407 48),(R Z6413 u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3445,(R Z7184 u74 74),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3710,Z7370,(R Z298 u66 66)⟩,⟨(R (R Z1197 u83 83) u85 85),Z4769,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2015,Z5744,Z2015,Z2015⟩,⟨(R u118 (R Z2782 u114 114) 118),(R Z6760 u74 74),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨Z512,Z3998,Z7542,Z512⟩,⟨(R u32 Z1426 32),Z4979,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u98 Z2167 98),(R Z6054 u85 85),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R u59 (R (R Z3023 u51 51) u57 57) 59),(R Z6909 u74 74),(R u59 (R (R Z3023 u51 51) u57 57) 59),(R u59 (R (R Z3023 u51 51) u57 57) 59)⟩⟩,⟨⟨Z668,Z4262,Z668,Z668⟩,⟨(R u96 Z1599 96),Z5173,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2327,(R Z6248 u85 85),Z2327,Z2327⟩,⟨Z3319,(R Z7070 u85 85),Z3319,Z3319⟩⟩,⟨⟨(R Z904 u17 17),Z4530,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u116 Z1850 116),Z5473,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u48 Z2456 48),(R Z6461 u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3501,(R Z7208 u74 74),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3555,(R Z7262 u74 74),Z160⟩,⟨(R u116 Z1028 116),Z4622,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1911,Z5563,Z1911,Z1911⟩,⟨(R u112 Z2483 112),Z6600,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z346,Z3824,(R Z7416 u83 83),Z346⟩,⟨(R u96 Z1241 96),Z4827,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2041 48),Z5859,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2835,(R Z6794 u85 85),Z2835,Z2835⟩⟩,⟨⟨(R Z562 u67 67),Z4078,(R Z7605 u83 83),(R Z562 u67 67)⟩,⟨(R u25 Z1483 25),Z5061,(R u25 Z1483 25),(R u25 Z1483 25)⟩,⟨Z2230,Z6115,Z2230,Z2230⟩,⟨Z3137,(R Z6947 u85 85),Z3137,Z3137⟩⟩,⟨⟨Z724,Z4346,Z724,Z724⟩,⟨(R u96 Z1645 96),Z5233,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2348,Z6316,Z2348,Z2348⟩,⟨Z3372,(R Z7104 u83 83),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3642,Z7303,(R u65 Z227 65)⟩,⟨Z1100,Z4690,Z1100,Z1100⟩,⟨(R u118 (R u98 Z1956 98) 118),Z5639,(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,⟨(R u116 Z2659 116),Z6715,(R u116 Z2659 116),(R u116 Z2659 116)⟩⟩,⟨⟨Z385,Z3861,Z7464,Z385⟩,⟨Z1327,Z4903,Z1327,Z1327⟩,⟨Z2079,(R Z5962 u74 74),Z2079,Z2079⟩,⟨(R u113 Z2924 113),(R Z6822 u85 85),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z617 u74 74),Z4146,(R Z7663 u85 85),(R Z617 u74 74)⟩,⟨(R u32 Z1522 32),Z5094,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2260 48),Z6158,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u118 Z3189 118),(R Z6978 u85 85),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z768,Z4418,Z768,Z768⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5267,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u112 Z2386 112),(R Z6353 u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3418,Z7151,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z276,Z3675,(R Z7331 u83 83),Z276⟩,⟨Z1159,Z4742,Z1159,Z1159⟩,⟨Z1992,Z5702,Z1992,Z1992⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6740,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z473,Z3879,(R Z7503 u85 85),Z473⟩,⟨(R (R (R Z1408 u83 83) u89 89) u123 123),Z4926,(R (R (R Z1408 u83 83) u89 89) u123 123),(R (R (R Z1408 u83 83) u89 89) u123 123)⟩,⟨(R Z2131 u97 97),Z6026,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2991,(R Z6888 u83 83),Z2991,Z2991⟩⟩,⟨⟨Z652,Z4210,Z7795,Z652⟩,⟨(R u96 Z1560 96),Z5137,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2304,(R Z6206 u74 74),Z2304,Z2304⟩,⟨Z3261,(R Z7050 u74 74),Z3261,Z3261⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4482,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1814 u67 67) u97 97),Z5362,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u48 Z2411 48),(R Z6418 u83 83),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3452,(R (R Z7189 u74 74) u83 83),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z309,Z3739,Z7379,Z309⟩,⟨Z1201,Z4774,Z1201,Z1201⟩,⟨Z2019,Z5751,Z2019,Z2019⟩,⟨Z2787,Z6765,Z2787,Z2787⟩⟩,⟨⟨Z531,Z4014,Z7549,Z531⟩,⟨(R u96 Z1440 96),Z4985,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u98 Z2179 98),Z6070,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u116 Z3092 116),(R Z6916 u74 74),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z676,Z4278,Z676,Z676⟩,⟨(R u96 Z1603 96),Z5186,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2332,Z6262,Z2332,Z2332⟩,⟨Z3323,Z7078,Z3323,Z3323⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4546,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u116 Z1854 116),Z5508,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u48 Z2464 48),(R Z6466 u85 85),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3510,(R (R (R Z7215 u74 74) u83 83) u85 85),Z3510,Z3510⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41487 ok41487)
