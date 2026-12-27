import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s18430 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 1062938032812687382) (lf 2113542) (lf 2113542)) (node (lf 1564861) (lf 747687700647411738) (lf 1564861) (lf 1564861)) (lf 62129856700463) (lf 9372026932528314974224)) (node (node (lf 47832447049751) (lf 1157562556476244038) (lf 47832447049751) (lf 47832447049751)) (node (lf 130306960629957) (lf 9002902910864219226148) (lf 130306960629957) (lf 130306960629957)) (lf 1702429936633724986) (lf 8855419025868775440412)) (node (node (lf 30239321546759) (lf 8707745983091911983112) (lf 30239321546759) (lf 30239321546759)) (node (lf 5973401685) (lf 9224263857341322543172) (lf 5973401685) (lf 5973401685)) (lf 3178773) (lf 8855364992568851546158)) (node (node (lf 34638307680295) (lf 882795691481792526) (lf 34638307680295) (lf 34638307680295)) (lf 2105567) (lf 3473761) (lf 9298239990318203011150))) (node (node (node (lf 9740205152083120300038) (lf 141303082745882) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1459212463857270853) (lf 1098969576328445978) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1675405039931916340) (lf 9372080980121890029592)) (node (node (lf 972878685320454280) (lf 1126035157578367094) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 122059751022790) (lf 1107976775717503014) (lf 122059751022790) (lf 122059751022790)) (lf 139105067245805) (lf 7527109338470707314718)) (node (node (lf 11342766217) (lf 91262015356940) (lf 11342766217) (lf 11342766217)) (node (lf 6241869899) (lf 1126008766681661510) (lf 6241869899) (lf 6241869899)) (lf 3178789) (lf 9372026952319524274228)) (node (node (lf 8120639513) (lf 107756703334414) (lf 8120639513) (lf 8120639513)) (lf 1876165) (lf 3277173) (lf 10805583898))) (node (node (node (lf 1207006484530167821) (lf 1062940780182470694) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 118211393167559) (lf 1126007667169984538) (lf 118211393167559) (lf 118211393167559)) (lf 9298276040562678857908) (lf 6862945485923151052828)) (node (node (lf 120958896832669) (lf 738665108095582216) (lf 120958896832669) (lf 120958896832669)) (node (lf 14027448465) (lf 1107976775717699622) (lf 14027448465) (lf 14027448465)) (lf 1056889) (lf 9150566932148176764958)) (node (node (lf 1062952877965025444) (lf 108856349179916) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6241869901) (lf 1108019656671526986) (lf 6241869901) (lf 6241869901)) (lf 3350935) (lf 9371873833230728282170)) (node (node (lf 11585104751533025091610) (lf 1098987168514752526) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 16712081609) (lf 3375485) (lf 141297310679052))) (node (node (node (lf 114361021759633) (lf 1157554859760517188) (lf 114361021759633) (lf 114361021759633)) (node (lf 7969930299079227113608) (lf 1126034055449444378) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1117028513516011702) (lf 7600896313666168111132)) (node (node (lf 270353) (lf 747672308289945608) (lf 270353) (lf 270353)) (node (lf 134155184308437) (lf 108859033698354) (lf 134155184308437) (lf 134155184308437)) (lf 3482023) (lf 7600977387255553949740)) (node (node (lf 168229171789875) (lf 134148204118028) (lf 168229171789875) (lf 168229171789875)) (lf 8523603999) (lf 3244363) (lf 9298140910026889052236)) (node (node (lf 4228341791) (lf 82468338352150) (lf 4228341791) (lf 4228341791)) (lf 139104396091621) (lf 8043483056850111528976) (lf 90170758299662)))) (node (node (node (node (lf 4764803079) (lf 1107974029086474262) (lf 4764803079) (lf 4764803079)) (node (lf 1548465) (lf 90164919828506) (lf 1548465) (lf 1548465)) (lf 1974385) (lf 6862891440528599253016)) (node (node (lf 118209782161559) (lf 141303619682378) (lf 118209782161559) (lf 118209782161559)) (node (lf 129757137731789) (lf 1098968476817113124) (lf 129757137731789) (lf 129757137731789)) (lf 1144052860663316666) (lf 9372026939125384740892)) (node (node (lf 100617059377319) (lf 9224254817156718952456) (lf 100617059377319) (lf 100617059377319)) (node (lf 8120901717) (lf 1107993268392116292) (lf 8120901717) (lf 8120901717)) (lf 3211543) (lf 7600896326860307644468)) (node (node (lf 135802102669479) (lf 1098968476816801806) (lf 135802102669479) (lf 135802102669479)) (lf 2105565) (lf 3178861) (lf 9298239994716249522262))) (node (node (node (lf 110512261177481) (lf 135250735710234) (lf 110512261177481) (lf 110512261177481)) (node (lf 117111747322053) (lf 108856349179930) (lf 117111747322053) (lf 117111747322053)) (lf 134706483601589) (lf 6715326497336932417564)) (node (node (lf 50031738740763) (lf 738665108095483912) (lf 50031738740763) (lf 50031738740763)) (node (lf 14899863750) (lf 882796793812254758) (lf 14899863750) (lf 14899863750)) (lf 9445872510601273245884) (lf 8043618172535514284062)) (node (node (lf 6789194545579406164104) (lf 4966170636) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 6376087627) (lf 1098987168515080262) (lf 6376087627) (lf 6376087627)) (lf 3424553) (lf 9371864823832450269238)) (node (node (lf 16711622839) (lf 134148203626510) (lf 16711622839) (lf 16711622839)) (lf 15906676901) (lf 3408249) (lf 88519812956168))) (node (node (node (lf 43432789794823) (lf 1157560355305472038) (lf 43432789794823) (lf 43432789794823)) (node (lf 1646665) (lf 1098987168514752538) (lf 1646665) (lf 1646665)) (lf 8121147447) (lf 9297933718055750565916)) (node (node (lf 52228882915351) (lf 1098953083653931016) (lf 52228882915351) (lf 52228882915351)) (node (lf 22683500628) (lf 1098969576329035814) (lf 22683500628) (lf 22683500628)) (lf 2105593) (lf 9372080983420424912926)) (node (node (lf 3288703017) (lf 107757106135052) (lf 3288703017) (lf 3288703017)) (lf 6241820701) (lf 3506497) (lf 9298140900131284402234)) (node (node (lf 4094124061) (lf 7382581262) (lf 4094124061) (lf 4094124061)) (lf 136355549839560) (lf 3473789) (lf 107762944606220))) (node (node (node (lf 5704687641) (lf 1157559257807093828) (lf 5704687641) (lf 5704687641)) (node (lf 1679437) (lf 747687705479266340) (lf 1679437) (lf 1679437)) (lf 13872528070710259286072) (lf 8855274910680699322396)) (node (node (lf 1319057) (lf 8707610875103090622472) (lf 1319057) (lf 1319057)) (node (lf 1761367) (lf 7382581298) (lf 1761367) (lf 1761367)) (lf 3178765) (lf 8855364991469339918380)) (node (node (lf 64324987412517) (lf 738672804676943886) (lf 64324987412517) (lf 64324987412517)) (lf 17114587343) (lf 3391821) (lf 9298276018015710412876)) (node (node (lf 12819325087) (lf 738672807227195414) (lf 12819325087) (lf 12819325087)) (lf 139104127590605) (lf 7822230214356251344912) (lf 108856349040654)))) (node (node (node (node (lf 2617434119) (lf 90170758299674) (lf 2617434119) (lf 2617434119)) (node (lf 1515681) (lf 1107975676205760538) (lf 1515681) (lf 1515681)) (lf 16175177905) (lf 8043492068447412797464)) (node (node (lf 117659959230615) (lf 141303082762348) (lf 117659959230615) (lf 117659959230615)) (node (lf 61028197556295) (lf 1098968476817408036) (lf 61028197556295) (lf 61028197556295)) (lf 68727732084845) (lf 6862963501421172195358)) (node (node (lf 1384489) (lf 9002902895471056437256) (lf 1384489) (lf 1384489)) (node (lf 8120901657) (lf 9224434994127162933316) (lf 8120901657) (lf 8120901657)) (lf 3490073) (lf 9371864822732938641460)) (node (node (lf 1107989974287311014) (lf 882796790993436686) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 1777825) (lf 3375473) (lf 9372026973210245202010))) (node (node (node (lf 109962438246537) (lf 1157554857613033508) (lf 109962438246537) (lf 109962438246537)) (node (lf 125358017413317) (lf 134148203626522) (lf 125358017413317) (lf 125358017413317)) (lf 136905641074869) (lf 7600770212876601507868)) (node (node (lf 1270064576834289691) (lf 74771756859400) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 7583965261) (lf 8707755006783841157158) (lf 7583965261) (lf 7583965261)) (lf 115457138711704186634616894) (lf 9371783745845017919518)) (node (node (lf 1532079) (lf 90164919828492) (lf 1532079) (lf 1532079)) (node (lf 6107521051) (lf 9224471024023693590598) (lf 6107521051) (lf 6107521051)) (lf 3506477) (lf 9372080996614564446262)) (node (node (lf 16711622825) (lf 1062957271447273486) (lf 16711622825) (lf 16711622825)) (lf 974959) (lf 3506553) (lf 88519813742600))) (node (node (node (lf 9346855575561) (lf 10805133362) (lf 9346855575561) (lf 9346855575561)) (node (lf 114912455614661) (lf 134148203823130) (lf 114912455614661) (lf 114912455614661)) (lf 136905775538391) (lf 7379508363183486566428)) (node (node (lf 86441664369572614550798350) (lf 738665109035188232) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 7852433477) (lf 9224471006431507546150) (lf 7852433477) (lf 7852433477)) (lf 3227907) (lf 9372080988917983051816)) (node (node (lf 7583703057) (lf 1062958370958917644) (lf 7583703057) (lf 7583703057)) (lf 14832804045) (lf 3195205) (lf 9372026963314640552008)) (node (node (lf 4094009373) (lf 134148204118030) (lf 4094009373) (lf 4094009373)) (lf 136355549610152) (lf 3383707) (lf 17247584268))) (node (node (node (lf 151738242203676) (lf 108856617779233) (lf 151738242203676) (lf 151738242203676)) (node (lf 42336231399437) (lf 90167335862308) (lf 42336231399437) (lf 42336231399437)) (lf 9445854497302812229816) (lf 8043681221830785957916)) (node (node (lf 160531650773029) (lf 9224119709167897591816) (lf 160531650773029) (lf 160531650773029)) (node (lf 103367511432038939215052822) (lf 129749754937394) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3211535) (lf 9372026947921477763116)) (node (node (lf 134702859460773) (lf 3355656206) (lf 134702859460773) (lf 134702859460773)) (lf 761945) (lf 3277139) (lf 8043744299713359953998)) (node (node (lf 12819226783) (lf 82468338548758) (lf 12819226783) (lf 12819226783)) (lf 1135039063399366828) (lf 9297996761853464100880) (lf 10805133326)))) (node (node (node (node (lf 13745036271623) (lf 108862456250394) (lf 13745036271623) (lf 13745036271623)) (node (lf 2105505) (lf 891803990382395418) (lf 2105505) (lf 2105505)) (lf 16846348531) (lf 8043618169236979400728)) (node (node (lf 1677910025) (lf 1157562559026380908) (lf 1677910025) (lf 1677910025)) (node (lf 61028197556239) (lf 91264431570982) (lf 61028197556239) (lf 61028197556239)) (lf 114852675792889672658419772) (lf 8043591150937750011934)) (node (node (lf 92919941079177) (lf 1098953083654324232) (lf 92919941079177) (lf 92919941079177)) (node (lf 14564368585) (lf 1062958370958950470) (lf 14564368585) (lf 14564368585)) (lf 3326235) (lf 9298113875234985246772)) (node (node (lf 3825639449) (lf 91266847391758) (lf 3825639449) (lf 3825639449)) (lf 1990885) (lf 3482023) (lf 9372081028500401651824))) (node (node (node (lf 42334217707533) (lf 891803990382395425) (lf 42334217707533) (lf 42334217707533)) (node (lf 47834058006599) (lf 107757106135066) (lf 47834058006599) (lf 47834058006599)) (lf 9298276040563618513076) (lf 8855148809891132719132)) (node (node (lf 33537051025421) (lf 1125974681820708872) (lf 33537051025421) (lf 33537051025421)) (node (lf 7583965201) (lf 9224263840848648126502) (lf 7583965201) (lf 7583965201)) (lf 1153061708849987774) (lf 8043708244528061857822)) (node (node (lf 11068532865974057410572) (lf 91264431472652) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14899970267) (lf 1126029657402867786) (lf 14899970267) (lf 14899970267)) (lf 3309875) (lf 9298077849736501100602)) (node (node (lf 67624059232283) (lf 1126007667169984526) (lf 67624059232283) (lf 67624059232283)) (lf 974887) (lf 3244411) (lf 1107974028146950152))) (node (node (node (lf 82208726765350394861289480) (lf 17247879218) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 14564270279) (lf 134148204118042) (lf 14564270279) (lf 14564270279)) (lf 136905775308983) (lf 8043600157037493141532)) (node (node (lf 1318945) (lf 8707601867903835865096) (lf 1318945) (lf 1318945)) (node (lf 134704738771141) (lf 1062957271447273522) (lf 134704738771141) (lf 134704738771141)) (lf 3326211) (lf 9371729710346070769708)) (node (node (lf 16174686381) (lf 1126008766681628684) (lf 16174686381) (lf 16174686381)) (lf 6376087583) (lf 3342661) (lf 8043735291414593568844)) (node (node (lf 12685058221) (lf 738672804676976662) (lf 12685058221) (lf 12685058221)) (lf 62129722466349) (lf 5829873768000938803216) (lf 137449758998540))) (node (node (node (lf 30238247673863) (lf 141300532625478) (lf 30238247673863) (lf 30238247673863)) (node (lf 59928551661581) (lf 882795694300626980) (lf 59928551661581) (lf 59928551661581)) (lf 68727731871803) (lf 9371864809538799108124)) (node (node (lf 125355869667493) (lf 74774173073416) (lf 125355869667493) (lf 125355869667493)) (node (lf 135804116066455) (lf 891820483325509700) (lf 135804116066455) (lf 135804116066455)) (lf 3440913) (lf 9298077843139431333934)) (node (node (lf 134152768102564) (lf 134148203429902) (lf 134152768102564) (lf 134152768102564)) (lf 1056849) (lf 3318163) (lf 9150566958536455831630)) (node (node (lf 516145) (lf 9076689879462610255894) (lf 516145) (lf 516145)) (lf 8523751535) (lf 8043699229632225706000) (lf 134151224066062))))) (node (node (node (node (node (lf 1006706695) (lf 88520753266710) (lf 1006706695) (lf 1006706695)) (node (lf 1564833) (lf 90163309215770) (lf 1564833) (lf 1564833)) (lf 8523735119) (lf 9372080975723843518480)) (node (node (lf 10256777044239291965446) (lf 141303082745930) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1062970472298815684) (lf 9076689887159191650340) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 140204713140467) (lf 9150566931048665137180)) (node (node (lf 3691323431) (lf 882780301137838088) (lf 3691323431) (lf 3691323431)) (node (lf 5973401673) (lf 1062957271447322692) (lf 5973401673) (lf 5973401673)) (lf 3277077) (lf 9298239972726016966702)) (node (node (lf 30239992635415) (lf 891802890870751246) (lf 30239992635415) (lf 30239992635415)) (lf 1826977) (lf 3490145) (lf 9372026966613175435342))) (node (node (node (lf 9740205152083657170950) (lf 10805428250) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 178125984563269) (lf 1107976775717404698) (lf 178125984563269) (lf 178125984563269)) (lf 1675407238955171892) (lf 6198817663272125448220)) (node (node (lf 32437673631771) (lf 747672307484426248) (lf 32437673631771) (lf 32437673631771)) (node (lf 13960339654) (lf 1125991174495420454) (lf 13960339654) (lf 13960339654)) (lf 139104664527037) (lf 7600896314765679738910)) (node (node (lf 11879653541) (lf 3355557900) (lf 11879653541) (lf 11879653541)) (node (lf 6241869851) (lf 1062958371093446726) (lf 6241869851) (lf 6241869851)) (lf 3260709) (lf 9372080995515052818484)) (node (node (lf 12416639157) (lf 108856349179918) (lf 12416639157) (lf 12416639157)) (lf 1876133) (lf 3309941) (lf 134151224172660))) (node (node (node (lf 17043571204103) (lf 1157554857747251238) (lf 17043571204103) (lf 17043571204103)) (node (lf 13826064583) (lf 108856617779226) (lf 13826064583) (lf 13826064583)) (lf 2023543) (lf 8043537106642709839900)) (node (node (lf 120958896832669) (lf 891787497707880456) (lf 120958896832669) (lf 120958896832669)) (node (lf 16174948557) (lf 1125991174495617062) (lf 16174948557) (lf 16174948557)) (lf 1056881) (lf 9298140884738121613342)) (node (node (lf 1433647) (lf 4966465548) (lf 1433647) (lf 1433647)) (node (lf 8389369947) (lf 1126034055449444426) (lf 8389369947) (lf 8389369947)) (lf 3408193) (lf 8043735281518988918842)) (node (node (lf 137451705696443) (lf 1107994367903711246) (lf 137451705696443) (lf 137451705696443)) (lf 16712081577) (lf 3391869) (lf 10804740108))) (node (node (node (lf 936845490254913672) (lf 107762944950340) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 181424653697099) (lf 1126035154961088538) (lf 181424653697099) (lf 181424653697099)) (lf 1144050661371592886) (lf 7822257242551085383708)) (node (node (lf 1319071) (lf 7231871349203642138632) (lf 1319071) (lf 1319071)) (node (lf 134154915848388) (lf 1098987168514752562) (lf 134154915848388) (lf 134154915848388)) (lf 3514795) (lf 8043699245025388494892)) (node (node (lf 168229171806259) (lf 135247849963532) (lf 168229171806259) (lf 168229171806259)) (lf 14967070879) (lf 3260747) (lf 9371927886321861476428)) (node (node (lf 8523341883) (lf 82470754271254) (lf 8523341883) (lf 8523341883)) (lf 139104396091597) (lf 9371648630159615164432) (lf 91270269943822)))) (node (node (node (node (lf 1543626759) (lf 1157560354231730198) (lf 1543626759) (lf 1543626759)) (node (lf 1548449) (lf 1062939679260966938) (lf 1548449) (lf 1548449)) (lf 111225898279995991998988336) (lf 8043483061248158040088)) (node (node (lf 118209782210711) (lf 141303753916490) (lf 118209782210711) (lf 118209782210711)) (node (lf 129757137707204) (lf 1107975676206071844) (lf 129757137707204) (lf 129757137707204)) (lf 1135045111048782010) (lf 9372080982320913285148)) (node (node (lf 11678318759) (lf 891787497976676360) (lf 11678318759) (lf 11678318759)) (node (lf 5973385241) (lf 1126007667170033732) (lf 5973385241) (lf 5973385241)) (lf 3277079) (lf 7822257255745224917044)) (node (node (lf 135802505322663) (lf 1107975676205760526) (lf 135802505322663) (lf 135802505322663)) (lf 1810593) (lf 3309933) (lf 9372026971011221946454))) (node (node (node (lf 110512261243017) (lf 137449758998554) (lf 110512261243017) (lf 110512261243017)) (node (lf 125907840344261) (lf 4966465562) (lf 125907840344261) (lf 125907840344261)) (lf 139104933028069) (lf 6862900449926877265948)) (node (node (lf 1270046982769180699) (lf 74770146246664) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 5436465225) (lf 9002893904764476096550) (lf 5436465225) (lf 5436465225)) (lf 2089087) (lf 8855274911780210950174)) (node (node (lf 12550791341) (lf 91262015455244) (lf 12550791341) (lf 12550791341)) (node (lf 6376087579) (lf 1107994367904038982) (lf 6376087579) (lf 6376087579)) (lf 3506473) (lf 9371900852629469298742)) (node (node (lf 12416622761) (lf 137447141163022) (lf 12416622761) (lf 12416622761)) (lf 16443547845) (lf 3424633) (lf 725162012505718792))) (node (node (node (lf 9961593097067841052678) (lf 1157562554328760358) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 40136939708425) (lf 1107994367903711258) (lf 40136939708425) (lf 40136939708425)) (lf 66528440148023) (lf 9371720694350722990108)) (node (node (lf 34636696870927) (lf 1107960283042889736) (lf 34636696870927) (lf 34636696870927)) (node (lf 22683533396) (lf 1107976775717994534) (lf 22683533396) (lf 22683533396)) (lf 2105585) (lf 9371765736944066543656)) (node (node (lf 3288702993) (lf 107759522054156) (lf 3288702993) (lf 3288702993)) (lf 8389369933) (lf 3522881) (lf 9371927876426256826426)) (node (node (lf 8389107771) (lf 134148203823118) (lf 8389107771) (lf 8389107771)) (lf 136355549839528) (lf 3506557) (lf 141300398063628))) (node (node (node (lf 5704687645) (lf 1157560357318737988) (lf 5704687645) (lf 5704687645)) (node (lf 44535388921925) (lf 9002758795676143108132) (lf 44535388921925) (lf 44535388921925)) (lf 13872528070710125068344) (lf 9150422815860589019164)) (node (node (lf 1351717) (lf 747672312316477448) (lf 1351717) (lf 1351717)) (node (lf 6376054807) (lf 134148203823154) (lf 6376054807) (lf 6376054807)) (lf 3244301) (lf 9371873825534146887724)) (node (node (lf 7852171315) (lf 82466727706638) (lf 7852171315) (lf 7852171315)) (lf 14966972575) (lf 3490125) (lf 9372062994310682837068)) (node (node (lf 12819292335) (lf 747680006481952790) (lf 12819292335) (lf 12819292335)) (lf 139104127590573) (lf 9371765723749927010320) (lf 108862456250382)))) (node (node (node (node (lf 4764917767) (lf 91270269943834) (lf 4764917767) (lf 4764917767)) (node (lf 2105529) (lf 1125990074983677978) (lf 2105529) (lf 2105529)) (lf 1153054011597390000) (lf 7822230218754297856024)) (node (node (lf 963870386419859607) (lf 1157559260491448428) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 43435743043599) (lf 1107975676206366756) (lf 43435743043599) (lf 43435743043599)) (lf 68727329366109) (lf 8043555122140730982430)) (node (node (lf 22542605918217) (lf 9076689871766028861448) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564384981) (lf 1098986069003452484) (lf 14564384981) (lf 14564384981)) (lf 3244315) (lf 7822347327737772490804)) (node (node (lf 1107989974287310998) (lf 891803990382395406) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 2105553) (lf 3408241) (lf 9372081016405773746266))) (node (node (node (lf 900812294652559497) (lf 141298250924068) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 125358554284229) (lf 135247849472026) (lf 125358554284229) (lf 125358554284229)) (lf 139104664461525) (lf 7822131141761518780444)) (node (node (lf 1946378253) (lf 74774172778504) (lf 1946378253) (lf 1946378253)) (node (lf 5436448785) (lf 891803993067012134) (lf 5436448785) (lf 5436448785)) (lf 115457138711701987074490430) (lf 8043681222930297585694)) (node (node (lf 12483674284) (lf 90167335747596) (lf 12483674284) (lf 12483674284)) (node (lf 8255135771) (lf 9224480031222948347974) (lf 8255135771) (lf 8255135771)) (lf 3522861) (lf 8043681238323460374586)) (node (node (lf 16711622809) (lf 107759522054158) (lf 16711622809) (lf 16711622809)) (lf 909383) (lf 3539321) (lf 141296371875848))) (node (node (node (lf 26939175854093) (lf 17247584306) (lf 26939175854093) (lf 26939175854093)) (node (lf 13490512069) (lf 135247849668634) (lf 13490512069) (lf 13490512069)) (lf 136905775538359) (lf 7822230220953321111580)) (node (node (lf 86441664369572614550765582) (lf 7231862342004387381256) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 696389) (lf 9224480013630762303526) (lf 696389) (lf 696389)) (lf 3260675) (lf 7600842279266732589100)) (node (node (lf 11879702701) (lf 108859033698316) (lf 11879702701) (lf 11879702701)) (lf 16980353237) (lf 3227973) (lf 8043708269816829296716)) (node (node (lf 8389107757) (lf 137447141654542) (lf 8389107757) (lf 8389107757)) (lf 1941613) (lf 3506559) (lf 141303082745868))) (node (node (node (lf 1237015) (lf 108860308799558) (lf 1237015) (lf 1237015)) (node (lf 51132458688525) (lf 1125990074983792676) (lf 51132458688525) (lf 51132458688525)) (lf 2056315) (lf 7822338307344378200092)) (node (node (lf 160532187643941) (lf 882780298319118344) (lf 160532187643941) (lf 160532187643941)) (node (lf 135804250415303) (lf 134148204118066) (lf 135804250415303) (lf 135804250415303)) (lf 3244303) (lf 9372080991117006307372)) (node (node (lf 103366442524836) (lf 107756703137806) (lf 103366442524836) (lf 103366442524836)) (lf 761937) (lf 3293523) (lf 8855401038958056620110)) (node (node (lf 17114325167) (lf 82470754467862) (lf 17114325167) (lf 17114325167)) (lf 1080994217999302828) (lf 9371783738148436525072) (lf 17247584270)))) (node (node (node (node (lf 22541666230281) (lf 10805133338) (lf 22541666230281) (lf 22541666230281)) (node (lf 9445588753034933305504) (lf 91264431472666) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 2007157) (lf 7822338305145354944536)) (node (node (lf 84628054252200188107210760) (lf 141303619682414) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 61028197523471) (lf 1062940778772709414) (lf 61028197523471) (lf 61028197523471)) (lf 114852675792889672658288700) (lf 6863008537417445982238)) (node (node (lf 11342766245) (lf 1125974681821200392) (lf 11342766245) (lf 11342766245)) (node (lf 14564270233) (lf 108859033731142) (lf 14564270233) (lf 14564270233)) (lf 3391773) (lf 9150566944242804670516)) (node (node (lf 8120639541) (lf 1098969576328445966) (lf 8120639541) (lf 8120639541)) (lf 1982692) (lf 3506545) (lf 9372081032898448162936))) (node (node (node (lf 42334217805837) (lf 891803994342080550) (lf 42334217805837) (lf 42334217805837)) (node (lf 5302198343) (lf 107759522054170) (lf 5302198343) (lf 5302198343)) (lf 9298276040563618382004) (lf 9150296715071022415900)) (node (node (lf 51129237069837) (lf 6051207670890045292552) (lf 51129237069837) (lf 51129237069837)) (node (lf 14027448525) (lf 1062940778772906022) (lf 14027448525) (lf 14027448525)) (lf 2105473) (lf 8043735266125826129950)) (node (node (lf 90673421238059478307602444) (lf 91266847391756) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 137453853442267) (lf 134148204118090) (lf 137453853442267) (lf 137453853442267)) (lf 3326259) (lf 9371864826031473524794)) (node (node (lf 34638576115739) (lf 108856617779214) (lf 34638576115739) (lf 34638576115739)) (lf 581671) (lf 3277179) (lf 1125988426656464904))) (node (node (node (lf 82209907429036952849072140) (lf 141303753916466) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 13490512009) (lf 135247849963546) (lf 13490512009) (lf 13490512009)) (lf 140204310192311) (lf 9371765730346996776988)) (node (node (lf 270367) (lf 738665113061720072) (lf 270367) (lf 270367)) (node (lf 134705007206597) (lf 107759522054194) (lf 134705007206597) (lf 134705007206597)) (lf 3350935) (lf 7822230229749414133804)) (node (node (lf 16174686377) (lf 7382581260) (lf 16174686377) (lf 16174686377)) (lf 6376054863) (lf 3424585) (lf 9150539935839179931724)) (node (node (lf 16980091061) (lf 82466727739414) (lf 16980091061) (lf 16980091061)) (lf 68726792233005) (lf 6641530507245635469328) (lf 141304022384652))) (node (node (node (lf 47832447000599) (lf 1098987171535028294) (lf 47832447000599) (lf 47832447000599)) (node (lf 100344237589254090412032012) (lf 9002893903664964468772) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 69827243499579) (lf 8043708243428550230044)) (node (node (lf 125356406538405) (lf 1107960283043086344) (lf 125356406538405) (lf 125356406538405)) (node (lf 1108007568621101254) (lf 8707755023276515573828) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3457297) (lf 9371864819434403758126)) (node (node (lf 134153036538020) (lf 135247849275406) (lf 134153036538020) (lf 134153036538020)) (lf 106390194915959185433296928) (lf 3375457) (lf 9298140911126400680014)) (node (node (lf 499761) (lf 82470754664470) (lf 499761) (lf 499761)) (lf 7584210991) (lf 9298077826646756917264) (lf 135250735710222))))) (node (node (node (node (node (lf 1543577607) (lf 141297311399958) (lf 1543577607) (lf 1543577607)) (node (lf 2105535) (lf 882795691481792538) (lf 2105535) (lf 2105535)) (lf 8523735087) (lf 5829873772398985314328)) (node (node (lf 100615985504407) (lf 17247879242) (lf 100615985504407) (lf 100615985504407)) (node (lf 120960239378628) (lf 9224263839749136498724) (lf 120960239378628) (lf 120960239378628)) (lf 1144052860663513306) (lf 9298140883638609985564)) (node (node (lf 2751782919) (lf 9002893888271801679880) (lf 2751782919) (lf 2751782919)) (node (lf 8120901719) (lf 107759522103364) (lf 8120901719) (lf 8120901719)) (lf 3293461) (lf 9372026949020989390894)) (node (node (lf 65424633258023) (lf 90164919828494) (lf 65424633258023) (lf 65424633258023)) (lf 1810649) (lf 3514795) (lf 9372026969911710318676))) (node (node (node (lf 92919001391241) (lf 17247879194) (lf 92919001391241) (lf 92919001391241)) (node (lf 178126521434181) (lf 1125991174495322138) (lf 178126521434181) (lf 178126521434181)) (lf 139104664576213) (lf 6346391615862070296604)) (node (node (lf 50029859676187) (lf 891787497707765768) (lf 50029859676187) (lf 50029859676187)) (node (lf 14899871951) (lf 7305793449980110340134) (lf 14899871951) (lf 14899871951)) (lf 9445872513900345000124) (lf 7822257243650597011486)) (node (node (lf 12416524453) (lf 107756703039500) (lf 12416524453) (lf 12416524453)) (node (lf 51133398212635) (lf 9003074066341757288518) (lf 51133398212635) (lf 51133398212635)) (lf 3309861) (lf 8043618185729653817398)) (node (node (lf 12416639145) (lf 4966465550) (lf 12416639145) (lf 12416639145)) (lf 16443613413) (lf 3342709) (lf 137449759055994))) (node (node (node (lf 25840603766799) (lf 141298385141798) (lf 25840603766799) (lf 25840603766799)) (node (lf 14362935495) (lf 1062958370958917658) (lf 14362935495) (lf 14362935495)) (lf 8523817079) (lf 6862963500321660567580)) (node (node (lf 17044242358287) (lf 74771756957704) (lf 17044242358287) (lf 17044242358287)) (node (lf 14027432081) (lf 1062940778907402278) (lf 14027432081) (lf 14027432081)) (lf 2105599) (lf 9371927861033094037534)) (node (node (lf 104465417232550) (lf 137447141163020) (lf 104465417232550) (lf 104465417232550)) (node (lf 6241869853) (lf 1126035154961088586) (lf 6241869853) (lf 6241869853)) (lf 3440961) (lf 8855419042361449857082)) (node (node (lf 4094124085) (lf 1126008766681628686) (lf 4094124085) (lf 4094124085)) (lf 16174882985) (lf 3416479) (lf 17247191052))) (node (node (node (lf 3557007385) (lf 141300398407748) (lf 3557007385) (lf 3557007385)) (node (lf 181425459003467) (lf 7305658340891777351716) (lf 181425459003467) (lf 181425459003467)) (lf 2039929) (lf 7896044218846057807900)) (node (node (lf 1319069) (lf 7305658325498614562824) (lf 1319069) (lf 1319069)) (node (lf 134155184283844) (lf 1126008766681628722) (lf 134155184283844) (lf 134155184283844)) (lf 3547567) (lf 9371864818334892130348)) (node (node (lf 1482805) (lf 137447141654540) (lf 1482805) (lf 1482805)) (lf 14967038159) (lf 3293515) (lf 9298239989218691383372)) (node (node (lf 4228309023) (lf 1098960780235325462) (lf 4228309023) (lf 4228309023)) (lf 139104396091565) (lf 6862900443329807499280) (lf 10804936718)))) (node (node (node (node (lf 2617368583) (lf 1125988427595989014) (lf 2617368583) (lf 2617368583)) (node (lf 2105533) (lf 90167335747610) (lf 2105533) (lf 2105533)) (lf 13577380161132323012656) (lf 6862900447727854010392)) (node (node (lf 100066162573463) (lf 137449758998602) (lf 100066162573463) (lf 100066162573463)) (node (lf 1062970472298815684) (lf 1125990074983989284) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 1144052310303523002) (lf 6862945487022662680606)) (node (node (lf 12215189671) (lf 8707754990291166740488) (lf 12215189671) (lf 12215189671)) (node (lf 8120901705) (lf 1062957271581818948) (lf 8120901705) (lf 8120901705)) (lf 3408153) (lf 8043618184630142189620)) (node (node (lf 135801968320663) (lf 1125990074983677966) (lf 135801968320663) (lf 135801968320663)) (lf 1777873) (lf 3342701) (lf 9372081014206750490710))) (node (node (node (lf 92369178460297) (lf 1157532867380150308) (lf 92369178460297) (lf 92369178460297)) (node (lf 125908377247941) (lf 129749620244506) (lf 125908377247941) (lf 125908377247941)) (lf 139104933028053) (lf 7379409283991684235292)) (node (node (lf 1270064574955225115) (lf 882780298318823432) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 5436465169) (lf 9076680881059448520742) (lf 5436465169) (lf 5436465169)) (lf 69827243729007) (lf 9150422816960100646942)) (node (node (lf 1433773) (lf 108856348983308) (lf 1433773) (lf 1433773)) (node (lf 52232909840411) (lf 1126008766681956422) (lf 52232909840411) (lf 52232909840411)) (lf 3522857) (lf 9372026953419035902006)) (node (node (lf 16711622837) (lf 891820483057057806) (lf 16711622837) (lf 16711622837)) (lf 16443547813) (lf 3449251) (lf 88519813054472))) (node (node (node (lf 9961593105864873598982) (lf 141300398063666) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 12101460473106039095304) (lf 1126008766681628698) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 8523800663) (lf 8043564128240474112028)) (node (node (lf 52228882915343) (lf 1125974681820807176) (lf 52228882915343) (lf 52228882915343)) (node (lf 22683533398) (lf 1125991174495911974) (lf 22683533398) (lf 22683533398)) (lf 3162371) (lf 8043618178033072422952)) (node (node (lf 3288670225) (lf 1126007667169984524) (lf 3288670225) (lf 3288670225)) (lf 6241755165) (lf 3547567) (lf 9372026955618059157562)) (node (node (lf 4094074909) (lf 135247849668622) (lf 4094074909) (lf 4094074909)) (lf 131956697792680) (lf 3539325) (lf 108862456250380))) (node (node (node (lf 151736094523416) (lf 1126007669787672644) (lf 151736094523416) (lf 151736094523416)) (node (lf 44535388921869) (lf 891802890870865956) (lf 44535388921869) (lf 44535388921869)) (lf 16712130805) (lf 9297996768450533867548)) (node (node (lf 29140078370853) (lf 9002758780282980319240) (lf 29140078370853) (lf 29140078370853)) (node (lf 5839052823) (lf 135247849668658) (lf 5839052823) (lf 5839052823)) (lf 3293453) (lf 8855419034664868462636)) (node (node (lf 4094074917) (lf 882787994900283406) (lf 4094074917) (lf 4094074917)) (lf 778333) (lf 3162451) (lf 9372081008709192351820)) (node (node (lf 12819292319) (lf 747680008897871894) (lf 12819292319) (lf 12819292319)) (lf 139104127393965) (lf 7527109330774125920272) (lf 108860308766734)))) (node (node (node (node (lf 4765048839) (lf 10804936730) (lf 4765048839) (lf 4765048839)) (node (lf 1450145) (lf 91262820859930) (lf 1450145) (lf 1450145)) (lf 16577896691) (lf 9371765728147973521432)) (node (node (lf 117659959279767) (lf 1157560360003092588) (lf 117659959279767) (lf 117659959279767)) (node (lf 61029271330891) (lf 1125990074984284196) (lf 61029271330891) (lf 61029271330891)) (lf 68727329366077) (lf 6862999530218191224862)) (node (node (lf 10920724719606218145800) (lf 9224263824355973709832) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 16711885015) (lf 1107993268392411204) (lf 16711885015) (lf 16711885015)) (lf 3277083) (lf 8043708256622689763380)) (node (node (lf 3825655833) (lf 91264431472654) (lf 3825655833) (lf 3825655833)) (lf 1712289) (lf 3441009) (lf 9298276037806919712880))) (node (node (node (lf 24740957921293) (lf 1098968479837356068) (lf 24740957921293) (lf 24740957921293)) (node (lf 125358554316997) (lf 137447141163034) (lf 125358554316997) (lf 125358554316997)) (lf 139104664330421) (lf 7895918118056491204636)) (node (node (lf 4093878299) (lf 1098953083653832712) (lf 4093878299) (lf 4093878299)) (node (lf 7583965257) (lf 9002902911963730853926) (lf 7583965257) (lf 7583965257)) (lf 9445881521099733975230) (lf 7822338308443889827870)) (node (node (lf 1417261) (lf 91262820859916) (lf 1417261) (lf 1417261)) (node (lf 67626072629275) (lf 129749754937418) (lf 67626072629275) (lf 67626072629275)) (lf 3162419) (lf 7822338323837052616762)) (node (node (lf 1531963) (lf 1098986069003108366) (lf 1531963) (lf 1531963)) (lf 909351) (lf 3187075) (lf 1098966828892192776))) (node (node (node (lf 44531361898509) (lf 141303082745906) (lf 44531361898509) (lf 44531361898509)) (node (lf 110514274869385) (lf 129749754937370) (lf 110514274869385) (lf 110514274869385)) (lf 140204444672215) (lf 8043591149838238384156)) (node (node (lf 999903581619609750) (lf 7305649318299359805448) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 958549) (lf 891820483057057842) (lf 958549) (lf 958549)) (lf 3293443) (lf 8855220876281263800364)) (node (node (lf 11879702673) (lf 1098987168514752524) (lf 11879702673) (lf 11879702673)) (lf 6376087639) (lf 3260741) (lf 8855365009061525962828)) (node (node (lf 8389107741) (lf 1108019656671526926) (lf 8389107741) (lf 8389107741)) (lf 68727060930637) (lf 3539327) (lf 134151224066060))) (node (node (node (lf 30238650343447) (lf 141300532330566) (lf 30238650343447) (lf 30238650343447)) (node (lf 59928551710733) (lf 7305793448880598712356) (lf 59928551710733) (lf 59928551710733)) (lf 69827377979483) (lf 8043699236229295472668)) (node (node (lf 160532187676709) (lf 891787497708077064) (lf 160532187676709) (lf 160532187676709)) (node (lf 135804653068487) (lf 135247849963570) (lf 135804653068487) (lf 135804653068487)) (lf 3375377) (lf 8043699246124900122670)) (node (node (lf 1098981675520925860) (lf 108856348983310) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 1056857) (lf 3342675) (lf 9298122896727891165262)) (node (node (lf 516157) (lf 882787995303313430) (lf 516157) (lf 516157)) (lf 1135039063399170220) (lf 8043681215233716191248) (lf 129753177489422)))) (node (node (node (node (lf 40133852274697) (lf 17247584282) (lf 40133852274697) (lf 40133852274697)) (node (lf 1613893) (lf 1062940778772611098) (lf 1613893) (lf 1613893)) (lf 68727597867093) (lf 8043735262827291246616)) (node (node (lf 972878685320454294) (lf 141303753916526) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 61029271330831) (lf 91266847490086) (lf 61029271330831) (lf 61029271330831)) (lf 114852675792889672121417788) (lf 8043600158137004769310)) (node (node (lf 11879653543) (lf 9003074032256896827400) (lf 11879653543) (lf 11879653543)) (node (lf 16711884953) (lf 1098987168514785350) (lf 16711884953) (lf 16711884953)) (lf 3408159) (lf 9298140896832749518900)) (node (node (lf 3825541145) (lf 1107976775717404686) (lf 3825541145) (lf 3825541145)) (lf 1941733) (lf 3539313) (lf 88519813898248))) (node (node (node (lf 1207006483456327693) (lf 91270270238758) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 5839069255) (lf 1098986069003108378) (lf 5839069255) (lf 5839069255)) (lf 9150688575524852891828) (lf 9297870667660967264284)) (node (node (lf 85837127663781805736280076) (lf 675614714251886600) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14027448521) (lf 91266847686694) (lf 14027448521) (lf 14027448521)) (lf 1056895) (lf 8043744273325080887326)) (node (node (lf 12684992677) (lf 1107976775717404684) (lf 12684992677) (lf 12684992677)) (node (lf 137453853442267) (lf 135247849963594) (lf 137453853442267) (lf 137453853442267)) (lf 3506491) (lf 8043708259921224646714)) (node (node (lf 67624193450011) (lf 1062958370958917646) (lf 67624193450011) (lf 67624193450011)) (lf 16711983305) (lf 3309947) (lf 10804641804))) (node (node (node (lf 82209907429036952849072136) (lf 107762944655428) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 14027399365) (lf 137447141654554) (lf 14027399365) (lf 14027399365)) (lf 1144050661371822294) (lf 7379535384781250838556)) (node (node (lf 270365) (lf 9076536749378697986056) (lf 270365) (lf 270365)) (node (lf 1098999269854716100) (lf 1126007667169984562) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3416479) (lf 9371765739143089799212)) (node (node (lf 32439284441139) (lf 129749754937356) (lf 32439284441139) (lf 32439284441139)) (lf 8523604055) (lf 3490121) (lf 9150548943038434689100)) (node (node (lf 4228341815) (lf 882787994900316182) (lf 4228341815) (lf 4228341815)) (lf 1639378441600868428) (lf 6862891436130552741904) (lf 88520752545806))) (node (node (node (lf 30238650327047) (lf 1157559257941311558) (lf 30238650327047) (lf 30238650327047)) (node (lf 100344827939109294114947084) (lf 891802891139465252) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 13946306041455445753914) (lf 8043735265026314502172)) (node (node (lf 125356406571173) (lf 1125974681821003784) (lf 125356406571173) (lf 125356406571173)) (node (lf 999917878962077846) (lf 891820485741428804) (lf 999917878962077846) (lf 999917878962077846)) (lf 3490065) (lf 7896134300734210031662)) (node (node (lf 1098981675520925860) (lf 747687700647411726) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 1827033) (lf 3408225) (lf 9371927887421373104206)) (node (node (lf 466993) (lf 1098960780235718678) (lf 466993) (lf 466993)) (lf 69826572574799) (lf 9371864802941729341456) (lf 738678859641421846))))) (node (node (node (node (node (lf 2617319431) (lf 1098966829831716886) (lf 2617319431) (lf 2617319431)) (node (lf 1548473) (lf 891802890870751258) (lf 1548473) (lf 1548473)) (lf 69826438094895) (lf 6641530511643681980440)) (node (node (lf 118208171548823) (lf 134151224066122) (lf 118208171548823) (lf 118208171548823)) (node (lf 129756332400836) (lf 90167336058916) (lf 129756332400836) (lf 129756332400836)) (lf 1144052860663513274) (lf 9371927859933582409756)) (node (node (lf 3691307015) (lf 9076680864566774104072) (lf 3691307015) (lf 3691307015)) (node (lf 5973401625) (lf 1098986069003157572) (lf 5973401625) (lf 5973401625)) (lf 3326229) (lf 9372080992216517935150)) (node (node (lf 65424633258007) (lf 90167335747598) (lf 65424633258007) (lf 65424633258007)) (lf 1810641) (lf 3539297) (lf 9372081013107238862932))) (node (node (node (lf 110511187435657) (lf 134151224066074) (lf 110511187435657) (lf 110511187435657)) (node (lf 178126521466949) (lf 107756703334426) (lf 178126521466949) (lf 178126521466949)) (lf 139104664576181) (lf 6641539521041959993372)) (node (node (lf 50031738724379) (lf 1125974681820692488) (lf 50031738724379) (lf 50031738724379)) (node (lf 122059751022790) (lf 882796791396335654) (lf 122059751022790) (lf 122059751022790)) (lf 9445872513899808129212) (lf 7896044219945569435678)) (node (node (lf 11342749833) (lf 108856348885004) (lf 11342749833) (lf 11342749833)) (node (lf 67626206978075) (lf 9224434995226674561094) (lf 67626206978075) (lf 67626206978075)) (lf 3326245) (lf 9371846809433940754486)) (node (node (lf 12416639129) (lf 7382384654) (lf 12416639129) (lf 12416639129)) (lf 15906676933) (lf 3252619) (lf 141296371073032))) (node (node (node (lf 43432789811215) (lf 1157559255793827878) (lf 43432789811215) (lf 43432789811215)) (node (lf 14362984647) (lf 108859033698330) (lf 14362984647) (lf 14362984647)) (lf 69827109511255) (lf 8043555121041219354652)) (node (node (lf 34636696870935) (lf 74774172876808) (lf 34636696870935) (lf 34636696870935)) (node (lf 16174948553) (lf 9224434977634488516646) (lf 16174948553) (lf 16174948553)) (lf 2105597) (lf 9372026940224896368670)) (node (node (lf 3288719377) (lf 891820483057057804) (lf 3288719377) (lf 3288719377)) (node (lf 8389369941) (lf 1126035154961088622) (lf 8389369941) (lf 8389369941)) (lf 3473729) (lf 9150566947541339553850)) (node (node (lf 4094124077) (lf 129749620441102) (lf 4094124077) (lf 4094124077)) (lf 16711753897) (lf 3441021) (lf 141298384551948))) (node (node (node (lf 5704491033) (lf 1098986072023400516) (lf 5704491033) (lf 5704491033)) (node (lf 181425459019851) (lf 747687703063347236) (lf 181425459019851) (lf 181425459019851)) (lf 113643749955258445950812216) (lf 8043618171436002656284)) (node (node (lf 1319065) (lf 747672309900558344) (lf 1319065) (lf 1319065)) (node (lf 1098999269854716100) (lf 129749620441138) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3211529) (lf 8043708252224643252268)) (node (node (lf 3557187621) (lf 1126034055449444364) (lf 3557187621) (lf 3557187621)) (lf 14967038111) (lf 3342667) (lf 9372026965513663807564)) (node (node (lf 8523341855) (lf 1125982378402201622) (lf 8523341855) (lf 8523341855)) (lf 132507057627309) (lf 8043492064049366286352) (lf 107762944606222)))) (node (node (node (node (lf 4764852231) (lf 1157562553255018518) (lf 4764852231) (lf 4764852231)) (node (lf 1515697) (lf 1098968476816801818) (lf 1515697) (lf 1515697)) (lf 13577380161132188794928) (lf 7822131139562495524888)) (node (node (lf 117658348617879) (lf 141304022384714) (lf 117658348617879) (lf 117658348617879)) (node (lf 1695823) (lf 1062939679395774500) (lf 1695823) (lf 1695823)) (lf 2072701) (lf 8043537107742221467678)) (node (node (lf 12215238823) (lf 891787500392595464) (lf 12215238823) (lf 12215238823)) (node (lf 5973286937) (lf 9003074065242245660740) (lf 5973286937) (lf 5973286937)) (lf 3424537) (lf 7822338320538517733428)) (node (node (lf 855785096552431766) (lf 91262820859918) (lf 855785096552431766) (lf 855785096552431766)) (lf 2105561) (lf 3285391) (lf 9298239996915272777818))) (node (node (node (lf 109961364504713) (lf 141298250629156) (lf 109961364504713) (lf 109961364504713)) (node (lf 1026937276964864197) (lf 7382384666) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 139104933028021) (lf 7526983236581629083676)) (node (node (lf 1270064576834273307) (lf 891787497707782152) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 5436448841) (lf 891803990651093030) (lf 5436448841) (lf 5436448841)) (lf 69826975227999) (lf 9297996769550045495326)) (node (node (lf 1532077) (lf 891802890870751244) (lf 1532077) (lf 1532077)) (node (lf 8255135819) (lf 9076897071433748742214) (lf 8255135819) (lf 8255135819)) (lf 3391789) (lf 9372062982216054931510)) (node (node (lf 12416524441) (lf 107757106135054) (lf 12416524441) (lf 12416524441)) (lf 15369543845) (lf 3473785) (lf 1157554855733985288))) (node (node (node (lf 1187857) (lf 141300532297778) (lf 1187857) (lf 1187857)) (node (lf 12101460473106039078920) (lf 7382581274) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 140204444672243) (lf 6862999529118679597084)) (node (node (lf 52231030431771) (lf 6125057697579801018376) (lf 52231030431771) (lf 52231030431771)) (node (lf 1744981) (lf 9076897053841562697766) (lf 1744981) (lf 1744981)) (lf 3195139) (lf 9372026945722454507560)) (node (node (lf 7583703081) (lf 108856617779212) (lf 7583703081) (lf 7583703081)) (lf 8389369885) (lf 3178821) (lf 9372080998813587701818)) (node (node (lf 8389107765) (lf 137447141359630) (lf 8389107765) (lf 8389107765)) (lf 136354744303784) (lf 3359103) (lf 10805133324))) (node (node (node (lf 151738242203672) (lf 1157562556342026308) (lf 151738242203672) (lf 151738242203672)) (node (lf 59928551710789) (lf 90164919943204) (lf 59928551710789) (lf 59928551710789)) (lf 16712114393) (lf 9371783744745506291740)) (node (node (lf 1315079681447624741) (lf 9076545756577952743432) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 7986667543) (lf 137447141359666) (lf 7986667543) (lf 7986667543)) (lf 3326221) (lf 9298140892434703007788)) (node (node (lf 7852171301) (lf 91262015455246) (lf 7852171301) (lf 7852171301)) (lf 778329) (lf 3227987) (lf 8855392031758801862734)) (node (node (lf 17114325175) (lf 9224119716864478986262) (lf 17114325175) (lf 17114325175)) (lf 1135039063399366860) (lf 8043618164838932889616) (lf 141300532297742)))) (node (node (node (node (lf 1122313) (lf 107762944606234) (lf 1122313) (lf 1122313)) (node (lf 2105521) (lf 882796790993436698) (lf 2105521) (lf 2105521)) (lf 16846332147) (lf 7822257240352062128152)) (node (node (lf 1253401) (lf 1126029660020228204) (lf 1253401) (lf 1253401)) (node (lf 52232104534031) (lf 882796790993535014) (lf 52232104534031) (lf 52232104534031)) (lf 114852675792889672658419804) (lf 7822230222052832739358)) (node (node (lf 10920724719606218129416) (lf 74774173270024) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14564384921) (lf 1126007667170328644) (lf 14564384921) (lf 14564384921)) (lf 3293467) (lf 9371873829932193398836)) (node (node (lf 8120639543) (lf 1062940778772611086) (lf 8120639543) (lf 8120639543)) (lf 9445732885817342951584) (lf 3457393) (lf 9372063014101892137072))) (node (node (node (lf 42333143965709) (lf 1157562554194542628) (lf 42333143965709) (lf 42333143965709)) (node (lf 1630279) (lf 891820483057057818) (lf 1630279) (lf 1630279)) (lf 9298276040563618513108) (lf 8043492070646436053020)) (node (node (lf 6241361947) (lf 1107960283042791432) (lf 6241361947) (lf 6241361947)) (node (lf 5436416017) (lf 9076689888258703278118) (lf 5436416017) (lf 5436416017)) (lf 1153061709118423230) (lf 8043699237328807100446)) (node (node (lf 59926403915789) (lf 891803990382395404) (lf 59926403915789) (lf 59926403915789)) (node (lf 137453853442267) (lf 1099008059235991626) (lf 137453853442267) (lf 137453853442267)) (lf 3277107) (lf 8043699252721969889338)) (node (node (lf 33539064487963) (lf 1107993268392067086) (lf 33539064487963) (lf 33539064487963)) (lf 974919) (lf 3219847) (lf 1157559253780561928))) (node (node (node (lf 26939175854089) (lf 10805428274) (lf 26939175854089) (lf 26939175854089)) (node (lf 14027399367) (lf 1099008059235991578) (lf 14027399367) (lf 14027399367)) (lf 140204444672183) (lf 6863008536317934354460)) (node (node (lf 122058542678175) (lf 738665110645800968) (lf 122058542678175) (lf 122058542678175)) (node (lf 7852433477) (lf 107757106135090) (lf 7852433477) (lf 7852433477)) (lf 3318163) (lf 9297942734051098345516)) (node (node (lf 16174686383) (lf 1107994367903711244) (lf 16174686383) (lf 16174686383)) (lf 8523604059) (lf 3293509) (lf 9298086866831360507980)) (node (node (lf 12685107381) (lf 1126035154961088526) (lf 12685107381) (lf 12685107381)) (lf 68727060930605) (lf 7822104113566684741648) (lf 135250735710220))) (node (node (node (lf 47830836387863) (lf 1157554859894734918) (lf 47830836387863) (lf 47830836387863)) (node (lf 51132458639373) (lf 882795691884707876) (lf 51132458639373) (lf 51132458639373)) (lf 69827377979451) (lf 9298077833243826683932)) (node (node (lf 99517413531813) (lf 74771757154312) (lf 99517413531813) (lf 99517413531813)) (node (lf 122609976533143) (lf 137447141654578) (lf 122609976533143) (lf 122609976533143)) (lf 3408145) (lf 8855355985369596788782)) (node (node (lf 134153036562613) (lf 7382188046) (lf 134153036562613) (lf 134153036562613)) (lf 729121) (lf 3359063) (lf 9371909873022863589454)) (node (node (lf 516153) (lf 882787997719232534) (lf 516153) (lf 516153)) (lf 1135037413527748780) (lf 7822338300747308433424) (lf 17247879182)))) (node (node (node (node (lf 40134926082057) (lf 129753177489434) (lf 40134926082057) (lf 40134926082057)) (node (lf 46734412161093) (lf 91266847391770) (lf 46734412161093) (lf 46734412161093)) (lf 68727597867061) (lf 9372026936926361485336)) (node (node (lf 7969822190145161576584) (lf 141304022384750) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 122059751022790) (lf 1098969576328544294) (lf 122059751022790) (lf 122059751022790)) (lf 114852675792886373586534460) (lf 7379535385880762466334)) (node (node (lf 12416524455) (lf 9224479997138087886856) (lf 12416524455) (lf 12416524455)) (node (lf 1794139) (lf 1107994367903744070) (lf 1794139) (lf 1794139)) (lf 3490079) (lf 9371927873127721943092)) (node (node (lf 8120639529) (lf 1125991174495322126) (lf 8120639529) (lf 8120639529)) (lf 2007269) (lf 3178869) (lf 10805583884))) (node (node (node (lf 1207006484530069517) (lf 141298384846886) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 5839052807) (lf 1107993268392067098) (lf 5839052807) (lf 5839052807)) (lf 9298262528114529304756) (lf 9371657643955939688476)) (node (node (lf 120958896832669) (lf 7231799291609604079624) (lf 120958896832669) (lf 120958896832669)) (node (lf 16174948559) (lf 1098969576328740902) (lf 16174948559) (lf 16174948559)) (lf 1056893) (lf 8855419026968287068190)) (node (node (lf 15906218149) (lf 1125991174495322124) (lf 15906218149) (lf 15906218149)) (node (lf 6241869909) (lf 137447141654602) (lf 6241869909) (lf 6241869909)) (lf 3522875) (lf 9298086856935755857978)) (node (node (lf 67623924949019) (lf 108859033698318) (lf 67623924949019) (lf 67623924949019)) (lf 15369576617) (lf 3342715) (lf 88520752545804))) (node (node (node (lf 82209907429036952849055752) (lf 141300398112836) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 13490495625) (lf 1108019656671526938) (lf 13490495625) (lf 13490495625)) (lf 1144050661371822262) (lf 7527109337371195686940)) (node (node (lf 270361) (lf 9224110701968642834440) (lf 270361) (lf 270361)) (node (lf 120960776315076) (lf 108856617779250) (lf 120960776315076) (lf 120960776315076)) (lf 3449251) (lf 8043618180232095678508)) (node (node (lf 168228903354419) (lf 1099008059235991564) (lf 168228903354419) (lf 168228903354419)) (lf 6376054815) (lf 3162443) (lf 8855419052257054507084)) (node (node (lf 4228341807) (lf 891795194289274902) (lf 4228341807) (lf 4228341807)) (lf 1639378441399271468) (lf 7822122127965194256400) (lf 10804740110))) (node (node (node (lf 47830836371463) (lf 1157560357452955718) (lf 47830836371463) (lf 47830836371463)) (node (lf 100344827939109294114897932) (lf 891802893555384356) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1702428837122097210) (lf 8043744272225569259548)) (node (node (lf 1368103) (lf 882780298721918984) (lf 1368103) (lf 1368103)) (node (lf 1108007568621101206) (lf 9002902928456405270596) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3522833) (lf 8043708253324154880046)) (node (node (lf 1499191) (lf 90163309215758) (lf 1499191) (lf 1499191)) (lf 1827025) (lf 3440993) (lf 9150666037728258162766)) (node (node (lf 96718788214909369626001440) (lf 1125982378402594838) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 69826572574767) (lf 8043708236831480463376) (lf 882794047717539862))))))
set_option maxRecDepth 524288 in
private def p18430 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1474263879903aa037425d87c1010e0224363814f03ca07fc069814d00ae1b3c01587a68f6f131426584c90f2e066c2638799083e16a425d846a8ba3132426285d08a1f16b428747af8a8a07fa3c8c3a107911dae28785ad09f11d9e19a87908ec70864109838f01391cee1c98389050915fe20f8bb089f70dec28785ad0afd138627084fa8e5f132c26384c50d920f54363472d8992131c262841508ba117c21c82e902fe0594372c2c916ce057a0c8c4c9098a084c102818f0322105417c845c8c2b132c26384c50c2a1b943cc472990aa225410982050e511c46435826f1115112e26484c7098a1e6c225878c8dcb0f643794679874a2e6230ac4cb098a185232dc4cb09920f4230ac3d507b61bc22fec25f046113fe1138ba701e5073e262865b09961d9c263876d041a085c0e781410dca0f5c41882130bfa2152272c4e509fd17f60b981670e2110ee26484c7071e0e2416f843a80530e4c10c82170052018a0e7c4c5074613242658389043208340618679079613140e787110cb6131c3b684cb0ece0e4c10c821701ee049c37280630c2a17f2395c3a30996132408d83ca8e531cac42141cf899213143b5819b098e1db40e781650746132c3b383930432085c10982050e5210e420a83cb024e046c03181910bfa053c07081510572112442d8849076a06045af4729898a131c3b684c90ed6107c394472b832206140a747298746132c26483cb0236211c1da889a8e4f088c5d380f08b2f13842cb46dd883605f2365c73b08f21d8a32dc39d173118561eb80350fa5110626584c9079600ac1e4443b88820e6421d43098612093a296c0eb02f90c2610e82e6843f1394296414f829e087c1c7838905c10ad609380f8829f132c264814f0611087e0a78b87098e1314398872b09961cb40a78727056a0e4c1c4821f177117ae26584c906130e7c1e4421f87aa087c43042b181ee05f20a7c4c506121ca40a780170726086410b8063056217aa26fc38f07120b7a184c2b507260e2414684c5029e005c1c783890432084c10682290e56028430a806717650ac626284cb0e5a131c39883d5056a1f4c01b8ba10cb5053e1c78389029e2edc16f414f898a1324397872b098e1cc420e84cb0e5a053c1eb86dd056a085c10682b10f6e0e7c2208ba502810ac626284c70e62132c396814f07aa1ca415a83930712097c146414f856a1314264872f09961cb4263873109761ebc12f814f0562165426f85ab177e1b2c395841d061211aa365c4c509921cbc15a87af177e096c12f84cb0e5a053c158859509be14a443b8bbd0622185401586cb077604525dfc19f03421b2c0158614977b0ad43d7825f098a132c396814f0562165426f85ab09921cbc25d838f07122eee235841b05cd0ac615a84c509961cb425d83930712103c1588bb9851a1ca20a7c14f02a21b2c01485ea976f0ad426284cb0e5a131c39882290e520f5412f87ae856b0e7426284c90e5e132c263838f07120fbc15a8309061a1cac393822905bd2ed60a882b9081d2ec60e7849e856b13141c48219041a2ec415a8bb38186196a15ac3d3098a132439784cb0e5a131c39884bb071e0864109834f03aa127c5d785c303fa067c0d084dd0d9618542c980a1081e00ac15a872697631314264872f098e1cc41c7838908361074170872a975f07541a7846b093e16a42e2c5c50b852eb65d482269757132426583ca9753156426d80f4974f14942abc5790aad2e9607b83ca9747132426583c897430e2410c820d01852e7e1668571800215c42c784d2973b05bc07a4b9b865e0b2a5ccc4cb098e0fba324c1e901ad074e0e981cb038e19220e9c64503a619b25cbc2050702035a5c9c37b172615fa5cac37b0962173c2bd4b9389be16ac2344b91882e0e6a18cc31905c11f2e3e487cb04352e3e2a181fe8ba3105422f458389ca161a298c109031d14be26f85aa89c71714297427f89c6160c1bd413b86960f6c09d827f0a6215ae2c2856a8b9f17442e745098b6e14225c6c33115192e2e16580b1171315bc289c5a70a252e1e1d08232970b10641cd4b8381ee07640ba4b81873a0e6a5bfca8b07622a1a5bec3a70735027e073809e96f709945bcc5610add2d9628b85bd8af216f2259c4bd09652d7e261840d0b3307fc2cb85990a8d2d562b785b98b4e16e2383c3ad073515de2e885768ae70b2c26bc5730846135c2d145898b6a1622285c58f0a151bee26584c7098a1c1c38283d50df52d365af826689a3134400044d58002135c26a44f18b6e13c22b0c5a70ac1149e26384c516aa2d3424244db89b6149a5aacb5516c92dde2a7856c96a300045a880f48a0316d42804b75816602ba5b9c41f083a2dc60b08b6705952dbe2bc857296db163c2b84b5596aa2d3620c8b4c96d7094c1e44b55863e132426384c5090e06d45b5817f16a92dae5a684c9098a11741748b69859a058c5b3c5730af214e25b2c3b510b12d8e05980708a4316d429044e98b6a13a229bc58f0a6d2d861328b5f80021584381c5a709a11b5e26584c70e061b5a5aecb5704452d6e2bc856496b309bc1324b578abe153e2da854e8e07132c26383d907b61c0a36bc6d707aa1b525aac45f16992d4e079800116a314842da84cc969f04dc13a80b300812096412833111092d361dc83b511392d2e1ec83db0f1d2d261dd83b510f1) (ReplayFast.packedGroup 6 0xcd413344078996131420386fc881b12045aa82cc880f1ddc1ff8772880311ec23c802687e30d7c3be84770ef50d7e26384c50e7a1d0423a873e867b131c0e7873908ea1cda18cc6d507fa1b4a186c6df08ee1bba182c40708020092150c7610ebe0f5c3714261839e132c263875507fa1b841eb8756809b0314005804d00021c0c2794235884a10cc1cd4219898610320d6c43506a612920c7c4c7035a10bc238413b83aa1272061c3a10bf9013e1d38234804f131c2628ba10d16013c01384c7098a0e3c1c48213041a0b9c3c3806b02ee1c8a027c0c304be013a061c3a1174502fe26584c904a61e42031c19f022d013e01384c7098a08641c78389042608340508621063205dc3c380690e4500ee2c284fc8053054415c805a804f0e7c20d84c7098a13243cd84cb097608641c4820d004e17ac061868b009e18840d0831108d616ac2d684f90b2a00ec01483ca8077037400b8025098e131425d8217041a180c016815105722ed4093803b00bd013e013839f088100ee01a83d302821bca013c393071e17ac01d802704c100ee26384c509921e6c10c8213071e028431083110342106c25d846b0b62161428880df027601cc04d85eb07260e2410b820d017e08a43b680c300c61a2c3018065003600dc39186d10076013a05fc4c7098a0864109838f014218841c4820d0f0e019c05f868a827717ac1cf82a104a62eac09d843b071e0e04109820d040a05cc08d818f0ba20bfa09dc4c5098e0864109838f01421884264813a8543131c262821904260e3c0508621071e0e0417e84c9098a04ee09d841508b904ee26384c5042608140c9813b0e6109ee20a8255873e0e6a027c4cb098e013c0e7419b84aa08c209dc4c7098a112c09d878c832f105439682cf086d053e20a839a827701ec405412d87560e6a060c0c10d0e19bc054863e818304ec35880a50e95021e114828c804f009c1c98217043201841c4820d018213140968289039e18540a787d3010e178a0a7c82101661f4a096c4cb098e0e941f8409f8b32103a013c219172e0e4c10b820d070204bc152812d004e05041d2809e8277029c05186c4804f0e4c1c4813f03220a240e780270ba21ca2013c389041a08640608025098e13141ea80270e5e1a2c051874e813f132c26483cb013e090a096c381072604b415282430216027e129809e817b06fc5b4409f87260e24142809f01ee10ea04fc217041a19e40a04087806e00e43254025899613141c48219041a0094061868880a70954017404f87ea18543e9403b842e083407b83bf17320502013c81d04ea1f12012c02500e6132c262838f0432084c106809d0c3e019403387210f0a05cc0bb83ad08520e6a012c4c7098a132c3cc81d5069e13243cb84bb0426083401284dd0b86009c01d83d30afe127c36e8720807700ec1c98389051100ee01384cb098a085c10681cf009e0504378861500761f4a027c027004a13742e184c7098a132c3cc834f09921e5c25d8213041a0f4c33c857f02fa1c82013c02509ba170c26384c509961e640ea834f09921e5c25d8213041a009c1e9857f093e1c8420d8176804f0e4c1c48289010e009426e804f00a6137c0134087809e097c0294027839e170c26384c509961e640ea834f09921e5c25d8785083a127c0138085875e08d2013c4cb098a085c109820d040a019c30f80270c0200dc3e8826f0f95015e1d7823280a7013c093865a809f132c26280530f0a013c26284cb0432084c1c780a10c3e01943908393042e018c30087510cb6015c07b80350de1014e26584c5071e0864109806700a5015e26284cb0726085c10c80630c020e3c10987a7003a014e050861e809f1cac26284cb0726085c10c80630c02009426e85690a36131c3cc81d5069e03741c4838109be087411481cf006e0acc05e87c704f6149c3ed833d0ecd009626384c509961e640ea80dd09921e5c25d8393071e0e2410c82170a1a16a40298721004a187c18881a10136005c03380630f0a180400d801d0d9e1d4402780eb01ee1bc401a8bbb0296087411481cf056604ea027c4bb042608340424025871e0864109809d098a132426583930432085c027860100c6009401383d0809f131426484cb0f2e015c3c5804f033e027c367404f898a132c029872100ae1e2c2a180dd098e1314265879903aa12ec04381ff0afa027c027408582fa106c235404f8432084c1c780a1009e00c426284c909961e5c18284c70f320d3c06e84bb07260e0404286c706be0dec15982ad039e1e0c39d82550541021626584c507020864042814f03ba19243a6409f8432084c1c780a1098a13242658797060a15f42638799069e037425d802b0ea20adc1bd835f172e1b1a043c4cb098a084c106814d02961b3c37880f702e5015e26284cb0a86131c3cc81d501ba13243cb84bb010e0224363814f032e07940ff84c5099613241c782190426028402b809f0c0200941e8409f899613140a581470de204b4382405789961314013802b0c02053436740538a86147426384c509961e640ea80dd09921e5c25d83930432085c0cd80650c3e1edc1b78305061a1e2c3a88763010e0224363814f03ca07fc030860100ae132c262838f042607e40a680530d9e034c01586c7010e027a02bc4c5099613243cb87b7061a1d44182878b06de019430f819b0a86)) (q (ReplayFast.packedGroup 6 0x13241c9838907420a0c116839f07a210cc20e84850ece1d52242c3b10e21107626584c9098a0e3c1c4845d04820b743bf87550ede09bc20e886888670e4c1c483ef05060f541fc81ce845b1ddc219822d111e12441cf8888886711341d8888a845b13142638399090e06d4242831f0992117422f82e902fe2da4429402587420e4c1c483ef05061ddc2268433045a0092219c403004d08b61fe8432804b100c012422b850608ac1168b868eef0fbc226877707de220c1cc84cb0992131422e845f05d205fc3bc8899065e0b342b6854f07420e7c1e8886111261e36124878b85a208923bcc3ef0732131c2628485090e0c7c0da87788ebb14dc0af444d8742219426584c907a2092444283ef112209bc111855516da0e7c44d839307120a0c1cc844d05d2150a226c1cf0992131422e889d088a11343ae478784820f423c2c3ef112102f619980bc8f0700941ea80268ef32da442a440d895a10323bbc3b111291dd6353869b00f61832358c4750d611dce22180e08ee3106417f476787260e041524751911e09bc437474b8ea2227a38fc11901f10fbe3a783ee8e3b05bc07943ef8996131c1c98389073a0a141f7471b8992131c262871b0e3a1d2c38f4763874a0e6a3abcba904451c061fc87008ea30ed4395884a899f1714267408584d20b3c0424405865e0b321fdc40507f600923a7c0bf053d1d3612483c88e9711dc5b946f7913a0ee442246eb876621d218cc4cb098a0c62374c11902151b661fe86f686331ba418c86d88dd30c1426584c50dd20ffc37541f18b36103a06bc1f101ad00ae01581af01411d0624d85c5171d1cfe0bf810c8de7046c08641598746049c12d86f301f2090c0ac861e8e77002c2a3473187e213f4056472f83b2054c10d472d84de000c2a34723830a057a17dc2fb011d192616882218442154c2b08263051e1924123472182b2104a38ac52f08d51c1e24a834305f91c1615f82428e07001c25b46fd8ac209922c3c5870af1161617785848443088412482450c930ba432446f38746049c12d83cc8de30b24370c24905d2091236ec11b02151b5615d82a48da70f34368c1570c3d1b3e00284d08d8f09bc113454789a218fc2b085468d17058c344c53707e11a1e19f8226835306a42384679830e058a337c587044d196e11185478a8e098a2d5c3b90b55192e2a782228c930b242b7856d0ac2153c1318547044118fe2c382228c4300141f8461f857e104a30ac2670c032de416545fd8592000c2b845eb800625b22f1c2d50591095620b82548b872de4133458f830e163a2dec25f170d16ee2b882c889df13bc2ac45b784a2090a2dac253048516b608980f08b570edc2d4c3b11565169e174859e8b43146c0ff459f84a609122ccc31508e116561d0839a8b1f05a40af45878a9e00022c2c1870a91160e26a853902bd16060b5815e8aff0ebc07e457d89060e6a2bdc26f044515e6137856985a6089a2b2c2670abb0ba414782468ab70cc41218245051e0ba41338b790a651536121856f051e1584133454b96de14922a4c2d502d61b922a3c249051e090a2a0c2d30a811516001805109a213ac01f412d882e04b22a1c2d105910f76247840907b915061648b77044d14fe20b87068a7714642b3453386620b32298c59709b114a625f8bae827712fc09d44b1898215fa0d2c1a50a6111ae260846a88d3130423440e1897a12c202cc0e100b1119e2608466893312fc24c405f81c2017a02dc0e100b5103e261840e8137037c04d449b897e126a24fc4bf093d125e25f8496893b12fc24e440b8986102a293c54d0a7d147e2a685328a3b16142ae451b8b0a147a25bc541096d14662a0853a8a2f150428c45078a82141a277c54109dd14562bc85168a0b15e428244ed8af213b2288c5ad0ab5140e2c785a089fb163c28a44f38b1e140a275c5a709d5139e2db84e689bb16d42cf437b8b0e0dea26cc58106f5133e2be837a899b15ec1bd41ff8a9207fa25cc54703fd00062668000896f136400040db899e0002068c0db01a10176070805c81a7036c06941ad898e06b2014c0e1005112d62618bb4895306ac5c1406181d2018206ac0e301a9104e26584128143039c050409d81ce0272253c4c70951129626284b888e3132423840d781c6035a225c4c5096d110626284b4880f131c2534401898e12921bfc11503fe15141afc5ad0a510bf60ff837b0b06152a154c1ff0a9a152a151c2a906fe0a8a14fc4c7098a0e241c0829f05fa106419c848485fb1444200429f85fa1fbc203884f11021324263839307120e0414f8875066e0cbc26e835f0ef21dec0da8b7304f621f2203c2fd080321e41d8887e85fb13cc28884fd05fa063439585d107120e0419b8393054e0ecc106821302ea216444287f7113620cc197829302d21c5217ec38907020cdc1c98511054e132c26484c5071e084c10282fd08ba118c1cc83cb0a62110444f880f08020bb42034441871e0e0417e8393054e0ecc44287f70882112a288c3b3076e227227ecb4907662112269c4810b7a1592200c4dd05221fca1f8c4d300010d7e1af840107e113ce1d9889e87e3131c26283f089bf163c2dd44dd89be137443c44df85320a6c43a444b8526112a26ec293110912ee1c083368897131c26287750eee11d43b8444185da201221dc4ad090110ce1ea81ce884b) (ReplayFast.packedGroup 6 0x184607180e501ce1844051860a896713040d0831117250c361c5820b08e6101c07480e301ca0e5406086ef0dda17bc37a84b30296054418687210e8912ce07286670716082c23984070e920d3c0ea80e30d520d840f380e70c3203a42f784bd01b21bdc15485d509661be43a284450e8e0f0439982b7061e0bf237cc0d90552167407483fb0bdd1bde07186a906c2039c30c80e90bde12f406c819d03421b343a383c30e8a0ae41e382190e66166c187827e8deb038c07280c10716082c23984070dde1bb41ca821508260fe43a245a180ea06542d080d28ddf038c072847b08ee0422376c0e301ca11d405fc0bf0d5d1bae1c1839505491b8e40d87c304ea207a269c1bf066a109425684d28db3090c123824905d20efa16dc2d505a629ea16cc2d905b604c236bc4150ec51a4e20c848c8d23105c250848a8c4b0fc4279853700e2174605381608b5f000c14c8b4c8b47159c133457b844a15462aa8b6d09cf0b4c16544cb85962d5423f44c984a60e841e644c785a6086a262c4910ae512ee1ca838b0b2a0e6c1ce828c890f0e441c582e1045d121641483b11045119e0b38160889b11b421c443390320edc414441d83aa126a201c39f08da0f3a160c2c100c1068e0d581a302190ffe12d824287f7054415c821887e70684188809b0ed601721f7c1a108cd0f6619982ca877f0b245bb8224835b076c0d6439785da0b221c9c5070ab10e3e08c83a30dba03ec38f8389821a07ac0d1802087030ebc07d4377834e04321b4c36905320a6c56f436995d20a4c5704367827e0ea41f941598746049c07c813f02b105561d18b8480c30554030436385a2086a19ec489091a105c253433786ce035a18ec32f0c290a2e267849a841303f40d580f883b304640ec420186a204c20ecc0f903b203ea09ec2f9012104ce1d4813d0412080409980f902360512143c28b070e0a1a18cc36908950c161b484a483db0cbc0f642bd8242042a14fc29904cd07b613380d596f20b32045c1ed06d60a8c15280d5057a022c12242618596141c2ba422b81d2039c08c802c8437089c5bb82ca842f002400a88e683d307a41b180d4842706a42298b80840f11640d441cf86e20dd41bb847703c61d020cbc4e30271027618e809c82f70efc1cd417984aa129a068c2f9048d015628d827f00aa034208fc11f03120432010c0210e5d04c60108396825f008410d412b82f6081c0bc412989b603c2084c4470d8502fe052866c804b2dbc2d140238a960b2a010c29f0046008405f81090042008c14f80250996132410b821307960f2412d874b02510426084802300421d3c437872b0456008c0108025099613241e5872b02221c9c41b4109804a132c264874c8047042409581cf0996131c262839307120e0419c8489025e04c40118825054a065c18c826107b60f643c0412b853e0e4c1c483ef02550a861b081e717290a0e3b8839a8457042401087db026e20da05fc0bf0839083633a86b701461cda102c6250d26029c3484197860a1b5c26583050db10646032861a825702fc141410987de042444a83b1112104261f7802111321064012839a804311cc1c48381066e042419783ef02560084109820d03221cac41883b1112a21540cb82a1112506461f7812b0042064444a84ad0e51064609583ef071e065c42a412b853e02fc084822b00420e4c1c483ef053e02fc14184730702064419b812a83230644010839307120fbc14f80bf0506073c26584c7042e081423a876507fe051437c419180420e4c1c483ef053e02fc14181cf095a132c239810907021cac0c8882d04de0cdc19783f90ebd073e3c181ce8047132c26380230dc61bbc1ea86ec83230fec395802107260e241f7829f017e0a0c0848213041a0644095826f0e2221340cb8869054305d40b4871a8257132c0e782a1067a1d7c09583ff0de90fee197810883230e2423984ba804704d426584c716960a82010c39307120fbc14f80bf0506009426584c9079209241e5811108e604241c087850042008c13788330e4e0cbc09a83370541008e14f80bf10c90086084829f017e009426584c90792096c1e5811104920e4c1c483ef05061e14395819109961324263889b10ca1ecc422849104de001c2bd87650ed21544273802300420ee40d083110572054423482190b2e16ba0c8c72b053e06442e886f6871f04241f7832f071211cc1c08337053e02fc430839305060e3c44982dd05a208ac3ac4197804a13242638196845b060c0af4109845a221421983ef1106131c1c783890426083439580bf105e217c08483b11116106420a82dd10a6223c4448175092205a4168871882130e4c1c483ef017e0a0c01284cb09920f241e588850866220c26283b107f6222c22f845d0212090437d84030e0110ce219883e888f1d24051868488670ed4442441d87de1d4444c433d898e073c3b0847706790a8626584c7054108ae10b8213041a081420e82750f9609bc20e4025804a0efc115441d87de218413887d2845b1bac442422b87260e0414f82a50485009e19882ca804b1134116802707f208b4012829f0732132c26484c7098a1e04115878708b908ae26384cb045a00943c0829f0eee132c263822b0eca0e8426384c909961e54013871107a2111c120878884570fbc1c98389045508b6012829f0eee11341cc83ef0996))) (q (q (ReplayFast.packedGroup 6 0x38c01780e504160e2c25e84bf01821d04357408781c600bc07280630c120c2c183830f0d4a1a9c34f841f0182021c1e086fb01c61aac0a080e90bca0f1c346801b00be00ec2cd821907fa1bac351408781c603a42f280e50c560e541c58037010e1a820a0c0e301d21794067c2b9056e1aac1e0869e816f018c07180e5005e18ac1a280e90bca182406c827f06f6172c27280b70d560f0c1e0868d0d3e053439440b780c6038c072802f0c560d14304830d04160e2c20480b70836129c05f813b07aa0f5c3508205019e1a940a0817980ca1a520a0c20b072a0e2c10a8141051a0e8c07b82290799033e07180e500ce18aa05bc0e301ca18ac105838b083a1abc253842d00ce1a9205ac42d085e198c034864e805f02dc1c5820b005e0cf4203402f81d2039403180a50bba1c9c33482b902a2038c05b80c1097a02d41ac8609061a036405f84890686225c01786f903420c4417e827f092a16c4235402f81d203942ee802f0f76007400d865d078e190205bc0e500c602941ca8215016e104c33440b7816a018c05283830406129422180cf0df202dc031860901d2039405285dd05720d6406c84b2819f0e0c10184a501d2039405285dd0572054426183590c12038c06c820b0716039c22b841f0cae024c3328075032a2004183846d094e201c38380be816f0394105838b06860cfc3368663046a129a05ac0e501c6079c3a5406380c60e5410a80b508261d1205ac0e700c618641458747062206840bc80e50cce03a42f780e30d520364105838b019e111c25380b7016a00a205bc0e30d5203940f38493018100a601482b902a202dc17e402982a200a2067c151034207541508029819e03340ff803b00510a860ea834f0572054418881a105fa0dec06584e500510a2e0bc806301ce1864072866701d217bc07186a9061a0e4410880d904160e2c2ea835f033a06540cc86cd0e4a1c341e184570e8a030415c83610516129c23883c7088e110c399834f061e0a82145c0e70c32039433380e30d52036420d8431085e1d0c223834906160a2a0bcc06301c61aa418680e504160e2c25f87a502f2111a1afc06303ca17541ba80e70c32039433380e90bde038c354830d01b2082c1c5821503fe2e3c3d7852d0b8a0d7c39985d30d9a006c033874308d2129c22383c1069e04ec08b874501d60f5c0a086de8ba7018c0f285d506ea174a0f2c0e30d5203940f381e50182115c39245d581ca018c33380e30d52082c1c581cd03aa1c343a784468ba7039c30c80e50cce03a42f780d903fe14b41e387328a5b00ec3944469883610b4223834f09350dd607485ef029a054436683c30e89018e18680e901c60364072861108d2028c0e485e700c60dbc1ba837106160c1c18783110d761af435986c103ba107c060843508aa0aa40a681510d1e0f1435f445581c606741e3868e886b0e4410880e30baa1734070844308e2106c2168434883f0e0c10184550949077607180e503ba078c34e84570181018e0718469014603a42f381c90c22084406c80e50416107c347801b029a06742e980c10e4e1afc26182b90d0a077434e84570d8202cc02f806509f21a64297835f08d6018c20d852c8d0b06740a6801b03fe00ec38d45d38c22067407480e30146179c0a6801b039203641ca8215097a078c0ff80b30076017c15c8684883f038c23480a301d2179c308830d01b20394105838b0e22107c0fb81950342066434e86c10d320f0c35f82b908ae0304257844308b21af41ae80e10ba609fc37a874f885e129a257c0e301ca028c22b80c101d2179c15c81c9072203640c781a90dea1b0c244841b1142126c2e485cb0b2e09fc25783fa88af0e0c10184570949107e07180e5083e078c3a5c0c10e961d361c182030e5d1d2e105838b0e83124c253472f894a112c395c4190915107e23480a301d2038c2f38395042a107c0a88684883f11a4051871101d2038c2f381c90c2203640ff803b0e521acc20f83c70d8110d624d86c2883f11a405180e30e561a6430880e90bce036438881c903fe00ec39486b3078a1afc15485cd04160e2c20f84a7086a019c35d472b88d20194308441f88d20724051830d01c6039437a86c30276126c20f83d708361a6425482048e53007415b871b8166017a388c0e30986130435f83c30d811a1620986be8d0710bc216865500d219f2234c0e508d21a0c3424701888a0382341c38b0416101c2538417091a124e1c1820304f61292234c0e301ca18dc0f080e90bc218441ca81cb0e021a0c0d0831109261c4424784890622068425f838301b2080c15485b308d2110c252449381ca038c18683830406225c38d84410182038c072863706c212fc07485e101b21c9c340815105720aa417e85b3092611aa393c395042a104a38dc4bf01ca03a42f080d9072a110c23485b305521c460a581510c8e1c843404701891e184438084890e211c66218867c8e230c3407280e90bc200bc3dd801d003619c41e38642805f03a4073802f078e00b2017c0e901ce00ba380c3830406129424780e301ca18dc308830d01ce113c22b84550cb2024c03a848b10190c361c1820308e6112c18646fb81d2038c2f281510d551be607180e50d5a029433540bf81c6039405f460981c603940738609014a1832014c0b300511bde34180a30d811bd6051834f0d85) (ReplayFast.packedGroup 6 0xf4c07282b3057208341a483e7040a00d40cb4029807e00bc07480e301b2039407386a90c3217bc05c81cd028a07440ba84c1062203bc348830d0182079c01481d50e8902ee25c82fd09c202ec02d41d589820f4c294846b0e9216cc1f282a902961b7a0e8c145039a02e407485ef01ce186401f802f07a603640f281d10f46027c3a283c307821b34019801b0f69074601f81e5028a073405c80e90bde039c30c80e30d5200bc1e980d901ca1a4418680c1097a07443a2815100520aa41b8830b0b9a1d0c24f842d0e91074607180e5007e00bc348830d068a03020a2c0e70c3206840cc81750e1a051421880670e8505160738619034205d40ca8145005e0e4410941cd883603be073861901de019438640ef8422082c0bb40b9807e03a42f780e70c3200bc0fd81d1017207340ea86df0e1a1d241f2874503e2006c07786cd083612a20f8c0e90bde0ae401783d300be00ec0f840ef8dbe1c3407485ef01ce186400d801d00321b3439984d501ee1494077817b084e20d21bac49f0566133a04fc1510572027a1afc0e501d21784333803f005e052c0a8864707ca0d2219ec3e30dd902d615c8531096901a601f80690c1200bc348841b07a6038c072830d018202d407180e50c56079c1ac80e90bba182407380bf0dda0d0c24b85c10b92173c2cb80e1088612d433483c307820cf43204069805e1a4420d803f07a603a407180e501ce029c05485d90c0a0c34060847b06ae078c034863d039612642e085c90b9e165c0708443096a18e41e183c1067a188a034c0e301ce0394302842d085e01a21a7c0e301ca00fc0178691061a030430886830ddd0d2607180e50d02028c35f432b81c6039401f838304061104060861101d2039c1e183c100660d24195801b003e17d21a4c0e301ca190c051868e868b11b407485ef01ce18641e183c10d9a0cf6019801b06571eec3dc84ad0f6105d601f81750e8d042601f80e301ca0422182c1e301c10b761c8821104160e2c033806502ee0b84385421596c61404000417581c6039437b4145807e038c07287250d36029432b403f807e1f0a06ac419170101560b484d7059100fe017803f0d220e541c58055050a0e9c06a841910520514119839107160b820a2c395071605d41424055805e00fc3488145073210644148055090e05d612983b7103101561088391005e00fc34880e301ca206c0a2841908e2209c23987a101d203641c580e7102e0b7413882d70e6a1d642fb86730d6a186c3ad81c906b20c841888054828b2e0401740d5805e122c246808787d215f2031c48b0912106418240458a4e173201fc4850706080c411844b007e1bac3e1882b1036011414c87de808b00bc07480e50bfe1df439e867b08ee00d401b877b0dce0fb43a9403f8fbe20ac1c182030896208c022802f0f860844074820b071608540a286d7102a1004413803f00a21eb4115881102ea05a440d8383072a0a64152871708f61c22022c82b10361f7c41186eb05320cbc07480e30d7217fc02286fe807f00fc23c84750be500fe2f8847b0c0500be01f80d501ca00bc371820b07161f0c04380350cea197c031847308f2101c33b4087805e035407486e30bda17e403180e904160e2c2398479080e17ea031c02f103e1f0c09b8811010e082c1c5833c807f021c017881f10361b8c03187c3065620ac245848f07be162c2768b5b04c600fc02387de865700bc06a86e30706082c1c5820308e6101c1a2844b06561d8423d876c868b11cc1c182030e72112c195433d9056122c29f84a686571b2c23a84770e6d0c361c1820308950a861cf846d07910a361cf846d07950a2e01687ac81ab0e541c58288816f0354132405583c2015429e81c0810f00bc40d8823010e208c1ca82150826207c1c1820b0716080c20c8415080e20ac225882709220cbc3c783f90f25021e1d8882880c70e2c1058063094e124c0434063810e02dc1c1820300c5021e04380b7805e038c1c18203105602dc10cc44b035306a423c84770d8906a635886a8816f038c017882b0716082c203838304061b0c357847b08961b22043c20b07160cf2031c72b094900be05b80e500c600bc05480e901c6029c2ec87270c720ae40a884c301ce181418683910422082c1c58087094e18f41a181cb043203040f181a9060e0c3c18886350c5a18ec23883bd08a20e6a0d4c0e301ce0394302839101b2133417e85cf032a068407086290c76110c0d442198716082c253874c839f039407180e70c0a0c1c1888635083e18ea043c0b701ca018c01780a901d2038c05385d90e4e18e415c81510986039c302830d01b2106c043863d0686072c24d85cb04fe0c2c18383110c6618d431d8431083e189c0608199039d021e1c5820b080e02dc0728063005e02a407180a70e4e18e419e80e501c60e2c1058407082e03a42ec82b901ce18141c180d904061294221839b046a10ac319863b067e12ca034c63300d2189a017c0e901c60e5410a802f0bca021c15c84130d55021e1ca82150826018c30480870df20c4406c80e301ca00bc315834504320a2c060835704fe166c07485e50d560fe41fd428b80c6182404386f901c60394017862b068a0e0c06c8203016e129422184b28283139438d40b78656018a043c21901c600bc03180e50282021c05b835506ae1a9c20f80c08433)) (q (ReplayFast.packedGroup 6 0xc3c1c183950076147402e824d046e0a6c1538630819b038c07380e5007e00a4054860501d2176400d814d033a00bc1e980d909860ae425a85910b3616742e7803b043e017402f8117022a00341f884d109e613ac06681cf018211ec18240cd84fe0d0419f8b6301da010202dc03f005202e401783d300b60f1c06680e901c6036407286090bba18ac334865d06b2130c0a882b9096a0c3c00e859b0076147413f805d049e0d0419f80430cdd0336014803f005e0f4c07480e301b2039407380a90bb2181431c862d0986054415c84b5061e00742cd85970076147402e824d049e003c25b8559017613641a08686817700a401f80e301ca0d5c1aa80c1083e18d205cc0e301ca1be4054863a80eb00a41c8821100d211c202dc0e500b60f0c335405b805200fc07180e501520f0c31d4029807e03a407280290cce178405c814d02a2190c1a480ef005202e401f80e50cce03a42f08151069202ec0a68643028e19340fe80e30c6e039c30582030622016c04d807300ea069432c405b805202e41af810901ca03a42f0814b0c8e00bc01f866702a20d241f38675069607ec1e9850d0b8a016c24e40c9818a033427d809a8177039407485e1029a190c073860b003a0f1433840b981c603940148141027603940148667007e038c31b81e101ce182c06c820b071602e423981b90802106c18680c1097a0d3c0ba831103421c543d740b981ca00a433380e70c1603a42f080b90036006432184d50a4a02ec0e381c50c8e03c432a80f70fc102ee07380e50052182c09d80e90bc202e400d8643003a19c41e381750342130433380e30c6e078406c81ff0f5e146c29780bb0192120c0bd40c981ca00a433380e30c6e0784073860b007e084406c820301821a4c1b080d30b4201cc06440bb81ce0394014860b0c8619c41e3817503420c44105838b0802106c23540b9827602e407280290cce038c31b81e101d2178401783910422036402e803b017603840ba8471028a063c34886550f4a07140ff40e181ca03a401485e10172038c31b80e70c16084410183f300e601d4064c1930cb102ee07280e90052178405c805d09ea173c01d866701c618dc0f080e70c1600fc22180bb02ea0fcc03a80770192196433f80e108b6030205dc13b01ca00a433380e30c6e078401780d9028a06540ff81c7038a191c32a83eb0176113c1cd419581ca00a4333803f005e038c26184bd0f4a0d24060848307c20e6a0a2c0e701ca00a430581950332196432a8457017504ee05c80e50052199c01f80e30c6e078407485e1021204ec1b6834b068e083433e805b0e9a030424481450392017427a81970b9e1dca0e4c0e701ca182c07485e1003a0064338863f037b08a4436419780b6039401486670212072c25f80e30c6e0784073860b005e0f4c1c8821101b213dc01d85c503fe12640d0841b08e205d20a2c0e301ca00a40a0c63701d217841c18395008e0a9433d413b821204ec02dc4730706080c07180e5007e0424014805b0ccd04ee07280290cce072c25f80b901c618dc0f080e70c1600fc01783d30722084406c849d0b82172c2e685cf055206540d081990cb205d432a845701820d84070827f08860c2c38c847081730394014866701c618dc0f080e70c1603a42f0803f005e0f4c06c837906e60acc15c820d06920f9c1f1810903a602e424e85cd055206740d0864301df0f0c0ba40b9807e0e0c07180e5040611cc02dc47700b3112c0604029807e00bc1e980e901c600a430880a30bce05140cb80b903ee06f40ef81dd02ea0c4402d81090dea04ec2e385c90b9a143c27080ef0282026c05982ad009a0162077c03f0052028c07180e90bce18440a28197017200bc1e981bd00b61bd4084813b0b9614b435985c90b2e006c34783c5096a0d2202dc03f005218440518145032e02e40ee81750622038c07281e3018203a42f381c9005e0f4c1c180d9072a07341a482b903a208141f686b7006e0d340ea859b007615ac13f805b04fa0a5c07741d581d2038c2f382b9081d074615c80350272138c2c9840e839b0e0c10183e108962e14252419781d2038c01f80290146179c01784c3097e0d2436183e30d6e00dc3cf414581d2038c01f80290146179c017838301ca080c0a58151040a0d241f2872f01d2038c01f80290146179c0a88349005e03940a5820507ce1adc01b83e5021212240d487d88173038c01f80290146072430880d901ca082c1c580b906de0dc4183830b06220c3c35e86bb02ea1acc20f845501820aa421a84730dde10b420040b981c600fc01480a30c2200bc1e980e5017206540d081990d3a05d434c8457018202ec08486f509121bbc09d85cb0b82173c0a2835d0d7a116419584af0691051607480e3007e00a405185e701b209fc15c80e10692110c19540bb8722082c1c5818f085e1a4c20040b981d2038c01f80290146179c0e48611005e0f4c06c80e509722e3c0ff85970a5a02e434280bb028a0bf437a834d041a0f8c04f8348828b00fc01480a301c61a3c359802f07a6051420583c506910516071803f0052028c1c18395053a03be15286b88177036401481c9171e02e415485cd0972138407480e3007e028c2f3802f07a60e0c07282030176016c1b68035006e081410683ed021212742398218817303a4071803f0052028c2f381c9005e) (ReplayFast.packedGroup 6 0x57a03ac169045901a6172838505c5019e174817f08ca1182031c33b0031017e0b4805c804b0094210405d837e0ccc5b8405b8ae20b2a02cc0df0965011e115838e807f0c54103403b83660272015c31b005500e61d78230805f059c0794029831a043a00cc38301c60394101803f00b2030439780e301ca00fc02c80c10052006405480a7005e011c01d832d01d217641868483010e0e6c31783eb040a00e43e7404788e60c3201dc0e301ca00fc02c80c1007600a400c80a701ce02a4302831101d21764260802f07a60e0c06c820300b607d403380470c7a12742e5827f055a18c4031844a808f00bc01d84c1007e00a400c80a70152038c07380e50c0a0c4402d81f500b20304033805f0a3e07e407485d907a6036402384d90b2e01743178069040a0f9425a863880d300e409c405d87a6038c07283e300ba18e2033c0e301ca082c1c5834306820cfc31e862f0c66021c11a840080bb039407480e3096a176202dc0e301ca00fc02c80c1007600a400c80a701ce02a43028311098200bc1c1820300b6017410281c700be0d0c1a0863d0c5e021c225405f8b9a0f4c07180d901ca0dec24e80470c79017607280e901c6176406c805d06f60acc15c862f07ce18e202ec0e301ca017a02dc03b007e00a400c80a701c6039c07280a90c0a068407485d9098200bc06c805d040a016c02fc343068218f41f6862e80b700fc07280e30052006405480d90076130405380e90bb2039c30281a100ba081402c80c1005e0e0c101805b0c7a0fac2be844a80bb071c0a582a880b700ec01f80290032029c07180e701ca02a430281a1062203a42ec84c1005e0f4c06c81cb093a0aa42e58151029609fc31c820505660f9c3174059807600fc0148019014e038c07380e5015218140d0831101d21764260802f07a6036423d835703c6016431e8343039612742e585cd04fe0aa415982b9029618bc31c83e70409016600c81e3005200ec01f80a701c6039c07280a90c0a068407485d9098200bc1e980d900b20d0431783e307da18e410281c7013d0166017803f0052006405380a9008e078c1ab847b0076038c07380e50c0a0c4426080d9099a173c380404781ca03a407185d905660ae431783e30c710066014803f00320294071802f008e0e9430480650d2a019c1cd84290d49006601780470d2200fc014860901d203942ee8059003a006432e805b06820cfc193865f0c7e06f4331405b805200fc07180e50c5603a42ee8609005e011c348830d0182079c1ac841b0076068418884c101b2016c02e85b10b6609fc15482b30572197c33483e707c6074a02ec311088a0fba02dc0e501d2177401f80290c12016400e865d003619040a883c50cd1016607180e5007e00bc0238691061a0304014862b06b203a42ee841b007618240d0831109820f4c06c805900be19a402d81fb029619141f383e50cbe0dd405f405b81ca036430480e90bba038c315835900be19a40f3805d0566016c19e865e80bf054415c805c80b300fc01780470d2200a419283271119011e014803f064603a40728029007e011c05285dd00b219a41ac803b0c120c44260802f07a6036405a405981ca00a401f8047014a0d6401d860906221304017838301c60364101807500d2190405c837b04fe13942e5809b0c8a017c32f83e30176016405f409b80ea03941e9821104160f9405f84b10562193a02fc0e901ca17740a5803900be007404d40bb80ea0f4c07283e707c6074c24e80be817300a401f8047014a0394034864101d2177415b809b878a1972034c02f007e00a4052807501d203942ee8359007618240d0831109820e0c07180d9040601a4159865f07c602fc04d805988e611d402c409b814a039407485dd01b218241ac807500d20acc32f83e3017e0f9c0e9801b029a0f4c02d849d018e171c287809a80eb03941a18341017e0f8c32f40698036053402ec0c906f6139402e405b81d203942ee83d301b20dcc159865f07ce0f8c0e980bf0552173424e4047807e00a407180e50c560b74304403b805200fc01783d301d2038c0738047014a029c2f2860d0d5a00ec1e383c30d3e1aac37d84b50a5a166a01dc029007e011c05280e3014e1ab4073860d0d1a00ec03386a5086205e201dc03f0052011c05380e701c6029430680e90bca006c0a686ad005e0f4c1c8821101ca11c4067803b00be00d401b82050d420fb425d80bf089e114c228841903521dd4049880c8077038c07485e50722033c073860d003605341c584f9007614442cd8067081e1a9435583c10d3e0c3c1844047805200fc01783d301d2039405c806900ea016c05d86090bba011c06582b9056e19a41e0865c819703a407285dd0c82006c0a680cd00b9011e07480e50bba190400d814d033a038c315821107a6036410580c5008e032c33080e10cd2130c25a809f0b3a087c08b80eb02da05f432740e1870603a41ca80e7078200cc15387ab01a70be412240cd81d203942ee864100360534071862b06b20e4406c838b01ce13e401d84e50a22166c2078669078200cc32e879d061e093c1bd821d067e0b9c33140bb842200a40348075088600fc07480e301ca082c07380a90bb2181405d8623033a053400d80cd0c720f04019862d0f621ed4069852b022e03ac0b7817d0c4d034e07280e901c6176415b80e70c0a)))) (q (q (q (ReplayFast.packedGroup 6 0xed40b583e915122afc08d845288ab2a14023891488a71cfc05e4451837e01f2226c41508990fde25083f6889f0ecc57441c18382139a225cb1f07622c6a1acc48f026a0fda054c50b0152020a1a6c013081d0bae59783b116510abe1978358844b0ed45914147876e0ecc57a405985a605ac2a481470b020bac29c85350a0a155c26e807100de0894210834d055e0162070c2d101c1111e1d98abc888b1054236843686c30b3c20a853709be05841b0847e888327e418289c2887f16ac55b843d876a0ee45954435949a0f04522442f96360ed4557442d86662c82215ca4b03422c7a158c2b114190e4e168839287cf10541f343d787ae2a7220fc3b9083d10a60b38323010f136c28c8087005d109e0df834e883f0ed4549417585de0b440ba858e883b0ec456644138762274a207c2ef030e0fc45cf850b0a6e020c0548678881b105c5c0434585a20d1415c440b97122dd2204c0030649101e269855d08190f5620a83d48803060c1fec16702be146419143fb818a02c21fcc2710a8d0fce198860102290d3e008834e8613001436783f1173e144c29b830887df0b4415c422184e208821f6c32f07d712dc5cf85670ac9064e168819285e315dc178405f85a2017a1f4c16705a601721f3c46d03dd0f961da8a5c84070b4c197857a8387000c478406384060e2c10581c300c503f609f80fc87c70cbc2d743e186622b0a1efc16b00b90e4e1c9832f051e18521edcae907622bb21b7c36f076a0ee459e436f86de2af21bdc3b9157d0dd62ac856706e90dce1b9837b14b50f5e1d88aa087ab11b41c7843906a60b7a03fc07f01610f0e00580c507860fc21e6c16501e10f1e19981bf060b002c062830507e10a7614e845c82b711b415083cf02b6187a1e1c50b010504661158118828f0b4c0a343c18af20cbc2a84397882a0e3a1c9c2d30db10e3e236843c87130c8c28c8580870b1924507414782d6051a0ecc3b5150d068e19a826482a7095c209411983b21ba408c871f021a03ec0a981eb034604ba1bdc3b9143d0de61dc8a9886eb09bc32d4373876a0ec4511407d816201f40b143718dba046c07d838901f100860d1802086df0ec456041ef88c211740f7824686db0a64131402b800612da014c02b005203441b580d686c3123c0b2843e854f0e8c153435f82d62a021aec33106b309bc09d409391f60ec447c402b831a0be4069810d0056024a1abc00d096d0d560c1858283af075c0bb434f83061a2a1a5c0370ca501e628c8078869305bc16b8198867f026419f8620833309c40cc4347873a28721a2c4db0a32045a1a0c09900dd08b61da822c867f13cc0374213826e2d3c10980f4867b1494017433b84de1cea15bc2b703c504ee09d822680f305ac03c432b86620caa196c331096e0cae2ba85670aca14ca193c3310b86139a03cc06f00f2057a192c4b705710c8e16982b8807f02741cf803e86370ed452741ff826e07fa18cc005115107fe13c80b303fe089a188c3b512a50b8e13782e2861f00fc04e430d95320ed4574430b876a2b82184c0b10102058a182c4fd01610bf62ad800504b623b2172c25b0ab50b8e08a855b0abe092432541478a82089c2ac85070a32051a16ec0c517150ae62ba855903250ade169819485670ed450642b187622842156c00b096d0aa61cf8b1c854f0e7c540429d88c207be0f78318852f09e413e427f84b20bcc122427d826e1512127c33116b1093616a82ca847f0b5c337421f84de087a11ec2930477077c2d14235873e2afa116c39f167507961d081e4809b0a4c02642078746081a06fc3a3073e283a06ec0dd01be01b20e0cb6f0211011602281c084530e741cf8b36843f0cc45bd821985a2009a0ccc19916c5084e2768524841b0ecc59d41518c7e12dc0a84207873e2a22102c5590ace09bc131823b044507d616b81f483ff13bc02041fd873a0e7c52b41fb82de08520fcc2790cdd07de280853483eb05ac5b140cf85a6033a0f9c4d503c507c61d98a3a83cf003c26a41e5873e0e7458741e382ce04220f0c39f10cd077e00784b683bb15d427341d58242074a076c2d101d9074e0c6810c83a30ecc4d941cf85a6059c27f41cd94fe0ed453241c98a3216fa0e3c6250aea0b2a0e2c54b0e3906f6125878a8373004c17680be8367092c16880ee8353092c16980ef81de08920d2c2d103430cc402d419d86622d320ccc393044d065e0098571072d04ee37e8552807f0ffc090810b021a00fc09d41958aae2dbc0c9c6f1044905ee0bd899c831f0ba404e417d85a2272a0bdc3b1133105e619784c482eb2d9c164416d8d1205820a8c5670476098a0a6c1f308bd052e090810c828f057c03d806e8277090409d82410c3e0f420a2c0f30eba148a0a0c3b3134d04ee0ab83d0827312ac22f40e182d20382078c4db0a3203c2070c6c704de156407084fe822f05a407840e18a32038208ac33104c9042629280f78a7203c607080f281df15545b6839681db05a416480550ada14842a780f507b6089a070c1110e7e057a06cc26f0b0e08fc2a040cf8aea1564164823d04490336066899a8197032c4cc40cd876a2742065c3b31325031e063897c8193149407940c7876a261a060c3b1133902fe25b85750a6502ee198826681730ee44e140b585ae1fe204fc1690e45027612d824481370cc45b040878206) (ReplayFast.packedGroup 6 0x15e40c80b30f99014e0b38b62803b044c5a9401b970a018a00cc01b046e007407180e7011a06341c1838b067200640da80e701c6023c174808d02fe006c1dd82c716d100761c8838301c6039c17d401b8036106c00e806300a607845c8405381c6039c046808f05d205fc16982c90aea14640b18035836a00641c1838b0671007609680628037082c108817707160e44170838301d2039c00e882702d60b542f48613006a204419c8019036a058429a852101e6044400d828a806b03a42f480e50ca60e541c587c3006a00dc36d870f027e0a2200ec01d02d621ec052816b02ce20d41c5839105c2014c02b8331110d015e072838307160ce433e405387160e4417082d310ce094c02b401d841608440bb838b07220b8407480e501ce028c16982d510ce21ec02987b5014a181c2ed801d04a61942052c0b30fa9028e07180e50ca61a5c05280a316e1018e1c180628597094c06942c7907a0cc440942c18532218a15ac2ed173d0aa618f81b5003104ee138813a854f14041a04033858200ca148c99513320a444c9426187460ad212bc233085a290a119c331065e293207cc3a901f108661d780f8841b003426a40fb874603ea103c2d504c22d8a100c2d507bd07a62e882ca837706ec1988333161506ee520832f147106e60dc8a13065e28220dcc3331719022e045836b01ae043a0dbcabb154e09e449c41a983520ccc1978a1a83530f8451241a585a60b54555419f84e209920cbc3650549061e1198231062608020bec2570e0a0f220bac39f055105261cf844c82730eec21e40f5873e111205fc167028902a61dc895680f30b1c390403b80f200ec0dc834d00fb0ecc59e4079807601f403c81a9073e06e40548b85123502a61e388b080f300ec03c803b0372083203ec03b00fa0bb40a5817f078609ec0dc817d032d01f601d807d0372111a03ec18300260bb41f88b9f01520d3a03cc2d1032d01ce03e839f01e901661d18370807701e41778187017a0f0c01d839f1722104a01dc0730076016405f807905de061c1e180f50272001420741398a9222d207ac30f073a01f61ff809d04b604841b283cf062a0bfa03cc03b00b202fc07a839f172201e403e83c7168a247c19885af168d01f64e6807d13ad01e604e814b05d205fc03c40f5807602fc07a82dd139a06944ea40f580b200ec005800513aa22dc1a28047131502fe02c80f505de061c1e180bf05de061c05e839f1722271205fc2ef030e0f0c09c8005017e26ea09cc9c102ea22bc023898281eb00ec03980f5165e0e7c58f833117222ccc0df844081eb00ec07a82d1085503d600589c280b3016401d839f172203d41778187017a0ee420e40f5873e2e4407a8ad3066606fc182899c81eb0e7c5c88011069e06fc03f8b4480f302f41e189d680b301e402c803b0b0a0b4419280110016267203cc05905a200ec03c85a90022103a03ccab7002210aa02cc03b00b201e417780f5017e0dea07ac01101ea2afa03ccacf16820044196405980762cbc1dc8ab4807700ec1cf8b8500b100ee03c8059007604e40a480050659052620c8b81061e052410f834502aa23620a4c2e3123904e602c803b01aa04e4137821f0136002c4e04139964a0b4409c81a080f3016403c8081873e2e1203cc03b010205241688219034215b42ba850100f1052619680f580220bf2040c0590076020407a82d1043206842b680110a9e089c138893681eb0a9c5c2408186620204168821902d206842b68b71046a001429084dd037606dc41c883b01e603d4210819f02920dfa040cab5002201fe16981a080b3016401d807d0ab60cac12d84b7055a001445c407d866206fc19585170a3201ee03e84b680b300ec0f48059066201ec153807f05a602040d0800508a901ee19882d1043206842b78575000a144c28c845108a90166198807b00b20b4410c81a10ade15d400885130a32114455c41e980760cc40f4820704f601fa103c2d100be068400589c480ff2cc40df830912220484086817f017a058c29c851500fe13520f4c20700b201ee1cf8415066207a4167838f02ca08d455c81bf00f508d6008835483d302040f4420785a2017c0f4c1a100222ae202ccb31084e2ad201dc03b083207a411a805917022e141d1839f061e081c46b82d10812261202cc235170a0e8c1038a670306110c02c40fb824e03ea11ac235068a2e141cf89cb05bb0ab419142a987fe096c0ad4235970a08d416882b90a320ab403a8994846b100411a41ef82ce057a0f4c03b083207a41d182a914fa26ec00582ad07e215d42d2853700cd07a65c2803a80cf0b440b484210592019c0af41c9876a2c6a09cc00b137902062368415037e0ccc1ec805d0ade15d40b285b90a3211340b1848f02fe04e423e403b810200ec1ce839f07462c845a18a8d167203b41748399048a0ef40f7408180760e741cf82d3037e0ccc04084cb139612444e3403b80762cfc01d8333037e072416782d100f62cea0e4c9c9010306fc19982dc80770b4c01d407b882a0e3c2228165091e05840e4847e807700ec03d82e91642027448d8409139d01ee01d82c90aea0ab44e7403b80e6087419981bf07b20174265856f0aea059424785b90a3212040b184ab02fe113403483e905d201ec04084630076187430b81e90c1d0fa602e8165066606fc265848f089a)) (q (ReplayFast.packedGroup 6 0x28bc168826f01da05a417484ff013a044c463410b820a041c0a2410396a6040c2c140ef87760ed452340b5876a28ea048c3b7140d023606f8b90809f09c43374047811a0cdc048401184f202d408d8279016a004405a8279147206ec0278a5101de290c023811b118a074c0d989e081df28e40278a51016a09e4379817f071228aa027ca39037602d402780ef1485013e13c81bb009e02d2077c279075a0464462824b02360b4c0e980ef13c1013e08d86f3023e054c0c5804e816b282408681bb016a29440f08279006223142cf802905d227840b785e305aa0a9c2b640b5821a09e40dd81e100af11b420a83a10b3e02d40be811f05ea04740258057029102d62da859f06ca094c1d5810b09920f3c36882bf016a015c140822e821b282451c81bb021a294408b81e0821b078451c8157021a09e420a846d023e28ac0a9811d0096052416781950679012e0b1804b029a043a0abc10d03c209e4088815382160a34236839f02ae04a2086c279021a044436b8a510512290c090815311890a260648a2a822f09e40ad85250a72045c515410d83c209e4086817f07fa28aa064c2d102d20654064412382d20a0a027c04f0246012c208828c850f05941678170850b09fc0d64173829205cc0b841e183c2290a0ddc1bb14a50a0e0898183028909e618d8a1a83770ec452740df8836037a031c1bb00c6095a12ec269059e09945bc8b9a8413167c2da82e9051e07b201cc13f007102560df81608037006c04a4061830601820ebc57f0412075a128c387071a0b84128822f057616da028c2f500a1090609f857e847f2774005897284730ee44db422994de282401d89e883fb07f41dc83b512c507f60fe893c815308a41dd80a8845324f41db893683fb0ec449d402585a200942a140c580160b4417785ba81070314176808283cb08e411481e504e2086c0fe4239873a0e7c4af421b85a60cc410d423186622dd20e3c003096e071a115c32f05aa13120d7c1af06ed088e00180f68423000c0f940f78002135429080f6807f0e7401f41c5838a0932105c275013507de1d889b683d307a4038412584de1b1c11182cf049203d2091c04f024a048c02541db850e0a241a885bc808b11e4022849c835b0e7c1ea4039807215fa073c39f01cd05c61cf8396829311b420a839f086e076c1cb404f82e2128c0a440398432013c01c81ad078a0fd207cc0f9007107ae1d98a2e83c30ecc52741dd8766287a0dec1370b5906d613a832f16c1069e0b581a680a30bcc02841b183222b8c0b78a6c834f059c548418d86b606320cdca1f076628620c8c16706bd063618182390556062617884cc81eb03d41ee82a0830f0cc42d7416383160624025415b8aae2dbc0c941358666102c1ec4023826a0d640118b9c81f303e41e2836682a706f45d3871c8043094c010413585aa05bc2b9413184de2d74132407b837e0cd413385630ace13f429b807a80430e841228021048504be25b83ee806304840184129879e054c1e540fd8742018e04e85bd03360ffc189835106ca018c02840e988da0e7c20a829d0482056a073c46d082a0e5c1a9843880c3057c0fb83408063042c12f80c300620b1403040e5853209c413140d781ae0252071c279026e1d5a05dc3a116d613240d885990b3d02de1d0822e816b11bc0284011821604341c0821903d60042055c3b515b502660b38aea811f096c069407795b209c4573406594a20cbc530406385760974118402186ca08c415d80628023004401040638022061a02cc01100b1015e00882d880a30044098404b802204ba020c32f016d006e04781a7014100661d5814e8023004400d8433003601041db87d700321fea020c0111032015c02087ea8023018c05d8010803700441d0801a806f026431084f300d900d619784c680230e2c1ca8285002100660598040802300443f387c90032038c0728817018a019400c80110fce205c062800b10ba1f2406d84f1008200dc01a40418032002c1f884fd008100d6160804a80270bb40098b9e805b12dc0ee401180221f0c008802d04e2206a016c01900221f7c00584b70aea0e44071838b01ce0b7c16982c90c3601dc35a401180c6004401684d10a2601441388035015608fc29f87f8815709c4074405180321fc40598041818a02ac1548050806b000427484b70ab203a43f087f1169e089c05987f5016a010409a803481d3006407180e5018a0196059862e806b0e941fb402d806a00643e787bd06620c12008c0190016001400880630fc61ea43f8822b0fc200b43fa840d0ff20d243de402d8032002c00287a901ce03a4016811100221f8c11587e100261fac3f887bd026e04a41ba405180160314398401980ca0064028839f100d019600c8051100e200c0a783b11011014620d820b00a208440bb4051803201443ff818d0f7e09e44008065075203f2032c0190ffa00643df818d02c6014420d839101ca0e2c173816f069601920c6c16300a2106c1c8839507160b9c14280e501ce1c3c0c8867282c7006402882d70ffd014600c841b07220e2c16a82e1031a01940b1801900a21efa032c0e901ca039c2f485df00ca175a0c6c0190fb9058e2de87aa81f304fc07c40bb80320e441c183a10506167a00cc01910a2038c0738815011e1f9417485330ade158442b80a5853202ea051c2d30cdd) (ReplayFast.packedGroup 6 0x299a01fc2e5007e2a9c01d89eb013a0be41b7406b815e01ac04a4033813a096c1ff80730296048415e8089006506ee14c84d2805f044c017419f82ce299a0a7c167029d019e16b8066833b09c45ae819e8323059c0df816c82c706fc2334153960a0ec45844151876227320a6c14d120d053e0b58a6a829b0ec44814049809210920a4c3af03ad051616181da808b0d0c022401d81d6007209bc8eb076223ba092c1f71365047e55683b1155104760058318823717ac45f4111822222ac00588bc8223000c002896a821b0a541808188820b0eec1854079880601e4146410181fe0eec21740f782ce0b4c0cc40f58492162407a40bf816a270a048c091020e041405f40f3876a0eec57e401d803a008a074cb57044d03861dc83b515e9037e56d837515e102e6006819c813f0ed4582404b87722c2200ec3bb003900b6198823c803b0074016804b017203f4129809f000e156c458409f87e22db406f809f1251037e1f88b6d01be082c1da89c881bf027c4e340b99376249c07489bc80970074016804b001a0fc45b684d50a4a0ed405c809f12b502e607e809f166a06f448b404b803a00341da89531636082c591401d805a007402580b904a6156a05cc06d01bd012e00e802d016a02e200ec02d001a0fc45b6801d0096027e2d385328097083429c804a80db10645be404b874e09545c283b515d22cf404f8b3a803b072400684b70ace02941068539074e2e140d082cf0b7a10340258ae1013e05a400e8912805b00b403680e11292251c492800d0659038607089af136203a613a81150abe13a45a740e1801a0fc425b8b6d0ace0384074833104162b6412a80f302d22c3a079c2cd05d2027400e890081d30034581813716a20954583816915ad038657c8afb066209d4132406d805a01b44a48925001a12dc2b380a5129501b6016806d073a2e1411c406d805a0034070832d041a14e40068ad700021404059816700da08d42c18723012e27d40bf813d1611038600684b70ace2be40528afc81bf0ee44e6402d805a003407089231252059c19884e70ada15d4290851901bd0386064800d134a059c1698b6309e61414291853901bf03cc080815e80a705bc103402d805a0fc45b680010a02135429c833100a6250c169807782ce07a2029c3310002153c28082d3044e07e402981fb081a02645b1405380a601da064c271043502460b38102811b04b40c84075876a0ee458a4065800e22ba025c3b9165d008e03280230096008403a803100220244064832f0766231c4f18009056901d60258023006201d4032801100520234048c8c3148e08cc2d7897480eb024403a810d01230084025406580ca02d4025406581be0244025802301c204b4018806502d204344bd8223119501960328a5e81c328a41db8a3281bf012c05a804b017704b405d859f0b6a0afc0cb4091809602d40258a11140604b450780910b0a2762048c04b1422024409680bb0b3e16d415f82f70549032652683b314b9019e0b7833e80cb0edc524404b8096019c0118145140a00a411f8a2701ee05a413d8a3c809701940258011011b0ecc4bb8a5d01030a4c007832f16990196025808100220ecc52a897704de046a025c01101c2032421a801101c203240118067011a00a406f834500ca105408f80e907ce11b40a9824305d20474124804b077e0b3c0a440c98046019c070808d0022044411980c90dae2922088c01100521b5c088834500cb2794032897900160faa088ca35072628c2070c08d00ce008c0088081029a28a4522811101c22922088c975148a28a408889df001612dc2ac858d0249044613781d30222073a0a6c0290022037c1a2818b04aa058a06fc9db145a0cec4b8408d80ce0044503808d03720534505826f06c6037a0a6ca130dae0e4c507408d80220204505826f0119037e50780df029d020606a806780ce020208dc00f02a1019e1db806681030ac4040811b149502060a680808367000c1f54081810228fa0cdc1690445062e09082bd061e096c1ff839f0da505360a680230022062c531897b14b60cbc14c85af03da063c465418b856e062a0a6c14d0045062e1d88a2e82c7004452b89790e5a23220abc1371759053612a814d0762055a0a6c255029a29620abca5f068a28ca0a6c345145d02360468384828b07c451b412382d203da08dc3b1148d04361d883b7148d02061d88a3a80eb292c033c3b314b5008e008837300ea019c0118a25033600645108253065e1534126402380ea280450b801100ce0dcc512832f010228841688363055e09a450e834700450206512841517020f0450e406786e601d403380b5142d019e03a837308322804008808114420b4450a80d5143a1b1c2ac85550a322db4033407580ea0dcc1da80b5141a043407741178b7a0974061401d800e0072086c011059603f400c810d146a279c466812314c1043619788c714b203b608981c4816b0e845c2407580ea02d2068c46d082a034203ac0ed06e60044159810d07ca0cbc03a83bb149203261b18271125901d600883b5019229641688b9b0aea1464517807513c50436077846d082a2e040ba80d107ca0ed452a8a2f118e278c15782870505032617c809d14b2231c51781130191034606882f9053903b607680b480cf140c03340ed856603bc1b980d500220ed412a8a5914aa))) (q (q (ReplayFast.packedGroup 6 0xee5908087165900a601f8029124600fc014800b13562694028803b1341014601f80290016269410489aa80530094028803f00e601f402b802500fa08741f182d30572141c1ed802904fe27c41a0816502de06b404c407d91ee027447c407380a2009401f8073007e094c2cf85b505d20d9436a80b7059e17f4012820911ed01ce56b804b11e5015e0258ae880a300fc005802511fa000c0288add128a009447e800307f22bba028c06315dd00fe0058073056e01444e989c9008226cc02b803e80a30adc03e803f073e023402b846d07ce26bc0be82e900a2101407383cd0ae902360208150807f00fc4da89af02d20cbc078808b8aea093203ec9b9139e00fc00c804080e70adc01080250016084447f890900820cbc22183eb00e600a4483406984e22bea029c02b130d00fe1d0801b8b3e16d412881968017002c00d803f15aa28a456f80c9128100fe005801b006223d451489a315be061c570401b801600fc00d89a104aa26a416889a50442248a00dc255004a006c01480d5022201a4011401b84aa008c012801b0006024a00dc02500a612dc1748567048e091404582590036027c0528af515b62bcc06289f280d3014c25b82e90ab201a41228aeb0f1a2b5a034c567014a037a029c4b70aea14cc1648aeb05a22b5a005c00b00f600ac4c3803f004a00ac05c8a8711b6000c25b85870aea15645478193081a2a42005c00b007e002c012805302ce09540348041056e00a408489b512da141416a8341115901a64e58345135d014e005802504aa08440298041056e00a448280730245014e47f83451231002e0058053124e00c41d08b85025a22940cd82ea80a7002c01880bf011a04b4011805312162c7416a81c680a7014c071891080a70cc4029400b80d2251c005806912aa008c4a782d306ba034a034c00b00d201f4011816715f210341098afa80fb008c07b82d303fe103458c406983622bfc58e82d30332008a005c41b0256002c4d689bb124e0d24011400b82d2106c034800b129e0a8c4a3895305a60a64389400b883601a40b480e915f20a8c169871310e621c40b480f100fa07cc2ba85590886002c2a1878b044e09dc0c640e982d203c42b38023014a0d2457e40e3830e2ca205fc9bf076202fa069c40d12a1033e13880e901c9031e0058005115d02f61d989f280fb01f422540b9805629e2057c08900f5027e57682ef13e1025e0b381c080fb0edc03e408f80d627d203dc02b14fd01ae0b380f1019d017e14c80b8805700ac012808900be29d453e898305320c9c503405f8112027c015c02b12fe23445378187140500ae057802b00d6017c03d8299011e234c19388c0811f01ec043c187004501ee12a82db115226044c48195064605ac29c850702be01bc1a083b102fe025c4b4813d131501ae057802b00be095416d898511ae102453b405f815e00fc015c087004a00ac0478a6e8057021c0dc802300d6008c02f80c70056233c46b83570ace0a7a02fc02301a600ac46b805f053201ec05e40d3804626141f5805f023a034c4c5406b91be26340c38a8c805706fc1998003005613541f885750a7213f403583d881a700a44b440bd91ba00a445d40bb96ea2d9421d4087811229b45428a07037e021c53a82d3026a24ba043c98304022a0419981bf075629f40dd829f0532021c54140af8112281c46a8983030e29f204fc0310399027616982990639024600383ea811f29cc46883e312fd02261d98a87076e2a4c0478987001e022425b820501aa2a3a047c3b3150e2a54197823d130d02261d98a8714e229e45068331076e2a4c4998a0d00322a440d38206810f158c1b0831c80e722b4005811a80c712dc2ba856704a6167c2da82e9051e018a020c0210081018e1648263059e09a405b40418122018c0208073010e0ec4569803b1279021e566803b03f901ce031804100e6021c1d88023030e2672043c25503fa2b24168822080e7009409b40638082047a02fc1bf080d012e19781b280830adc012814d0422049201fc3a1170a02ea019c16505090096012803280770cbc138819d0dc20102019c1590045009607e82e5004a0c341728025134a0b940128ad7006600a44f882ad0aea15640c9818b15d500ce172802515da00cc1bc402585ca00fc0258025011e2e1404e82f900761b5c0ba403b807627fc02f89fc804b0094172806300e602740ac80af05d22a340c280bc80e70b94012804b00c6056412a80871511018e00e809d05d20ee45a28333017a041c5cf404b804a00fc172804b170a2c2c0448183031e02f2025c2e50096009601f82e500c600ec012812100e600a45c2893915860b4c0df813480e700fc01282e500e604645bf402580c600fc172809f05a205a402e8345158600945c28ac0804b05a4168809d05d21b942248024813f018c01d82e5013e054c07589eb12722afc06986d70492067c0718aba82a700a40c589fc813f0b94019836e80c700fc1728237154e027c0de8b0702d207240318b0b037e02540a98539005214544fa83fb135d072601f8b85006506f6553815303171b5c0c5412193d604644f4408f82b20b940478228815f0564545409f954e046453b408785a224c415c850703e900fe01f82e5010e0ed40ac8a86810f0b9401f809f015e0b440b48087057102be172822c8113023c4fa407382b2) (ReplayFast.packedGroup 6 0xcc01c8037004e264201cc0350066009c553403781d6021a013c2d1006e2b0c013804f127d00de07582d102d2017401140338066266a01ac8e311ce23c41c988ec802b00b400a8ac5157a00dc01a8acc806f059c1e08aa9003200da01ac419007209ec564821f143d00560168031002a009405a80eb059600642cf814f05d200d401d820915a227bc16a833e80772aec5618abf05aa124402a403591ce23a4478822b11d900ce55f83e315a10056018802d01d6009401f8015154e00ec471401581d6009411b844300662e1412a814f006a010442088e903ca265c001806700290106075835d004500d601a8aba80670094020804700662b1a023c2af004e161a020c0251576239c4ca8297127100fe16781a502e205cc236839f0356083c094403b810e264201acabf127206dc0b482d102ad00ce4cb83e311d100c60188abd00620ecc5574031806200cc06a802c806700cc559802d0062106401a80398b2a2aa201ac0d9158900ce0168031083200d41d9803316fa2a92019c3b301d6008c1988032806b0ecc20c80350b2a2a9201acab101d6008c137824f043e0cc41ae855f156a04c416780f4806300c401a8ab2806f08ac5644035959a02044cc403187662ae40188ab9065e2a94019c2d3027624da018c0310ac62db45cd82cf0b7a23941f1899280630cbc1d9829f132500b6075800907ae03ac004802d00520dba016c0eb001200b455983b7159500b61d9843e804f070c4cf400d803a002e0578007801600340108007076a0eb45c8802701fe0dbc0068007004a002c0688917160a27ec169803300c1009e1da8ae9000f003400580ff000e1b5c010807505a608840fe401585a6016c00083f101460ca4190850116da09ac06e806f05920c1c0c44007876a0034012800b075a00845c8800705a608844b282af12b9001e4818007008d003e0df80ba801b0404005800f081a00341dd800b00a201340798015009204e200ac3b500a5003e005800f0dae04e2007c3bb001e0ed400a8271006a2cb200ac95907822542007c00d0776251c5808afb007606d2006c101001e002c1dd802d04820594018803700721034013800d002a06fc4ba4027896e15d42b3802701dd00e60b68161001a14e44ba8515046100de1208165001614fc01c40319452268c02f8ae0805b0eec112800f82020eec1e9800b075a003c018802d04ea06d425b8567172200fc4e2402d924e22941dc895712a605541f18958801f049c07d80c30b7a097c218814507a1002e00583b51676002c1dd83b505aa2c6c012805712b62ba40b582150021002e00583b505a6003c016822112c100b6007800b05a60eec4aa804f001a2702007c00b05a603fc0078221005a05540fe402d801e0094005821d07760e4c020400f80160b4c1dd83b512a609c40278227020e156428c858115c1002e1da800f16260eec1dc83af00162e140108b2e801700dc01083bb12aa2c9459881b50016001c488400f801e0f4c031816b05aa0ed401b804b004a240c003802c80970f4c1dd803b005900de09f8064801f0b54007803702aa01d201bc021075e2e141dd83b501fe00dc054827507e6291a007c06302d60b541dd800f00d200940358b1100962402035c16b05aa0ed40bc8b1680d32c040bc8afa801f00841dd8069164e0cbc005800f121901a60b582d507760ed40bc8b2c80cb08642bf8149035604cc0bb4063876a2b6c1dd83b500422b8201dc00d135900b60d08583096e05b402d81810b4a00b42114039925a25644a8803b04d200e2029c053121d015e0038916808325344b388a705aa001c0204053800e028a028c3bb0621013613a8068802b005400689c480970cbc0074049824e01e4130404792962c5c0da8b0c808b0cbc09d4041864a2562013c115010a009a01dc1a30a760252018c00d006100de1dd822480630054032402d83960112014c0eb0081004e0298009002600ac534401380260954009802b00522a1c0068a9514f20cbc268856104ca09bc54786d7083d00a600c841e8027022403d81d90026003416d81a10045004e0ec800d00c5003e381808a80170cbc08b400980160224004802d001e01ac005400f801600c40e880098052002c0048023057a050c0a5817f001e036c284814703aa004c02680bc806300c40044013807627c2004c009002607ac005401380260024016c1410015004e004800b005a113a004c0130016011c0048036808f003c01bc1910045004e009800b00520ecc4e940298016079c0f140138026002c0f9800980120ecc45940138016004c0f3853903de05fc0878047035e02841be831701ad004e00580290046003c1f884f303ce14e40ef8575005a004c03b82d5011e04b44fe4013801e0fc4285801300760ecc053815d006e245a01dc00f010500a600581e70a72119a005c02900f60094014800b00562a1c54a89870096236a014c0290076002c51489a315ca2b7c0288adf06d20c9c0244051934623d41f18ae0809300c456a403b8052002c01d8049138a26ec1978031012e26b2024c00b005200ec4dd89c5124e26fc3f487ed07620cbc0f981e3018e2d6c5b7826504ce10145cd827304da043201fc36d165900ee014800b0076008c12b81bf02c614e428a8b5b09aa2dd40588049129d00ee014800b12b22c8401d891500622c0416980cf1659)) (q (ReplayFast.packedGroup 4 0x3e002802505a6003a00bc005004a005c1988a16802f238c0d98014802300442af82710a9e15a2008c00504e2045450c400f91c608844514005801e0014533400f874600ac553800f157e004422381b7155e2e442a082e907ce0dba007c02302b2239c1d1812f001e0e6a008c6d706dd003e00b8217155e24e455e800f157e0b5400880b3153205ac038850700420fbc553400f8022105c20a8a99158606a40078ac080572af41d98021155d007e015801f155d00ae14d82931579009e018808914c9008e2238aae803f0a645594015802a26444ca89990766264c1698022802b009c00a8995003e032a013c9990032030200fc41b003e00844c840238442248200fc17b002a007c4cf80d5132e087c4b7401f85a201144904015802a00240664015800e01644cd400d800e0074006802500460cc4015809111b500160758009005a001454e8031004a238400a8a971532007c54d806d15460f8c4c7401f800a2a6449a8031004a238413a827d131d00560028a99005a00c401288e1002a2a6c36b8a9f05a2056c1f785250a0e05bc38e806f01aa007c1018aa2802b2a641698040800b00b40188015004e2af401288eb00662aa40368acd07da001416589ec80671b5c5648abd01aa0e4c566402780620084018802d002a1b5c01280d5006a) (q (ReplayFast.packedGroup 3 0x36001800d0052007401283b5001e2c5c4818167065e044c14181c513ee0344589400f80520e8400c801a801b0ed4003800d001e082453c400f800e2a52004c0ab000500160128003000a1b5c0704005803a2ba457b88f915e60cbc0764003800a016400140058012000e0018237001e00540028011066208ea008c1dd000700440108002802300445588005126e09d401140118022005c013826901f2007a013c9370047286400283310166026c08a855f0ac613a427e803d015a010c00a4011800a004449b4017802e2a9200fc009004d003e00f82908007005c00a800f000a000c25b856700fe001449580e5143d) (ReplayFast.packedGroup 2 0x800500060022002c0210015000e0018007076a0004538800300020ed4574800300020ed4001801d0016001457b83c115e1002e0018105000300040b380010006042c08140018002002c00140018006000400380128003000c214800d00060ed40038a8700060ed40128057000214841da802f122d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18430 : (runProg 6 (evenMask 217) (s18430,get4 s18430 0) p18430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h9 h10 h41 h50 h51 h57 h67 h69 h74 h85 h89 h105 h116 h117 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s18430 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z6274,(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u96 Z1643 96),(R Z7398 u77 77),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2797,Z4900⟩,⟨⟨Z531,Z6600,Z531,Z531⟩,⟨Z1967,Z7536,Z1967,Z1967⟩,(R (R Z3131 u53 53) u57 57),Z5183⟩,⟨⟨Z944,Z6843,Z944,Z944⟩,⟨(R u48 Z2243 48),Z7740,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3412,Z5562⟩,⟨⟨Z1371,(R Z7085 u71 71),Z1371,Z1371⟩,(R u112 Z2475 112),Z3761,Z5833⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z6332 u77 77),(R Z164 u2 2),(R Z164 u2 2)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z7420 u77 77),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R (R Z2970 u50 50) u57 57),Z5056⟩,⟨⟨(R Z617 u74 74),Z6710,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R (R Z2025 u71 71) u101 101),(R Z7586 u89 89),(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,Z3189,Z5259⟩,⟨⟨(R u116 Z1025 116),(R (R Z6888 u70 70) u71 71),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u41 Z2300 41),(R Z7775 u101 101),(R u41 Z2300 41),(R u41 Z2300 41)⟩,Z3488,Z5649⟩,⟨⟨(R u32 Z1432 32),(R (R Z7118 u71 71) u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u116 (R u113 Z2551 113) 116),Z3847,(R Z5895 u77 77)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z6431,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1796,(R Z7452 u77 77),Z1796,Z1796⟩,Z2998,Z5077⟩,⟨⟨(R (R Z721 u70 70) u77 77),(R Z6779 u77 77),(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨(R u112 Z2065 112),(R Z7610 u101 101),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u48 (R u32 Z3283 32) 48),Z5304⟩,⟨⟨(R Z1147 u70 70),(R (R Z6983 u70 70) u89 89),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u48 Z2350 48),(R Z7815 u101 101),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3613,Z5731⟩,⟨⟨(R Z1490 u21 21),(R Z7142 u71 71),(R Z1490 u21 21),(R Z1490 u21 21)⟩,(R u116 Z2671 116),Z3873,(R Z6040 u70 70)⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z6552,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨Z1866,(R Z7487 u77 77),Z1866,Z1866⟩,(R Z3049 u115 115),Z5140⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6807 u89 89),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z2185 u74 74) u105 105),(R (R Z7701 u89 89) u119 119),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,Z3335,Z5473⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z7031 u70 70) u119 119),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u48 Z2411 48),Z3665,Z5809⟩,⟨⟨(R u32 Z1575 32),(R (R Z7299 u77 77) u101 101),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2771,Z4763,(R Z6114 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z6286,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u96 Z1649 96),(R (R Z7403 u77 77) u101 101),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2840,Z4910⟩,⟨⟨Z548,(R Z6620 u101 101),Z548,Z548⟩,⟨(R (R Z1974 u70 70) u101 101),(R Z7543 u101 101),(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,(R Z3155 u117 117),Z5189⟩,⟨⟨Z967,Z6847,Z967,Z967⟩,⟨(R u48 Z2254 48),(R Z7746 u101 101),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3424,Z5600⟩,⟨⟨Z1395,(R Z7092 u71 71),Z1395,Z1395⟩,(R u112 Z2479 112),Z3810,Z5858⟩⟩,⟨⟨⟨Z186,(R Z6342 u77 77),Z186,Z186⟩,⟨Z1749,(R (R Z7435 u77 77) u89 89),Z1749,Z1749⟩,Z2982,Z5061⟩,⟨⟨Z634,(R Z6734 u71 71),Z634,Z634⟩,⟨(R (R (R Z2029 u71 71) u101 101) u119 119),(R Z7593 u119 119),(R (R (R Z2029 u71 71) u101 101) u119 119),(R (R (R Z2029 u71 71) u101 101) u119 119)⟩,Z3210,Z5263⟩,⟨⟨Z1036,(R (R (R Z6893 u70 70) u71 71) u101 101),Z1036,Z1036⟩,⟨(R u41 Z2306 41),(R Z7791 u119 119),(R u41 Z2306 41),(R u41 Z2306 41)⟩,Z3510,Z5679⟩,⟨⟨(R u96 Z1446 96),(R (R Z7125 u71 71) u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u113 Z2555 113),Z3859,(R Z5958 u71 71)⟩⟩,⟨⟨⟨Z318,Z6444,Z318,Z318⟩,⟨Z1818,(R Z7458 u77 77),Z1818,Z1818⟩,(R u51 Z3008 51),Z5100⟩,⟨⟨Z737,(R Z6790 u77 77),Z737,Z737⟩,⟨(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),(R Z7627 u119 119),(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57)⟩,(R u112 (R u96 Z3309 96) 112),Z5312⟩,⟨⟨(R u32 Z1212 32),(R (R Z6993 u70 70) u101 101),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u48 Z2361 48),Z3618,Z5745⟩,⟨⟨(R u32 Z1522 32),(R (R (R Z7148 u71 71) u101 101) u119 119),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u116 (R Z2675 u115 115) 116),Z3877,(R Z6062 u70 70)⟩⟩,⟨⟨⟨(R u10 Z475 10),Z6560,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1924,(R Z7497 u119 119),Z1924,Z1924⟩,(R Z3077 u52 52),Z5144⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6813,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2189,(R (R (R Z7708 u89 89) u101 101) u119 119),Z2189,Z2189⟩,Z3372,Z5484⟩,⟨⟨Z1316,(R Z7054 u71 71),Z1316,Z1316⟩,(R u112 Z2435 112),Z3672,Z5814⟩,⟨⟨(R u96 Z1601 96),(R Z7312 u101 101),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2777,Z4831,(R Z6133 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z6294 u77 77),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u96 Z1653 96),(R Z7409 u77 77),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u116 Z2879 116),Z4932⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z6676 u119 119),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1989,(R Z7561 u119 119),Z1989,Z1989⟩,Z3163,Z5211⟩,⟨⟨Z989,Z6853,Z989,Z989⟩,⟨(R u48 Z2261 48),Z7762,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3437,Z5624⟩,⟨⟨(R Z1408 u89 89),(R Z7097 u71 71),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u112 Z2483 112),Z3826,Z5865⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z6384,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z7441 u77 77) u89 89),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,Z2988,Z5065⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R Z6740 u71 71) u101 101),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u48 Z2044 48),Z7600,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3234,Z5267⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),(R (R Z6951 u70 70) u101 101),(R u85 (R u69 Z1082 69) 85),(R u85 (R u69 Z1082 69) 85)⟩,⟨(R u41 Z2313 41),Z7795,(R u41 Z2313 41),(R u41 Z2313 41)⟩,Z3533,Z5707⟩,⟨⟨(R u96 Z1457 96),(R Z7132 u71 71),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u51 (R u49 Z2586 49) 51),Z3863,(R Z6014 u119 119)⟩⟩,⟨⟨⟨Z354,(R (R Z6502 u89 89) u101 101),Z354,Z354⟩,⟨Z1845,(R (R Z7465 u77 77) u101 101),Z1845,Z1845⟩,Z3028,Z5117⟩,⟨⟨Z748,(R Z6795 u89 89),Z748,Z748⟩,⟨(R u41 Z2144 41),Z7631,(R u41 Z2144 41),(R u41 Z2144 41)⟩,Z3321,Z5417⟩,⟨⟨(R u32 Z1221 32),(R Z7004 u70 70),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2385 112),Z3633,Z5785⟩,⟨⟨(R u32 Z1533 32),(R (R Z7167 u71 71) u119 119),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u116 (R Z2679 u115 115) 116),Z3881,(R (R Z6072 u70 70) u101 101)⟩⟩,⟨⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),(R Z6569 u101 101),(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨Z1931,(R (R Z7518 u89 89) u119 119),Z1931,Z1931⟩,Z3101,Z5152⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6817,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z2214,(R (R Z7723 u89 89) u119 119),Z2214,Z2214⟩,Z3384,Z5505⟩,⟨⟨Z1351,(R (R (R Z7071 u71 71) u77 77) u89 89),Z1351,Z1351⟩,(R u48 Z2461 48),Z3703,Z5823⟩,⟨⟨(R u96 Z1606 96),(R (R Z7345 u89 89) u101 101),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R Z2782 u117 117),Z4857,(R (R Z6138 u71 71) u101 101)⟩⟩⟩,⟨⟨⟨⟨Z146,(R Z6314 u77 77),Z146,Z146⟩,⟨(R u96 Z1657 96),(R Z7414 u77 77),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u113 Z2930 113),Z5007⟩,⟨⟨(R u10 Z567 10),Z6688,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1993,(R (R Z7580 u89 89) u101 101),Z1993,Z1993⟩,Z3180,Z5242⟩,⟨⟨Z1018,(R Z6860 u101 101),Z1018,Z1018⟩,⟨(R u112 Z2279 112),(R Z7771 u101 101),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3449,Z5636⟩,⟨⟨(R u32 Z1425 32),(R (R Z7103 u71 71) u119 119),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u113 Z2508 113),Z3830,Z5871⟩⟩,⟨⟨⟨Z263,Z6413,Z263,Z263⟩,⟨Z1770,(R (R Z7445 u77 77) u101 101),Z1770,Z1770⟩,Z2994,Z5069⟩,⟨⟨Z679,(R Z6747 u71 71),Z679,Z679⟩,⟨(R u48 Z2050 48),Z7604,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3262 u119 119),Z5287⟩,⟨⟨(R Z1119 u21 21),(R (R Z6963 u70 70) u101 101),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R (R (R Z2343 u77 77) u101 101) u105 105),(R Z7811 u101 101),(R (R (R Z2343 u77 77) u101 101) u105 105),(R (R (R Z2343 u77 77) u101 101) u105 105)⟩,Z3560,Z5723⟩,⟨⟨Z1476,(R Z7136 u71 71),Z1476,Z1476⟩,(R u51 (R u49 Z2590 49) 51),Z3869,Z6022⟩⟩,⟨⟨⟨Z374,(R (R Z6520 u89 89) u119 119),Z374,Z374⟩,⟨(R u116 Z1852 116),(R (R Z7483 u77 77) u119 119),(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z3035,Z5133⟩,⟨⟨Z777,Z6801,Z777,Z777⟩,⟨Z2176,(R Z7692 u89 89),Z2176,Z2176⟩,Z3327,Z5430⟩,⟨⟨(R u96 Z1242 96),(R Z7008 u70 70),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2405 48),Z3641,Z5797⟩,⟨⟨(R u96 Z1556 96),(R Z7293 u77 77),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2750,Z4751,(R Z6098 u70 70)⟩⟩,⟨⟨⟨Z520,(R Z6588 u119 119),Z520,Z520⟩,⟨Z1943,(R Z7527 u119 119),Z1943,Z1943⟩,Z3115,Z5164⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R (R Z6835 u89 89) u119 119),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z2235,(R Z7733 u101 101),Z2235,Z2235⟩,Z3394,Z5557⟩,⟨⟨(R (R Z1357 u74 74) u89 89),(R (R Z7079 u71 71) u77 77),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,(R u48 Z2468 48),Z3756,Z5829⟩,⟨⟨(R u32 Z1629 32),Z7368,(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u51 Z2792 51),Z4871,(R Z6158 u71 71)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),(R Z6278 u119 119),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u96 Z1646 96),(R (R Z7400 u77 77) u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u51 Z2804 51),Z4903⟩,⟨⟨(R Z538 u9 9),(R Z6612 u101 101),(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R Z1971 u101 101),Z7537,(R Z1971 u101 101),(R Z1971 u101 101)⟩,Z3132,Z5184⟩,⟨⟨(R u51 Z945 51),(R Z6844 u119 119),(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u48 Z2247 48),(R Z7743 u101 101),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3417,Z5582⟩,⟨⟨Z1374,(R Z7086 u71 71),Z1374,Z1374⟩,(R u112 Z2476 112),Z3762,Z5834⟩⟩,⟨⟨⟨(R Z165 u2 2),(R (R Z6334 u77 77) u119 119),(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7421 u77 77),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R (R Z2971 u50 50) u57 57),Z5057⟩,⟨⟨Z621,(R Z6718 u70 70),Z621,Z621⟩,⟨(R (R (R Z2026 u71 71) u101 101) u119 119),(R Z7587 u89 89),(R (R (R Z2026 u71 71) u101 101) u119 119),(R (R (R Z2026 u71 71) u101 101) u119 119)⟩,Z3202,Z5260⟩,⟨⟨(R u116 Z1028 116),(R (R (R Z6890 u70 70) u71 71) u89 89),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u41 Z2302 41),(R Z7787 u119 119),(R u41 Z2302 41),(R u41 Z2302 41)⟩,Z3493,Z5652⟩,⟨⟨(R u96 Z1440 96),(R (R Z7119 u71 71) u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u116 (R u113 Z2552 113) 116),Z3848,Z5943⟩⟩,⟨⟨⟨Z305,Z6432,Z305,Z305⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z7453 u77 77) u101 101),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,Z2999,Z5083⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R Z6784 u77 77),(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u112 Z2070 112),(R Z7611 u101 101),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u48 (R u32 Z3284 32) 48),Z5305⟩,⟨⟨Z1148,(R (R (R Z6984 u70 70) u89 89) u101 101),Z1148,Z1148⟩,⟨(R u48 Z2351 48),(R Z7816 u101 101),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3615,Z5733⟩,⟨⟨(R (R Z1515 u77 77) u89 89),(R Z7143 u71 71),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,(R u116 Z2672 116),Z3874,(R (R Z6042 u70 70) u77 77)⟩⟩,⟨⟨⟨(R Z405 u70 70),(R Z6554 u119 119),(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z7488 u77 77),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R Z3050 u115 115),Z5141⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6808,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z2186 u74 74) u105 105),(R Z7702 u89 89),(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,Z3337,Z5476⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z7032 u70 70) u119 119),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u112 Z2431 112),Z3666,Z5810⟩,⟨⟨(R u32 Z1576 32),(R (R Z7303 u77 77) u119 119),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2774,Z4767,(R Z6118 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z6288,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u96 Z1650 96),(R Z7406 u77 77),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2864,Z4916⟩,⟨⟨Z557,(R Z6624 u101 101),Z557,Z557⟩,⟨(R (R Z1975 u70 70) u101 101),(R Z7544 u101 101),(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,(R Z3156 u117 117),Z5192⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z6848 u101 101),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u48 Z2255 48),(R Z7747 u101 101),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3427,Z5601⟩,⟨⟨Z1404,(R Z7093 u71 71),Z1404,Z1404⟩,(R u112 Z2480 112),Z3816,Z5859⟩⟩,⟨⟨⟨Z187,(R Z6346 u77 77),Z187,Z187⟩,⟨Z1750,(R (R (R Z7436 u77 77) u89 89) u101 101),Z1750,Z1750⟩,Z2983,Z5062⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R (R Z6737 u71 71) u89 89),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u48 Z2035 48),Z7594,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3211,Z5264⟩,⟨⟨(R u85 Z1070 85),(R (R Z6933 u70 70) u77 77),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u41 Z2308 41),(R Z7792 u119 119),(R u41 Z2308 41),(R u41 Z2308 41)⟩,Z3514,Z5692⟩,⟨⟨(R u96 Z1450 96),(R (R Z7127 u71 71) u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u113 Z2556 113),Z3860,Z5966⟩⟩,⟨⟨⟨(R Z322 u5 5),Z6448,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨Z1822,(R Z7459 u77 77),Z1822,Z1822⟩,Z3009,Z5101⟩,⟨⟨Z738,(R Z6791 u77 77),Z738,Z738⟩,⟨(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),(R Z7628 u119 119),(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57)⟩,(R u112 (R u96 Z3310 96) 112),Z5362⟩,⟨⟨(R u32 Z1215 32),(R (R Z6997 u70 70) u119 119),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2362 48),Z3619,Z5746⟩,⟨⟨(R u32 Z1523 32),(R (R Z7149 u71 71) u101 101),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u116 (R Z2676 u115 115) 116),Z3878,(R Z6064 u70 70)⟩⟩,⟨⟨⟨(R u10 Z478 10),Z6564,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1925,Z7498,Z1925,Z1925⟩,(R Z3078 u52 52),Z5145⟩,⟨⟨Z883,(R Z6814 u119 119),Z883,Z883⟩,⟨(R u41 Z2202 41),(R (R Z7709 u89 89) u101 101),(R u41 Z2202 41),(R u41 Z2202 41)⟩,Z3375,Z5487⟩,⟨⟨(R u10 Z1317 10),(R (R Z7057 u71 71) u89 89),(R u10 Z1317 10),(R u10 Z1317 10)⟩,(R u112 Z2436 112),Z3677,Z5815⟩,⟨⟨(R u96 Z1603 96),(R Z7324 u101 101),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2778,Z4848,(R Z6134 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z6298 u77 77),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u96 Z1654 96),(R Z7410 u77 77),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R Z2890 u119 119),Z4984⟩,⟨⟨(R Z563 u67 67),Z6680,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1990,(R Z7562 u119 119),Z1990,Z1990⟩,Z3175,Z5217⟩,⟨⟨Z992,Z6854,Z992,Z992⟩,⟨(R u112 Z2269 112),(R Z7763 u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3445,Z5625⟩,⟨⟨(R Z1409 u89 89),(R Z7098 u71 71),(R Z1409 u89 89),(R Z1409 u89 89)⟩,(R u112 Z2484 112),Z3827,Z5868⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z6388 u119 119),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R Z7442 u77 77) u89 89),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,Z2989,Z5066⟩,⟨⟨(R u10 Z676 10),(R (R Z6744 u71 71) u119 119),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u48 Z2045 48),(R Z7601 u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3236,Z5272⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R Z6955 u70 70) u119 119),(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u41 Z2314 41),Z7796,(R u41 Z2314 41),(R u41 Z2314 41)⟩,Z3534,Z5712⟩,⟨⟨(R u96 Z1458 96),(R (R Z7133 u71 71) u119 119),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u51 (R u49 Z2587 49) 51),Z3864,(R Z6016 u119 119)⟩⟩,⟨⟨⟨Z356,(R (R Z6504 u89 89) u101 101),Z356,Z356⟩,⟨(R u116 Z1847 116),(R (R Z7466 u77 77) u101 101),(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z3029,Z5120⟩,⟨⟨Z749,Z6796,Z749,Z749⟩,⟨(R u41 (R u10 Z2145 10) 41),Z7632,(R u41 (R u10 Z2145 10) 41),(R u41 (R u10 Z2145 10) 41)⟩,Z3323,Z5423⟩,⟨⟨(R u96 Z1229 96),(R (R Z7005 u70 70) u119 119),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2386 112),Z3635,Z5791⟩,⟨⟨(R u32 Z1534 32),(R (R Z7169 u71 71) u119 119),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2734,Z3885,(R Z6084 u70 70)⟩⟩,⟨⟨⟨Z512,(R Z6571 u101 101),Z512,Z512⟩,⟨Z1933,(R Z7521 u89 89),Z1933,Z1933⟩,Z3105,Z5158⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6829 u89 89),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z2223,(R (R Z7727 u89 89) u119 119),Z2223,Z2223⟩,Z3385,Z5508⟩,⟨⟨(R (R Z1354 u74 74) u89 89),(R (R Z7072 u71 71) u77 77),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,(R u48 Z2462 48),Z3704,Z5824⟩,⟨⟨(R u96 Z1607 96),(R (R Z7349 u89 89) u119 119),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R Z2783 u117 117),Z4858,(R (R Z6140 u71 71) u101 101)⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R Z6318 u77 77) u101 101),Z158,Z158⟩,⟨(R u96 Z1658 96),(R (R Z7415 u77 77) u101 101),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2946,Z5022⟩,⟨⟨Z590,(R Z6692 u119 119),Z590,Z590⟩,⟨Z1996,(R Z7583 u89 89),Z1996,Z1996⟩,Z3181,Z5247⟩,⟨⟨(R u116 Z1019 116),(R Z6862 u101 101),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u112 Z2286 112),(R (R Z7772 u101 101) u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3452,Z5644⟩,⟨⟨(R u32 Z1426 32),(R Z7104 u71 71),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),Z3831,Z5872⟩⟩,⟨⟨⟨Z267,Z6415,Z267,Z267⟩,⟨(R u51 Z1771 51),(R (R Z7449 u77 77) u119 119),(R u51 Z1771 51),(R u51 Z1771 51)⟩,Z2995,Z5070⟩,⟨⟨Z680,Z6765,Z680,Z680⟩,⟨(R u112 Z2058 112),(R Z7607 u101 101),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3264,Z5293⟩,⟨⟨Z1121,(R (R Z6967 u70 70) u119 119),Z1121,Z1121⟩,⟨(R (R Z2344 u77 77) u105 105),(R (R Z7812 u101 101) u119 119),(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,Z3561,Z5724⟩,⟨⟨Z1478,(R (R Z7137 u71 71) u101 101),Z1478,Z1478⟩,(R u51 (R u49 Z2591 49) 51),Z3870,Z6026⟩⟩,⟨⟨⟨Z377,(R Z6528 u89 89),Z377,Z377⟩,⟨(R u116 Z1854 116),(R (R Z7484 u77 77) u119 119),(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z3044,Z5137⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6802 u119 119),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2179,(R (R Z7693 u89 89) u119 119),Z2179,Z2179⟩,Z3328,Z5436⟩,⟨⟨(R u96 Z1245 96),(R (R (R Z7012 u70 70) u101 101) u119 119),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2406 48),Z3654,Z5799⟩,⟨⟨(R u96 Z1558 96),(R (R Z7296 u77 77) u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2754,Z4755,(R Z6100 u70 70)⟩⟩,⟨⟨⟨Z522,Z6590,Z522,Z522⟩,⟨Z1946,Z7528,Z1946,Z1946⟩,Z3121,Z5167⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R Z6837 u89 89),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R Z2236 u105 105),Z7736,(R Z2236 u105 105),(R Z2236 u105 105)⟩,Z3395,Z5558⟩,⟨⟨(R (R Z1358 u74 74) u89 89),(R (R Z7080 u71 71) u77 77),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,(R u48 Z2471 48),Z3758,Z5830⟩,⟨⟨(R u32 Z1633 32),(R (R Z7373 u101 101) u119 119),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u51 Z2794 51),Z4874,(R Z6162 u71 71)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z90 1),(R Z6280 u119 119),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u96 Z1647 96),(R Z7401 u77 77),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u51 Z2805 51),Z4904⟩,⟨⟨Z544,(R (R Z6616 u101 101) u119 119),Z544,Z544⟩,⟨(R (R Z1972 u70 70) u101 101),Z7538,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,(R Z3152 u117 117),Z5185⟩,⟨⟨(R u51 Z946 51),Z6845,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R u48 Z2248 48),(R (R Z7744 u101 101) u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3418,Z5583⟩,⟨⟨Z1375,(R (R Z7087 u71 71) u101 101),Z1375,Z1375⟩,(R u112 Z2477 112),Z3763,Z5849⟩⟩,⟨⟨⟨Z184,(R (R Z6336 u77 77) u119 119),Z184,Z184⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7422 u77 77),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z2978,Z5058⟩,⟨⟨Z622,(R Z6722 u70 70),Z622,Z622⟩,⟨(R (R (R Z2027 u71 71) u101 101) u119 119),Z7588,(R (R (R Z2027 u71 71) u101 101) u119 119),(R (R (R Z2027 u71 71) u101 101) u119 119)⟩,Z3207,Z5261⟩,⟨⟨(R u116 Z1030 116),(R (R Z6891 u70 70) u71 71),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z2304,Z7788,Z2304,Z2304⟩,Z3495,Z5658⟩,⟨⟨(R u96 Z1444 96),(R (R (R Z7120 u71 71) u89 89) u101 101),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u113 Z2553 113),Z3849,Z5951⟩⟩,⟨⟨⟨Z308,(R Z6436 u119 119),Z308,Z308⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z7456 u77 77),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,(R u51 Z3004 51),Z5091⟩,⟨⟨Z735,(R (R Z6785 u77 77) u101 101),Z735,Z735⟩,⟨(R u112 Z2071 112),(R Z7623 u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u112 (R u96 Z3300 96) 112),Z5306⟩,⟨⟨(R (R Z1199 u71 71) u119 119),(R (R Z6991 u70 70) u89 89),(R (R Z1199 u71 71) u119 119),(R (R Z1199 u71 71) u119 119)⟩,⟨(R u48 Z2352 48),(R Z7817 u101 101),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3616,Z5743⟩,⟨⟨(R u32 Z1520 32),(R Z7144 u71 71),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u116 Z2673 116),Z3875,(R (R Z6044 u70 70) u77 77)⟩⟩,⟨⟨⟨(R u10 Z471 10),(R Z6556 u119 119),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7492,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z3052,Z5142⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6809,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z2187 u74 74) u105 105),(R Z7704 u89 89),(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,Z3339,Z5480⟩,⟨⟨Z1307,(R (R Z7033 u70 70) u119 119),Z1307,Z1307⟩,(R u112 Z2432 112),Z3668,Z5812⟩,⟨⟨(R u32 Z1578 32),(R Z7304 u77 77),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2775,Z4773,(R (R Z6126 u71 71) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z6290,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u96 Z1651 96),(R (R Z7407 u77 77) u119 119),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R Z2865 u52 52),Z4926⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z6626 u101 101),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R Z1976 u70 70),(R Z7545 u101 101),(R Z1976 u70 70),(R Z1976 u70 70)⟩,(R Z3157 u117 117),Z5197⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6851,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u48 Z2259 48),(R Z7759 u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3433,Z5603⟩,⟨⟨Z1406,(R Z7094 u71 71),Z1406,Z1406⟩,(R u112 Z2481 112),Z3817,Z5862⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z6364,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1755,(R (R Z7439 u77 77) u89 89),Z1755,Z1755⟩,Z2984,Z5063⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R Z6738 u71 71),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u48 Z2039 48),Z7595,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3222,Z5265⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),(R (R Z6937 u70 70) u77 77),(R u85 (R u69 Z1071 69) 85),(R u85 (R u69 Z1071 69) 85)⟩,⟨Z2310,(R Z7793 u119 119),Z2310,Z2310⟩,Z3515,Z5704⟩,⟨⟨(R u96 Z1452 96),(R Z7128 u71 71),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u113 Z2557 113),Z3861,(R Z5970 u77 77)⟩⟩,⟨⟨⟨(R Z326 u5 5),(R Z6496 u89 89),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1843 u52 52),(R Z7460 u77 77),(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R u51 Z3016 51),Z5110⟩,⟨⟨Z739,(R Z6792 u77 77),Z739,Z739⟩,⟨(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R Z7629 u119 119),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57)⟩,Z3317,Z5368⟩,⟨⟨(R u32 Z1218 32),(R Z7000 u70 70),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2363 48),Z3620,Z5749⟩,⟨⟨(R u32 Z1531 32),(R (R Z7150 u71 71) u101 101),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u116 (R Z2677 u115 115) 116),Z3879,(R Z6066 u70 70)⟩⟩,⟨⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z6566,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨Z1928,(R Z7513 u89 89),Z1928,Z1928⟩,(R u116 Z3080 116),Z5146⟩,⟨⟨Z894,Z6815,Z894,Z894⟩,⟨(R u41 Z2204 41),(R (R Z7710 u89 89) u101 101),(R u41 Z2204 41),(R u41 Z2204 41)⟩,Z3378,Z5499⟩,⟨⟨(R u10 Z1324 10),(R Z7058 u71 71),(R u10 Z1324 10),(R u10 Z1324 10)⟩,(R u48 Z2456 48),Z3697,Z5816⟩,⟨⟨(R u96 Z1604 96),(R Z7328 u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2780,Z4850,(R Z6135 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z6306 u77 77) u89 89),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 Z1655 96),(R (R Z7412 u77 77) u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u113 Z2921 113),Z5001⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z6684,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1991,(R Z7563 u119 119),Z1991,Z1991⟩,Z3176,Z5236⟩,⟨⟨(R Z1014 u52 52),Z6855,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u112 Z2274 112),(R Z7764 u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3446,Z5627⟩,⟨⟨(R u32 Z1419 32),(R (R Z7099 u71 71) u101 101),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2485 112),Z3828,Z5869⟩⟩,⟨⟨⟨Z261,Z6390,Z261,Z261⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z7443 u77 77) u89 89),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,Z2991,Z5067⟩,⟨⟨(R u10 Z677 10),(R Z6745 u71 71),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u48 Z2047 48),Z7602,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3260,Z5278⟩,⟨⟨Z1095,(R (R Z6960 u70 70) u89 89),Z1095,Z1095⟩,⟨Z2315,(R (R Z7808 u101 101) u119 119),Z2315,Z2315⟩,Z3553,Z5718⟩,⟨⟨Z1466,(R Z7134 u71 71),Z1466,Z1466⟩,(R u51 (R u49 Z2588 49) 51),Z3866,Z6018⟩⟩,⟨⟨⟨Z357,(R Z6516 u89 89),Z357,Z357⟩,⟨Z1848,(R (R Z7479 u77 77) u119 119),Z1848,Z1848⟩,Z3031,Z5122⟩,⟨⟨(R Z773 u77 77),Z6797,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u41 (R u10 Z2146 10) 41),(R Z7688 u89 89),(R u41 (R u10 Z2146 10) 41),(R u41 (R u10 Z2146 10) 41)⟩,Z3325,Z5427⟩,⟨⟨(R u96 Z1235 96),(R Z7006 u70 70),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u48 Z2402 48),Z3637,Z5792⟩,⟨⟨(R u32 Z1535 32),(R Z7170 u71 71),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2748,Z3886,(R Z6090 u70 70)⟩⟩,⟨⟨⟨Z518,(R Z6572 u101 101),Z518,Z518⟩,⟨Z1934,Z7522,Z1934,Z1934⟩,Z3108,Z5160⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6830 u89 89),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z2232,(R (R Z7728 u89 89) u119 119),Z2232,Z2232⟩,Z3392,Z5554⟩,⟨⟨(R Z1355 u89 89),(R (R Z7073 u71 71) u77 77),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u48 Z2466 48),Z3706,Z5826⟩,⟨⟨(R u32 Z1627 32),(R Z7354 u101 101),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R Z2784 u117 117),Z4863,(R Z6150 u71 71)⟩⟩⟩,⟨⟨⟨⟨Z159,(R (R Z6320 u77 77) u101 101),Z159,Z159⟩,⟨Z1712,(R Z7418 u77 77),Z1712,Z1712⟩,Z2958,Z5037⟩,⟨⟨(R Z614 u74 74),(R Z6696 u119 119),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1997,(R (R Z7584 u89 89) u119 119),Z1997,Z1997⟩,Z3182,Z5253⟩,⟨⟨(R u116 Z1022 116),Z6875,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u112 Z2287 112),(R Z7773 u101 101),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3462,Z5645⟩,⟨⟨(R u32 Z1430 32),(R Z7105 u71 71),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u116 (R u113 Z2549 113) 116),Z3832,Z5875⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),(R Z6418 u101 101),(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u51 Z1773 51),(R Z7450 u77 77),(R u51 Z1773 51),(R u51 Z1773 51)⟩,Z2996,Z5071⟩,⟨⟨Z695,(R Z6768 u89 89),Z695,Z695⟩,⟨(R u112 Z2061 112),(R (R Z7608 u101 101) u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u48 (R u32 Z3274 32) 48),Z5298⟩,⟨⟨(R u85 Z1126 85),(R Z6969 u70 70),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R Z2345 u77 77) u101 101),(R (R Z7813 u101 101) u119 119),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,Z3595,Z5727⟩,⟨⟨Z1482,(R Z7140 u71 71),Z1482,Z1482⟩,(R u116 Z2668 116),Z3871,(R (R Z6030 u70 70) u71 71)⟩⟩,⟨⟨⟨Z378,(R Z6538 u101 101),Z378,Z378⟩,⟨(R u116 Z1856 116),(R (R Z7485 u77 77) u119 119),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R Z3046 u115 115),Z5138⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6804,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z2183 u105 105),(R Z7696 u89 89),(R Z2183 u105 105),(R Z2183 u105 105)⟩,Z3331,Z5453⟩,⟨⟨Z1255,(R (R Z7027 u70 70) u119 119),Z1255,Z1255⟩,(R u48 Z2407 48),Z3658,Z5804⟩,⟨⟨(R u32 Z1573 32),(R Z7297 u77 77),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R (R Z2755 u50 50) u53 53),Z4757,(R Z6106 u71 71)⟩⟩,⟨⟨⟨Z529,Z6592,Z529,Z529⟩,⟨Z1948,(R Z7531 u101 101),Z1948,Z1948⟩,(R Z3128 u57 57),Z5173⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R Z6838 u89 89),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R Z2237 u105 105),(R Z7737 u119 119),(R Z2237 u105 105),(R Z2237 u105 105)⟩,Z3397,Z5560⟩,⟨⟨(R Z1359 u74 74),(R Z7082 u71 71),(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R u112 Z2473 112),Z3759,Z5831⟩,⟨⟨(R u32 Z1636 32),(R Z7374 u101 101),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2795,Z4875,Z6238⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z6282,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u96 Z1648 96),(R Z7402 u77 77),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2807,Z4908⟩,⟨⟨Z545,(R Z6618 u101 101),Z545,Z545⟩,⟨(R (R Z1973 u70 70) u101 101),(R (R Z7542 u101 101) u119 119),(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,(R Z3153 u117 117),Z5186⟩,⟨⟨(R u51 Z956 51),Z6846,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R u48 Z2249 48),(R Z7745 u101 101),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3420,Z5586⟩,⟨⟨Z1376,(R (R Z7091 u71 71) u119 119),Z1376,Z1376⟩,(R u112 Z2478 112),Z3764,Z5852⟩⟩,⟨⟨⟨Z185,(R Z6338 u77 77),Z185,Z185⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z7434 u77 77) u89 89),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z2979,Z5060⟩,⟨⟨Z628,(R Z6730 u70 70),Z628,Z628⟩,⟨(R (R Z2028 u71 71) u119 119),(R Z7589 u101 101),(R (R Z2028 u71 71) u119 119),(R (R Z2028 u71 71) u119 119)⟩,Z3208,Z5262⟩,⟨⟨(R u116 Z1031 116),(R (R Z6892 u70 70) u71 71),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2305,Z7790,Z2305,Z2305⟩,Z3496,Z5671⟩,⟨⟨(R u96 Z1445 96),(R (R (R Z7124 u71 71) u89 89) u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u113 Z2554 113),Z3854,(R Z5956 u70 70)⟩⟩,⟨⟨⟨Z309,Z6440,Z309,Z309⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z7457 u77 77) u119 119),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,Z3005,Z5097⟩,⟨⟨Z736,(R (R Z6789 u77 77) u119 119),Z736,Z736⟩,⟨(R u112 Z2073 112),Z7626,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u112 (R u96 Z3306 96) 112),Z5309⟩,⟨⟨(R u32 Z1209 32),(R Z6992 u70 70),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2360 48),(R Z7851 u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3617,Z5744⟩,⟨⟨(R u32 Z1521 32),(R (R Z7147 u71 71) u101 101),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u116 Z2674 116),Z3876,(R Z6052 u70 70)⟩⟩,⟨⟨⟨(R u10 Z472 10),Z6558,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z7493 u101 101),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z3075,Z5143⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6810 u101 101),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z2188 u74 74),(R (R Z7707 u89 89) u101 101),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3352,Z5483⟩,⟨⟨(R u10 Z1315 10),(R Z7035 u70 70),(R u10 Z1315 10),(R u10 Z1315 10)⟩,(R u112 Z2434 112),Z3670,Z5813⟩,⟨⟨(R u32 Z1582 32),(R Z7306 u77 77),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2776,Z4779,(R Z6130 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z6292,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u96 Z1652 96),(R Z7408 u77 77),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R Z2866 u52 52),Z4930⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R Z6628 u101 101),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1977,(R Z7557 u119 119),Z1977,Z1977⟩,Z3158,Z5203⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6852 u119 119),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u48 Z2260 48),Z7760,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3434,Z5618⟩,⟨⟨(R Z1407 u89 89),(R (R Z7096 u71 71) u89 89),(R Z1407 u89 89),(R Z1407 u89 89)⟩,(R u112 Z2482 112),Z3823,Z5864⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z6372 u101 101),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R Z1759 u97 97),(R (R (R Z7440 u77 77) u89 89) u119 119),(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2985,Z5064⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z6739 u71 71),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u48 Z2041 48),(R Z7597 u101 101),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3228,Z5266⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),(R Z6950 u70 70),(R u85 (R u69 Z1076 69) 85),(R u85 (R u69 Z1076 69) 85)⟩,⟨(R u41 Z2312 41),Z7794,(R u41 Z2312 41),(R u41 Z2312 41)⟩,Z3528,Z5706⟩,⟨⟨(R u96 Z1456 96),(R (R Z7129 u71 71) u101 101),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u113 Z2558 113),Z3862,Z6012⟩⟩,⟨⟨⟨Z353,(R Z6500 u89 89),Z353,Z353⟩,⟨(R Z1844 u52 52),(R (R (R Z7464 u77 77) u101 101) u119 119),(R Z1844 u52 52),(R Z1844 u52 52)⟩,Z3026,Z5116⟩,⟨⟨Z740,Z6793,Z740,Z740⟩,⟨Z2136,Z7630,Z2136,Z2136⟩,Z3319,Z5414⟩,⟨⟨(R u32 Z1219 32),(R (R Z7001 u70 70) u101 101),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2364 48),Z3632,Z5752⟩,⟨⟨(R u32 Z1532 32),(R (R Z7151 u71 71) u101 101),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u116 (R Z2678 u115 115) 116),Z3880,(R (R Z6070 u70 70) u101 101)⟩⟩,⟨⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z6568,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨Z1930,(R (R Z7514 u89 89) u101 101),Z1930,Z1930⟩,(R u116 Z3092 116),Z5147⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z6816,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u41 Z2205 41),(R (R Z7711 u89 89) u101 101),(R u41 Z2205 41),(R u41 Z2205 41)⟩,Z3380,Z5501⟩,⟨⟨(R u10 Z1327 10),(R (R Z7069 u71 71) u77 77),(R u10 Z1327 10),(R u10 Z1327 10)⟩,(R u48 Z2457 48),Z3701,Z5819⟩,⟨⟨(R u96 Z1605 96),Z7331,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R Z2781 u117 117),Z4854,(R Z6136 u71 71)⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z6310 u77 77),Z141,Z141⟩,⟨(R u96 Z1656 96),(R Z7413 u77 77),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u113 Z2924 113),Z5005⟩,⟨⟨Z565,Z6686,Z565,Z565⟩,⟨Z1992,(R Z7578 u89 89),Z1992,Z1992⟩,Z3179,Z5240⟩,⟨⟨(R Z1015 u52 52),(R (R Z6859 u101 101) u119 119),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u112 Z2275 112),(R Z7765 u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3447,Z5631⟩,⟨⟨(R u32 Z1420 32),(R Z7102 u71 71),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2487 112),Z3829,Z5870⟩⟩,⟨⟨⟨Z262,Z6400,Z262,Z262⟩,⟨Z1765,(R Z7444 u77 77),Z1765,Z1765⟩,Z2993,Z5068⟩,⟨⟨(R u10 Z678 10),(R Z6746 u71 71),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u48 Z2048 48),Z7603,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3261 u119 119),Z5280⟩,⟨⟨Z1114,(R Z6962 u70 70),Z1114,Z1114⟩,⟨(R (R Z2342 u101 101) u105 105),(R Z7809 u101 101),(R (R Z2342 u101 101) u105 105),(R (R Z2342 u101 101) u105 105)⟩,Z3559,Z5720⟩,⟨⟨Z1472,(R Z7135 u71 71),Z1472,Z1472⟩,(R u51 (R u49 Z2589 49) 51),Z3868,Z6020⟩⟩,⟨⟨⟨Z359,(R (R Z6518 u89 89) u119 119),Z359,Z359⟩,⟨(R u116 Z1850 116),(R Z7480 u77 77),(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z3032,Z5127⟩,⟨⟨(R (R Z774 u71 71) u77 77),(R Z6798 u101 101),(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨(R u10 Z2156 10),(R (R Z7689 u89 89) u101 101),(R u10 Z2156 10),(R u10 Z2156 10)⟩,Z3326,Z5429⟩,⟨⟨(R u96 Z1236 96),(R Z7007 u70 70),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2404 48),Z3639,Z5794⟩,⟨⟨(R u96 Z1546 96),(R Z7172 u71 71),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2749,Z4744,(R Z6094 u70 70)⟩⟩,⟨⟨⟨Z519,Z6584,Z519,Z519⟩,⟨Z1942,(R Z7523 u101 101),Z1942,Z1942⟩,Z3109,Z5163⟩,⟨⟨Z920,(R (R Z6831 u89 89) u101 101),Z920,Z920⟩,⟨Z2233,(R (R Z7729 u89 89) u119 119),Z2233,Z2233⟩,Z3393,Z5555⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R (R (R Z7078 u71 71) u77 77) u119 119),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R u48 Z2467 48),Z3716,Z5827⟩,⟨⟨(R u32 Z1628 32),(R Z7358 u119 119),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R Z2785 u117 117),Z4869,(R (R Z6156 u71 71) u119 119)⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z6330 u77 77),Z161,Z161⟩,⟨Z1723,(R (R Z7419 u77 77) u119 119),Z1723,Z1723⟩,Z2959,Z5053⟩,⟨⟨Z616,(R Z6700 u119 119),Z616,Z616⟩,⟨(R (R Z2024 u101 101) u119 119),(R Z7585 u89 89),(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,Z3184,Z5258⟩,⟨⟨(R u116 Z1024 116),Z6883,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z2295,(R Z7774 u101 101),Z2295,Z2295⟩,Z3465,Z5646⟩,⟨⟨(R u32 Z1431 32),(R Z7106 u71 71),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u116 (R u113 Z2550 113) 116),Z3842,(R Z5879 u70 70)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z6420 u101 101),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u51 Z1785 51),(R Z7451 u77 77),(R u51 Z1785 51),(R u51 Z1785 51)⟩,Z2997,Z5072⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z6769,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u112 Z2064 112),(R Z7609 u101 101),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u48 (R u32 Z3280 32) 48),Z5303⟩,⟨⟨(R u85 Z1128 85),(R Z6970 u70 70),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u48 Z2349 48),(R (R Z7814 u101 101) u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3596,Z5730⟩,⟨⟨Z1485,(R (R Z7141 u71 71) u119 119),Z1485,Z1485⟩,(R u116 Z2670 116),Z3872,(R Z6038 u70 70)⟩⟩,⟨⟨⟨Z379,(R Z6540 u101 101),Z379,Z379⟩,⟨(R u116 Z1860 116),(R Z7486 u77 77),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R Z3047 u115 115),Z5139⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6805,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z2184 u74 74) u105 105),(R (R Z7697 u89 89) u101 101),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,Z3333,Z5459⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z7028 u70 70),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u48 Z2408 48),Z3661,Z5807⟩,⟨⟨(R u32 Z1574 32),(R Z7298 u77 77),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R (R Z2759 u50 50) u53 53),Z4761,(R (R Z6110 u71 71) u77 77)⟩⟩,⟨⟨⟨Z530,Z6596,Z530,Z530⟩,⟨Z1950,(R Z7535 u119 119),Z1950,Z1950⟩,(R (R Z3130 u53 53) u57 57),Z5178⟩,⟨⟨Z936,(R Z6840 u101 101),Z936,Z936⟩,⟨(R Z2238 u105 105),Z7738,(R Z2238 u105 105),(R Z2238 u105 105)⟩,Z3399,Z5561⟩,⟨⟨Z1360,(R (R Z7084 u71 71) u89 89),Z1360,Z1360⟩,(R u112 Z2474 112),Z3760,Z5832⟩,⟨⟨(R u32 Z1642 32),(R Z7376 u101 101),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2796,Z4878,Z6254⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18430 ok18430)
