import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def s30050 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3441021) (lf 1138823) (lf 1138823)) (node (lf 11879686313) (lf 9150485880549023481910) (lf 11879686313) (lf 11879686313)) (node (lf 64327135158293) (lf 1157560360539963508) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827109511223) (lf 9076743930354720194596) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7600770206283894702214) (lf 6862891440528599253016) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 67624059232283) (lf 9298239996915272777818) (lf 67624059232283) (lf 67624059232283)) (node (lf 104576584825608357357961242) (lf 7748542316153569624078) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419804) (lf 8707809069770579001418) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 34636696870935) (lf 8043708243428550230044) (lf 34636696870935) (lf 34636696870935)) (node (lf 499745) (lf 141301337702420) (lf 499745) (lf 499745)) (node (lf 1826977) (lf 1098987168514752532) (lf 1826977) (lf 1826977)) (lf 3195163)) (node (node (lf 15637749925) (lf 8855256902879259574312) (lf 15637749925) (lf 15637749925)) (node (lf 1053955576194228362) (lf 1125990077601628196) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 13429788193594314408012) (lf 6272640667264605274138) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3391821))) (node (node (node (lf 11342651527) (lf 8043465042451602014224) (lf 11342651527) (lf 11342651527)) (node (lf 11363716799950966136868) (lf 8043699252721969889338) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 47834326425623) (lf 6051207674188580175886) (lf 47834326425623) (lf 47834326425623)) (node (lf 1117028512710705334) (lf 8707755006783841157158) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 3557007381) (lf 9298140881439586730008) (lf 3557007381) (lf 3557007381)) (node (lf 16845856923) (lf 134151224172660) (lf 16845856923) (lf 16845856923)) (node (lf 6241869909) (lf 9224480000436622770190) (lf 6241869909) (lf 6241869909)) (lf 115457138711704186634616894)) (node (node (lf 270365) (lf 8043555122140730982430) (lf 270365) (lf 270365)) (node (lf 2105521) (lf 1157540563022135318) (lf 2105521) (lf 2105521)) (node (lf 2023655) (lf 6051225692985136201750) (lf 2023655) (lf 2023655)) (lf 3260711)) (node (node (lf 1417261) (lf 8855401018067335692328) (lf 1417261) (lf 1417261)) (node (lf 15906611405) (lf 1157562554328760358) (lf 15906611405) (lf 15906611405)) (node (lf 1135037413930401964) (lf 7453376403172240179226) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3408225))) (node (node (node (lf 10403045515) (lf 8855148803294062952464) (lf 10403045515) (lf 10403045515)) (node (lf 12416639143) (lf 9371864833728054919240) (lf 12416639143) (lf 12416639143)) (node (lf 8191327264458147414166) (lf 6272631653468280750094) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854497302006923448) (lf 9003056034351061729318) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10330428900450345598996) (lf 8043492070646436053020) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12685058221) (lf 1157516373229092878) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 945840589646282772) (lf 14832803997) (lf 14832803997)) (lf 2105593)) (node (node (lf 1368103) (lf 7379535385880762466334) (lf 1368103) (lf 1368103)) (node (lf 127007486189767) (lf 1157516374034399258) (lf 127007486189767) (lf 127007486189767)) (node (lf 136905372803273) (lf 7453232285785140805654) (lf 136905372803273) (lf 136905372803273)) (lf 3391797)) (node (node (lf 15906250925) (lf 9371864818334892130348) (lf 15906250925) (lf 15906250925)) (node (lf 13893165199) (lf 1157552660871446598) (lf 13893165199) (lf 13893165199)) (node (lf 17114456239) (lf 9224470999834437779482) (lf 17114456239) (lf 17114456239)) (lf 3285391))) (node (node (node (lf 112161730035850) (lf 9297996761853464100880) (lf 112161730035850) (lf 112161730035850)) (node (lf 3825639449) (lf 9298140911126400680014) (lf 3825639449) (lf 3825639449)) (node (lf 14564368585) (lf 9076545759876487626766) (lf 14564368585) (lf 14564368585)) (node (lf 140204578791643) (lf 9076707904856236048426) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 102815008776331) (lf 6863008536317934354460) (lf 102815008776331) (lf 102815008776331)) (node (lf 8523341855) (lf 1157559254183215118) (lf 8523341855) (lf 8523341855)) (node (lf 17114587355) (lf 1044926379994693652) (lf 17114587355) (lf 17114587355)) (lf 3293455)) (node (node (lf 57727649128487) (lf 9298086841542593069086) (lf 57727649128487) (lf 57727649128487)) (node (lf 1646791) (lf 1157559254988521498) (lf 1646791) (lf 1646791)) (node (lf 1941739) (lf 9076689879462610255894) (lf 1941739) (lf 1941739)) (lf 3162439)) (node (node (lf 11745452199) (lf 8855401021365870575662) (lf 11745452199) (lf 11745452199)) (node (lf 14027432081) (lf 1126010968322555978) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867093) (lf 9076563786369625047076) (lf 68727597867093) (lf 68727597867093)) (lf 3342711)))) (node (node (node (node (lf 1237127) (lf 3359103) (lf 1237127) (lf 1237127)) (node (lf 16174686377) (lf 8043744286519220420662) (lf 16174686377) (lf 16174686377)) (node (lf 16443416787) (lf 693632409685622798) (lf 16443416787) (lf 16443416787)) (node (lf 1684415537923153974) (lf 9224471005331995918372) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1187857) (lf 6862900447727854010392) (lf 1187857) (lf 1187857)) (node (lf 67623924883483) (lf 9372081016405773746266) (lf 67623924883483) (lf 67623924883483)) (node (lf 122610245066955) (lf 8560235084195285319694) (lf 122610245066955) (lf 122610245066955)) (lf 114852675792886373586534460)) (node (node (lf 52231030431771) (lf 9150566931048665137180) (lf 52231030431771) (lf 52231030431771)) (node (lf 96718788214909369626001440) (lf 725164212468531222) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105561) (lf 1044946171204288532) (lf 2105561) (lf 2105561)) (lf 3375389)) (node (node (lf 32438747504683) (lf 8043618178033072422952) (lf 32438747504683) (lf 32438747504683)) (node (lf 59928820162635) (lf 891803996489564198) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104396091627) (lf 8560036932408750424090) (lf 139104396091627) (lf 139104396091627)) (lf 3195219))) (node (node (node (lf 13490135185) (lf 6420169578360718196752) (lf 13490135185) (lf 13490135185)) (node (lf 16443187381) (lf 8043735281518988918842) (lf 16443187381) (lf 16443187381)) (node (lf 65426780905495) (lf 9002686725987477143566) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440393817) (lf 7748542329347709157414) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 47830836387863) (lf 9372080980121890029592) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124077) (lf 78073982779406) (lf 4094124077) (lf 4094124077)) (node (lf 6241820749) (lf 765694402843820052) (lf 6241820749) (lf 6241820749)) (lf 140204578889919)) (node (node (lf 1319069) (lf 8855220868584682405918) (lf 1319069) (lf 1319069)) (node (lf 14228750536) (lf 1098966829831716886) (lf 14228750536) (lf 14228750536)) (node (lf 16577781927) (lf 9224065673668950442006) (lf 16577781927) (lf 16577781927)) (lf 3506473)) (node (node (lf 11068532865974057410602) (lf 9371927866530652176424) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 44535523139655) (lf 1157536166317735978) (lf 44535523139655) (lf 44535523139655)) (node (lf 17114734823) (lf 9076689881661633511450) (lf 17114734823) (lf 17114734823)) (lf 3514795))) (node (node (node (lf 13624369291) (lf 7895981161854204739600) (lf 13624369291) (lf 13624369291)) (node (lf 12819292327) (lf 9150548940839411433544) (lf 12819292327) (lf 12819292327)) (node (lf 5973401673) (lf 8560027918612425900046) (lf 5973401673) (lf 5973401673)) (node (lf 69827377979483) (lf 9224471006431507546150) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 12416393367) (lf 9371657643955939688476) (lf 12416393367) (lf 12416393367)) (node (lf 16980091053) (lf 1157533965415399438) (lf 16980091053) (lf 16980091053)) (node (lf 1826911) (lf 1107970178647539732) (lf 1826911) (lf 1826911)) (lf 3252619)) (node (node (lf 161631833538599) (lf 7896044219945569435678) (lf 161631833538599) (lf 161631833538599)) (node (lf 1035945575865450695) (lf 891801247240732698) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1117024664621465800) (lf 9076545764274534137878) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3359035)) (node (node (lf 15906349229) (lf 9372026947921477763116) (lf 15906349229) (lf 15906349229)) (node (lf 5436465169) (lf 1107994370789785670) (lf 5436465169) (lf 5436465169)) (node (lf 1144046262452601006) (lf 7748380198661611896868) (lf 1144046262452601006) (lf 1144046262452601006)) (lf 3482023))) (node (node (node (lf 43432789811215) (lf 9298077826646756917264) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639513) (lf 9372081009808703979598) (lf 8120639513) (lf 8120639513)) (node (lf 1794139) (lf 7748398200965493506062) (lf 1794139) (lf 1794139)) (node (lf 1144052860663447738) (lf 9076861027243566923818) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 981871590655615114) (lf 7527109337371195686940) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 17114325179) (lf 1157562552718147598) (lf 17114325179) (lf 17114325179)) (node (lf 14967038111) (lf 891806189405683732) (lf 14967038111) (lf 14967038111)) (lf 3457297)) (node (node (lf 10920940896786848227364) (lf 9298122870339612098590) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 15638143177) (lf 1157562553523453978) (lf 15638143177) (lf 15638143177)) (node (lf 2056427) (lf 8560235088593331830806) (lf 2056427) (lf 2056427)) (lf 3293511)) (node (node (lf 11745419407) (lf 9298239972726016966702) (lf 11745419407) (lf 11745419407)) (node (lf 1522266157846528083) (lf 1108000967859552338) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1675405039931916340) (lf 8560181053094384680996) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3449251)))) (node (node (node (node (lf 11208351879) (lf 3473791) (lf 11208351879) (lf 11208351879)) (node (lf 1491124) (lf 9371927874227233570870) (lf 1491124) (lf 1491124)) (node (lf 1761367) (lf 891790796242714638) (lf 1761367) (lf 1761367)) (node (lf 140204444672215) (lf 7748398214159633039398) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1225023082331373585) (lf 8855148807692109463576) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 12685107371) (lf 9372081032898448162936) (lf 12685107371) (lf 12685107371)) (node (lf 138003676356763) (lf 8707908115977032499214) (lf 138003676356763) (lf 138003676356763)) (lf 9445872513900345131228)) (node (node (lf 86441664369572614550798350) (lf 9372026939125384740892) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1548473) (lf 1157516373765963798) (lf 1548473) (lf 1548473)) (node (lf 9445732885817342951584) (lf 1126010965704917012) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3359007)) (node (node (lf 1342130966965354539) (lf 9371783751342576058408) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 14027432139) (lf 945847192018108454) (lf 14027432139) (lf 14027432139)) (node (lf 139104127639725) (lf 9224119719063502241818) (lf 139104127639725) (lf 139104127639725)) (lf 3342675))) (node (node (node (lf 109961364504710) (lf 7600761199080276983824) (lf 109961364504710) (lf 109961364504710)) (node (lf 134702591025317) (lf 9298140900131284402234) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976631495) (lf 6272586617472006963214) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955258445950812216) (lf 9076707902657212792870) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1252047979033116695) (lf 6641539521041959993372) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8389107765) (lf 693632410155433998) (lf 8389107765) (lf 8389107765)) (node (lf 6241755165) (lf 1062931982679457812) (lf 6241755165) (lf 6241755165)) (lf 9445881521099733975230)) (node (node (lf 29140078370853) (lf 8043591150937750011934) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 1125988427595989014) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 7453223278585886048278) (lf 66528037642281) (lf 66528037642281)) (lf 3244331)) (node (node (lf 130304007577771) (lf 9372062974519473537064) (lf 130304007577771) (lf 130304007577771)) (node (lf 52232104534031) (lf 1157554858015686698) (lf 52232104534031) (lf 52232104534031)) (node (lf 17114734767) (lf 8707773014585280905242) (lf 17114734767) (lf 17114734767)) (lf 3228003))) (node (node (node (lf 13758603403) (lf 8043564121643404345360) (lf 13758603403) (lf 13758603403)) (node (lf 16577388711) (lf 9372081006510169096264) (lf 16577388711) (lf 16577388711)) (node (lf 5973385241) (lf 9224110705267177717774) (lf 5973385241) (lf 5973385241)) (node (lf 13946306041455445885018) (lf 8560181056392919564330) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 32437673631771) (lf 8043555121041219354652) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341807) (lf 945844441963970574) (lf 4228341807) (lf 4228341807)) (node (lf 6376087583) (lf 891802890870751252) (lf 6376087583) (lf 6376087583)) (lf 3416479)) (node (node (lf 100617059360903) (lf 9297996769550045495326) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035945575865442438) (lf 1157536165243994138) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1117024664621220008) (lf 8707628897198181531670) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3350935)) (node (node (lf 26941189349391) (lf 7896026214343152943150) (lf 26941189349391) (lf 26941189349391)) (node (lf 7583965257) (lf 945866983227408458) (lf 7583965257) (lf 7583965257)) (node (lf 13577380161132188794928) (lf 9076545771971115532324) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3195253))) (node (node (node (lf 1216014783430656015) (lf 8043735258429244735504) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16711622839) (lf 8855419057754612645974) (lf 16711622839) (lf 16711622839)) (node (lf 67626206978075) (lf 9076563774274997141518) (lf 67626206978075) (lf 67626206978075)) (node (lf 2072701) (lf 7748542346939895201862) (lf 2072701) (lf 2072701))) (node (node (lf 33537051025429) (lf 8043618171436002656284) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819226783) (lf 91262015512596) (lf 12819226783) (lf 12819226783)) (node (lf 778321) (lf 1062942977795899412) (lf 778321) (lf 778321)) (lf 3293463)) (node (node (lf 128104447402149) (lf 9371927861033094037534) (lf 128104447402149) (lf 128104447402149)) (node (lf 50033081294923) (lf 1157518573728776228) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250155) (lf 7305649328194964455450) (lf 16846250155) (lf 16846250155)) (lf 3490121)) (node (node (lf 7583703087) (lf 9371765743541136310324) (lf 7583703087) (lf 7583703087)) (node (lf 120410953392339) (lf 1157559260223012968) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641074869) (lf 9224263839749136498724) (lf 136905641074869) (lf 136905641074869)) (lf 3187075)))) (node (node (node (node (lf 13356032135) (lf 6346364587667236257808) (lf 13356032135) (lf 13356032135)) (node (lf 64325255864341) (lf 9372080996614564446262) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426915254343) (lf 1062927584632930318) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204310192311) (lf 9224137740059081523238) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 29139004497941) (lf 8043618169236979400728) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819325083) (lf 91270270689318) (lf 12819325083) (lf 12819325083)) (node (lf 9224371956933029675210) (lf 9076861011850404134926) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 9445872510601273245884)) (node (node (lf 8191210140627843104910) (lf 8043537107742221467678) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1515697) (lf 1157533965952270358) (lf 1515697) (lf 1515697)) (node (lf 1908967) (lf 1126015363751493652) (lf 1908967) (lf 1908967)) (lf 3195173)) (node (node (lf 1053944579064430763) (lf 9371846801737359360040) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14832738507) (lf 1157554857747251238) (lf 14832738507) (lf 14832738507)) (node (lf 139104127393965) (lf 8707628899397204787226) (lf 139104127393965) (lf 139104127393965)) (lf 3359067))) (node (node (node (lf 1171595) (lf 9297861653864642740240) (lf 1171595) (lf 1171595)) (node (lf 65425170161703) (lf 9372026955618059157562) (lf 65425170161703) (lf 65425170161703)) (node (lf 118211661586583) (lf 9002704740385986658318) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775456441) (lf 9002956955159259398182) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 963857191877664902) (lf 7526983236581629083676) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12685107381) (lf 738668406630522894) (lf 12685107381) (lf 12685107381)) (node (lf 16980353243) (lf 747682203089190932) (lf 16980353243) (lf 16980353243)) (lf 1056889)) (node (node (lf 98967590600869) (lf 8043600158137004769310) (lf 98967590600869) (lf 98967590600869)) (node (lf 179225630408775) (lf 738675009941438490) (lf 179225630408775) (lf 179225630408775)) (node (lf 1621361844068098088) (lf 9076536757075279380502) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3391789)) (node (node (lf 130304812884139) (lf 9371729710346070769708) (lf 130304812884139) (lf 130304812884139)) (node (lf 14966972619) (lf 1157562554597195818) (lf 14966972619) (lf 14966972619)) (node (lf 15772278959) (lf 8560235090792355086362) (lf 15772278959) (lf 15772278959)) (lf 3178857))) (node (node (node (lf 13758734493) (lf 9371765723749927010320) (lf 13758734493) (lf 13758734493)) (node (lf 9076653869361651826838) (lf 9372081008709192351820) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384981) (lf 7748380186566983991310) (lf 14564384981) (lf 14564384981)) (node (lf 140204713140443) (lf 7748542331546732412970) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1270064574955225115) (lf 7600842270470639566876) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 4228309023) (lf 1044923633766301710) (lf 4228309023) (lf 4228309023)) (node (lf 6375989279) (lf 765703198936973332) (lf 6375989279) (lf 6375989279)) (lf 3547567)) (node (node (lf 1035927981128999046) (lf 8043699237328807100446) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1477237858288402505) (lf 1157552657918656538) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 7315742763) (lf 7453376400973216923670) (lf 7315742763) (lf 7315742763)) (lf 3473729)) (node (node (lf 11142112670088899641358) (lf 9371783754641110941742) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027448521) (lf 1157554860163170378) (lf 14027448521) (lf 14027448521)) (node (lf 16175177937) (lf 7748398213060121411620) (lf 16175177937) (lf 16175177937)) (lf 3211639))) (node (node (node (lf 113811198697611) (lf 9371927853336512643088) (lf 113811198697611) (lf 113811198697611)) (node (lf 12416524441) (lf 9372026971011221946454) (lf 12416524441) (lf 12416524441)) (node (lf 67626072694859) (lf 8560181040999756775438) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727732019293) (lf 8560235114981610897478) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14832345243) (lf 9371783744745506291740) (lf 14832345243) (lf 14832345243)) (node (lf 516145) (lf 141298653020180) (lf 516145) (lf 516145)) (node (lf 106390194915959185433296928) (lf 909835981346619412) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3424537)) (node (node (lf 128105521160359) (lf 9298275992726942973982) (lf 128105521160359) (lf 128105521160359)) (node (lf 1486246157188956235) (lf 1157540563961659428) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 68727060930637) (lf 8707601877799440515098) (lf 68727060930637) (lf 68727060930637)) (lf 3244363)) (node (node (lf 7583703081) (lf 9372026952319524274228) (lf 7583703081) (lf 7583703081)) (node (lf 14631485651) (lf 1157559260491448428) (lf 14631485651) (lf 14631485651)) (node (lf 136355885252788) (lf 9076707901557701165092) (lf 136355885252788) (lf 136355885252788)) (lf 3309947))))) (node (node (node (node (node (lf 1130630) (lf 3473789) (lf 1130630) (lf 1130630)) (node (lf 11879686289) (lf 9371846809433940754486) (lf 11879686289) (lf 11879686289)) (node (lf 12544308438262711230484) (lf 1157562559563251828) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 66528440148023) (lf 9224317882944665042980) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7600842263877932630150) (lf 8043483061248158040088) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34638576050203) (lf 9372026973210245202010) (lf 34638576050203) (lf 34638576050203)) (node (lf 121510733439179) (lf 8707773007988211138574) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419772) (lf 9224317903835385970762) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 52228882915351) (lf 8043735265026314502172) (lf 52228882915351) (lf 52228882915351)) (node (lf 466993) (lf 141302814277652) (lf 466993) (lf 466993)) (node (lf 1810649) (lf 1107994367903711252) (lf 1810649) (lf 1810649)) (lf 3244315)) (node (node (lf 15637881001) (lf 9150404808059149271080) (lf 15637881001) (lf 15637881001)) (node (lf 1053962173263995018) (lf 1157562554194542628) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 13429788193594314407980) (lf 7305658335394219212826) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3457357))) (node (node (node (lf 13490135175) (lf 9297843639466133225488) (lf 13490135175) (lf 13490135175)) (node (lf 11363716799950966136852) (lf 9371864826031473524794) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 65426781003799) (lf 6124994650483552600078) (lf 65426781003799) (lf 65426781003799)) (node (lf 1144050110474928310) (lf 9002902911963730853926) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 5704687637) (lf 9371927857734559154200) (lf 5704687637) (lf 5704687637)) (node (lf 138001260044443) (lf 137449759055994) (lf 138001260044443) (lf 138001260044443)) (node (lf 6241869901) (lf 693636807732150292) (lf 6241869901) (lf 6241869901)) (lf 14093889002893577273406)) (node (node (lf 270361) (lf 6862972508620426952734) (lf 270361) (lf 270361)) (node (lf 2105505) (lf 1044923634303172630) (lf 2105505) (lf 2105505)) (node (lf 1892551) (lf 7305604289999667413014) (lf 1892551) (lf 1892551)) (lf 3309863)) (node (node (lf 59926403964965) (lf 9150548923247225389096) (lf 59926403964965) (lf 59926403964965)) (node (lf 1810637) (lf 891806195512819754) (lf 1810637) (lf 1810637)) (node (lf 1135039063399170220) (lf 7748524308352129875994) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3440993))) (node (node (node (lf 11476787339) (lf 9297870661063897497616) (lf 11476787339) (lf 11476787339)) (node (lf 12416639127) (lf 8855365006862502707272) (lf 12416639127) (lf 12416639127)) (node (lf 9076798002144061571222) (lf 7305649321597894688782) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854496202495295672) (lf 9003074048749571244070) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 84628054252200188107210772) (lf 8855148809891132719132) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685058205) (lf 765700456868823054) (lf 12685058205) (lf 12685058205)) (node (lf 16980353229) (lf 1044919782924828692) (lf 16980353229) (lf 16980353229)) (lf 2105585)) (node (node (lf 30239724216359) (lf 7527109338470707314718) (lf 30239724216359) (lf 30239724216359)) (node (lf 113812943986823) (lf 765700457674129434) (lf 113812943986823) (lf 113812943986823)) (node (lf 136905372803241) (lf 7748380190965030502422) (lf 136905372803241) (lf 136905372803241)) (lf 3424565)) (node (node (lf 12684992677) (lf 8855364991469339918380) (lf 12684992677) (lf 12684992677)) (node (lf 8191291231262545068174) (lf 1062958374515998790) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144046262452797646) (lf 6272640672762163413028) (lf 1144046262452797646) (lf 1144046262452797646)) (lf 3408241))) (node (node (node (lf 112161730035856) (lf 9371783738148436525072) (lf 112161730035856) (lf 112161730035856)) (node (lf 8120639541) (lf 9150666037728258162766) (lf 8120639541) (lf 8120639541)) (node (lf 16711885013) (lf 9224119712466432475150) (lf 16711885013) (lf 16711885013)) (node (lf 140204578791611) (lf 9224281857446180896810) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 120409073901723) (lf 8043600157037493141532) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325111) (lf 1107974028549603342) (lf 12819325111) (lf 12819325111)) (node (lf 14967070879) (lf 1062940778772611092) (lf 14967070879) (lf 14967070879)) (lf 3375377)) (node (node (lf 57728185999399) (lf 8043735266125826129950) (lf 57728185999399) (lf 57728185999399)) (node (lf 15638012103) (lf 1107974029354909722) (lf 15638012103) (lf 15638012103)) (node (lf 16846266603) (lf 9224263832052555104278) (lf 16846266603) (lf 16846266603)) (lf 3211591)) (node (node (lf 12819226795) (lf 9150548926545760272430) (lf 12819226795) (lf 12819226795)) (node (lf 16174948553) (lf 1157562556744679498) (lf 16174948553) (lf 16174948553)) (node (lf 68727597867061) (lf 9224137738959569895460) (lf 68727597867061) (lf 68727597867061)) (lf 3375481)))) (node (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (node (lf 16174686353) (lf 8855401025763917086774) (lf 16174686353) (lf 16174686353)) (node (lf 16443449557) (lf 738668406630416398) (lf 16443449557) (lf 16443449557)) (node (lf 1684412239320891446) (lf 9224480012531250675748) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1225023081257508878) (lf 7600770210677578252312) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 11584834534455803985946) (lf 9298276037806919712880) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 138003676356819) (lf 8707809036785230168078) (lf 138003676356819) (lf 138003676356819)) (lf 139105067245805)) (node (node (lf 34636696838159) (lf 9298140883638609985564) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564857) (lf 1157509776696098838) (lf 1564857) (lf 1564857)) (node (lf 1777825) (lf 1062960569982205972) (lf 1777825) (lf 1777825)) (lf 3391773)) (node (node (lf 1342104577880981547) (lf 8855274917277769089064) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 59929625469003) (lf 1157533967026012198) (lf 59929625469003) (lf 59929625469003)) (node (lf 132507057873101) (lf 8707610884998695272474) (lf 132507057873101) (lf 132507057873101)) (lf 3227987))) (node (node (node (lf 13490266257) (lf 6641530507245635469328) (lf 13490266257) (lf 13490266257)) (node (lf 12685058213) (lf 8043744288718243676218) (lf 12685058213) (lf 12685058213)) (node (lf 103367511432038939215151126) (lf 9224047654872394416142) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440295513) (lf 8560199068592405823526) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 47832447000599) (lf 6198817663272125448220) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124061) (lf 141296773791758) (lf 4094124061) (lf 4094124061)) (node (lf 8389369941) (lf 891795194289242132) (lf 8389369941) (lf 8389369941)) (lf 17114816735)) (node (node (lf 1319065) (lf 9297942726354516951070) (lf 1319065) (lf 1319065)) (node (lf 1671368) (lf 1157559254720086038) (lf 1671368) (lf 1671368)) (node (lf 15503777959) (lf 6125057705276382412822) (lf 15503777959) (lf 15503777959)) (lf 3522857)) (node (node (lf 11068532865974057410596) (lf 9298239969427482083368) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 44535523139599) (lf 1157540564364312618) (lf 44535523139599) (lf 44535523139599)) (node (lf 16175128783) (lf 9224263834251578359834) (lf 16175128783) (lf 16175128783)) (lf 3539297))) (node (node (node (lf 13624500363) (lf 8043555114444149587984) (lf 13624500363) (lf 13624500363)) (node (lf 12819292311) (lf 9298239987019668127816) (lf 12819292311) (lf 12819292311)) (node (lf 5973401625) (lf 8707601871202370748430) (lf 5973401625) (lf 5973401625)) (node (lf 69827377979451) (lf 9224480013630762303526) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 14563877015) (lf 6862945485923151052828) (lf 14563877015) (lf 14563877015)) (node (lf 16980091037) (lf 909815644944941070) (lf 16980091037) (lf 16980091037)) (node (lf 6376087639) (lf 1125984577425457172) (lf 6376087639) (lf 6376087639)) (lf 3285391)) (node (node (lf 100617059377319) (lf 8043618172535514284062) (lf 100617059377319) (lf 100617059377319)) (node (lf 963883583378350214) (lf 891797397272313882) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1117024664621465768) (lf 9224119716864478986262) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3391803)) (node (node (lf 8707709976289488486564) (lf 9298276000423524368428) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436448841) (lf 1157560357452955718) (lf 5436448841) (lf 5436448841)) (node (lf 1144046262184165550) (lf 8560036937906308562980) (lf 1144046262184165550) (lf 1144046262184165550)) (lf 3506545))) (node (node (node (lf 43433863553039) (lf 9371864802941729341456) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639157) (lf 9150548947436481200212) (lf 12416639157) (lf 12416639157)) (node (lf 51133398278219) (lf 8560054940210190172174) (lf 51133398278219) (lf 51133398278219)) (node (lf 1144052860663316666) (lf 9224434979833511772202) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 981886983952629915) (lf 7600896313666168111132) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819292335) (lf 141297310679060) (lf 12819292335) (lf 12819292335)) (node (lf 17114587343) (lf 909820588183601172) (lf 17114587343) (lf 17114587343)) (lf 3490065)) (node (node (lf 97318121824421) (lf 8855419026968287068190) (lf 97318121824421) (lf 97318121824421)) (node (lf 1777865) (lf 747687708901818404) (lf 1777865) (lf 1777865)) (node (lf 1925323) (lf 9224434968838395494422) (lf 1925323) (lf 1925323)) (lf 3342663)) (node (node (lf 7010555477762724118670) (lf 9372026949020989390894) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 185823237144659) (lf 1157560358258262098) (lf 185823237144659) (lf 185823237144659)) (node (lf 1675407238955171892) (lf 8707755005684329529380) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3473785)))) (node (node (node (node (lf 13355835527) (lf 3506559) (lf 13355835527) (lf 13355835527)) (node (lf 1523892) (lf 9150666024534118629430) (lf 1523892) (lf 1523892)) (node (lf 48934106587207) (lf 909805195020632078) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204444672183) (lf 8707628905994274553894) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1187983) (lf 9297870665461944008728) (lf 1187983) (lf 1187983)) (node (lf 12685107355) (lf 88520216551438) (lf 12685107355) (lf 12685107355)) (node (lf 138003407855819) (lf 9003056021156922195982) (lf 138003407855819) (lf 138003407855819)) (lf 9445872513900345131196)) (node (node (lf 86441664369572614550765582) (lf 9372062967922403770396) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548465) (lf 765700457405693974) (lf 1548465) (lf 1548465)) (node (lf 2900074) (lf 1044950569250865172) (lf 2900074) (lf 2900074)) (lf 3408159)) (node (node (lf 1342130966965370923) (lf 7600959370658021179432) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 14027432139) (lf 1157540564095877158) (lf 14027432139) (lf 14027432139)) (node (lf 139104396091597) (lf 7305676349792728727578) (lf 139104396091597) (lf 139104396091597)) (lf 3391829))) (node (node (node (lf 109962438246534) (lf 7822122127965194256400) (lf 109962438246534) (lf 109962438246534)) (node (lf 1098981675520925860) (lf 9371927876426256826426) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 135804653068499) (lf 7305604285601620901902) (lf 135804653068499) (lf 135804653068499)) (node (lf 113643749955258445145505848) (lf 9224281855247157641254) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 118209782161559) (lf 6715326497336932417564) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094009373) (lf 725164211931660302) (lf 4094009373) (lf 4094009373)) (node (lf 8389369885) (lf 1107967979624251412) (lf 8389369885) (lf 8389369885)) (lf 2105473)) (node (node (lf 3020234789) (lf 8855247890182446678046) (lf 3020234789) (lf 3020234789)) (node (lf 47834058006599) (lf 1157562553255018518) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129453998121) (lf 7748371183765775745046) (lf 62129453998121) (lf 62129453998121)) (lf 3260715)) (node (node (lf 103915460059301) (lf 9372080988917983051816) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448523) (lf 1157559256062263338) (lf 14027448523) (lf 14027448523)) (node (lf 16174932143) (lf 9002920919765170602010) (lf 16174932143) (lf 16174932143)) (lf 3260771))) (node (node (node (lf 13758734475) (lf 6862999522521609830416) (lf 13758734475) (lf 13758734475)) (node (lf 16577388695) (lf 9371927886321861476428) (lf 16577388695) (lf 16577388695)) (node (lf 8120901705) (lf 6272640660667535507470) (lf 8120901705) (lf 8120901705)) (node (lf 13946306041455445884986) (lf 9002902914162754109482) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 50029859676187) (lf 9297933718055750565916) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341791) (lf 945833995731091470) (lf 4228341791) (lf 4228341791)) (node (lf 8523604055) (lf 909817289648668692) (lf 8523604055) (lf 8523604055)) (lf 3449251)) (node (node (lf 819750800968704134) (lf 9371783745845017919518) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1646665) (lf 945844442769276954) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 9002776802378071228438) (lf 1925227) (lf 1925227)) (lf 3375425)) (node (node (lf 34637770743847) (lf 9150404811357684154414) (lf 34637770743847) (lf 34637770743847)) (node (lf 5436416017) (lf 1157540566511796298) (lf 5436416017) (lf 5436416017)) (node (lf 13577380161131920359472) (lf 9224119724561060380708) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3277173))) (node (node (node (lf 1216014783430770703) (lf 9298113855443775946768) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416622761) (lf 9150566962934502342742) (lf 12416622761) (lf 12416622761)) (node (lf 52232909905995) (lf 9224137726864941989902) (lf 52232909905995) (lf 52232909905995)) (node (lf 68727732084845) (lf 8707773038774536716358) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 51129237069845) (lf 8855274910680699322396) (lf 51129237069845) (lf 51129237069845)) (node (lf 17114325167) (lf 91270269943828) (lf 17114325167) (lf 17114325167)) (node (lf 761945) (lf 1098971775351734292) (lf 761945) (lf 761945)) (lf 3326231)) (node (node (lf 11879653543) (lf 9150666011339979096094) (lf 11879653543) (lf 11879653543)) (node (lf 58829979623499) (lf 1157533966891794468) (lf 58829979623499) (lf 58829979623499)) (node (lf 15772246187) (lf 7453223280784909303834) (lf 15772246187) (lf 15772246187)) (lf 3539273)) (node (node (lf 3288702993) (lf 8043618184630142189620) (lf 3288702993) (lf 3288702993)) (node (lf 119861130461395) (lf 1157560359734657128) (lf 119861130461395) (lf 119861130461395)) (node (lf 139104664330421) (lf 7748542328248197529636) (lf 139104664330421) (lf 139104664330421)) (lf 3219847)))) (node (node (node (node (lf 10268844167) (lf 6420151563962208682000) (lf 10268844167) (lf 10268844167)) (node (lf 33538661720085) (lf 8043681238323460374586) (lf 33538661720085) (lf 33538661720085)) (node (lf 65427317907539) (lf 1098956382188765198) (lf 65427317907539) (lf 65427317907539)) (node (lf 135805189939383) (lf 7453376409769309945894) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 46731190542357) (lf 9297996766251510611992) (lf 46731190542357) (lf 46731190542357)) (node (lf 16845889723) (lf 141300800765985) (lf 16845889723) (lf 16845889723)) (node (lf 8191345281055680184474) (lf 9224434964440348983310) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2089087)) (node (node (lf 8191210140627843072142) (lf 9150341752166807830558) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1515681) (lf 909815645481811990) (lf 1515681) (lf 1515681)) (node (lf 16577798375) (lf 1126027458379579412) (lf 16577798375) (lf 16577798375)) (lf 3162407)) (node (node (lf 1053937981860438154) (lf 9371864816135868874792) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15906480331) (lf 1157559255793827878) (lf 15906480331) (lf 15906480331)) (node (lf 1135039063399416012) (lf 9002776804577094483994) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3490139))) (node (node (node (lf 1269899) (lf 6862900443329807499280) (lf 1269899) (lf 1269899)) (node (lf 65424633159703) (lf 9298276008120105762874) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164759) (lf 9076491716680959082510) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641238713) (lf 9076743931454231822374) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 963870386419859607) (lf 7600770212876601507868) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12685107373) (lf 738678859104550926) (lf 12685107373) (lf 12685107373)) (node (lf 14832853149) (lf 765696601867108372) (lf 14832853149) (lf 14832853149)) (lf 1056881)) (node (node (lf 11544101029) (lf 9150404802561591132190) (lf 11544101029) (lf 11544101029)) (node (lf 179226167279687) (lf 1157515274522755098) (lf 179226167279687) (lf 179226167279687)) (node (lf 1621357445551554600) (lf 9224110709665224228886) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3506477)) (node (node (lf 15906218155) (lf 7896026213243641315372) (lf 15906218155) (lf 15906218155)) (node (lf 122609439694991) (lf 909835987185123398) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114652879) (lf 8707809043382299934746) (lf 17114652879) (lf 17114652879)) (lf 3211625))) (node (node (node (lf 94568470151306) (lf 7527109330774125920272) (lf 94568470151306) (lf 94568470151306)) (node (lf 3825655861) (lf 8043744299713359953998) (lf 3825655861) (lf 3825655861)) (node (lf 14564384969) (lf 8560036925811680657422) (lf 14564384969) (lf 14564384969)) (node (lf 140204713140411) (lf 8560199070791429079082) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1270064576834289691) (lf 8043564128240474112028) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8523341879) (lf 1157552657113350158) (lf 8523341879) (lf 8523341879)) (node (lf 8523603999) (lf 891803990382395412) (lf 8523603999) (lf 8523603999)) (lf 3383707)) (node (node (lf 1035927981531652230) (lf 9371864810638310735902) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027399367) (lf 1062938033081122842) (lf 14027399367) (lf 14027399367)) (node (lf 8255266891) (lf 8560181045397803286550) (lf 8255266891) (lf 8255266891)) (lf 3506497)) (node (node (lf 11879702699) (lf 9150485876150976970798) (lf 11879702699) (lf 11879702699)) (node (lf 16174948559) (lf 1157559258209747018) (lf 16174948559) (lf 16174948559)) (node (lf 16175177905) (lf 8560054952304818077732) (lf 16175177905) (lf 16175177905)) (lf 3252619))) (node (node (node (lf 113810124955783) (lf 9372026932528314974224) (lf 113810124955783) (lf 113810124955783)) (node (lf 16711622825) (lf 9372062999808240975958) (lf 16711622825) (lf 16711622825)) (node (lf 50033349713947) (lf 9002902898769591320590) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732019261) (lf 9224317901636362715206) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 990895282853224602) (lf 8043681221830785957916) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1056831) (lf 108862456250388) (lf 1056831) (lf 1056831)) (node (lf 1827037) (lf 945864778902454292) (lf 1827037) (lf 1827037)) (lf 3473689)) (node (node (lf 15637749927) (lf 9372080983420424912926) (lf 15637749927) (lf 15637749927)) (node (lf 1486246157188972619) (lf 1157552658589745188) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 68727060930605) (lf 9002749782979330211866) (lf 68727060930605) (lf 68727060930605)) (lf 3260747)) (node (node (lf 7583703057) (lf 9372080995515052818484) (lf 7583703057) (lf 7583703057)) (node (lf 1744981) (lf 1157560360003092588) (lf 1744981) (lf 1744981)) (node (lf 138554908508340) (lf 9224281854147646013476) (lf 138554908508340) (lf 138554908508340)) (lf 3375485))))) (node (node (node (node (node (lf 303125) (lf 3506557) (lf 303125) (lf 303125)) (node (lf 16174686381) (lf 9371864823832450269238) (lf 16174686381) (lf 16174686381)) (node (lf 14564368595) (lf 1157562559697469558) (lf 14564368595) (lf 14564368595)) (node (lf 69826975031351) (lf 9224434976534976888868) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7600842271574581174410) (lf 9297861658262689251352) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 67624193450027) (lf 9298276025712291807322) (lf 67624193450027) (lf 67624193450027)) (node (lf 138003542139091) (lf 9002920913168100835342) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658288700) (lf 9224434997425697816650) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 34636696870927) (lf 8043744272225569259548) (lf 34636696870927) (lf 34636696870927)) (node (lf 1056825) (lf 141303082745876) (lf 1056825) (lf 1056825)) (node (lf 2105565) (lf 1126008766681628692) (lf 2105565) (lf 2105565)) (lf 3277083)) (node (node (lf 8560118009301034123428) (lf 9371765736944066543656) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1053962173398212746) (lf 765703206922960934) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 13429734148749316948012) (lf 7453232287984164061210) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3490125))) (node (node (node (lf 13490266247) (lf 5829873768000938803216) (lf 13490266247) (lf 13490266247)) (node (lf 93091568025198314593222676) (lf 7896134307331279798330) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65427317907527) (lf 6272568603073497448462) (lf 65427317907527) (lf 65427317907527)) (node (lf 2039929) (lf 9076689888258703278118) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 9150666008041444212760) (lf 1237015) (lf 1237015)) (node (lf 9224227824150619963546) (lf 78067540328462) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389369947) (lf 738672804676943892) (lf 8389369947) (lf 8389369947)) (lf 14093889002893308837950)) (node (node (lf 270353) (lf 7895990176750040891422) (lf 270353) (lf 270353)) (node (lf 9445588753034933305504) (lf 1157552657650221078) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1892519) (lf 7453178242589612261398) (lf 1892519) (lf 1892519)) (lf 3326247)) (node (node (lf 59927477723179) (lf 9371909852132142661672) (lf 59927477723179) (lf 59927477723179)) (node (lf 1941709) (lf 1157533967294447658) (lf 1941709) (lf 1941709)) (node (lf 17114734827) (lf 8560181047596826542106) (lf 17114734827) (lf 17114734827)) (lf 3473761))) (node (node (node (lf 13624270987) (lf 9150341744470226436112) (lf 13624270987) (lf 13624270987)) (node (lf 16577405111) (lf 9150512912042392404040) (lf 16577405111) (lf 16577405111)) (node (lf 9076798002144061472918) (lf 7453223274187839537166) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056315) (lf 9076861025044543668262) (lf 2056315) (lf 2056315))) (node (node (lf 10330573028833030774806) (lf 9150296715071022415900) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16980091061) (lf 1157518572252381198) (lf 16980091061) (lf 16980091061)) (node (lf 14832738461) (lf 1062934181702746132) (lf 14832738461) (lf 14832738461)) (lf 3187075)) (node (node (lf 161631296618535) (lf 7600896314765679738910) (lf 161631296618535) (lf 161631296618535)) (node (lf 127008023060679) (lf 1157518573057687578) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789159081) (lf 8560036930209727168534) (lf 132506789159081) (lf 132506789159081)) (lf 3359031)) (node (node (lf 130304812884133) (lf 9298086849239174463532) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436465229) (lf 1157554859894734918) (lf 5436465229) (lf 5436465229)) (node (lf 1144046262452797614) (lf 7305658340891777351716) (lf 1144046262452797614) (lf 1144046262452797614)) (lf 3441009))) (node (node (node (lf 1171471) (lf 9150485859658302554128) (lf 1171471) (lf 1171471)) (node (lf 3825541145) (lf 9372026966613175435342) (lf 3825541145) (lf 3825541145)) (node (lf 14564368537) (lf 7305676343195658960910) (lf 14564368537) (lf 14564368537)) (node (lf 140204578660539) (lf 8707809052178392956970) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 120409073868939) (lf 9371765730346996776988) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819325103) (lf 1157560353694859278) (lf 12819325103) (lf 12819325103)) (node (lf 14967038159) (lf 1098969576328445972) (lf 14967038159) (lf 14967038159)) (lf 3408145)) (node (node (lf 57727649128485) (lf 8043744273325080887326) (lf 57727649128485) (lf 57727649128485)) (node (lf 15638077641) (lf 1157560354500165658) (lf 15638077641) (lf 15638077641)) (node (lf 15906726091) (lf 9076707893861119770646) (lf 15906726091) (lf 15906726091)) (lf 3227975)) (node (node (lf 11745452175) (lf 9371909855430677545006) (lf 11745452175) (lf 11745452175)) (node (lf 14027399313) (lf 1157552661676752978) (lf 14027399313) (lf 14027399313)) (node (lf 1675407239156768852) (lf 7453376408669798318116) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3408249)))) (node (node (node (node (lf 1630343) (lf 3408255) (lf 1630343) (lf 1630343)) (node (lf 12550856885) (lf 9150548930943806783542) (lf 12550856885) (lf 12550856885)) (node (lf 16443482325) (lf 747675606019375118) (lf 16443482325) (lf 16443482325)) (node (lf 1684415537855774774) (lf 7305676356389798494246) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 10035389090458612408334) (lf 7895918115857467949080) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 11585104751533025091626) (lf 9372063014101892137072) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 122610245066907) (lf 9002956941965119864846) (lf 122610245066907) (lf 122610245066907)) (lf 139105067180253)) (node (node (lf 52231030431767) (lf 9371927859933582409756) (lf 52231030431767) (lf 52231030431767)) (node (lf 1564833) (lf 1157515274254319638) (lf 1564833) (lf 1564833)) (node (lf 2105553) (lf 1098989367538040852) (lf 2105553) (lf 2105553)) (lf 3473693)) (node (node (lf 10994736881380318609451) (lf 9150422822457658785832) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 12249124504285802504266) (lf 909818394999078950) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132507057873069) (lf 9002758790178584969242) (lf 132507057873069) (lf 132507057873069)) (lf 3277139))) (node (node (node (lf 13490266265) (lf 6862891436130552741904) (lf 13490266265) (lf 13490266265)) (node (lf 16443220149) (lf 8855419042361449857082) (lf 16443220149) (lf 16443220149)) (node (lf 119311441748167) (lf 6051225688587089690638) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440295481) (lf 8707773021182350671910) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 47832447049751) (lf 6346391615862070296604) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107771) (lf 725162012908371982) (lf 8389107771) (lf 8389107771)) (node (lf 6241820701) (lf 909809593067159572) (lf 6241820701) (lf 6241820701)) (lf 17114816703)) (node (node (lf 1319057) (lf 6862999530218191224862) (lf 1319057) (lf 1319057)) (node (lf 1736904) (lf 1107974029086474262) (lf 1736904) (lf 1736904)) (node (lf 1908841) (lf 6272631657866327261206) (lf 1908841) (lf 1908841)) (lf 3162411)) (node (node (lf 97318390292645) (lf 9372026945722454507560) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232104534087) (lf 1157552658992398378) (lf 52232104534087) (lf 52232104534087)) (node (lf 16175128751) (lf 7748542322750639390746) (lf 16175128751) (lf 16175128751)) (lf 3162467))) (node (node (node (lf 11611021451) (lf 9297933711458680799248) (lf 11611021451) (lf 11611021451)) (node (lf 16577454263) (lf 9372026963314640552008) (lf 16577454263) (lf 16577454263)) (node (lf 5973385289) (lf 9002749776382260445198) (lf 5973385289) (lf 5973385289)) (node (lf 68727731871803) (lf 7453376411968333201450) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 972878685320454294) (lf 8043537106642709839900) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 9298010295745849426076) (lf 1157536164438687758) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6376087631) (lf 747687700647411732) (lf 6376087631) (lf 6376087631)) (lf 3318163)) (node (node (lf 96218610196615) (lf 8855274911780210950174) (lf 96218610196615) (lf 96218610196615)) (node (lf 1035941177416278150) (lf 1157533966220705818) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1080992019110232232) (lf 7305676347593705472022) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3440955)) (node (node (lf 1433647) (lf 9372062976718496792620) (lf 1433647) (lf 1433647)) (node (lf 7583965261) (lf 1126008769299300422) (lf 7583965261) (lf 7583965261)) (node (lf 1144042963649282222) (lf 8707610890496253411364) (lf 1144042963649282222) (lf 1144042963649282222)) (lf 3539313))) (node (node (node (lf 43433863667727) (lf 8043708236831480463376) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639145) (lf 9372026969911710318676) (lf 12416639145) (lf 12416639145)) (node (lf 51133398278171) (lf 8707628892800135020558) (lf 51133398278171) (lf 51133398278171)) (node (lf 1135045110511911098) (lf 9076897056040585953322) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 981886983818403978) (lf 7822257242551085383708) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12819292319) (lf 88521021014036) (lf 12819292319) (lf 12819292319)) (node (lf 778333) (lf 945849385739436052) (lf 778333) (lf 778333)) (lf 3522833)) (node (node (lf 101716168335525) (lf 9150566932148176764958) (lf 101716168335525) (lf 101716168335525)) (node (lf 1908937) (lf 1157516374705487908) (lf 1908937) (lf 1908937)) (node (lf 1925291) (lf 6125057707475405668378) (lf 1925291) (lf 1925291)) (lf 3424585)) (node (node (lf 3288719401) (lf 9372062977818008420398) (lf 3288719401) (lf 3288719401)) (node (lf 185823505580115) (lf 1157562557281550418) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104933028053) (lf 9002902910864219226148) (lf 139104933028053) (lf 139104933028053)) (lf 3506553)))) (node (node (node (node (lf 11208417415) (lf 3539327) (lf 11208417415) (lf 11208417415)) (node (lf 1523894) (lf 9372026953419035902006) (lf 1523894) (lf 1523894)) (node (lf 65426915254355) (lf 945833992576466958) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905775440055) (lf 9002776811174164250662) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 11879456911) (lf 7600842268271616311320) (lf 11879456911) (lf 11879456911)) (node (lf 16845873339) (lf 10805583892) (lf 16845873339) (lf 16845873339)) (node (lf 120410684874907) (lf 9224416950041839468558) (lf 120410684874907) (lf 120410684874907)) (lf 9445872513900345000124)) (node (node (lf 7010483411371519295630) (lf 9372080982320913285148) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1548449) (lf 1157518572789252118) (lf 1548449) (lf 1548449)) (node (lf 1925351) (lf 1062964968028782612) (lf 1925351) (lf 1925351)) (lf 3490079)) (node (node (lf 102816082665643) (lf 7896107275837910876200) (lf 102816082665643) (lf 102816082665643)) (node (lf 15906480331) (lf 1157552658723962918) (lf 15906480331) (lf 15906480331)) (node (lf 139104396091565) (lf 7748398207562563272730) (lf 139104396091565) (lf 139104396091565)) (lf 3424599))) (node (node (node (lf 109962438312070) (lf 7895909104260166680592) (lf 109962438312070) (lf 109962438312070)) (node (lf 1499191) (lf 9150666026733141884986) (lf 1499191) (lf 1499191)) (node (lf 122609976631447) (lf 7748326143371455447054) (lf 122609976631447) (lf 122609976631447)) (node (lf 113643749955257345633878072) (lf 8560235097389424853030) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 118209782210711) (lf 6862900449926877265948) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107757) (lf 693632416597884942) (lf 8389107757) (lf 8389107757)) (node (lf 14832853205) (lf 1125982378402168852) (lf 14832853205) (lf 14832853205)) (lf 1056895)) (node (node (lf 1315079681447624741) (lf 6863008537417445982238) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1468220762757857351) (lf 738675003700289562) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 66527500509225) (lf 8707601875600417259542) (lf 66527500509225) (lf 66527500509225)) (lf 3309867)) (node (node (lf 11611234469) (lf 8855220876281263800364) (lf 11611234469) (lf 11611234469)) (node (lf 14027448519) (lf 1157560355573907498) (lf 14027448519) (lf 14027448519)) (node (lf 17114685647) (lf 9076707896060143026202) (lf 17114685647) (lf 17114685647)) (lf 3309923))) (node (node (node (lf 11611119761) (lf 8043591143241168617488) (lf 11611119761) (lf 11611119761)) (node (lf 105015642742935) (lf 9372026965513663807564) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973286937) (lf 7305658328797149446158) (lf 5973286937) (lf 5973286937)) (node (lf 13946297033705294348346) (lf 9076689890457726533674) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 50031738724379) (lf 6715398554930970476572) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341883) (lf 1157540562485264398) (lf 8523341883) (lf 8523341883)) (node (lf 6376054815) (lf 1107975676205760532) (lf 6376054815) (lf 6376054815)) (lf 3482023)) (node (node (lf 1035927981531660455) (lf 8043681222930297585694) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 57730333745223) (lf 1157540563290570778) (lf 57730333745223) (lf 57730333745223)) (node (lf 8255283307) (lf 9076563778673043652630) (lf 8255283307) (lf 8255283307)) (lf 3408193)) (node (node (lf 25841409253391) (lf 8043618181331607306286) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583965201) (lf 1157552661139882058) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279994892218925104) (lf 7305676355290286866468) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3342709))) (node (node (node (lf 96216999387271) (lf 8043744265628499492880) (lf 96216999387271) (lf 96216999387271)) (node (lf 12416622745) (lf 9371927891819419615318) (lf 12416622745) (lf 12416622745)) (node (lf 67626341195859) (lf 7453376396575170412558) (lf 67626341195859) (lf 67626341195859)) (node (lf 68727732084829) (lf 9002920943954426413126) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10478164998020239958042) (lf 9150422815860589019164) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 516157) (lf 141298384551956) (lf 516157) (lf 516157)) (node (lf 761937) (lf 1107978974740693012) (lf 761937) (lf 761937)) (lf 3375385)) (node (node (lf 128104984289447) (lf 9298239963929923944478) (lf 128104984289447) (lf 128104984289447)) (node (lf 1486237360290627659) (lf 909817295487451172) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1941613) (lf 7748371185964799000602) (lf 1941613) (lf 1941613)) (lf 3162443)) (node (node (lf 7583703085) (lf 9371864822732938641460) (lf 7583703085) (lf 7583703085)) (node (lf 14363033811) (lf 1126027460996972648) (lf 14363033811) (lf 14363033811)) (node (lf 138555110105300) (lf 8707773020082839044132) (lf 138555110105300) (lf 138555110105300)) (lf 3244411)))) (node (node (node (node (lf 11342585991) (lf 6862873421732043227152) (lf 11342585991) (lf 11342585991)) (node (lf 64325524299797) (lf 8855337977568157040698) (lf 64325524299797) (lf 64325524299797)) (node (lf 52232641470487) (lf 1107963581577723918) (lf 52232641470487) (lf 52232641470487)) (node (lf 1144050661371723990) (lf 7748524314949199642662) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 3556974613) (lf 9371783742546483036184) (lf 3556974613) (lf 3556974613)) (node (lf 12550758555) (lf 141302814277665) (lf 12550758555) (lf 12550758555)) (node (lf 9224371956933029675162) (lf 9076897040647423164430) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 69827243728959)) (node (node (lf 1318945) (lf 9297915704756752678942) (lf 1318945) (lf 1318945)) (node (lf 2105529) (lf 1157536164975558678) (lf 2105529) (lf 2105529)) (node (lf 15638257863) (lf 1126029657402867732) (lf 15638257863) (lf 15638257863)) (lf 3211559)) (node (node (lf 1053944578930204810) (lf 8855364989270316662824) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 15906513101) (lf 1107976778603741222) (lf 15906513101) (lf 15906513101)) (node (lf 1135039063399415980) (lf 9076563780872066908186) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3318163))) (node (node (node (lf 1400971) (lf 7600770206279531741200) (lf 1400971) (lf 1400971)) (node (lf 11437260579666835849238) (lf 9372062984415078187066) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 135804653068487) (lf 9224065669270903930894) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445854497302812360920) (lf 9224317884044176670758) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 963870386017198214) (lf 7822131141761518780444) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12685107357) (lf 1157515273717448718) (lf 12685107357) (lf 12685107357)) (node (lf 14832804045) (lf 891797393312530452) (lf 14832804045) (lf 14832804045)) (lf 2105599)) (node (node (lf 12080971941) (lf 9297978755151535980574) (lf 12080971941) (lf 12080971941)) (node (lf 179226167328839) (lf 747682203089248282) (lf 179226167328839) (lf 179226167328839)) (node (lf 1621361843598065704) (lf 6272640665065582018582) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3522861)) (node (node (lf 11879686309) (lf 9371765739143089799212) (lf 11879686309) (lf 11879686309)) (node (lf 13893197967) (lf 1157536168196784198) (lf 13893197967) (lf 13893197967)) (node (lf 17114652847) (lf 9076843004048964386842) (lf 17114652847) (lf 17114652847)) (lf 3178861))) (node (node (node (lf 112160656195722) (lf 7822257235954015617040) (lf 112160656195722) (lf 112160656195722)) (node (lf 3825655833) (lf 9298122896727891165262) (lf 3825655833) (lf 3825655833)) (node (lf 16711885015) (lf 8707610878401625505806) (lf 16711885015) (lf 16711885015)) (node (lf 139105067163867) (lf 8707773023381373927466) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 120407060603019) (lf 6862999529118679597084) (lf 120407060603019) (lf 120407060603019)) (node (lf 4228243487) (lf 1098956382188871694) (lf 4228243487) (lf 4228243487)) (node (lf 14967070935) (lf 909818389160312852) (lf 14967070935) (lf 14967070935)) (lf 3211535)) (node (node (lf 1384489) (lf 8043708244528061857822) (lf 1384489) (lf 1384489)) (node (lf 14564270279) (lf 1157554856941944858) (lf 14564270279) (lf 14564270279)) (node (lf 8255266859) (lf 8707754997987748134934) (lf 8255266859) (lf 8255266859)) (lf 3522881)) (node (node (lf 11879702695) (lf 8043708253324154880046) (lf 11879702695) (lf 11879702695)) (node (lf 14027432137) (lf 1107996569813041226) (lf 14027432137) (lf 14027432137)) (node (lf 9445818463007429755056) (lf 8707628904894762926116) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3277175))) (node (node (node (lf 113811198697607) (lf 9372080975723843518480) (lf 113811198697607) (lf 113811198697607)) (node (lf 1531963) (lf 9372081014206750490710) (lf 1531963) (lf 1531963)) (node (lf 67626072694811) (lf 9076689875064563744782) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727329366109) (lf 9224471024023693590598) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1302559) (lf 8043699236229295472668) (lf 1302559) (lf 1302559)) (node (lf 499769) (lf 141300532297748) (lf 499769) (lf 499769)) (node (lf 1827033) (lf 1044943972181000212) (lf 1827033) (lf 1827033)) (lf 3490073)) (node (node (lf 11879653541) (lf 7379517376979811090472) (lf 11879653541) (lf 11879653541)) (node (lf 120410416455883) (lf 1157554857613033508) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129722466349) (lf 9076536759274302636058) (lf 62129722466349) (lf 62129722466349)) (lf 3293515)) (node (node (lf 11879702701) (lf 8043618185729653817398) (lf 11879702701) (lf 11879702701)) (node (lf 64327403610195) (lf 1126029660020228204) (lf 64327403610195) (lf 64327403610195)) (node (lf 2023543) (lf 8560235096289913225252) (lf 2023543) (lf 2023543)) (lf 3391869))))) (node (node (node (node (node (lf 1171591) (lf 3539325) (lf 1171591) (lf 1171591)) (node (lf 11879653521) (lf 9371900852629469298742) (lf 11879653521) (lf 11879653521)) (node (lf 14832804051) (lf 675618010907705358) (lf 14832804051) (lf 14832804051)) (node (lf 1684415537923154006) (lf 9076897052742051069988) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 7600842271574581174406) (lf 6420178589958019465240) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 67624193450011) (lf 9372063002007264231514) (lf 67624193450011) (lf 67624193450011)) (node (lf 138003542139083) (lf 9224281842053018107918) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672121417788) (lf 9224471026222716846154) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 52228882915343) (lf 8855419025868775440412) (lf 52228882915343) (lf 52228882915343)) (node (lf 1056817) (lf 137449758998548) (lf 1056817) (lf 1056817)) (node (lf 1810593) (lf 945866977925742612) (lf 1810593) (lf 1810593)) (lf 3293467)) (node (node (lf 1400875) (lf 7379535391378320605224) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 1157518573862993958) (lf 1679437) (lf 1679437)) (node (lf 13429788191944845393964) (lf 7748380193164053757978) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3162451))) (node (node (node (lf 11342651537) (lf 6346382602065745772560) (lf 11342651537) (lf 11342651537)) (node (lf 12416622757) (lf 8043708259921224646714) (lf 12416622757) (lf 12416622757)) (node (lf 65427317907479) (lf 7305586271203111387150) (lf 65427317907479) (lf 65427317907479)) (node (lf 66528440393833) (lf 9224263840848648126502) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 30238650343447) (lf 9372026936926361485336) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124085) (lf 88520215658510) (lf 4094124085) (lf 4094124085)) (node (lf 6241869853) (lf 747680004065902612) (lf 6241869853) (lf 6241869853)) (lf 17114816759)) (node (node (lf 1319071) (lf 8043564129339985739806) (lf 1319071) (lf 1319071)) (node (lf 14295867593) (lf 1062938032812687382) (lf 14295867593) (lf 14295867593)) (node (lf 16577781959) (lf 9002704744784033169430) (lf 16577781959) (lf 16577781959)) (lf 3424553)) (node (node (lf 11068316686594672508964) (lf 9298140890235679752232) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1695823) (lf 909820594022334506) (lf 1695823) (lf 1695823)) (node (lf 16175161519) (lf 9002902905366661087258) (lf 16175161519) (lf 16175161519)) (lf 3490145))) (node (node (node (lf 11476885643) (lf 6862963493724590800912) (lf 11476885643) (lf 11476885643)) (node (lf 135802102669479) (lf 8855401035659521736776) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401685) (lf 7748371179367729233934) (lf 5973401685) (lf 5973401685)) (node (lf 69827377979499) (lf 9224434977634488516646) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 10330573028833030774804) (lf 9297870667660967264284) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12684992669) (lf 891801246435426318) (lf 12684992669) (lf 12684992669)) (node (lf 16980353181) (lf 1098962979258581012) (lf 16980353181) (lf 16980353181)) (lf 3219847)) (node (node (lf 161631833489447) (lf 7822257243650597011486) (lf 161631833489447) (lf 161631833489447)) (node (lf 127008023044231) (lf 891797393312587802) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835670185) (lf 9002758787979561713686) (lf 136904835670185) (lf 136904835670185)) (lf 3506487)) (node (node (lf 15906218149) (lf 9150566939844758159404) (lf 15906218149) (lf 15906218149)) (node (lf 7583965263) (lf 1157559257941311558) (lf 7583965263) (lf 7583965263)) (node (lf 1080992568866095278) (lf 7453232293481722200100) (lf 1080992568866095278) (lf 1080992568866095278)) (lf 3457393))) (node (node (node (lf 25840603766799) (lf 8043699229632225706000) (lf 25840603766799) (lf 25840603766799)) (node (lf 8120639529) (lf 9298276019115222040654) (lf 8120639529) (lf 8120639529)) (node (lf 16711885001) (lf 7453250295785603809294) (lf 16711885001) (lf 16711885001)) (node (lf 1144052860663447770) (lf 9224317886243199926314) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 837756402579759242) (lf 7379535384781250838556) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12819325087) (lf 1125988427059118094) (lf 12819325087) (lf 12819325087)) (node (lf 17114587351) (lf 1125991174495322132) (lf 17114587351) (lf 17114587351)) (lf 3440913)) (node (node (lf 57728185999397) (lf 9150548917749667250206) (lf 57728185999397) (lf 57728185999397)) (node (lf 1712329) (lf 1125988427864424474) (lf 1712329) (lf 1712329)) (node (lf 15906726059) (lf 9224281846451064619030) (lf 15906726059) (lf 15906726059)) (lf 3260743)) (node (node (lf 12819226791) (lf 8855419035764380090414) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 1157554860700041298) (lf 1728595) (lf 1728595)) (node (lf 1675407239156768820) (lf 7748524313849688014884) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3424633)))) (node (node (node (node (lf 10134610055) (lf 3441023) (lf 10134610055) (lf 10134610055)) (node (lf 12483739828) (lf 9298122883533751631926) (lf 12483739828) (lf 12483739828)) (node (lf 1098999269854716114) (lf 765690004797292558) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204444672231) (lf 7453250308979743342630) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10035389090458612408334) (lf 8043492068447412797464) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 11585104751533025091610) (lf 9372081028500401651824) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 138003676356811) (lf 9224317870850037137422) (lf 138003676356811) (lf 138003676356811)) (lf 139105067180221)) (node (node (lf 86441664369572614550798358) (lf 9150666010240467468316) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105535) (lf 747686058896179222) (lf 2105535) (lf 2105535)) (node (lf 1712289) (lf 1107996566926999572) (lf 1712289) (lf 1712289)) (lf 3490077)) (node (node (lf 1342130966160048171) (lf 9297996775047603634216) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1495254456089575501) (lf 1157536166049300518) (lf 1495254456089575501) (lf 1495254456089575501)) (node (lf 139104127639757) (lf 9076545766473557393434) (lf 139104127639757) (lf 139104127639757)) (lf 3293523))) (node (node (node (lf 92369178460294) (lf 7526974222785304559632) (lf 92369178460294) (lf 92369178460294)) (node (lf 16443154597) (lf 9150566947541339553850) (lf 16443154597) (lf 16443154597)) (node (lf 135804250415315) (lf 6125012664882062114830) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445950943288) (lf 9002920926362240368678) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1252047979033067543) (lf 6420178592157042720796) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094074909) (lf 1157507577135939598) (lf 4094074909) (lf 4094074909)) (node (lf 8389369933) (lf 945838390622994452) (lf 8389369933) (lf 8389369933)) (lf 17114783935)) (node (node (lf 1351717) (lf 7600869293167915466782) (lf 1351717) (lf 1351717)) (node (lf 1736908) (lf 1157560354231730198) (lf 1736908) (lf 1736908)) (node (lf 66528037642313) (lf 7305649325995941199894) (lf 66528037642313) (lf 66528037642313)) (lf 3195179)) (node (node (lf 11879686315) (lf 9298275998224501112872) (lf 11879686315) (lf 11879686315)) (node (lf 43435743043599) (lf 1062942981353209898) (lf 43435743043599) (lf 43435743043599)) (node (lf 17114734799) (lf 8560199061995336056858) (lf 17114734799) (lf 17114734799)) (lf 3195235))) (node (node (node (lf 13758505099) (lf 7600842263873569800208) (lf 13758505099) (lf 13758505099)) (node (lf 12282290327) (lf 9372062992111659581512) (lf 12282290327) (lf 12282290327)) (node (lf 8120901717) (lf 9076536752677232869390) (lf 8120901717) (lf 8120901717)) (node (lf 69827243499579) (lf 7748524317148222898218) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1269787) (lf 6862963500321660567580) (lf 1269787) (lf 1269787)) (node (lf 4228341815) (lf 945833992576573454) (lf 4228341815) (lf 4228341815)) (node (lf 8523604059) (lf 765702099425329172) (lf 8523604059) (lf 8523604059)) (lf 3350935)) (node (node (lf 127005338443943) (lf 9150422816960100646942) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035945575462789254) (lf 909815645750247450) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1117020816129196200) (lf 7453250300183650320406) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3506491)) (node (node (lf 26941189349415) (lf 9372080991117006307372) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436448785) (lf 1157562556476244038) (lf 5436448785) (lf 5436448785)) (node (lf 1974385) (lf 9002758795676143108132) (lf 1974385) (lf 1974385)) (lf 3178869))) (node (node (node (lf 1215997190170869775) (lf 9298086833846011674640) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 12416639129) (lf 9372081013107238862932) (lf 12416639129) (lf 12416639129)) (node (lf 51133398212635) (lf 9002776797980024717326) (lf 51133398212635) (lf 51133398212635)) (node (lf 1144052309766652090) (lf 9224480015829785559082) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 981886983952621706) (lf 7896044218846057807900) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 17114325175) (lf 141297579147284) (lf 17114325175) (lf 17114325175)) (node (lf 778329) (lf 1044928579017981972) (lf 778329) (lf 778329)) (lf 3211543)) (node (node (lf 11342766245) (lf 9298140884738121613342) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 765702107411333156) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 6272631660065350516762) (lf 16846250187) (lf 16846250187)) (lf 3457353)) (node (node (lf 3288719377) (lf 9372080992216517935150) (lf 3288719377) (lf 3288719377)) (node (lf 185823505596499) (lf 1157554862176436328) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104933028021) (lf 9076689887159191650340) (lf 139104933028021) (lf 139104933028021)) (lf 3539321)))) (node (node (node (node (lf 13355901063) (lf 5756068777307456864272) (lf 13355901063) (lf 13355901063)) (node (lf 1482805) (lf 9372062982216054931510) (lf 1482805) (lf 1482805)) (node (lf 48934106587159) (lf 1044913185855012878) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775308983) (lf 9076563787469136674854) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1946361877) (lf 9371765728147973521432) (lf 1946361877) (lf 1946361877)) (node (lf 12819325099) (lf 88521021857818) (lf 12819325099) (lf 12819325099)) (node (lf 138003407855771) (lf 9003074035555431710734) (lf 138003407855771) (lf 138003407855771)) (lf 9445872513899808129212)) (node (node (lf 8191210140627843104918) (lf 6862945487022662680606) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 2105533) (lf 891801246972297238) (lf 2105533) (lf 2105533)) (node (lf 1917158) (lf 1108000964973576212) (lf 1917158) (lf 1917158)) (lf 3178789)) (node (node (lf 837765199746654346) (lf 9298059825442386935848) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1679563) (lf 1062940782329954342) (lf 1679563) (lf 1679563)) (node (lf 132507057627309) (lf 8560054946807259938842) (lf 132507057627309) (lf 132507057627309)) (lf 3539287))) (node (node (node (lf 109962438312080) (lf 8043483056850111528976) (lf 109962438312080) (lf 109962438312080)) (node (lf 65424767508519) (lf 9298239979323086733370) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116164807) (lf 8559982882616152113166) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554793) (lf 8707809049979369701414) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 819742003801809030) (lf 7379409283991684235292) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 8389107741) (lf 1157509776159227918) (lf 8389107741) (lf 8389107741)) (node (lf 14832853197) (lf 738675003700232212) (lf 14832853197) (lf 14832853197)) (lf 1056893)) (node (node (lf 99517413531813) (lf 7896026205547059920926) (lf 99517413531813) (lf 99517413531813)) (node (lf 1468220762757857351) (lf 738678859909857306) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1621361844068098120) (lf 9002749780780306956310) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3326251)) (node (node (lf 130303739125925) (lf 9297942734051098345516) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893198023) (lf 1125993376136511530) (lf 13893198023) (lf 13893198023)) (node (lf 17114685615) (lf 9224281848650087874586) (lf 17114685615) (lf 17114685615)) (lf 3342691))) (node (node (node (lf 13758734481) (lf 9150404794865009737744) (lf 13758734481) (lf 13758734481)) (node (lf 135802505322663) (lf 9372062994310682837068) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901657) (lf 7453232281387094294542) (lf 8120901657) (lf 8120901657)) (node (lf 140204713140459) (lf 9224263843047671382058) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 50031738740763) (lf 6862972507520915324956) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228309039) (lf 1044913185855119374) (lf 4228309039) (lf 4228309039)) (node (lf 8523604047) (lf 1125990074983677972) (lf 8523604047) (lf 8523604047)) (lf 3514795)) (node (node (lf 1035923583082487942) (lf 9150485867354883948574) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12101532535098593321030) (lf 1044923634571608090) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 7315742795) (lf 9224137731262988501014) (lf 7315742795) (lf 7315742795)) (lf 3440961)) (node (node (lf 11142112670088899674126) (lf 9297996778346138517550) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 14027448525) (lf 1062960573539254346) (lf 14027448525) (lf 14027448525)) (node (lf 16175177961) (lf 7453250307880231714852) (lf 16175177961) (lf 16175177961)) (lf 3162487))) (node (node (node (lf 113809185431687) (lf 9298140877041540218896) (lf 113809185431687) (lf 113809185431687)) (node (lf 16711622837) (lf 9150666042126304673878) (lf 16711622837) (lf 16711622837)) (node (lf 67626341195803) (lf 7748524301755060109326) (lf 67626341195803) (lf 67626341195803)) (node (lf 68727732084797) (lf 9224281872839343685702) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10478164998020239958036) (lf 9297996768450533867548) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 516153) (lf 93469293232148) (lf 516153) (lf 516153)) (node (lf 1056857) (lf 1125993373518610452) (lf 1056857) (lf 1056857)) (lf 3408153)) (node (node (lf 12416524455) (lf 9372026940224896368670) (lf 12416524455) (lf 12416524455)) (node (lf 1486246156383649867) (lf 1157536165915082788) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 68727060930667) (lf 8560027925209495666714) (lf 68727060930667) (lf 68727060930667)) (lf 3195211)) (node (node (lf 3288670225) (lf 8855419039062914973748) (lf 3288670225) (lf 3288670225)) (node (lf 14631469267) (lf 1157562558757945448) (lf 14631469267) (lf 14631469267)) (node (lf 138555110105268) (lf 9002920925262728740900) (lf 138555110105268) (lf 138555110105268)) (lf 3277179)))) (node (node (node (node (lf 13490069639) (lf 7600743184681767469072) (lf 13490069639) (lf 13490069639)) (node (lf 64324987297813) (lf 9150485882748046737466) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426781003847) (lf 1125977980355641358) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144050661371723958) (lf 8560181054193896308774) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 46732801155093) (lf 9371864807339775852568) (lf 46732801155093) (lf 46732801155093)) (node (lf 16845856939) (lf 141303082745889) (lf 16845856939) (lf 16845856939)) (node (lf 9224371956933029609626) (lf 9224470993237368012814) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 14093889002893577470014)) (node (node (lf 270367) (lf 6862963501421172195358) (lf 270367) (lf 270367)) (node (lf 1450145) (lf 945844442500841494) (lf 1450145) (lf 1450145)) (node (lf 15638257831) (lf 1126035154961088532) (lf 15638257831) (lf 15638257831)) (lf 3227943)) (node (node (lf 1053944579064422538) (lf 9150512894450206359592) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1712333) (lf 1157560355305472038) (lf 1712333) (lf 1712333)) (node (lf 1080994218401956012) (lf 9224137733462011756570) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3375457))) (node (node (node (lf 1663115) (lf 8043492064049366286352) (lf 1663115) (lf 1663115)) (node (lf 11437512784544570728470) (lf 9372080998813587701818) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 9076798002144061571270) (lf 6125057700878335901710) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812229816) (lf 8707908129171172032550) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 963870386419851398) (lf 7895918118056491204636) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16980091067) (lf 747686058359308302) (lf 16980091067) (lf 16980091067)) (node (lf 16980353237) (lf 909811792090447892) (lf 16980353237) (lf 16980353237)) (lf 2105597)) (node (node (lf 12081004709) (lf 9371765731446508404766) (lf 12081004709) (lf 12081004709)) (node (lf 118211393167559) (lf 747686059164614682) (lf 118211393167559) (lf 118211393167559)) (node (lf 132506789404873) (lf 7305658333195195957270) (lf 132506789404873) (lf 132506789404873)) (lf 3359023)) (node (node (lf 130304007577765) (lf 8043618180232095678508) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972615) (lf 1157540566243360838) (lf 14966972615) (lf 14966972615)) (node (lf 15503843503) (lf 9224434971037418749978) (lf 15503843503) (lf 15503843503)) (lf 3244397))) (node (node (node (lf 112161729937546) (lf 8043618164838932889616) (lf 112161729937546) (lf 112161729937546)) (node (lf 8120639543) (lf 9371909873022863589454) (lf 8120639543) (lf 8120639543)) (node (lf 14564384921) (lf 9002758783581515202574) (lf 14564384921) (lf 14564384921)) (node (lf 139105067032763) (lf 9002920928561263624234) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 120409073885339) (lf 8043591149838238384156) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341871) (lf 1098966829294845966) (lf 8523341871) (lf 8523341871)) (node (lf 14967070927) (lf 945847186716147732) (lf 14967070927) (lf 14967070927)) (lf 3244303)) (node (node (lf 57727112241189) (lf 8855364983772758523934) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638012103) (lf 1098966830100152346) (lf 15638012103) (lf 15638012103)) (node (lf 7181262891) (lf 9002902903167637831702) (lf 7181262891) (lf 7181262891)) (lf 3547567)) (node (node (lf 96218744414351) (lf 9150512897748741242926) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174948557) (lf 1157560357721391178) (lf 16174948557) (lf 16174948557)) (node (lf 2007157) (lf 9002776810074652622884) (lf 2007157) (lf 2007157)) (lf 3309943))) (node (node (node (lf 6420178585566483398790) (lf 5829873772398985314328) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 67624059232299) (lf 9150666044325327929434) (lf 67624059232299) (lf 67624059232299)) (node (lf 67626072629275) (lf 9224263827654508593166) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727329366077) (lf 8560235117180634153034) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 17044242358287) (lf 9371864809538799108124) (lf 17044242358287) (lf 17044242358287)) (node (lf 499761) (lf 111061479538708) (lf 499761) (lf 499761)) (node (lf 2105567) (lf 1062958370958917652) (lf 2105567) (lf 2105567)) (lf 3522841)) (node (node (lf 12416524453) (lf 7896026211044618059816) (lf 12416524453) (lf 12416524453)) (node (lf 1053962173398221003) (lf 1157560355171254308) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 68726792233005) (lf 9224110711864247484442) (lf 68726792233005) (lf 68726792233005)) (lf 3342667)) (node (node (lf 11879702697) (lf 8855337975369133785142) (lf 11879702697) (lf 11879702697)) (node (lf 64327672045651) (lf 1157562559026380908) (lf 64327672045651) (lf 64327672045651)) (node (lf 69827109511255) (lf 9002956954059747770404) (lf 69827109511255) (lf 69827109511255)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p30050 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3dee36c87aa9ef31b4c3f34f778ffe1ce27bac39707853dce3d087938ffe1e4a3d3c6d70f4e13e27b8c4f90f3e1b6c40486a48f0b1ea43c24f6f8ea63db640588088e031c04377c7f30ddd3dae701847b1bf53da63ff87409ecf119c3204f65845604fa3c5c0db0f161c0e3ed87029ec7158c2d04f618a8e190a5c1c3a503952e065c08b8306491d0e3f487429ebf15c428b4af58ac6145a579caf315ea0c927aec4c30d313d6e5c28b8706493d662b48f3e8e0b1c143e087329eaf157c0c74e9b8de63a6c2894f55846a09f410a4f53870e018a7a8c55f0aae33c27a7c55f06ee3b3676681909e9b154c7a34f4b8ab206427a4c5691e8f149428b4f458ab237d208ac12705ce04527a1c6730ff13bee77d871c9e831de43c547f981b61954383879d0ff13bfe2108eff06753cfe29185169e7b15cc28b4f3b8ada145a79cc56d16751b7e3ed86de9e6f15ac59d441d8ae60e1220bc41d082e13e279ac6a70a42188a799c43707f13cc6794852319d13cbe2b585169e5b202c3a44f2b8ada0a7c0cf4f298ad2145a793c52306a11a9635a86a49e431adc259830901ee1d5478fc7ff0e153c2635d85d31de70c243e387c90eb11dee35b86bb0b051b2e06d87050d961dec1bd4edb8ffe1f0a763c78b1d4f1f6c3fa4b45807a06d402d4b3b8a42145a56ac23504291ef63f887bc931b08bc107498b83aa3b1c0c746c58d8a1ef42c049879dce05123b4c7af0a251b1e290862081fb1b0c360898d130e14bc4c5407982821b0c35f86bd06420c3c2b48669053e03f42e185c503d601e403e800283171e743b440fd8ad21afc35e8669053e09f428c80fd168a2d64363818b02ba057c59d8edb02751df63d886cf8d923a9a363c6bf0d7a19a414f8b450d86157c2ac8b511dca2d720c5c52101fa2d9478f85690d7e1af433386c303162d442498b55083e1b3c39786c70e3a1d8c0a28ef306791b3e29080fd16ca15a435f86bd0cce062c5a8849316aa3c7c20f8669053e2d1413e84690d861b3455b83bd0b9207340a2872507de1b3c3c846cd83aa064a0c5c0fd0ad21afc35e8669053e2d1413e866708d21b0c3668f0881fb3c7c28c85210ad21afc35e8669053e09f4333846915aa062c5da8bdf17e6157c07e86cd032607547598ae48d9b1b0c35e872f0e6a1b1c366871d0efa05141bd8ef3839a0e9c2e440fd8abe3c440d081910e661cd436586cd0e0a1df41bd83a7075e036c57280fd0072024c57cc0070101062e2b486bf0d7a19a413e8ad50d863ca42e481cd15f2062c39886c90f623c9c289418b8d861afc0c9818b0abe15640d0859d17b12be62b486bf0d7a19a414f830f02820c843618f290b9207ac333846904fa146478f8ad51e42148c2908af91e56189c5d98ecf1de53cae01c8eb502821b0428484ff063a0c3c58a8259088a08ec2148a0c9e532b5427f85230a1a3acc1e14f278ad21afc56a86c30abe15645ec8f23874a166a790c6c30d7a2f545d6855f1d323c260c981cd0b920e9c7614ad59e3e146429185210ad21afc35e8669053e09f4333846902821b0c28484ff06420c3c249843f15aa3c84791841f1e060fbc1d387890f16172436386c903d61c743b187030292051419d823504763c147848b249e0b1b0c3608f049e4711a4790827d02821b0c35e8321061e2ed479185c903d63c960228eb09e471b0c35f83a706fa166c7858bfb067215643b581930e6f1b3c39b4f218d861af40e685c9074e0ef47818bb503aa2b9256ac5690d7e1af433384930cd20a7c13e86c317563c840e681d50b920ef456a4f2197561b0c35f8f210ab23b945f34f219d4a2eaa78fc5690d7e1af4334829f0a462e9413e866708d21b0c78f8ea50abe15645de8ee517893c7e29186c30d7a07340ea85c915920e9c1de8bbd0abe3b0a78ec55f1e370dec76681929e333afc19c4f178d9e1c9278ac725067a3c4e367876a8dbb1fcc36e4f1182ba057c09d8b7e9df30ebc77c4f0f828a1da43ce87229e1b14642a44f0b86a60caa784c00f01b603f405f4a138d861b04299853514253c1e77e833c9e0b14cc29a8a769e07107c780c33d1dff0fbc77ec7631df71fcc3c44ef98aae3b0a3bcc7db0ef13bde36186bf1dc93bd61cb832e9de700145b84eeb8d861afc7754ef188220fba777c00900051e3e3ce878e8f671ecc2894eed8a260fb43d9c7b30f1b1f043c64eeb836e1672774c35f0a913b9e289871d0fe61eba772c3950b353b8e208861c9dc3057c0a34edf8f66144a38bc7f10e2d3b762ab8ec89d2b3a543bc4edb83423b6674c81909daf024c0038ed58072020a769c55f1da30e1c76449ed8c0a27b2762c0391d893b3e36086bf045e17da761cec306f53ae6765837a936b1b0c35f8eb913693b3639a8ecb8f3a1df2764cec306f13b1e39786c70e3a0512762c01300053b0e75087789d830cf475fcea90eed3af636086bd086e187275dc0390126020a75cc6c30d7e15f42bf89e8936b26dc2bc89b49d6f08ec0a34eb5801e000a759c0391d63001c0014eaf8072000a756c513067a3aae3d78ea98fe61d8a753c73103213a962898e9703253a8e3ed87309d431b2474fc7b10a253a7630e825308813a6e36787b69d33144c74bc7311d2b1f6c3d84e938e5e3a463f9871c9d1f1b0c35e81e10b893a365d6815f16e13a2e294861e9d130f440fc85330ba5) (q (ReplayFast.packedGroup 6 0x46c4ad88e505a618d41458f2d0fc51ff636086bd14ae1b0c52a86d1133614c427f8323061e033c0048007164a045c56d80ff12b51b461108fbb03ea1f0c190831d030a0896005800283eb3eec35e86c114ae1afc52c86c314aa27042bd8bef0a5e14c4520899b00561b0c35e8a5510d60f547dd86bf14b227042bd8a9f056a07d411086b300be2394048803d007e00ec37288590da21ff434142218442089409d4335866a1df67558512844b3b3c0da81a10d821af452b86c314aa08844cd85311f761afc52c8225137a2eb45f785590ce62fdc79486bf0d7a1454334851304fa1df24dec6c10d8608844de42258d821af452b86c314aa08844cd8531137a2fc2110c12f0d7a1b0452b86bf14b21b0c52a86b3044a290422983d10a5e28144e0813713ea178c15882630c6a08843f24a0583ea15ec15a81ab0baa3b6c39c4225825e1af435f8a590d862954015886b024a07ec1ea80910dca1b4439c822513ea04dc4e0857b056a06aa112c6bd005a227c015886b0d82295c35f8a590bc608923aac03b01f5089635e850506460c5c112809911fe03ec01d875484431b443a082208eab009400142258d821af452b845704c61afc52c82b10d8629541ea81fb024a04bc35984ff06460c3c11287410da21b9437b8755011a030c1848065014a042c08d895a940715b474749f18d861b044dec5190a951eb63d68512930b144c74a837691cb1b0435e8a570d7e296418e83170bbe178c11989f48e171c2c3ff86f6912f1b543e348598c8a1af435f8a590a0a13fc18b830f054a127c511864d14a51f0e1908317007a072a3b7c63501bb0d643f587c90edd015635e86c3142a014450183d10d82285c29786bf143201544de857b0d6607d42ea87c30da21ce406e8f2317f2178c4f882b5063a0c5c0d5810d825e08ca02ac6bd01ba1b0c50a86c1142e0144501852f1e461afc50c831d062e01542f189f1021a28142bc8bef04661b0c36081370aa1043635e86c1142e261444b82690246014450184530d8628541e8805900ae239442c81fb1fba1b9437386e90da21b4c36a870b0df21d643d2810d0189284636c872a80ab1af44c28055112d26164c28051140e014c195498581ba1af43618a150d82285c0288a030a5e3c8c35f8a19063a0c5c4de857b17de2fe42f189f1046624fe0c0813a81bb1af43618a150d82285c0288a030a5e114c1e886bf14321acc284850506460c7418b85df127e26f40fa857b056a17543e187c50da21b4c3fe87e70d1218d425984a504d22394508889701f6033406e8eee927f261436086bf0d8601442fb85510bbe3c8c35e8321062e04dc0e5803d00aa281c44b40558d7a1b0c50a86c1142e0144501852f08a60f4435982690c6a1f9c369893f02461b9c472805510b207ec048493f8d7a1b0c50a86c1142e0144501852f08a61afc50c86b31f9224fc2bc885900ae2812503cfbf0005261635e86c3142a1afc50c8f230d82285c0288a030a5e2fbc2bc8a050af626f42ef84530a120c8c18e805700b2014c42c88e5127e09a444b8eef019924fe35f86bd14320adc25986c3142a0f540fd81250d82285c35983230c6a1f943f386d10da61c2c37387a301ea023427c80cf020e01947d0893e80a31af43618a150d82285c5038531130a1afc50c86b31fb200b4015889710b2048c1ea8051140a15e404886eb0dae1f2c2e840518d7a1b0c50a86c1142e281c2988985005621640168897004a3f6c7ec80509fab012400140518d7a1b0c50a83d50d82285c22b812301221b9437386e90da21b4c36a870b0df21d643d280c5021a23940288002821b029435f86bd14321acc27f8323061e12cc15b84f901ea0c2408680cf022e24fa503cfd51fae281a7eac6bd0d823f6c50b4a078d7a1b0450b8a07089e1afc50c85e10d8628547ea8579140a15ec4de86b30c6a1f9c36986e700ae21640fd8fdd80ae21647e8c1251fa13f567918fd49fb7099c1348985005a225a7ecc1f903f6261401588589faf3c8c35e86c3142a1afc50c8327140a15e47eac36d17dd3f4e0fd8fd187aa02427e7c47f17a53f360fd83d50ba93f2e15886889f930adc25986350d121f947e3c7ff0ff93f1602980029e471b0c2b086bf1e453f0e09b82329f831b6437f45cb8c9a2da22e4c5cb0a2a17227dfc50906460c7400480cc9f7b0a8410a4041808203ba7ddc6c30d7e15842cd4fb98542039a7dbc6c10d7a148430e4fb58076000a7d9cee702913ec635f86bd0cce125c03c4f138e4a3c4c19d4faf86420c3c00c801303d53eb6190830f002a003c0f54fa988720d42398c1a10d93063c39886c90f623ea27d5c04100053ea62af85129f4f068474b4fa58d861afc2b3859a9f47150c32148d39f460ab415488d29f47233c15a88f69eff13fc35e8f7e9f430c3c27f81189f3f00ec02f4f9d825203ea7b9c4f91ee6100a7cdc4f90d423db43cf4f998b72145a7cbc5191e753e560358069110d3e4e230840e86fb0f6426f8f8f06ba14441be85dd88c20cba1f1c6c307c617727c8c6c30bb93e3e25a84b7065d22561be83c29117222c03388949f1b1d541844e978a263a5c0c74f8b85d608527c4c1d502890d761ec835d0a213dbe7b783089f0f0bb417382149f0b03e42884f838e1e0a3c36b874e86bb0d741e14f818686000a7bfc3c30ad617127bec03b00b5) (ReplayFast.packedGroup 6 0x229e21c80b890f70d84195486b900a1c3e3d4870e90b30d8401a410b8216243447c80d71191042e085895301a628ca3a4c1cd0b911b6e77985d48da70d8401945cb809a1b0435e8a3d0a622642085c0d501a225c2059c289032101d600380430005013635f86bd0d862a3c3608a8d0166229c091845704d201344fc810b0da61414191831701f601d47da425f824612cc04c899a82171b0c35e80b3114e042c4bb804d13f201d42828323062e000c01c803b0db6026457780ff1555013635e86c3021625dc02680750d822a3405988a704d2115c35f8a8f0a12141427f8323062e1d5c001803b01f6244425982b70e72026c536825f014a02a40538a7900aa110c1f8820d150619ac51c80d30b95097e35e86c3062e14141918075009a1d24001803b01f6244401f85df021625dc12f8055049e083458580d114711d2603a874900061af4361810b12ee14141918317007200ec01f8ae101f62d8407f891113e22caa3a4c04d0eae1d2435e86c3021625dc03a80b3114e1afc54786c1151a14242828323062e1784536840f00063abc01d803f01f624444e7885901a2034c51c8a83041a0fc402a88e514f121665ac862716c91d5e36086bd0a52094430f47498db2013239cc12310d51c4636086bd0c3d1c2e36086bf081217d237cc309018a1d5c0d3c7e90df1042e0d3810a8da72444259809913361c2c06142218eae0c220d3c32300722162026c07500061b0c35f86bd06460c84187803d007200ec36981eb1f4227ac4bb806710f6013c02681f50b4608845d881a717311b6e07d89108da71afc35e86c3151e141427f8317061e00f401c803b007e2b0403c82a5093e2ba451c864d15050ad62918f3a85170f042e441a78d861af4190830f00ca07540f589ea8217000c03ac6bd0d8602cc45381a7021601d403b85c882171af436086c3151a09a422b86b309fe0c8c190830f00120034005801f003a046c3e2855112ee2c9456d8b950e22042c07f85fd16b218cc3f186db0e920a2c0f58bad03aa27aa145c6bf0d7a1b0c5478187053a28e4156828a834f1b0c36086d3004a3c3435e86c310f61b4c0128a4d07a613fc003830f0646002408d89770016003405988a706420c740c281a703d627ac03382b5155e148438842b58d861af40058321061e001c43d86d3004a29341e9831d030a069c0f5800d1409069e09786bd0d8602cc45381230d7e2a3c0c381b513920ad40f981a701221ce43ff86e4940b1b0c35e850d1efe17224d6c6c30d823c3236bc6c30d7a0c84187814d03d615b42e146d38d7a1b0c43d89ad03ee02cc45380010d822a34134845702461afc54786b30a12141427f8323062e0c3c0038009001a002c01b811b12ee1b5c04886e70da61be43f380c50e2202a405385fd14f2015431884410bc2178c53689f9064e0fc4106805d01de03ea36bc6bd0d86143436b49f58246031c04887558df21fa437347118d861af428484ff063a0c3c222825914f202ac02a46d789fe0f241e78a651eea07d2059cfbf1382029436186bd0d821afc1918003007a00e401d803f0eaa3e844888977139e27c412f8055016629e426a86d701a228e410685f68daf1afc35e86c3151e0adc25981210d660c5c18780f50e121c3c36d86d70e222014087868505a619141528a3884bf1afc35e86c3151e0adc25981210d66141427f82d904be03d4384870f0db61b5c3888805021e1a142688645093e2a0a12fc2d90d7a1b043618a8d04be1afc54782b709661acc28284ff01a62a0c24f864500f21a1411e87fb0e8b202c3a249f18d7e1af43618a8f056e12cc1918fa112ee02943608a8d0d66141427f8b6115c2034c0828a83093e191403c868517361fec12786db00aa1d1412f823c939f1af436183231f4225dc35f8a8f0d822a34284850509fe177c2f085e314da27e420789cf017e0fe4127820d093e28e403c80d11681273e35e86c306463e844bb850d09fe0fc421c8a830786034c5328ab716a20ebc5a647558a0a0c8c18b875493830c8c18e8509019926f63d486fc93370adc07b49998bc63f2a3f2c549004a152a3e2c6c30d7a1f1429787e48f8b1b0c35e87c51499256e44f879e91ff13e437c87e90f451b5636a86e8913f202c388486b818e1c2c07b47d98fe61f6242cc03b1f411d065e28be7083e2fea110c6c30d7e1af41108741151d1f9629a89ac8f8b14c44cc47418afa273a110c6c30d7a15e42bf89c883eb1f943a085df03ea14b436086bd14ae1b0c52a86b304423efc44f84570c6a1f9c36987c510b2007443581fb07aa174a42cc9f103e908861108fbb0d7a1b0c52a86bf14b221642bd89c10f86000a472c0a70c062cba3f2c2211f761af43618a550d7e296442c857b13821f0c3608a5704ce266c47280028e8308847dd86bd0d86295435f8a5910b215ec4e087c3062e0c840e581f50a5a1b0452b86b30a0a0c8c18e80031f7e08cc44f89f50426115c134829d0e8203ec04c88fe8e83178c15882230c6a1d043ff87e491cb1b0435e8a5704d2008444f48599f7608845be800516091ff61b6832a8db31b0c360851f02f6152a368c6d90dd907d61108fbb03ea1f0c0018009000e1af435f8a59062e3eec190822103ea072c3608a570d862954368899b0a621f0c00187fd16b20a7451182ad140e227c22b8267030e1acc27f8323061e))) (q (q (ReplayFast.packedGroup 6 0x276e298853313b5284e24a83f893d710a475649a58d821af40268a7b0a6226924c0c9eb1301280620f89ff8f660fba4bec6c30d8225f450989ff0a6228024c1c55d1d4926062928521063a0c3c51185230a421494560851915b6279451c497d8d861b044c089830a5e25f251ccac915ca1b0c360850909fe2abc222823b0852283450585310a5e0d5a511c9e504b12866773814693cb25dc77749d1846a3eca4d8ca0b133f25fc2988a0c933b192c3248f1a932726744cf852f13251f9e36086bd0f8a26c202ac6c10d7a1f9c02a86010bfe274202ac6bd0d821f9c02a860313c9285e1d3837a942b3c540a44a078a5e268a4fdcc010e162faa4fcc7b70a2527c6208833c93572a2c4d58535149527b6327864d003527ae4bb8eb093a7156476c49cf83aa3a5a4e4c2891db125de01e8976938315544c349b388fe3be2428c9ad107e01b442849ad80d201ac493499b88fe156c76449918a263aac19c495b8a2a143427f895a92ef145428684ff007e00e44adc9110a460f0a488c6c30d7a0c8418785c90b86243629281ea8deb1ad437a880b10121a8a47cc12101360994063489583e627d23f3c9d313da278a0c6ce9303191f1e16586968ee70f5c44a43dd87ba12dc28845d38d76174a3b8c5f3097e1a52395c6bf04ee17bc31f46ff801202fa37ec2b70d0d1bb622d84e507b21442375c00f00fd114e08f83c500da13e44ad8112879b048415980f6878f003c7da401b803600e4001800700350d5e789814684cf077c0cf41f98d861b0428e8ee881bb00f4001402384ce05a200dc02300361afc35e80dd10fa0d8419580fb809e000a06ec04d07aa07ec092802306621afc35e86c115220244376875f0ee60374528852f08a60d5a06ec361004500a62938ebc804f0e5c01f805c8047006c35f86bd0d822a4402683230a0a0c5c011852f0a6229444d98027005a00ac454887d04d2115c1ea89f501f600a435f86bd063a0c5c48a809b013229bc4fd8327046604dc031402380460db40118027009a1afc35e86b30a1a13fc06e85d3078e0f345348f7514b10376011802917e2009c35f86bd0d822a4418e83170f8e1f343e4875f0e560374454802d1366099c0b4812f160608cc10f89fa81bb1bec3f58a9d17821afc35e86c115221acc28484ff04d2115c31980c50bfa10a405288f8804f013435f86bd03f207ec4d9802b10f9008e35f86bd0d822a4402686b314a20f44229802311520d643b887a90f96174c74481fb1366009c43e40238046029435f86bd0d822a445288453009a0f440918269018a1bfc3af877306b1008e35f86bd14a20c8c27f830f023625ec4e088a90046037459240238d7a1afc4e088a914a21b0c360855103021bac35f86bd0d822a441348029009a1acc18e8317046627ec011876e8dd71af435f89c1115213fc1878323023625ec52880dd1619008e35f86bd09fe0c3c191811b12f6087c06e8aea80432fe45be821f1609006e35f86bd0d822a4402686b30646142427f830f004629441e8852f08a60034004811b12f61bac5e08b2501ba22a400d802110fa26cc0fd82670ba61f1c3e487eb0dfa18ca06ec6bf0d7a1b045488453009a14bc1e886b30a1213fc13480a914fa11142fe80dd0c651bf62fe842911f11bae01189ac8dd30e5c19540238dd20d0c02686bd0d7e007c43e83d503f604943608a910d660c8c28484ff061e00240128023023626cc454897b0a62099c22b85d30f8e1f243f586fb0c6603142fe890c8dd31af435f8a69009a0f1c35e86bf003e21f40fd81250d822a44359832309fe0c3c0048025023626cc4bd853100d2174c04787cb082f1ea4375408d83f60f540464029882e1ba429686bf0d7a013435986fd115200a443e812503f60f5404886eb0f521f2c2e946fd882e14b42ef86bf0d7a1b04548804d0d66048c13484570c6a1f9c3f486e70dfa3f4c43e46fd8d7e1af43608a9108ae09a409185df082e14b435986350fda1ea437e80c5014a1ba41b186c30646142427f830f012600ac08d854b12f6146c486c0a911f3111453e46e9935a105a317c6c10d7a146c30e44178c5e0c5c2828323082e03ee7da80fa8c5f177c35f86bd0d822a4402686b31f7e22a4134862f0012003435f86bd0d822a44026850909fe009438589b3088214c447c462f8ede294220bc6bd0d7e245409085df0d822a4402686b3082e29441e8852f08a61dbc1ac830304ce09a43b689b311521fa401386e7012221f220bc6bd0d7e105c48a4427864e17d220bc6bf0d7a1b04548841704ce09a44d9802d1151105e1b0870b0bbe1afc35e86c115220134359850909fe18bc4548457082e14c44d9802b10fa07ec1ea89110c6217f421f8a7d084e29641938a6f01362c044868afc884f048425880910dda1ba43af87c90f561bec27c84270189244602683d503f6048448844178d7e1af43608a910c5e22a422b83610e1604842ef804d0d66142427f8b0317ca18d404d87e70fda29bc3f487a9064e1e8c37e8a59018a0f3425880a5082e110453e462f86c21c2c09085df0d7e1af43608a91009a1acc014802d10fa26cc0fd83d50a622f945e0890d0c5e24463f387e90dce0242486c6bf0d7a142427f85fd083e10fc53e476f87a214bc229876e91f32f045f28b25084229f2472c51b0a2d23260d18b7a90d712cc4cd886b0d11) (ReplayFast.packedGroup 6 0xa9410a8eef04b1014629280510a3203f45ca8521173e148c2df8a6910ae050a07ec0bf0a2a3ec44c0806500a214843008c050a462f2c28c8bf30b7e07344bb86c10d7e0c8c42b87c50fce0ebc5ef83810fba3e843d781a1032a015c10a8213143a08d410b81490e4a1c743a887f30f6e1c64422886501fa14c43258996908b14cc48d47af817e14547d88c050d861afc2ce8f1113822fea300c0bf0a2a3ec40288519039a25dc49d8bf70c02067410a823502921c943a887b71089180605f85151f622fdc0e689770d861afc0ca859d0c021ebc3f9871d029208ec7778b2490af148418e830f13ca215c12c899e92770c3c290831d12760a7452849578c4e182a49dc0510b7e02fc28a8fb110ae1484291814393ca050a432c95700d221923f3c6c313261f9c29a853114851f9e36186c114c614cc52241438f8a142427f831d061e111412c81430fcd215e05f85230a4225dc28a85090a0a13fc4f2844507f20fd424f832707010146291805110ae14845cf485780a21b0c35e850909fe14842e48a4110ad246e28a81350a262dfc2aa8eeb17f5215e5e583a7017e14547d88c051302019427f83f90ee63e947858bfb067215543be40518a4601423eec4950709014602885fd063a0c3c51185fd0a1213fc520805480a3146429180508c0b02fc28a86bf0d7a124c33340518d861af42e480510c091ec619e860b0ece1d8e3e087dc8c0b2e2c286898100ca13fc1e183a70c0a10a44f28b108c0b29a45d08b8b067a1d8c3f987af0c0a29645cc46058a2a3bda028c323130201944bb8515033e0a747d080bf14d21b0c35e85c904fa066c36086bf09fe01445fb8605041a17dc5f8885708220fe423487731f4a2fbc30085550ce61ec23fbc7c10fed215e5348bf717820e9c19e87630fe61ebc422c1bb0c0118165e08a6917ee0e9c0dd86010f5e1fcc3b1833d082210a437f8b248c0329645f740518646260403289770a2a067c14e8fa10bfa0c741878601144601443e281438c0a25f2028c98112ee1b04001801f028617fc3018050828721140a1893b00ce215a422c91b00ce2112300c4ff0bfa142452085fd0d820c7418789a513ca09644d881430c02268a05fc5230a4a02fa4c9c6c30d82264a4bfc97f176926c636186c1136103f63608a1f01f926560ae898690eb2f3c5378c04817f148405f449d862e0c3c03c82a4817f142427f843f017e2f2c24e8874924b3a64366487593022e7c5da81d506420c3c03281eb0a2a14644888bf3074e21d436186c113c2278c19e85311e1d127605f8bcb093a21d64f28a38893b02fc5e5850909fe10fc43a89e514d230144c089770a2a141427f831d061e096449285bf132a0ebc5ef8385093a267e14e8214932b1afc35e850509fe297c52e8a570c96127414e8a24924b2cbc4c0806509fe0c8c187811b12ee14540cf8925053a03fc5b2487594d230145f5850909fe10fc4c0806512ee145436186bd0646143428281cd0336067c2e4829d078612747d08b65070611f402b896500ce21d205fc9e5017d25fe5d5841f17491f9e36087e7132902fe4c08065017e145448883a70a1213fc21f86bf0d7a0c74187825912fe199c7de846900f22e2c7818b9292ff0854190830f130201940f58055148e1464360827d12fe3b3c4cf81d514922eb45328bb2933f1424282840f0d820c8418e8317061e2e545c98b9b14962bca4bfc321061e260403281eb00aa145448883a712b6146436186c10d7e0c740c28a090b3a267c4dd8a0b141e28344bf857b0a622fba4cfc981133e281c19e8ea90e5d281e5038a49170e2db45cc855d03460642524c1d504762c52504c5150d861afc19083171dca072a05fc0bf0a2a142427f843f12ee29245048a4d14e629d60da819c94e70654536c20d027d29364c080650646085414e8fa10dfd282652485bf14d202fc28484ff087e0c741878259148e14547758977042a1b0c35f850509fe0a740ca849d083a29344dd8a0b141e28242bd8a6d17fd293627f8505093a1af45038a7314da29d2524c9770a2a02fc0da819a933f2e2c11d8b18817f13fc4bb85150a0a0c741878a49039a16fc53c819d053e0a7424e841d14460c8c4c080651f4213fc190831d0a320614284843f133e02ec7df80be933f291c4c0899f172a2c945ea823b17820ebc50a499f8d822694526899f14e713fc282849d0d82281c3008a6d14e529e618e830f149206545284a6f883e2fb2503cba104762cca3f3c6c10fce3c145034a4992ee3cac28a819f053a066c27f898100ca1b0c35e850d0b920f0c4bb851509fe141424e838300b2015c01349958fce2924298899494db29b47e78b5494db11f423c8b5093531b0435e804d150e14c44d44a6b8d861afc0268a810c9628b2534c6bd0a2a1afc14f866894cb189c5064a5b88d20fba3d8c6551d4e1ec252cc5550a25295e35f86bd14ba297c3248a5a94ab2d645ea8a538ab611fc1bd4a5193ca096410a4a4193ca11123facea10fe9287e2988a1e9473290451c4a4f854201e2526c6c30d8229dc3008a0a949710043138a6a948f29045df84231631290620f842916411f9e36187e68e930e9c3a44a1d8f8a1b0c36089ab0c9603f451a8535143926ae36186c10d7e26aa51ccbeb08422cba4d0c18b06791f9e4d08f05148d1f1636086bd009a1f143f38533149d)) (q (ReplayFast.packedGroup 6 0x1e3c765847b0ffe25f2520c1a1144a057409d4a39825a016a512c3870afa0cac1a9853a94470e1c197832b07f60d4c3bd4a1f842e287631385e8942f1d342894a0f875e3b041bb4a0d86560cbc1a98a0b87f6282619d8a079dfa0faa502c3fb07d5280e14a821293cb0e9c4c249e387aa3c224f0c27d03210e8e1d1832e93830ebc0a149bb86a60cea4cccc2d0fe235c24bfc41f084634ba49dc3db04123e4248dc23502b523e620f84231ab51d1e1bd8f410fe50c0623d87f303db3d044be416785921a62076c167060203b46e681ed11f21d1c6c548f99f7a1f3c11a822f1c86222e313886b8ed21f6430540ed860203b444585130f1e3b2c3b48ea90ad2246c49d83eb0a261e3c3f98e9f0f720fec47c822f0bf619c4435858692771fcc1c3832f0a2e0fec29183e91b060dc43a1491b8a261e3c765841f1eb2360c405c47b101523e66c684011971114e16e8452912b1e9c409488b911615a4289878f0ed21f6411e488b883e1eb43d585691e7e1f3c10b822f1c46336c31384010bd121ae0d0813e90170de43ffc3ed0fa70e1c1fd832e8ef7189c2f285790a6d03b6289878f1d961da43ec816701da35b423d87f306f6104420f8423074e371469580171e4d03b62b482a11f7a08d43ed836f01d90c060b38dcb0ef61f3c6c483010e8d1f3e15082128ef708bc7208ce10802144c180874d8f1e0faa3a3c7b30fe51d0e19b841b86ee0efe1a98389870e0caa180c411083e108c70f8d450a46005c1a883a70a26096c76589111b110b5e1b0800d0061096e00b8fb482cf059c2b487690a261f643c781ed0fe6362c11ec2a11f7a07c611a87da83db15a420f8f3f1c41059e32281a3060208d43b485131d3e1eb475487b50fb23b2c3c78ea30f721c5c0c781910ef6073416b81670fe608f41df81ed02ca04d41f781f11f7a360a0f8c33d06760dc4299858482cb0b5c12d82a707120a3c3138f2d0ea605940f8853883db09f40e686450f9e07b434d860683db1fcc313862d071207b21dfcfbd167907b63168135000a07b41f78473077d0e26153828f0e9a1d0c0028222847b3ef46c44167883e1054211841b0c061f4c1a4841112760e9c3ff837b06ee04d42358389000a059c57887a70e8e08f2180c1a30ed2144c74f87d90f1e3a8c0c8827d0fa60c0448d47cf8ad2148c3e285cd08d2285a180c41f06020d260028cda860315a420d84150822068c74f8ea3031e064416881cd0f721dec3d687170a263b2c3b487d90f6a19143ff8135000a07b40b383bf069218243e783a7060220241bd43bf877e14c415685828fff09f410b82128fe711ec1f747f1875e0cf23f4c00519c51f9e2e888970f451f6e30683ef0d3611a433747d3800a33821dfc77b0a6218ac1df85848f9f104449d83a70fcd1f261e988948f83048443547bf82423c823b7c6b90edd1ea67ca888a8f3b0c8c4bf479b88a223e237ec6b70df91d7e35c89988daf009436b46a38d823e8a350c6c11ec118d635c86348c671ae431940f5824203d207bc12101ed1a7e35a86a08d071ad435141258d6a1a7a045c125011518c635c86308bab1adc3414091824a0242091c6bb0ba9031e09180c68187048c06140c182460302062c12301891a1635b86848d131adc34446818d6e1a02343c6b70d0d174635d85d08e7b1d7c39e47518f521e6a38ac7a90e291bce3a886f28e0f1e7438346f18f3a1bc23c1c7c90f051e563f487948edb1fa43b647818ffe1e023a5c7ff0e951e6640587988f771f043e947b98fb61efa3dac7f30f751eae3f887ce8f4b1fc43dc45138f6a144a27cc7ab09f11e8e3d284f88f431e8c27c479f8f4213e23adc79f09f10c263ad83088eb31d6418449b18d86009435e85c2821f047c0874111823e0442047c125011d044e08f81128ee31afc3b849a58d823d9a3e3c6bf0f8d0236092808c93471aec7e64997802e3ea24c9c0251409260635f8f5c8237049c08d4117824e045a4bec55f06f1033609580cc8d331afc34c46438d82190a320c6c10c8118fe360863e8c7b1b0431e4119824e0462358c6bd0d611a5e35f86968d2b1afc34a46938d7e1a4a348c6bf0d211c7601e871c883b012c20e497786462e924adc525140524ee2b483488fcf0efc1bb43498a46171c1a485cf06a614da393c7e90e4d1d76338866c877f0e2c1c48af106bb0c2427c8f7b0eb903b601d8b6d16d6104420f84230fce37146958523002e0d441a783a7077e0dec23480ed01f20d723f3c411083e1f9c6e2491b8c1a0fbc34d84690f89244623d837a90cb0d4c19c48098d3611a4239866f0d4609f44048191101606943a9c7530611215e184875f0eb921160af8a188fcf148c1e0801306a11f7601c809300bd1f162b4866e8f6f156c2ae85551cb91dce20f87728e7f202c39f47af97be107c5e942678086099a3b9c4791e011c962108eac81fb009436086bd0a1213fc07e471d8ace06ec0ce47199d7e0dea370c15f170118160048fb48c031e743704323804a3cea0a1c429067903f674e861e817f11f41f74051801a000a012c0bf00a2260403289770a2a142428284ff063a0c3c29285210a46279412c8445042a0fe4001802506561dcc4888a69053a0e5c24f40518a4a148c07e80511302019405f850909fe14844ad8a41142503f6028898100ca14844ad8605061e01444bb831d062e) (ReplayFast.packedGroup 6 0x3b60768163148908261f1820906560f7c7c84a45932a05944f0cfa7027503b653780ec8e8708ac50140ed8aea3d24076458588ca0332239c217027911be74f85130ef2062c3054425830204f21aac7630e410cce20f8a6883a7147c5b6416394de3ed47ac84730c8a3a7c289877903162ac43058f4902c61d0c1d683a906760d4c19583871d5e3a7c3bc897d0ed21f643dc8c89186a2b4c567835508de29143d386270a5e20142c241639d3e1de4289818b0c1610642128ab503a6073c20d83a906662e2c75787ad0f561da43da8e9f0ef23a8c0b28ad3159e278410b822f191a189c511853d0bce25f40b1867f094a0d725c5ceaf19112ad67578c5895633a7c75187790ad205940e685751e9238740ea8c770a2e2dec75d4a05834204ea4ddc7cf1f7a089c12c44738aea3d2423980ec86030c043f983870f120cac75489ba88e7073c0ea8eaf08e51d7620f8a0488e73a7c75187790f721da474881650a26290c0c5856917160cac1c3837712fa11a4239846b0eba06840d2813b02ba3ed46198ab5186e2ac420f833b07520d5411b814697170d4c5be8fb518652e1e11d860c96fb107c19d4b7b8ad20e9c2dd837706f60e1c234832f0cde199c13e82bf097e064434c81a10be604fa5b6c17102ad2d967b7868293c304fc10981a113c12d8674f85130ef21e3c1bb83eb074e10441a54b4d845e08421f1c3e30412081409d4b4b846204f25a3c46907d92a7e54f877e965f001467d49eb875e27aa545c1cd03250ed61da8a8a965719bc33382bf0d31294616286988ef709c431f41659e920592305c3af0837106c19c416582ca2cac7ac8a510ef61da43ec8e910a26062c74f8ea31e5214645978b0d0c1608ec0038b468c17062c0a380071892002461084290c160cea5a3c00918412cbe597823b1a5e003c53d8c42965f05240ea800718851dee59587ad0f561da43da851303163a7c3bc8a51165e3ca428c85691f622c343bd85190ad23abc195832d157631241cf84bd07f61014204851115fa313435586270cce19c42f2477b86a60cec757841118920fd41fc83fb081211a4626877b12f92cbe5958e9f1d461da47488f5914a22cba59ec43507f12cbe53d8eaf188529ee0ea86cd1eaa05220b2cb2b0ed23a445288165165e001c0048a7a965f29445958f5902ca379c74f8ea30dbe3ed47578d75188e07541d78ef90d9a035c0394b2b9eb229446e281651b92144c595818b161a001c61f4b2b82ca3724289818b1d5e2c3461f4b1988220cea305c5350c1529ee6238a7b1a652c0e203832e94af101c1d14a5194ae2c0c5378b1903463a7c751818f03aa1eb438b87691d22001c5288b21800a305a58cc00d0a26062c0038349161a2c460028c0c961b0ebc77c833d161711a4582c41107f12c0e52b800d14de068c0b28e9f1d46063c3d687170ed23a44289818b16060754528800719112c0e70e8007001231644e08d4294af29bc52b4b01870e0cba2c1c5690b0619a257ec4850916144252bcafd0ad23a7c3dc8ea30ef2295c1c381a3032209f4794802506560cbc58083f108b615a42ba87c50cda1aac1fb840708121a6418a8b02960315a474f87b91d461de452b838707f21214245832f08c215d40c38b0116070d9c2884b01863e0c54094812d0396018a57ecf590346059474f8ea3031e07343d687170ed23a44289818b15e207545288c891cf2024c01c8ed51dde0e9c0a18d688b0719c42e485cf0b052bc60028cde86bf0d7c1954aef8f7a1eb253ece9f0ef229f2575c409065d07b60f683ee93430ebc4d04ae59e820fb2564c0e902523e12560c40107d51d1e23d8746956f3d041bd4aaf86da0cb20b2cf4902c92aae1fd83ec8b0b16142c081a50d092a7e39b818e953b0d841964a8d84d20d72545c35b069929f61c4837694af068c52b4a7b83aa08ec0a44a7984763eca539c7150611059653781648fb71d8c3ed47df8e9a1f7a11cc1d5029108de11c823706b929be28c8f2894d31df44dd8a65865a297e1fd8a1694bb1df419d4999865a0cac22c84bd0a2123e622e863e90130d246e241f188d21d720b2c5690aea03b40b281f10ed2144c74f87ad1d523a443c78ea30e2e294447c87f31012003452e82351f7a26640078d2094bb003447c87690fb23a447548fb3028e182c0ea8535067634bc0078c4290133a7c75185130f1e1da43ec86ef0ad2191411d80b1015e20247d948f9801a00244bf41f191f207c2524c353047b0fec19641f18ed2144c74f87d90f1e3a8c3f981f1047a35da0f8c1a3032209f40f882149013183430583ef023e0b8413481cf0d6a202247cc41f001a23e46f4800f0346273c63c416594921da47488e9f1d461eb438b85690a261e3c3da8ea90c8a29743f985170a463ed4502816494bb1da47488e9f1d461eb438b8a51083e3d647578c4303aa1b347aa8fb294a3057c0d18ee1026a064411a821704fa083a0b2cd7116962d1c0af81a31dc204d40c7816503212926524856914ba1da428987d90f1e2942502ca050675297620f8de903463a7c751818f03aa29667578c78949315a4289878f0ed21f645248a518fe6294252bc75d08d20de2528c23d149b35dc525c00519852926291841106c20d3a523c1d5031d291630586070d6a0b6c44a868293030b144c0475d8322161c13e875c940b0d4c502832c9487)))) (q (q (q (ReplayFast.packedGroup 6 0x1c2c1f58bec921f1afc33d84690d7a1b162b486668cf73c8c33d86c517b122961a68faf0b911b16791832317623b4c785467b8a5e01641a987b30d8a01643d98353071219ea3d9c0250aae15645f18f5f175119ee764805917c614bc1a9832d07f619ec5ed870b1dbe2a7c5e9467b87f6009436086bd0c4e178c5ef861f0c3a104433d8bd30f660fa233dc6c30d7e1af41f8866b041a27da02cc3530c8a016402689130aaa2a6c32586490cf219ec33983bf114a0cb44b9890f1dbe1e341fd870b135210441f48ec917a526a602680250d861b0435e8a710bfe18741f689fa92e7191428284ff09321c2c487cec917b5229602686c30d82141427f8a7f146a127c06f80e3019e243c4b98fb5065a0b8426d80f513521c247df8a77113e2294054810e9557204c3524a9b80b2244c2aa83530d8b0cac1c386c50f5927360038faa934f264c1e186d692273c8c5ec855b13f2144c39b8ecb06462ec47858387151511d6325855b0d861af43a789f9074e1cdc4d3405980b20d4c23a83231e46244c5d883890ab6271e2898ecb13f21cdc54549138a5e15ec33989130c9214cc3228f230d82141427f8321062e3b3c0e589c70e161262489cf230d821af41908317139a072c76785338d662eca23ac0590ab614bc3228353004a1b0435f850509fe14cc23a89130afa0cb454d8499150a11e44fc8e9f0e6e1de45458f3b17552a6e1fd855b0e1627e43d68e9f0f561cdc3bc85e515160c8c5d94a8b8ab61b0c35e837712fa0e9c4f689a795161722489c3530a5e01644d3855b1e463b7c3dd832d0e160fec2f28bf888eb1b0435f852d1396244c23a49a78c8a3c8c36086bf0a0a13fc5f3849908f22a1223acf2308ea1acc5d849138ab60e243a4caef0b0d1ace2ad89f91d3e1cdc3bc8acf089111d6190831d036a269a224c6c30d7a063c3a4837a87a30e9c2e441f58f561eb202ccf2317b2155454d852f07a219141a986c10d7a1acc28284ff170e15ec33c867b0ce615e45558bdb139a07d43858edf065a2f4c24c878d07f60164543891308fa11d407a83eb1e3e11243cf4b879e462f642aa852f06a614b42998edf0f5a1eec3de832d07f617945ed832b070e161c7678f2317b20c8418e8b77030a068c4ad8ba895573c8c5ec85550c9219cc5ed870b17a63b7c3c68aab065926be5cd8079180526ae0af81448a670d4c36086bf135614cc29789ae953f1e341f64a15874e28524d4c50509fe0fc424c498f8abe263a239c15d08e5263e54f83768b97263c2e589ed1351269e4ad8184931f1b0c36086bf134e27b43248a37147614c44c749a78d7e29ac5c38531134e192c4c44b878d821afc5bdca850c9628ba5b6c5610a2d1ebe3d78bbc9447288c2e84b55940e0cf2303c6270c0d1cce3fb873296a700341a74b258ace06ec01e819a964700ec0284adf9f8e1e7a56eceb90e692b5e23c83ee95ab11e44ff46098c122b4e3b18ede959f27b40c84ab5808e0a8c0cf4ab1853a067a52cc7690f6a14f2522cf1906ed288e44b88108edf11a413e866a8ea305bc32c474f8c923b0a367c565007e0e6c1c046598016055a316c565070118ae25a849e85e30bc408c4629892e0fda306c6270a71160e36787648b032c94591832488373f1c7c6423783aa0f8a118c28f09021d443a74209865e0fec2f540958ad202540f8c5190a2d069624b83f8812b02540f881a5148907c60d281650ad2145c2ba85fd03e23a7c32c8ea30b7a063c0c981a104fa03b409f41f1845e1024196813d0bf209ec4d241a5839a05942b485170a4600942ba85fd1d3e144c3b487ad1d461de43dc818b1d221ed43ec87ab16f619640ea81cf03e206840d2813b027e057410482170b921a6c3568231083629041bb897d08d213341fc84110c0e183435c862d0c56189c55a833b07521dbc2c084a5046e3aec56e441b94b22ac451186650836051c1fb83a9075a0fec2f485eb0d7218a433e82371d5e2b5a0f8c1cd0cb215d40b285690a2e3a7c3bc8ea316f61ee43b48e910a46064413e85830d561ab40f8815d15612ad655a8231159d2ad609f820103863abc63d8ac708120c9413d85f895632b540a341f18d36059428b81d50ed21f640e680250bfa04ec09e8231156207c416081bd159e2ad47578adf18520c947da827504d6046405b4acf9d7631ea55ac429170d2ac609d81bd027a0b047578ad9044e0c92511ceaf192519662ba81650ad2145c74f87791d462dec3d687ab0ed21ed4289818b0a4a148c2fe8659034204ec09f815d0412085c2e482311562288c31389950af614e232cc57502ca15a428b8e9f0ef23a8c5bd87b90a26062c29285230bfa064413e8583156207c45118409046217ec32c83f69447388c3058eaf18bd07c63d687ab0ed21ed474f87b91d46288c0f88edc84631024118832d07ee269432c85f49563387c3058eaf18b5289616081fd06491b260b7813a82c7148c1a6409582ca02540b183e281db19bc33484b914a102560b28163012a3a7c751818f034224fa04ac1650ad203b40b185750d92068409d813f02ba09cc74f85130ed23a8c3bc818b0f6a064c13e8f591562182c79480250a4a2dec71a8b9118b2289401c897d08d219b433782c50b7a1ab4041809506492ac62b48f471c3929a65aa8b5306491b260b186c893c317cc33649958c4e179a1f1c99513c1) (ReplayFast.packedGroup 6 0x9402a8059009a00640ad815702ba3c8c5ec895b175215643d687a50a7a064c145875717bd0a2e5e9804d0d821afc3138bdb0bea0fec50b842313ed064e0148bdf0c4e1b1202acf2317b201344ad8ba90ab2073436989f90e6e064c5f1828916462d42026c055051601341e089b10aa607345c7802513222f7c24e899714f22c7224ec055051601340f2867b17c60f044d8855300263c9c0e68b8f004a1b0c36085090a0a13fc24c8443130e05742a58bd50b960f1c24e499180aa0a2c02683c11362154c0e68b8f004a1b0435e89d10c3d015614581cd009a2e3c01286c30d820c8c5de802117aa152c2a4815d06a60514391818b0676015458e8fad1d5d0a2e7918bd9004a1b0c36086bd05160c8c5de802117522f542ac854906a617241d389908517013436186bd051518be2b88ab480ab1044214862f17bd01365058be3159a0c8c5d48b8f03aa3c8c5ec855906420c3c0f586c30d7a0c744c985c9009a2f4c014805502921c7c75186cd04fa0a2410a8b5104b6096202ac02917be08d411d805508722c72026cbe31e462f642ac80250d861b0428284ff07ce12640268a41046a1c445ef8055067e15245ea89db130d013636186bf009a27a432489e6948315647d94a0b8ad20c8c190830f03d6009436186bd0b89281651880d112151fd633987f50ca927de1278b1c93cb156474f49c79f6a0a924d7c43907f125ce23f82891e39244e7da8b5c9193093c05b48a588f60fb243acf790f411ee62bc898e8f5f00640ac479d9e4623245f7476f807e0e0a00dc04d0af2006a380c0ff01b61c040584761884627fa2e1ce9b016114ce4a4893501562222213c64912a50f8e025819c871300fc00143378096067a07ec03f072e0e0203cc1cb00b5008602c80250d861af419183890042155c07e80790a6617242e181cd0ad20cdc1c3842707c62ee457483af06721d843b287a51d46063c52089a887c71b0c35e85c906420c3c0f5855707c61d061d7899087c72b1435981a103461b2455e43378d7a009436185c30ad217240e6855706460f8c3708ac5066e2ba2370c3af14890f8e35e80250d86170c2b485c9039a155c191852d03d21d0419b8ba106420c7418b830f07c61b844c3474186420c7418b830f17723d6c3398e9f130e1ee40ae8e8d140a161a299c079071200842ab80590a1a13fc1d383c3084e0e1c52244278072141418b8007012601747d58f9c80f300841c4850d09fe25dc21383870a660e9c1e1803900f2024c5e7805f03421aca299c9770aae009436186bd0b8615a45e787690d661ed40d18a4116e5109e4bb83890042155c01286c30d7a109c2e18569138e2f3a213c3890042155c4f24079804a1b0c35e85690b8a073403c43379d3e3b2475189ed032503f61c480210aae03f419b838901fa00842ab838706462ecc5e386bf0d7a3a7c3b48ea30ef23aa43058ae10072024c02f81a10a660644224876f18050cde1918bb3004a1b0c35e8e9f130a3a8c3bc83a71516170c2b48c02804303f41c480591e462fe41918bb10abe009436086bd066e10443a0861d17f6189c1fa87691dbe0fec3da87bb0a7a17a40ae8217027a008219bc3231e462ec42af8a5d178903f67918337178a1c2c07e84270e833c8c01286c10d7a104430e8740884f3c8c3858be70d821afc2138a0c81fb3c8c19b870b07120c8c5d8855f065a0fec7918be701fa144c3a0874c866f016419b897706461b0435f870b175603f42fa879d14150cde38580fd07120cdc36086bf0bea0fec0d185571d9e2dcc5bf8b790bcf107c50b43378e161afc1c4855700b21b0c35e8e9f0ed21acc75187791d52063c0c88449039a09f423485c90cd60e9c5e78337122621d21c4c05906462ea47918bd90ab20e241d388a517be1b0435f8321062e1da476f87b50f7626c42b48be30f5e2f6c33986270bce14f410b815d027a072c5bb81a313951ebe02c88a51e462f641918ba90ab21da47548bbd06761c2c3d748a5977a016445280250d821af458c861c914b0c8c5d48f2317b215643be46c58e162f6a1c4c05907110cd62ff833487130c8c5d48f2317b215644c88bbc80f31b144bb40598da6229403c805906a60e241918bb9179e2f8c7918bff0d861b0435f850d09fe3acc1e1899315d207341d7898f14c615ec53348a586a6016436983891e462ffc5f185570646279401286c30d7a2292388c0250e211ece0da813a8da7009479446c58abe1afc35e89f90a261cdc76581930ede0dea33dc0250d861af42b489f70b8501e602c8f230d7e1af433d846912e601e45ff8b99149e19aa03cc6d312e61b1433d805906a61ecc03c8be3004a003451a89e5069901e623486bf0d7a19ac53889af00520a8403c8b4108f62e4a4d7c2a100f22e7c7678627135d29c65278b8e946b0e1c43d46d392e614b4190831d030a1b14006887b01f61b4a4fdc2e10d0527de01286c30d7a0c8418783c10ad207ac2e249a99e460c8418e8317061e2ffc5c081a3177125ce3628353004a00641a68f99004a1b1400c8353069a0e9c02c86c30d7a17142a9856914fa2f8a487c5fd0d3d1b1633d84690d7e1af4362890f00b20d4c79180250d821af45ff8be3179e1ecc19583870c3a10445078eb315d1244e38580fc921f14bc026805906a63c8c4878bff180a1ecc19686270bfe0fec76f8c030f1a)) (q (ReplayFast.packedGroup 6 0x1f0e23c83ec8f3b06740cd813b027e1dac15c879c8f7315b40cd479d85ca07fc02a476b827e09cc09d475782fe04f2398c1b50f6609cc09f471187f20fdc22c84448e1705bc36e46ed802214940f4815a8dbb04ec160813c8db305c409d46d780960e02361c2c3027d0f8e30f862308ba190a133c4790d85077e02181df002215b429283e304cd1b4e2b6819c8d8b15b429285cc8517116c14546c386f61b067a083ee87c7055c0cd82e3023709b410040b585da02d4274811a857715cc1f1420184020aec02a46b3825a04ac00586b28d7f049c09588c88d7b049c094829d01cd1ace0b7802e8d4304b409381df00fd19ee2108f008c5b2eec5ee8b8d00f62c6a30ac2c50b261dc419745cb89861a522c0c0b1067a15fe379876a8afb116429fc4e5026114f629086a70c3914ee2e285cd1276055a288c4930705045e17384e301c6045a049c03901261f7402e850d858e3e72284c77b0c2a2bd2282c6170ef513fe22e864084f709ec35044b789663f1c78f8f770d0e03d414481a884c7098c2f18630893b15640c74475872a18b2224c22d041d0f767c886970a7e3ca21e8c2c506fb145c2b4869686a30e9419543438a32175c2e34325896e12f41fb43238bae167a00dc01b14490c8600d8998863b006c564430f80362bf2145c01b07b9096e00d86ec8363006c1be41318036144202ac01b064901360d8819a808328144b7402581a623da00dc01b004a3cba014c9d713b219244ea4021872e1ff200dc04101ba1b4c00d8bb9009a00a4369801b004204c41c380551666155c012825b0a2626145b483a71486265c5f64143874e050a0fcc4011dd901de26d82e11f35015602a807683133db4341415191fa25640688a2080b3155c04a405580b2015400d86c30d7a141427f8321061e00ec01c803d0da60a2c5b4849f15d22ee407f81f902a217240e681eb03120c5c36489a88313013401485570e61054600d86d31772141427f849f16d200a402686c30d7e0e9c2dc8151034206245d081d512561ee449441899e461f0c020802502ae04dc1094151805205440c48317915a248406a891e83131b0c35f8189129a15ec4a841518052013436186bf02a224ac2bd892883f3013401485570042009436186bd0b8a26c40e683a700e61b743bb8a3506ed064e1f8849a80b3141418b80591f3904c643d802080fb01a4033898e80ab029427f830f00aa046a02cc0411f6900a6791801b0da62ffa00dc01b03f2008200dcf23004a006c0148f3b176100a6014801b03260c8c3858bb28053006c0108193005201f402c804d0ab619cc1918bb50c4e1da476f87b50f7614f44ca815d042e04f479186c10d7e0c8418b81cb16e204c44e54193803601342ad831d175611e40c9431d8082037200dc07d009a006c0c3846913da11fc02c855b0c8a010474f87691d461de43da81910516172c0ae853b063a15f4545431d9e46244a145c0410515006e32280410a0a13fc00d8fb5093d006e026855b00363b220c9c04d004201040128e9f0a261de43c7837b074e3bc41a8401b808219140c3804d051629ac7da801b032615f43594193809a3c8c18e819280373c8c35e801b14660c761448b5c85170c5c18789c68327156c74f84751d4e19520a6cea71d4606442bf865480fb01f41d38041004200941b0834c80fb010403e8fb514a901f63bc804d0ab63a7a010c0550042050419186c30d7a143427f8321061e0f0c0f585c880ef010400140218a1a13fc01083c300ab01047574021804201545ca814d00ee3c8c0108bef06462eb4020804d0d861afc190831700fa072c4e289c30af2263c0e68eaf132505360108bc1009a1b0c35e83af0b9207a456d407d80422f041918bad008201340128751039a3abc7da8adb16b20ebc03e4143839a263a03ec973136215a45fb4077804206841918bad0d921e7202ac6c3004a1b041b685488083009436186c106420c7418b830f00820154006832300423d6c5d680110939015601286c30d821af402a854b0a9201dc00983430dae172203bc6c3004a1b0402a854906a6152c0ae8041064625dc03b800f162a01ec5da8fb70e22104411a835680f710a411d835680ef1b04361802500aa152c28684ff134d0156020800d064600845d64041801a002c02a804d004205340078041039a01f44d885690342157c0c7872f1d22009436086bd06420c7418b830f00ee2e542c08149046a08ec30f8bf280ef06842af818f0e5e3a4401286c30d82152c0ae8145051501060a6800f004201540d0804d004a1b0c35e81930b8a17242b4807b00ee01043b281430d662f3a0a1c0250d861b040a188650a91050e01286c10d7a0c8418e8317061e16040a1833d1dc62fca020c31700aa0684026855f000214147518779032211241bb827d08d20e1c0208f9d00b90a2e3598ba083271b0c35e83d0829b002c0c3819280ab001c145801900aa053409d449d8a9605360a6899280ab015401286c30d82003401087e50f390a2e0068187000e064e190830f03d6264a0a8c6bd13721afc4db855f1e46009436185c50b9215a41d3898f133a26d45ff4055800e0034026855f030e009436186c10d7a0c8418e8317061e00844c981cd03d605347d68151031e152c2c0861f0e5e2b6c5e08bf31d522702026c04d00aa008436c8bd480ab01540fc8bd480ab) (ReplayFast.packedGroup 6 0x184447180bb014e1a9c598408b8a02049c094830d0256191404586b10a4208fc309861101760bec21582890c8e11dc068890511c602b42234477824e04ac05d893912ca02ac223cf3b162510ae093812b0176141c18a86450d2e04b408e81290a1e0c7c4a5885f146223c444c8a2b13fa1adc25982b7015a112c26a825d05b22c9c3398b290c6e3e4451681fb07aa0d7217dc6450a020c3435885fd0a0e0c5434b8127023a04ac238847d08ee0bec19f80250d6e111c06986790a66252422587a10f2a10aa223c127025222d447088ef014e0974225842b0f2e3f0406242fb824e04a4223423f8116141c18a86450d2e049c094823f05f6111e06b80d50c9a231a17dc6450a020c3435885fd025a04a444782fb088e19e4069882d07aa0f2447985af11d5111e19f845704d2141c18a86450d2e009435b847708e204b408e81290a1e0c7c22387a70a5a1fb47c886310cee0d7444080d3105a07ec4794881825a049c41d81fb12990bee28383150c8a1a5c012833f0a020c3435885fd11020bea447c1270252253c06988f4804b049c0948024910304b4094867901a60b7441688d707aa16c44794679825a049c41d83d5079225342d78944867f049c094812b1102034c44442fb85f20bdc17d847708e2049c08e81290a1e0c7c22b84470f4e14b43f687cb1f2218c433985d1129a034c479423f8c8a1404186808b0d6217f428383150d2e04b4093811d0a1e0c7c095823f1f22223c33c894b10be28c444c8a2f145a1adc15b826908ae07ec1ea833f0da2215c082808c8cf304b4093811d05020a1c32380d112da25bc41f867912d5223e096811d025204ac478890b121220dc441890705020a1c33cc6b704d2115c0fd83d510ae0cfe3f787cd0c6219cc2e8423f8c8a1404186808b0d6217f428383150d2e049c094852d067e0a041438679047e1d1648480d112d908fe32385fd025a047409486b904d2115c31987e30fd61fbc3a2889710ae223c2238a9b01a2136426a8103106e2404482823f03de170430c88d4953704b4093883f05da07bc4b585b1124d223e0968127111e034441f82ed079225ac2d7895c911f04b4094883705da0f2448385af120119e61448507062a191434b8127025221d44858679175e15b4472487581a212cc4b74647824e04a4095888f01a2220a223c6b904d2115c43a8632867f04b4093811d025204ac4a5885f146223c444c8a2f0d6e12cc13484570c661fac3f6889705da28b42d78a2709b20f243d3408b8a0e0c543228697025a049c08e81290a1e0c7c095810b0d6a29e453b894b10be28c4478889909b612cc19f81fb03ee07bc516898900523e442a185450b6628bc50d8a2708ae0f4c03487a30daa022a19fc12911e2141c18a86450d2e28c425982b7024e252c26d82e102562264096885f0d6a0474287831f088e0c2442b88150fde1a942fe8a9b145a3e44296833f145e150450d83d308aa0d7219fc12911e2141c18a86450d2e28c42598647024e252c26d812b113204b442f86b5023a17fc22b8a2b0f4e18d41e983c90ce6286c19a8a27067e2f0a54dc11d10ae1f340958899025a217c285831b07aa0bb41ae852d08ae19045174447824e252c26d82e102562264096885f0d6a142c18d811d04ca09741348261131227f451789f3151628b41ea8a9b0c82293c2fe861714521a94515844711292a6e29685470ba6286c3e584550f4d2a2e287831f0a863e4253fc08f0daa1d62089c0a704ba29cc0894a79824e04a4327864b008129de09381290c920096012895094eb04b40948315063e072c01e805c94e3085410982ef14d709ac12c4a67883e2b0203cc31f062a04a40968078897712ec7ce4a6389761432149c2930425171e2b685c6889f113c2f0863094ab29bc35846d78ae61b5a527c2770be2190a522c40b081a04c2521c395070527a62b689e89483158c337478b817e11f43c54a3587060f5c1c24a338ac61a2c3364615838e064c1d2859f0c2a1682512c36116a5282e10989f784d608524f6c56f1655046e171813f023604f24f4c1e5033d15f61eb832507f215f41fb49db880a0cb24ecc56b0709275e2ad847907da3b1c32a49d1825a04a402e49cb845e04f24e3c35302ba153a4e2c12d024e2be24e1c3530061270610f85ea914f049c09588a6937319cc3a449b792fa157c76649b5824e04ac000803b01722c224d8c1a7044126a628585010a5214ac22249a78c6e153a4cec2950cd12666139826b02b1064e0e3813e810f12d426e8192810b021400080868eab0d8c006834c85db07ec1ea85d285cf09a422b80c50eaa023a08cc06705ba044a08ac2690c6102d605a8215022a0b9c08c8435133102d617680b50232266627183f8932f11f41f641c58a2a056c0ac8211042a0b940ff8273045a01520dfc1c5037e01520dec1bd038601524c9c56b077a0e0212ac01504aa056a4c8c42107d5080e101813a92ef131c7ce495b82de002c28f81d3027a1b240ac82eb04d6006a49dc03d14e91ec631387b08a77149429d4921835a06cc28f8171032a0554171813d04d601523cec1b50f39247e1ed85b3033606b40db8f908ccb138433286b09227119c231832c919315cc17582e3066d22b615f819c90cb0cbc1c1832b08c2137c25a83d902610a2e26e828a85e313a417847e58ce617aa3eecadf0d09))) (q (q (ReplayFast.packedGroup 6 0x252c08e81fb07aa15dc04680f113e915de0958899025a217c093894b0187041408082e6811b15dc1ea81fb06ba0c240798417137a023407f80c28aef07ec2bb412583f609a415b81250aef04240838309082e0232092c2b709660f540fd845704d20d7427c81050da2023203bc727023204ac44c812911e204b442f81271296022c285831b023a0c542838577024a099412e8261131227f44f98a8b0a6628b408583d509b61e5434c863f04f628142fe8a1b0966115403b47958256226409488f1024e252c08e85df0be217bc5148a05095a11443ee47278232049c4a5808b02521aec35a86b7154628b40858a050cae18ce2d48516824b046439f8577024a04ac44c812911e204b442f81271296022c285831b023a0c247c68417137a19f47e38a1b0e4e26243cd8a290c66190c2a08fd114591c9e08c873f0aee0494096885f01162a2c39383d514591cfe093894b02520b8416c810b0a6627f22bbc129023223c4093894b062a141c15782b713e615dc50247278256226409488f1025a217c093894b0a1604741848f8d137a3f1c33e8a1b04f618cc51484ad08a2026c1ae8103018519f620b814e8c67177c2f68a0509661a12092c12d10be07dc0fd8989151628b208cc08b025a049c08e81290c8e046406882ab107e049427784f709e61144225845508ae258c4b2895512da0a342bc810b09aa184442b81f703f62464255896a8c23142c093826504c2246449885f104f51356285831b024e2054403869f0bfa18fc2ef85ed09a915e6285850106360c3430884d6851b049c09482cf05aa24e4299810a824b049c08c80d1025a20fc155864701160c6c08e8129062a049448c81f704ca0a34085857912d61aec1ea8633059e24e4299896d0a6227d404880990dce24c47bc87270c6a008c2ef810c8c6709940fb86318612184e20b80908af304b4093883f023a16bc2d8895d010a249c1e489ad05a22a4c53f428d8c8e0994096812701a220fc0fb82ab023a1ad416a88570612205420b809109e21a0a092c12702320344096883f0c8e022c08e8129062a141c092828d05ee09741348261127225b44988a8b12d60f54299810b0a8a17f430b896509a61a7c40987a710ea15de2f786988a8b049c068812d107e0aac285831b0e5619043bd887512de14b42ef86851006225c17645338a16140418d830d0c26135e52a8640851b04640688127011604a414682d105aa0a0c493810b0b6225ac26b896f0b8216dc2998501061a19b435845338d4e2ff45db85770af210747648be089af0c5428386970cae0762146c11901a204940968127107e022c08e8129062a141c14681ef03f6249c4b585a7095616cc2d8895512ba042c33783d309ae1a5c341887511290a3608c80d1024a04b4093883f0556022c285811d10ae0c244038417029e25542998931051a25b413d85df0bde21d426ac68512dd0a3608c80d1024e14cc4988647025a20fc08e8125055608840d38309082e053c4aa84ab12d61d4c7968857100e0c54283828d0d3217cc26a89628a67047408c80d1024a0aac11081a70c8e026406344d58136031a146c11905560344045812702520c5418f887512de1bf434285e30af624c418b81370396061c14644ab8a1e0c7c2a28f90829f0f4c0484125824e1aec35c896b151625b208cc647025a049c08e8129062a141c460883705a604944858699023217bc2f688df12060a9c130809f08a22a5425588cd1516241c0fd814e895707dc0a7c9b1018d046628383150252049448586970d32177c09388c105a604b441b86470a1e0c7c484826908ae11dc7c8890703f60f54255865702320aa415388d111be145c0a788cd0a6218d43f581d78daa02420a7c31b062a0c7c09b81cb030a00f40a7819e823304a4096883707aa07ec22b82690d72177c09388c1023a215c3a983090fde1f3444f873f082e18d408a85310ba2135408c81d700ce01a446d85c11201075e09481d703b2236a26ac129025a20dc09388c1020e023a08cc559023227e20ecc5bd0a2d0466094812d106e07ec09388c11e2e046446d85c1120201a404641198232019c75b81d8895704a4092890b0a0e0c543e2869688ef141c18a8a6f0d2d08fe280830d0cae239452a4125824e04a446082d30c8e0ab411f890904d2115c092844f8ce20bea092c6b7025204b441b81271182022c280811d0a1e0c7c1868bfd024a1ac408584db089e14b47c8890703f62d92227c1270252230426d86b7025a20dc08e844f120e07ec1ea885706ba1fbc33e8634889f049c09488c109b61adc0968837023a1a0c4078813102a3de442b863503de19f446d87a70b660f2448041258d6e04a409688370116049c08e85fd089e14b431987e30fde3db442b81ef03f6236c48385b1024a042a227c5fd01162ff435b8129025a20dc093811d0a1e0c7c7c88bf5120e07ec297857910ae23ec0a887ef089e0c9c481442b842a18641fc423f855a1adc338812702522304169812d106e191c045850b06360474287831f047e19ac085842b1f22190432189070bfa177c0fd8125101a20547e388570d0a098425588df088f17c4481442b811604a409388c1025a04ac21584470a8e00ba223c12d025600c2215c00700122b9c07f8b30847f19c4280830d047e1ac417dc5690cd908fe09381291182191c045812b0c26) (ReplayFast.packedGroup 6 0x3e44280830d06fa252c32482ed12a50df62808127061a1934325897105db1ac42d288e4823325344b5864d12e904363e2811900ee008c093812901d6141c095844f047e22444af89750b760432131c09b15d908fe093850f063e3e442d7847712c1046603b8023024e04a4075844f0f8a143c18f811914de3e4208cc3a7025a049c4208119125201ae042806a8233141c0938975025622442de810d87a224cc045c09915d901de094812d024e209401180eb062a141c03b88c70d2e1f1404585bd0b7622bc04288bb00d701ac559408b8a0e0c541be4077824e04a446088b501d6008c338864d05f62d9a011c50b063604b4093811d02520c54283812b011601dc08c80d701aa21fc412802311861aec0fd83d5021a08fc08587c505aa1a5c34188c7101a20447b684a5055a3f1c44b875b0d0a174c22b85df0a5a190c462423f821a04a403b811901ae04b409380d5104a008c46183d50d76047418a8507029e08fc13182ed0f961e9c25288c70d2e11b632b851684c701dc08c80d701aa053c0868129025a049c412802311860f540fd86bb025621fc045850b0636047418a8507063e14b423685fd0d4e1a5c5fe88c7094a0ab42bd879f0f421e9c18b8fc71ef21a142ef8643118a09a42988263061222ac45882cf026e22cc128818488db08fc280830d1e521ac21eec1d70f4508fe094812d024e20941ea81fb025621fc285831b0a32148c29285210b7a16ec32088af010a22ec462806b15c62b1c56c8abf0a5e14c403d82e6829f04a4093812b10fe112c22b88bf0af22312086c12900ee046406a80d7024e133445d84cf0216141c2dd810d055a0a9c46383d11161043608c807701ae03540938129099e042c26688bb0b8222bc168812b10fe132c45f8579118a09a409688250046230c1ea81fb0d760474318402380ee046406a80d7024e04a401184cf099a042c2d788ba804701dc08c80d701aa08fc0a781270252143c18f8f9108ee231c15684a50d6e14b4045811d0f4e1e8440287290eda1a140118359116d008e2ef81270252143c18f8f9108ee231c296812d104a0c6c18a846d0956231445585e303ee008c08688b0847f049c095812910fe115422b88b708da23120a7c119024e01dc06b80d50252143c18f8f9108ee231c15686b7025a2094095887f0116047427883c907a622ec45b85af0b6611b408588af118a0b540f7826916c9046603b808b025a049c08e8129062a143c283831f067e046445a883b047e053c44782690cfe13c41ea83c907a625344a289410b5e16cc1ee810b1246009416f81ef056e2d9233fc077067e053c4478457047e049c0948119116a129c096883b0116047433f810b099e1e9c27c88130d060be43cb467f847e01dc19f814f111e115c0938129023222d4253811d0cfe13e4368812d10761f8c4a287bf0b62248c0f7806b011d1efe0938119047e01dc19f814f111e115c09488b5094e047433f84f9025a1efc41d47e3847e01dc19f814f111e115c0938129023222d4253811d0cfe13e4096883b0b5e1efe44087978da2024233fc077024e046426684d7928a0b6e2da82b18b76145a0a7c23f024e046403b812909ae0ac40a784cb099e25242bc810a847f049c08c808b0252143c18f86bb0d6a1adc551894d0216254411f8f908563049c08c8129116a01dc19f850b063611442258455128e25244a08579021611b4440867f0c82190c52786170bda24b449a80250562026413082db0f7d19fe2368881024e253426b812d107614b404884170f96174a236c50f063e11b226bc127025a20ec287831f07aa0f4c4a6894108db15047c8414f80ee049c0948119116a129c096883b023a143c18f84f90da211b44a68f911516150448b894103ee053a236c127023204b441d81fb024e04b4048883a823304b4094807701a620b426b88f307aa07ec093846d02161ad408c84d1067e022c285831b023a0c5428386831022204c44b85d30a5a1f1434b8025094a1e9c22b888f0c86177c4068fc71026047409484a50d0a1e9c158845111ba17c447644d7824e04a4236810b0d6a0464096807701a6134419f808b0a1e0c7c0958f910a5a11dc34180250cd6203c4098815094a2ff47bc84d7111e2a2c31ac541006d135e0968129105a047413484570c6a1e9c33f83c910ae23ac0f785b311ad11b6096812900ee034c416808b024e143c18f846d11e63e442d885af11ae02140338a6f15cd11b6094807701a60cfc045850b0a020c6c093830d02560b64236888f0a6615e447080bb014e2cc435384d688db04b409480d3105a235c03383d503f61aec268833f023a115c236857789f21b44047446d825204b409383150a0e1294250846d11ee23b434b86990cae145c2dd808508122b4216cc5b703b10466096812900ee034c416833f024e0be4170810502020b7416c810b11ae23842d8853311e6223c1ea82e680ef049c0948119129615dc51680770e4f0b8416e810b0b62275203bc129023223c4093894b0a1e0c7c2bb8a2d1f2211dc50282b7096604ac44c8077145e115c1348727025a217c045811d0f2e042c26d8683102620543d38857079207bc3eeca270b6627523cbc12d10be049c4a5811d0b6216bc4ea8a2703de13641e4835c8f2b136c4fd45778256046444c8077145e115c1348727025223c4096885f024e)) (q (ReplayFast.packedGroup 6 0x2d8a318c27f050a049c09480eb16be008c285831b023a04ac2fb8b630c7e18c432688a3150e189c1348b570bae2a0c0fd89e28c63049c09480eb16c62a5c011811d02562a24454891512f62a4425384d10c4e115c5ab85750bae0fcc54745f78046174e2b08b3a8b6b15840f8457b824e04a4075857b16cd16ae1de89d88b0f049c09480eb152e008c2ba811d025628c447b889b1476129c313845716ae0fcc2eb8a368af707344c145318bfa049c09480eb16ce0c54283808b0d2a15ec142864b0a6225ba2bdc1270bfa252c170853189b6044438a8aaa89af0c7c186890c899707ec2e84481912e1742235c127129601a40338a270b7e2752227c5890a2d109e2d58516883b16b428b43f383f60f543f3428f88ae2a32045c127025203ac045821284c7085428b83f9049e26a2118c565028700fc521410f8252018a035c06b042502562b28a4280d70c542838127025203ac5b3812d00d608c434a808b845e1072035c127025203ac5b3812d062a04ac41b882110be21e4325887700d61dc4131887080d704ac0968821025220dc09380eb01162152029c2130ee20fda011c127025203ac09683150a0e008c5ad84271686050c02981a3166e043c093812901d6008c02981a1025a2d6c2138b4300b600fc5a780010129014e2138315063e132c0e58053051e01aa029c053070e0c5418f8023024e04a40758b5b13a200fc5a7832f0286140418d812d0a0e0c341b883f30c8a11e434b8a69046210243588b5f0a4219cc28b85b510dd0fce0118127025203ac5b3828f884e008c093812901d6014c5ad838713a200fc5a78001168602562ac87c50d4e02545b140538286008c093812901d604b4029885b10ce113c417857b16cd014e2138315063e132c0e581430046049c09480eb025a141c029810f8d2e2d9c035810f046308c4326864910c508c6430864f10f9043e0358023024e04a40758b670a0e0c5434b8501061a1ac429081430046049c09480eb16b6142c09685070256043c5af86731072208c2158aed081e026c439410f86360c5418f830d0a2e15ac5a7847914d210242fa857907e501ae0118127025203ac5b38507062a1a5c0a18b5b025a217c43b864b0ce621e45af822f131a14cc2fb40538996014c3e2806b01eb15bc1c2856f056101ae07a87c5028604b42658053084e049c09480eb00462d6c5a1855900d614042878b4f12fa1dfc39b818f039a1a9c5b1810f156601b4523886d167e0f0c00c8094821f1a9c093812d00fe1bac0088a7081eb132c2138315063e072c0a18127025203ac0118b4300d6043c0968129105a19145ad855903221cb43de80f5056e161a07ac12d025220b4253812b103a1344285850701ea1c243cc848107ce2bb404c809b10a62174117840e821f01ac3228143004604a4096812b05a6043c2988816821f008c093812901d604b40878027169d043e2138315063e132c0e581430046049c09480eb063604b4283830d0af608c408784a5094211ac41c883314d2102434c4231825a04a418a8507055a0a9c41c882b045e1a62087c57b00d60b4c2688645004608c403582d30c8a008c1f3810f0e261d2c147410f8286008c094806b0a161404096810f014a02a426b88348af701ac1698645004614c625382ab1f0603d2265c1430046049c09480eb00d6142c280812d02562064423884b104e0b4c26884cb094e0aac07a86450e12227c3cc810f0902029405483e71092135e3e286a70885132e09683150a0e1a5c5b3864d1099050e0118127025203ac213806b02860e1c5ad8b430ab204b409480630342017401c8ab300ce063c75189e48287049c09480eb00462d6c2138b430ab201ac09681430342016c01c803f15662d3c03489848287008c093812901d6109c5a1806b025a11dc5a7807d156600e400389c5028601fa23bc129025a009a227c12d062a141c322864d0d2e21a2213c129025a049c0758023168a107659b800515d90bb63608378847f11e476441198aaa26e2035c06b023208fc17686570a2e16ec1bec03f13b10bb6093812901d6008c0358119047e0bb45a1841d0cae0df40d081d9033110760968129070e018c1e8cb4514e90df6093812901d6008c11f8b5b169e155c338874885db2d6c5a786a716c60df42ab83d1070e0bb44e843d19eb22d2432b8517025a049c29285bd0b762cfc0428ab3075e07544c7437d8aae04b409481a100b60bb60008094859f049c0958893127a02ac4b4423f85f601aa08cc7c500d501de03b864d0c9625c203bc427129501ae093812901d6008c5b3807700d604644a589230c920b644a94119824e1934325892705b225c2035c127025203ac0118b6700ee04b408c864d0c9620fc4b8806b05b6257208cc127025203ac0118b6700ee04b44a5883b0c9201ac26b8952821b16d428b4077824e04a4075802316ce141c18a8697021a01dc54b850106360c7c186896f12a2129c32782ab12f61ac408c823f05a20b3c142892b127a2d0c2e0861907f210745348479169d08fe093812d108607ec08e83090e1e03d208cc12b024e224c12e8269127a14cc4bc406b839a04b409383a700d504360118127025203ac09683150a0e043434b8b6702320bb44b789511086193c4bd85b10b5e08fc035892a85db0c7c28781270a0e0c540868697004604a40758b670232) (ReplayFast.packedGroup 6 0xa4093894b025a217c09588990212050c35c845701d603c40948023018628cc342810b05c2023451684db01e615d41e4806914fe07cc4df8595008212cc3d388050d11030e09588990212050c22b86b901d603c4096885f024e252c014811d01ee28b40fd83d50186023207bc127129600a409487270212050c35c80eb01e603c409680230aea047409480f710ae097c40380630b260104259868881ef04ac44c81090286115c35c80f301e204b442f8127129600a40118575023a04a40f981ef137e275407b85970b620104510810b09661a241e784db15bd042607580f301e204b442f812b0052008c2ba850b0636047439f81091542190c29686c1145a1a8c31a410980521cfc07580f301e204b442f812b1132049c4a580230aea04740948a330d0a042c35a8109145a07ec046885709e611444038a290d1217b451841098c62008a075c0f301e204ac44c80230aea0c141348261028627cc07585ef0be20104514809b0f8103ae095889904d2050c12e80eb04ca262418180230a160c6c18a85070d4614245168695024a0102079c12b1132008c28583150a0e177c0878a310d2a03cc12e826901d614240a140f380460c5428385df021e28c434a8563025a217c23589bf03e603c40958899024e252c01485750a160c6c08e83cd01e6026c04c8a2913e6103c1198505025e050c28b866f03561ae422b8f771f1a16f42d4810905ba0fcc4f343cd825a217c23589bf03e603c409588990052047424084f709e6115c1e681430e1e1cfc1844481825a217c23589bf02562264014812702521f2450d8481096212b40a8832714511206095889901e21ce2087c4810286178451485e313e6043c096885f08d626fc0f985df01e2008c2ba831b062a08cc09783270356286c33e873a8903177c096885f08d626fc0f98125145a1adc078812b113200a4285831b023a190c39f86a30a82262450d82650cfa0c22087c12d021e11ae2ef812d10be142c18d831501ee010412f81f703f6262451686a30286178c7e189f284bf03dc020812d10be049c4a58023024a28b42cb8a21079e097c36a808f00ce01a43ee425f804603dc020812b11320c6c18a870d04be27cc0e38232824b1adc096885f02562264093894b0052008c2ba850b0636047409283d50286190c296842b93460abe30987ca81ef03c4096885f0256226401183150a0e16542c885990d2a28b451081fb07aa12c4157870d01ee026c51485070a16103c096885f0256226433785170a0a098c215846b028629c405282e6855f04b442f83d503f6008c2ba848081e300a401182fd05fe0acc15780f1056e26fc4f98a310b2a28b4096885f07aa04ac44c80230aea142c04889f5082e114422b87cb1452050c091852d149d1b6e34483cf15bd1b060fd83d50db51a96094812d106e23c4014802303e607ec46885950cad1a16280830d022119fe2c98a768a630f3c3cf8781071906260938029004628cc338809f01a60cfc2f68947013619fa04fc0290ce20cfc0118a330bbe15d409381290a62042c0c485ed0bde23b446e809f0cff2c1c23f823115fd06260938129116a0b84268802514ee12940c486808ce3008c51985df005215d4093812901aa035c298810b0c9e133c16a8671118e0ab42ea818983121fea338c127025604a443f85ed0bde22f4458809f160d088e09381290052008c51985310216230416986470bbe04741408a790bda17bc48188df04c2027c7c68f690445195e0938129120e03444b546318ba617de285831b0c82175c01145318a020c34358860f16d9050e0148143145d141628583f90a0a0852020c029024e04a402042d9836e06620a1c12702521d12075c029024e04a44fe893501a62382014c02300520b64093812901d6008c38e8b430052158c0a18b4f0abe28cc5af8b630a6219bc34d83f9082207c45ab8ad30c0d161e3d687ab0bd514c618d8023005228cc093812901d62d8c38e8b430ac6050c5a7855f16be0c5418f830d14d2161c2fb8b09084614c450b45f78252008c09680a5136a0e9402e45878a16140421f80230af70e9443d453188022bb216cc6a7148100a60118127025203ac014871d168509fe02189e8811704b4093895d10da019c4ee40298116049c09480eb05b200a45b380230a16140418d83150a0e0c3434a8b5f0bee2d8c358863f00d62d5c3138b7b150d01ae2b085d70a321712014c3150a0e022c34a8501061a00a403585f70d6100a616c8127025203ac5b380230a020c3401481118ba61ac2014c029024e04a40758b5f0046158454b850b063614c4088863f0c8614842eb85c4822307bc093811d0256161c142827f0c9a22a44bd8a9109a2019c2bd81108b0f07bc093811d0256254c44e8a3f147a134403382dd022219dc2bdc26914e500a6093812901d62d7c285831b0d36193c26786490052254416f806702221c5440986a50bfa18fc2c34531805219344f742d9862a141c16c808b0d2a15ec093812901d62d9c03586310c9e192c011850b063615842988a8503e2190a298c3150a0e0b6404586950af6049c09480eb16ce01ac318864f0256192c450827f050a2a5c0118575023a09a42988a8103f60f5477984ca8a63049c18a850705b2022c34a857b025203ac5b3806b0c62193c325896f16be008c2d985d714c22d5c03486270a62))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cc2eb88c281e7049c09480290082035c096882503ee008c2ba80f080ef00a402080d10636142c04f86430a5a008c2ba807701ee04b4094882d01e623ca07bc31b0a16010404f86430a5a00a40118575025a049c09480d7104a230c079c1fb01e30f5421540d1824e04a444780d7118901de020850b063604a403b88f5013e1a8a03bc0410052142c18d81270252035c46286710d45010601480230a160c6c096812900ee23c441b80d103ee07ec46686570082050c2a180a78ba61902020c02300ee0344014812911e204b441b81fb0cae07cc468858d03ee23340f788db0606049c460812b11060c6c18684570082031405280a70152238c482814b04b2186c28b404180ee03443528041025204b441b81f311a2008c01488f103f6195c2cb88fd095e0f3c17f8307024e23042ba811d0dee069c7e387a10d0e1364079890081d703fc08388ff01890346093812900ee23040958883025a20dc478802901e2034407f806700d2236c48085c101ee0bf415388df01d6050c22b80c5025201dc0688127118204b441b806711b601a448085c111e200a4085810d020e0b4c37a40f7824e04a4014807701e20344460812d106e019c46d80691202170408586b5021a041c07f88f105a604ac441850b06360474084814301ee1d4c1108f6d034e1a7c06285fd08a218fc2f68902821b04a403b81271182034401480ff01e223c4169812b1106008c08e83150a0e191414086950d0a042c35a82230286042622b82690df1040e0d380c481a303c4068812900ee23c4014812711820b4c0958883025a20dc011811d062a141c081864505021a54342810b0d6a088c084410381e20344094807711e2049c46082d3025a20dc011850b063604740478417020604340a1863f01ee1cac51988df15460a9c184410d825204b403b883701a2023c20b80f111e2049c46082d30256220c011850b0a020c6c08e830d0d7209a41738309014a029c05482a911c624144688259088616441314103825204b403b883701a2023c3718f6d082e23c409388c105a604ac44180290bfa04340a182e7014e02a408188e3120a1a7c30c810a821b03c4094807711e2049c46082d30046047407b810f06120aa415388d111be164408680ea821f04a40148023024e1ad4551810b0ac60436307851681ef04ac09480771106097413088e311be14cc07540f181a204a403b88f10052049c46082d3025a20dc07884ed01ee0434085810f011e1b8c0888f6d121d044607b812900ee23c402082ad0d6e049c46082d30256220c01185750a160c6c08e86e5082e3f1c18485d504d2177c31f8142821f01dc0948127118204b441b80691202019c46d8029021a042c07b80d111e2008c2ba85b30f2a288c32b410d8252049c03b88c1025a20dc0878901021a019c2e088da821b01dc094804101e2049c27688f1055a1adc06888c105a604ac441812d106e0474086410f825201dc02080f1024e13b447882ad0d6e034446082d30256220c0968837023a01a4086c11311c614cc084c14304d229fa07bc041024e04a403b88f10052008c280830d0c8a192c088810a81e304a403b88f100820ab435b80d1024e2304169812b110604b441b8029023a03c4325810b01e6240403484d902260a3c4718533028503ce3228501061a049c0948029008201dc478864b02161ac4290810c81e304a403b88f1055a1adc068812711820b4c09588830052008c2ba850b0636047434387fb100a201c7b6885704ba09a413088e30286237c299810b09b61a7c3d385fd08a2111c31f40d1825201dc4788127025a20dc0148023079e0f541e481510cae24042c58426811b16bc08540778052008c2ba8127011a191c06880f101e601dc17b8287051a050c22b80f7008221d437e8801034e025c06340f78052023432380d101e203cc03b828d0286115c093812905aa042c1688927050604b441f82ab004615d408e85b10cae0f5407b83170b32256425881090f96105c3c287a7011e0e341d885c112b904260968127107e0f5426540f787aa06a4309873a81e704b40938029011a034401181290d761adc32b896f0b26165403140f1825a049c014808d01a220fc0fd8657004604a40f983170b1a07bc20e892680ef049c014808d01a20aac323811d02520c54283807709de13cc225845108ae11544b28963028625542bc86110216215c26a864514f217b434a4077824e00a404680d10c8e008c2ba812900ee097413482611272050c4988533021603ac020887514f21bf440287fb1eda03c426989650c2e17dc2a2865681e304b40938029011a034441f811d0f4e0f5434f86570bfa17da075c023062a141c2f780c394821a5203bc12d024e00a404680d1107e0aac08e81290eb2215c7c683090f06225c403867d12aa030c075807706ba12c42568151064e258a03bc029011a0344093812d107e0aac011857509da174432b80f100821a1c03b85af0b6226b44ae40f1824e00a404680d1004615d42c9838f12b103ae08e808d05563e3406187590daa04b4093802901a2023c41f40c3825a049c014808d01a220fc15580230aea04a41e783d502a2195c2c98597008212dc18b408d8052008c0968127023a04a4095894b1132217c07880eb0212050c35c8457018628cc342810b05c20234516856101e6109c51340f3823a) (ReplayFast.packedGroup 6 0x201c2ba8127023a04a427c8687011a231a04cc129025a049c412811d013213e41e783d51172165c4614099824e04a4053408f80ee00a4020802501aa049c095812901ae21fc134812d104a1ae4011811d01320c5c04780a7894a128c46385991171023e0148129024e010401280d7023a01dc35c80d5025a2094095887f04d2026418b8457004615d404788c7013f165404dc3f31185026615481f310ad023e03b80290082009406a8127025604a406b887f04d2115c09688250d72008c2ba811d055a1a1c42b880503f607cc3d388c3062e0f3c2cb88b880a701dc0148041004a0354093812b0252035c43f826908ae04b441286b9004615d408e864f099e0b5402988c7094a0ab43438805100e1e9c42b83cf07aa07cc45c88c30b2e0c5a029c02505aa0104267864f00ee00a406a8127025604a406b887f04d204b441286b90046047402984a31172164c2cc88c3062e07ec1548b6480a7008c0148041004a035406b808d05aa133c327869b00ee049c095812910fe09a422b86b9023a0c543ad84f91eda3f0434f85fd0bfe22fc0298127025604a443f850b0a02110c05280c4811b04a40968127104a0f3c1ea88b90b26230a029ca4100a5009603b86b9008200a40118575025a049c08e8129067e115c04685df1466023c06984a710761a1408584cf01320f4c04f809b0f4e0bfc0f988050d120c5c2ca80248133010409381290052008c0468a33011e034c342810b099e04b441d84a70bbe01dc19f84570d7215d408e894101320e1c1e785310f4e11fc1b883730fda20144a281150d02018c19a80250b22145c1a08bcc81330104014808f01a6049c4a080991285026e093812d107604744a6888107aa0f7204cc12700520234020808f01a6129c2ef8077067e09a422b8099064e251a04cc09b018e100c3c986f6811f049c09480290046023451986850216010445a84d1025a20b42ef8077067e09a422b86b90aea0474047809911e6029c17f81f3119e165c2ca88e90db60092053c129023a0cfc096882d024e22d4268809911e60b8406183cf018219fc474409983f60f54061408f825200a4011808d1466010419f84a5094211c401288ed0be6237404e8b06811b008c0148041014e02640698129094623a425088ed025a20b404688f307aa07ec03b833f04d2115c2ba808f01fe03140eb86fa811f04b4094882d07aa07ec04784170f96268c297832711cd029e0968129008200a404c80d3105a023447983d503f6134403b833f04d2115c35c811d018502360968129008200a404c80d3105a134403b833f04d2115c35c80230aea049c08e80eb011a232c05387a30f4e1e0c40280f1119e07cc1c788e90b26034401288d30c920d7408582dd0b62235a078c0eb025215d418d83150b2a00943af8fc311b9034607585750252165c2c988d30d0e0092053c041005202640698129025a20b403b833f04d21ae40118127079e0f2447488eb0b2e233c2d781f302160b8405380c0811b008c014804101a603ac0968129105a134403b833f04d2115c35c8127023a03441e783c911d223ac2c9802501e2192404640f181a604a4096882d023a0cfc26880eb01a20f3c4748593004a165c46981f70aea0304343810102062002075c129094a128c012859311d103460fb80c381d615da060c12d025220b42ba811d09ea0f3c47485970b26234c0128857100e1a1a04cc127025a20ec01480230252026444081f303de0c5c491859712860f3c2d880c0813301040938129116a129c096883b00ee00a419f82690d72008c2ba811d0132042c05380c1079e0f541e48943129a25142cb85930b660c5c012892305661a1c16f841a818300a402081270252042c05384cf116a129c03b833f08ae1ae40118575023a0c5428387a7100a1bf40618024814f0c5428386450d2a29da04fc3d307b902660208127025222d4253807700520cfc22b86b90132049c096883b023a19e41ee4099824e0104011857509e213344a285af129a049c096883b055e132a03bc0410052008c2ba850b063604b4093807701a6035441d894f0132027c32186a30a5a253444080f0813f0104014807701a6049c06a894f094e008c2ba81290bbe28cc3428189021600942678a77056e1a243fd8f6d013e0be4341409f8bbe01dc014804101aa034c093894f0312009415b84a7004615d434488050132049c096883b0a160c6c33e89410a8e029a04cc041005201dc069812701aa253c0958889094e008c2ba8129122e027c2ef8a330d0a0624085802514ee0adc3448801034e1e6c4a385f1125a0264583409f8052010403b80d5024e034c096883b03ee253c01185750a160c6c321809f0122049c096883b0636142c321809f0a5a04ac44481f70dce105c3b687cb024625342a080f71281027e1ea83d3129a15044a04077808200a401185750a160c6c096812901a2027c321807701e60cfc41680c1020a0f541e988f30a82239a082c12d025220b446581f7020e023a060c12d025220b446581f704ca049c45a831b0a16190c2968575023a0c5407f81050bae23cc35d89a30d821f2c3e689bd142203040b4812f043608cc46e4107825a04a441688cb03ee0c6c28586430a5a1b9c20b876d0f96048c479854111ce03de22a835881e70c6c2858041013e190c29680290046049c09480d71156)) (q (ReplayFast.packedGroup 6 0x3caa2e8c68b0ac628cc33484e1096a126a12ac1e704a917061b2854c8b7712d4270813082eb07740ba81548b6330d4640847f191d16be2b8866e83b7078c0ed45a38b4635fc6ba84791ae5168e7b5847f08fa37ca2cfc97f084237ba265c4cb1c7a361c23f8e288997132c23e84791b09132e2658d90851b08841464245844e0914108459984a6188a2cac43b0b23094c37f458d84a214a4311458b842a29ac10945879af219cc6bd457d8b9a172428c8f908af306cc7b2454f82d6153a2bbc4c11f39153e0d6813a823708bc108811b04250a2e14583f48a8f175c2a2c59f0b360b2425f86948a8710241fa428d88b20a32143c569050d0a2e196832f05160fda29fc4df026114760028cd880df03fc03744d98ab61d3a229c4d908a5133e2b68f46894b002c252410d8ade0432059c55d01650c762ac84ce85ff149417f41d78ae20c720a8c03d02a100a62b58028821f14740eb410b821e00440854539802a1afa299c0190a561292298c91f0b89076e0ed80548a5f1a2c333446b807a11aa238c03d08e114463458f628a1b18942a7418d827a04fc0ae81a1031a0512284c13d027e05b40de450586a60c0a1f5c41f07d513fe31b85f485ab155416a44f989f239dc2af8e5689f315742ad8e4c89ef11f473b44f589c20422277c56709dd13ce07f878a89e3157c2ad8d56840f081c0c244ef83760e6c2cf44ed8d1617ea26dcdf30ab6380a26ac4d51cb2156c73344d58aba157c74140db81fe036a268c4cf0f6e39aa267c55d0abe3a12266c47b15ca0992265c47b1c651316673855b19b912de2b58e2e894b1acc25244b18ad238ca250c6370bf111ae23584a0895f108c3a644ad8c6e1872253c47f06f11296385875102de1b240ac813d03fa0bac4cc80548947266400d44a18ada1e72240c0ff0d9511c63ce846b836a0b9a233c5fb0bea115613b84fe88a315bc28b444b843e2872223c1a3031d110e773823888571f7c4ab43ed88020fb2213c005194510760028d0884e309c4321441b875e1c643f8440388221fc21f9ca170802334a1eec6bb0d7214e21eac4210fe50f3e1d78746860f37741838c4a879b1554688437181fe0dc21e4c3a713e10e66353866e87270c0c77e8990872315543fa438d880226421b9c27d01b50dc621480b086d315642ae8e0486c715640d189c886b31554289435582b609b40ab4071811201c21a1cd2d0ab234d219fc36b06510cde0028cf8866b0014683431d853e0672061c0c3006507be21081ee862f10847838990860f079476b43058802285a181c42106750bfe0f0815a80b7016c02f84c51f390bf626f862a85f319cc4eb42f785220b040ce42f584ee190a173c12914710b862ae87ac85bb0ae410a42db8482055216cc6730aaa161a0bcc17902a907ee128815483ef07dc2ab81fa85ab19cc32a42d384660a7c4fb42b384a63ef2158c2eb00350abe1718054834f0e4c0d342ad8a1a017a154c2bd1f390a3e32f828e854f168c03082bf12ed0a3e15f8694851b0e1451a853e850f1a9c3334283801605dc0ac428180163ed213dcc7d0c4e31e2137c26f019909e625c8690839307240e0805484d309f438e426588f60de2131c24f0421097e128821084470a7c38e4221896a12f41c141f382be07ca10dc4630c7907ee2af8c6c83ef320c2ac8c6683e708ec0a3835512ad06ae0d58c12805300fc01441ef88d23c020efc3a714b60e120ecc29f04250436249810d0afa0e120ebc00d06c60d3a0d7c29d042506ae2af8c0e835311e42ad8eec834f0e640984189831215742ac8c9a82d300fc0b4418998e61554636416989260434118839913d905960028c1082a306bc0ed819a829f157c11b414d8ab205320a5c03b0639050e4328380824b155c0b240a78a32029a04fc3d7013d048e2b48b3a822b159c16c411386d2276a088c5610685043e0ef86ec821b15bc288410b80861a82084c1e10d89041e2af8376820b011c5584103801a2162060c573018104062318a4e802f005c45340f78a3a1d52079c6b312b503c602386bc81d7119c13d40d585d21992069c573066d034626387c6818f2df4062c41f140d030e13c80cc8183012c1c140a78bae152a04fc3d90655026e2928015013307740ad408f88520cea046c253042101de0fe81ea80a7071c09d40418a2a00a61c8832b07b20e02012c023024e04a446082db024e04a40128029118e129445d84cd0082230c2d286328083049c094814f0052231c35b812d104a22ec1e4811d09f21b440fd809080530c54283865b0d2d00962b082b1024e04a401488c7094a1adc2ba814f025a209408e88bb099a009404d40298cb61a12012c5610c65008e09381290052014c0858041004a035c06a8023011a01dc26688bb0b762bd4342408d8c8a1a1203bc127025200a4029810b00ee010401280d50256035c43f8457025a209435c80230aea047404782f505a222bc04c808d118e1a1c40287a707aa16c4461408d804601dc35c80290082009406a80d7024e04ac094887f08ae023c17a805302160b444578099011a1cf414182f9025a20942ba811d0352027c18b4099824e04a425284a3118e22e42c781d8811f049c094802900ee010401280d50256035c43f8457025a209435c80230aea023c3e68099062e0aa40f9808d09ea129425188c71172164c2e888c2811b) (ReplayFast.packedGroup 6 0x148c2908b0f162e0f0c5968641067a075411c860313bd039e03383d309ad0396074814b01d20dbc30d8501024e04a428380e50bc6039a072c61b00ce039417340e9802e126423480e900460a7c598449989323b2224ec017075e148c58b40e9802e11a423f80e91611126600b831b061a157c2ad855716262cc45938f5f0ba6149412c81d0887f0fec5aa4417825204b4013813f168a019a09bc043026d0c26096812b06da00c2130c1b70275074614f8214826f0794795411d83ca18ba06ac15f0269005e00480dd01aa11dc130853901aa0c6c18a831f061a005c5b5800515e5005e06a801716de001457b401781aa047400b8023024e04ac00080b700720aac11a827d0abe02a208ec4770239035623b806705ce11dc03380170046049c095800114da02da040cba317762b1c2af830880fb00fc777401788ee140409381290a0e005c24d849900763ee200bc539024e04ac00b808117762e3403e81270a72005c0408bbb171a2e9c033812b1596035420883f1026e02dc11a82390e46062c19d8353065904de033841681ab049c095843e8103005c0338469024e04ac06a8ba301022b0c05c81d1082204da05cc12d02523d4a040c30d06360c5429c831f1eb6005c5d18127025601f600780b7046a02e42088039001e04b409386eb00fa020206ac0d500ce0f4e01c82e681ab157c00b812700ce14e4234812b01aa0f4c5c4841b082210fe05c841780020b9a1e9c55f08d204b409483d31ea625f21e9c7770efe0dd674883578e6e29ea06ac067002e2b1c29c8abf024e04ac1738001017202dc208823501a90c265c480a981521b32168c03f13a10aae5538005157503a60938129008e03a2130caff000a2dd20e8c3af0fe23afc1ba418d872a0caa0aac27d05a904de00480b8823b04a40338a388177148430f85a50a9102ae091861b00ce04b40948f7c812307544c3407f884210a45f4406780ce1acc30c407b8a4a2db203bc1710a3e0552033c0670002189430c812d025601dc0178137012201ec58d8bbb171a02ec5e8407b8c3218940338001025604b40178137042609f403d8ba31712157c0c681d503a101ee3128067000201dc30c812b025a00bc09b809100620d4c0ae80ab163e2e4403d8be90a4201fa055c61900ce04ac000812d005e01dc31281370122084c13e803106a6068405580bb1626157c0c681d500722ab205dc421017608d410840ab970a2c3c2af8583060502462858501024e04ac05c808d087d01de05580910a42019c3128077046a047401c8abe80ef019c0008127025602dc01c8076823b0c6c0008127061a04ac12c80b9023a074601c8ac6823b104406ac12d025600bc05dc12d025605744e183568157049c03380010256019403b80b91f8a02ac01183f1065d02ae033803b0c361864048862500ca071c000812b024e01dc05c8411016e08d429081a1025a083409e815d00620d4c056835717462eec2af80aa815b2e345c28b9700b22e7203bc6250a02143c1e1830d00ee024430c85210a2a142c18f84450b160fe406a81c70af902ae52380a99d2608e2048c06700ff145c28085070ad2178c0a5406780ce001c033812d024e01fc04085b90b7e145a03ec1cd142901a6003807e80cf019c56580a9171a075430c81a100d212740e38bd680d3019c56580a9171a07543128bbb061a01dc3978ea91d2208e40a2815d025a049c0958037005e0d4c004833b163602ac056888680cf18cc30c8625061a01dc280850f078602a403381a100d211a44db827d00fa186c2b4851700061484004858a80fb049c09480e680d3157c0d081270252008c13e81910e6a03a4765850b0a02186c559856904ca2b441fc85170a423bbc2224067825a04a40958067075e2e240ea8069105201f440d406983aa0ebc093812902561ea403488af00fb025c57d4067834202ec03386331e9e263c083807d05560b440ea81d10eee2e24754812702561ea419c8a99025a049c08e812b06a60f4c0488037082e04dc1848261125d18ce1c389d080cf049c09488d900ce22ea05dc12d025204ac427881f1062075418d8315063e0c3404b8af281531894280850f07860c3403b8619063604b40938129062a0c7c0958ba71eb62e8c56183af0c6620f440f81c700ba2ebc1c385570dc2283c1bb8353082202a43bb8b131d2202ec11a814702ba00da319c12702561ea41d7812d025204ac0e3805d175e0e1c2ab86e1141e0ddc1a987771d2200c401b800902ba2c4c05581468c633d6430d4625825a04ac16b4619862a0c7c0e58619025a04a402e803b0c36158c28b800106a20c6c18f812b06da00bc2928184811704b409388510115063e56e818e8c371404283849f0295186618f83151705052e011850b0a02049c18a850f061a052c152461785d20a92309c78f1321184625e840e82db05b4113813c88571004215460f922619022fec4c1055117e611785f8840705f4101803688bf117c06642dd84a20b7412f41fb8a5207ea25fc52904a20262242c6930d32121425f83f68bef09d4108445f88be11941fa45f39d16163422ec45d05e917be2e98f908bc700ec01f849e89ef178c6d084f71ce1178e2f08e7b08fe368a2f0c47b08f236aa06cc47b01b1175600480dc836b00f40da8196858705f409d42b1858615da157c26b055d075e13581d70562))) (q (q (ReplayFast.packedGroup 6 0x152114c229045a0152158c4970c521f3c150856913c109d62b7849306fd064e1ca85dd0319018e1a883a50326071c029832f00560ac403141638ffa2abc1b6893f084a060402b803704ea161209cc055025205f409c408383ca010c0cd80570105004e0098162861f0f94195406783020db4033421b8d6a3dc2068c21b01a10b7e3be808e8437148410d82df06590c361e584a9061d0b7e290821b061a0c647c88593065d086e2f6821a84171ad416f84d306b903460688123089d034622785ef0a2e0c4c102820b0b1211dc0688062889f113c32085030a2e16247c883130ad2121a227c319089e3e42243cb6d0d2d11de261858f0d2d11d600a824f08ad0f6604b832a864f15bc07e86e91dea0f64193445f8ac614ba22bc2fd0421113620483f6813302640ad899903910c0e203808083eb07d450e405f80ba298c02f423d84762862090c48d0611047e1818353047a264206cc121023e03620edc55b03b502e601f80b88883003c75744178ab60ebc0ed40a98422084c13e8235015102c64ab80b10de61f821f4c55f0e810bce26e849e84cf079c29d82ef02b505ae094805502d604ea0eec0630b423e7c133414385e605b40ee80550456050a1ebc227003505ee0c58ecb0c1500ce0bd8032809b159c02641958572065212dc1ad00aa0ba4179819e821f139405640f7821e2abc43d80f708b212f4272825b0101043601f810c87a70b8c09f813d04da03aa1e8c51b09590c9e2b7812b064e123c1c1403380160db43fe8033009e08921ccc45f08ca09bc2fb431b8a420c6a1c0c29f01a7084c069821486ef2c9427785b30d9d027e11886cf09be0e6c0c6809f065e11847c780808577189c52c40d384d6034c15d88c900350d2e02382618ace06dc130819d033604fc3b581ff03910d061ca8238867b07d42f441bf87f206fc1fb433981c602d42ca43258426282c00d4321808e3ef40d881ae863f00247ea431b8d4e15a42e24315853619bc177821485931a4c16488ac861f11347b9430d8a822692184c43307f10bf60ad8099133208540e4c2b905ca01520abc0190a56055c3d7813d02760bac0e4409588ea0254045818c832319340c842ed80020e040458382817315ac1cb80b885cf1df45be42d187b20202167c4e509ce1732165cd3f1a92107c6a142b7800a33d2157c3df0a910aae0028cca851b09f47a5428b841a1bfa071c595087601e407183f882ef138c27483f882e705cc0bb805484cf131c1658f9c84bb15a41cc425b87ae0d94195425987ea0bf41fc4201881206f20f5c32b073e02b20edc4791d85075e18e87b709a2155c731411b8052121c0404017802e046a0e4c0170945071600b81da837f005c14641bd802e0a2a0d8c01703ad069e00b85ba832b005c1574143802e1422086c017021904c600b81a6825b005c0e4412b802e2912094c0170379049e00b81be820f005c0e240f1802e2482075c017040102e600b81428037005c00d40ad802e0c82055c017061d025e00b825a8117005c0d84081802e04c202ac01700a901fe2ad847905d901e6129821480d301142d54067827604f4195832d0b2e15342a8851b08c617c413b863e805f005c1b0843906960d3c017832d135e0c941eb84050a7d00be1a0832a804f157c1bd402594920fa2011c47906f1005e011803d044a005a011c129025a009c011861b1e92005a011c025025204b40138267074a00ec0788078802f04a40968027002e140418d8507061a00bc034825901e2019c011849f00db15c459d4069842a019e01780f1025204b4013806700ca1404287812b05ae0f0c01e82e70a0e065414f849f01160094094812d004e0c6c18a831f061a01a40028b75166e11fc5c0406995fe2bb423f8b06805f0094094812d004e099c1d280790002009418d812d063e04ac01783090309019e01282ab004a04a4096802704ce0e9401c807903ca01a2012c025025a04a45a2802701550096012812d02522d14013806705ce3df430d800104ce005c2858501025615a428b8523088a00c419383f4804b04a40968027168a019c7be861b05ce00e4000813b02ba105c13383a50172005c2858507045e103c19683530c62009435982d1015a18b403f806d0e46062c04080ff075e2d22040cac715a22df4571406d817205140a3806d04762b8a03fc129025a009c5a280671efa186c283850b082e08bc207832d06a61acc09d82e7007218c400b815d05a218b413383a5000202b403f87771d523a4419c814517460754563407f825204b40138267074a0e1c1bb81070aae2eba012c12d0252009c5a280671efa105c28085070936008c10680b9002e142c09d82e7007208bc207832d0c62110428783c305a20c5413383a50d320b3c07584ab04fa186c000831f061a1acc0f585c9015a009415b84b3012e01fc040823b1791025e093812b111a24dc4b3809704ba115c39c42d18a423ce428b856b015501a6096812700d1099e096812900c6017401e8066847301144c9414b88f219ea074c55b04cd03962b285a0817303a40728387025a04a40a580b907a203a40a581bb017302e4072414b81ca0e1c096812900ce018a074c0e5070e0b42073c1e10f71039600b80e508ee2c6a072c0e51e52005c0748b1306de019c28585010636143c07382e700722ab424e81070eee3aa474885250a32) (ReplayFast.packedGroup 6 0x36bc11d842c82fb163c0be8d85003705b41278263003608520bec58f1b5a005c6d982411b5e189c04c83f507f60f4c10b822b044e28743e88e910f6a0a2c0ae817d028e015411a8f870dfd0a2e2c78dad07a602641208daf07ea0fe425a813b055e0d4c1b382d1034e14dc26f84e30b9e0a2c1bf85c8855f163c09d80091f8a0caa120c58f040b08140b1403787c200da102c93f00123f143fe41eb87f20fd419284e10d4e18aa0bbc3f907ea094c2ca8f3502ed026610281eb04a20262102c4311b6608141578dae840b163c21881eb0a3e05c436c813d0dba15042a5820503d602641248240890b149425242af83d610441578db51e9a222a157c2350131054e0b6801b82de002c364801b02a501de03b801b0db1026610a81eb0016149404c41eb855e07ac6d78d85082236b42168db5086606f41cfc303073e14e2216cdad085a35cc00b8db312ae1f5c3d581bd07a60fec50f442d9b5a3b84390876312ae08046d942af83d608d4108858f169a11741578db50a420f7e2168516855f07ac6d78dad1b0a08d42c78b4d1b66104410881bd010e0fec10b8489047628740fa8d250fa2154c21a87d90606181c172869b1b6212142aa86671b6d07ae6c285191b5a06f4157843306060d940f542af868a368421882af0b1235cc1e985170aa610442a0849e855f10c46d6823504221224157843311ca146c2168639046606f4181836506560f7c0c085c0855f08d46d68211086236d42a0823b1a4a10d428c8dad037a0c0c1b282af065510e67548438893f144c3b4818b08733a4419d89c7028d10c62c480171ae510b6244821506b7187c331856d0c2d0d1e27f83f70972197424f4345868a14ac512834501ee36bc6d68411086e0d6c6d98db50a56006422b82350b350d1629180f71b5a3614512842d086210e42cf8347068a0cac01883e10159167e21b8db50872349411d84111b5e0d6c6d9859b9116165e2a9851686b710dc218842d0812119c1ad80808b1f35cc2c4c005197d15fe2bf855b024635fa2bfcedf0f1a15fc5608cb68aff0dbc1f38411084215fc65b81f91e6a168a2bfc2531a410b9e173857e8b0b3a8c78b8a7a8b07155c76f42d186d60b422bfc1231af914e629c830288c71484353853d08c609c2061c4010bcd026604c82108063030c018457d800a32ea2a6cf15028d131e6128d4d075e353a1ecc3a501250f5e67680051bb10ece1c383fb06f23d043e1417782ee18aa13cc69104f2101c1fb42718c3a09c4311437f9f160f5a187c56b06fe0ecc263405f807e101c2be83d90a9a0c3c02f43d9880e0f622bec49507b30fe41ec837c88b7118422d83f489f713ec27e840e8acb1b5c06084df076604aa2a8c6d70116030219fc405067d15362028424898733fc68286731a0100d60048034860711641814097812e1ba2233c46709862baa2a4c39f0655151e0d1898a86b70d6c196454184ee23e2168c367010109d6098840704ea0b44195426f8e0a036a066c26f0bee0332272c4dd09ca0dfa29fc35306a114ee204812c8a730d9c19543a187422c0a297c08101562cf2280c7ad0f562874169c3fb03790b1616982c50a0216f44ce43579e2e0d5a1dbc3b70ad603f2287c28912490bd610a821106260bd430f4489842a0ae4108442589121092083c24f020d142e2c989808a130e7c7cf4507865a18441954503883e1fc2280c29105820662277c1a3026913b622e861e89d3156c4fc409182be0242026c04d00a9135e02581be89a718e411944d184ee08ca191c08f047615fc1b84273890a0b14501426d8ab21da20f2c3af0ee5045e1368273042102162b0832280af012c0348239077a09fc0f281170f72015c04243bb8c4e1822120c24100a90886110846107760202266c2890721131e1dc8080897b001466e44b3800a3392256c005195912ae55b83ec89070e1c2664425890602020d3c461034d0e762b08081073a10921e9c21307a608421a6c0190a56043e5128361076a043c1a644a38ba204b2041c56d01050c9e01f832684cf1494133425b8366096a11fc55b047d128612885f2891f02942cf44478ac2151a1e0c559088d046e247811a805f003401741758a3e05d2009c3c100250a3e25c828e84ab149412a41518ada054224ec6370bea0b1425044998c42139c30f44878ae603f2232c55f1c6511560028c0e831f157c0c7444f9992343c23d8d16884b17642cd42cb8596109471284211c75109621184291c390f9652f85fa85cb0d9c1ce832a83fb38040028d16839302ac1fc412d8d1617d409684ed07ca0b0413b820500aa1ab42b184250cd104b62da812c838319b4270866880370b9400d412d89da1a2c2fa827707ca109434585630b360f9427685f50392115413b81c10c8213f4281866d07360fd424d8fbd05de04b20e0c3e503821a2c2b1866909da0f9416085f504ee0a6c02a41c989da1a2c2fa83e5058209dc2b181fd00aa1aa433481c9063507f61f281fd0635109614d812c87cb158c28b85630d1610941f28668884b13b415c868b0bea158c2ce82770536176c02a43e58ac61a2c2d4859c87970dac196846500610bf612f82510a520bf2192c21107ea1b1c311851b02010c4e353861685ef13742228503093d08362b6826b041a0bdc0e2819e836307440d881d884af011c14e8105064a0672123c257048e)) (q (ReplayFast.packedGroup 6 0x13c52582010afa157c3d685130f56062c76581bd0c160fec0d38eb31812112c61c430b93f20d5c276428b845a0094145852706150a2e11681ed009e0bc46d48d931b4a157c65e82010516369a1adc09106890bc629180248517087c28042778a4235f2116c025045a09162928d6c845b013c6b7855f13f20d5c24f41ed8a320092021c0431d69032e1a98a7c805b00b406540259e7600920f4c63f0ef609dc108409988422b52012c0990572009200cc0190489041e00a824481330264087822d020e07a4178401180223aba0f4c04f06b600940f681e9071a107c289878f15ae0a2a1c6c5e10ec2348a0f4c35b002a093c0ad830b083e07a4289838d0f1e0ebc53386ed181107a66e081e503d230e21dfc5d70b3907b61f3804f004a35c46b78d7f0b46107c0f28c2d0dda093c6908eff077e07b2083c099045a043c17880250a2e041c027835b07920ccc2118ad51b550f26691842b1a510bf61f3804f1ae235fc2d1897f1a4201fc1df8efe845b0bc40878099004a08b41e4804f06b611d4019800b08ae08d42138005197a10a417e43cb9342144a1e4c22d021e013c04c835b004a35c46bd84751a4210a4005803308ae07ac6bb422d821e02640128507081208b21c6c51303b61e3c5608cca86ff108c56b436d880207d204cc04f05e22bd423b809885fb3324661888b198d0ae600582fc845b11d41f041eb846a222a0d3ceb31875046608c8eec82fb3d2c39982d4804b0094233414588f206a408cc3fb1da20cba046ce911d521a9c2b48147028a08d40e68f3507921732012c17d02320094027810f034e3ce409183cb03d63b7c3c6808d0516109c56b842106150236046807908760ae430b41eb9ae215fc6bd41a7821e00940be8f2903d6069c02741eb8a2e154c1f3804f1ae2168c2e98d791df23b7c616878d07de10442108d21011a01e42cc8075045a185a0bec119004a05f41b6837f02320094027838d0796292c0af8a19046a07ac108845d07bd12d611a8a1888c707ac244842f05e909c627082708767118c1fa438d824600921b6c20106fd05f60278d7502fa35c409183cb1d3e1da47518ea91d222db46bc84b51ade01d45868c2c82fb10dc799820107ea145c0be840504e1090655783b30ff9069e28f82aa82330464012804f0a2e154c09181a71dbe1e3407b8241051611e456b836d0842369c0fc8cbc86db349c0fc8ca2851736ac6658d29071a37020d3c0250232048c28b863701ee09040d385170c6e154c185842708421da4269828a834f0f9c0278d7f0b4635c46908eff08420d4c05d8ad7046a069a1a3c35314c900d61b680348233009429b8123068e2db47cb857d000a332c6638cc50346143408c43478a2e14dc1a3837e8483023403c825304810d1e204844d0a8613741a345378246013c6bf85371f2e35ba29bc55b0ba635e413689f91d221cdc25a424189120902283c37f1ae913b67598c368877023412984ed0b3105de21d817689a708d421c4025804a119e6b6843d800a32e2012c2f1087a119c2698025009d0d3e1b0800d069d00961e5810f0a0e11e4012451f847e1f4c0d440259dbe1e34185841f004a2972218c431155d14361c387fc8a0f0ccc6d5446789a610f42338507009e0f2c3b48e91054a3b84525430b800a32f2152c2350476084410a8489084e08cc18585d505490f2e5b683ca8a0f10f4269846705e60dfa236c15d0a19119e02782ab08ce16d42748737155e1ff41fd83871f2e156c76f87bb0a0e064423645079b32366c65d84e38ce62702233c2ab009e119c3fe83870b6a36ec274873703223e5c6ca41918ab6144c765819112f9119e2048aae85e710242a1844d08ce0bca269c43d1afe013c2ad851709d23c5c39b84b50ada35ba25aca7b093f3acc616443d887a127c05e44af87f607d224fc43d009e2bd47af8477800a33140928cba821f0034087446d800a3312131c41f04c510f66be804f0a2e3d7c2b180988323068c0c8874888630fec0d4442d883e2b5a1a7c34f08222b5a215c41f15a90f861fb82f707e90f2e2ad85571b7d0ed624482a5061608ca1bfc00519810d9e7598c3086b7156c2af8d9e868b3acc61943258abe2862178cd7d017b001466440999ade04946bc404f809e14942cb8098816f02dc17880bc8133013c2c780990a521292157c5610c2902666da82af1b420ccc04c42af809e14cc2c74107802a041a145c513031618dc30f86210822285c19d83fb06a613fc24e832908da11da131c3a5141909161288456809f013c12282631b6215540918db6848b026465f804f015a36841228db7086236cc20087ad142e1eac2108d2504c636c433985eb042e0232131c0630b1d0916091804e841304643398387041102b62938361001a02b201ac0350197032c28340ad869e0ed421e80ac8483239428d835b0c6e134a027c58f1b6a361404c804f1a4a108c11d8cbf02c636bc120842b1b65090611789cb0eae05743078eb70bf21c8c1fd84ae809f163c04c8db507ce002477780171b6632fc20082031b42107c5048353009e0caa101c00906c221ec027c507009e0f2a0d3c4390f1105f627086610c5502662c780991b5a0fd41fc8017048205f4122817703d609341cc840507a608ac02a820306ce069c290827082fb163c6da817d090a36120bec3451b4205f469284290482) (ReplayFast.packedGroup 6 0x9e2071c0e302ed03961ca80e4858315cc26b42b18ab6129a083c529020d00c60978030854f08cc16086d284af267c12b82eb02090a9601e820c851b11fc76142779eb200c40918e011bce0a3469982770516376213bc0311bce157c2208276851b00c4178828d1bb204dc1908c4702c20ebc058c0ff01610a36018855f1d6609de623826b82f60d7211cc3fb062d07561e3816082cb108c75b8efb0fe5051e23d811880633acc01840f9800a343206ac1d5054902462de85ae80bb0d441d2801f00b900c600282f1006205847de8235012203e40af8c13064a035207cc00514de305a06ac321181d0246178803102c21f3c7de8235042e00140b2815f028e1c8c38d818b0e2e03540d0823903aa13bc04880cb05e2342c01d8351074a1444197806108c203e4207423981960c840028239007633b43028051195233a421087f084730c84675416585e200c40b08fbd046a001411c8a6f02ca0c846774239800a29bc68441f38efa140a0b2c55f0885032e24b82b10f9e3ef415082fb04d608cc3478272811b16b415340738a46043a018c165019600c40398005180e08041458c1b181e29bc60b815f0ad2063c60e8277011a1a9c60c82730e5e19a40d1828c831f10a40f9416585e201cc01880d7019e05dc002828b183a09d40c740d7800a304a065c005006201cc17881650196035c6098c1d0af6063e60781251831032e21b8527144900c61458030816310a411d8580810710a411d80b0806300c403980cf05e20014537818f075e020c677820102be33cc0658ca905fa33d429083b30472118a13bc3a105ca0d4422d82d101560c22065c3af02ee33d413a8f5101960aea13ac3a105ca0d4422d852e831f33ac68481d513561c8c38f818b1d4609dc68582e506a20d4c22d833b08220722041c18f06ba11a40c5840307f100c6145808300e603dc0a080308123157c4c34083800a29bc1788cfd19d2024467c4073800a01cc0418c148357155c08c40d7856a3042041c073000a0bc4041828b14de035a0a4cec91d861da477683c5075a3aa4254830d0676104c7b940d79826303c0d58c17155211ec0af814901ae306a0a4caa9154a177c23d8ec91d860c0477683c5075a104c099c4a91ee5035e74f8edf1d923b0c776898714321c0c3c683ff07fa08d41ea845306e60852041c28b00e600140418c11181e15ec60c812502463072041c073000a0bc460940738516052404182f1066a0f5c0ea818f01ae157c0ea83af00e5035e39187351f1204cc7ab40738c0201cc06b8ea4810705241788275000a0f5c67d855f01ee15ec68980831a2909d67388e5901ee15ec73f82751d010dd60af82ba854b0a944c3414982920dd41d7847b1e060c6c1de8123000a175465943bd82920dd423d818f075e3c0c002812319e9063e1d781d5031d0dd614582f106ea00140918d0e86eb05241ba856905e207c40ea80051a1226ac173872286eb00141ba438d800a33aa1bac2f119d5063e0c7802702661ddc7488f8886370ebc33d430f8cd212e434c4287800a33a2048c55f012105261458149050e157c23d83570f221dfc3ff8264850f0014798414985160bc4002814919d60bc41878d0a829300141788af50a4633e2068c2350292073418d85cd07b603441e184df050d0d9e28d89a686b721ec1ad8a9c86bb157c18540ed81da084a1adc3fb0905020e0af854680af0014654400f80ae003c0414239882208d42a64083877a020c11c4347876e37521a2ce9f0b0a27e2187c55904da0dd44fc430b8e461cd453d42fd847610a42a642f18ade010422842e783161e3c3ae42ab84760dc2046c52101190a9609989ce84ef07541e0427582be15642a34221872e154437440418082022e374839701fa022c3b74041807e1ba477a80fd0082088210ec49307f20fdc22c856f072a139413a41ed880e0c3a0e8c04f004a07b405e816103a209dc10e8d7503ca30b4198844105f908761558d7e83a30744152855b05ce057c291835b1b2608743b48e911d6e175469142e78a463692152c5231b55091605e850682071484081421d8a42148c6d441d18a4635c20b0c28b02c20094027821d0abe074210ec04f004a02f40b082f10ed23aa429085251b1e361c6c185031d6630ba0e8c5251b01069e20f843f0259058617880bd03da009402781a70516058429081d10abe15f2103ceb3186907460e88091068a00146608333199107463b48ea91b3a364c6ca850306cd05866dc8da50a4236f420f8207053e074413f8235186e140c0b08766840f365c2af830a834f0bc405e81ed004a013c6ba8d771ae2069c2ab855f1af235bc290829f03a235f413f84a3046a107c6168d7b075e1ec20d3c2f11ae202f401285211aea35f420f834705cd058628a878d0fb502f605e85210049040e2928d8e817b02f40b0838d004902f60b083c9034e07b402782f3017a0aac2748f17054a3b82018c00d005e2a741b08405073200c40818117040d0586012824505e235c40d38d7f1afa013c2ad8b39166a0f240f682f3196e35ec31387ad0f5606f41fd8407080a07d42f28217043208742c3867504220b9411a80810776286444584c90d3a13640b0841907520d721e4c1ed14990e36292843c834f0a2c0d342c58a2a076410082c4851700f40d8422d8a4a148c6c141a7804a1484145822d03da)))) (q (q (q (ReplayFast.packedGroup 6 0xb7429283130452187a019c1730a4a11d4059828d01960bb40c9803308ba110c6a74033851a064c0b982ed019602cc1418033082210a41fa83f91cc239bc23483af06f61dd43d583fb00f6150c7348e6d09c633d2019c283051a064c0b982ed016614941e58e6103d600cc72d41eb8016080422b81eb1cbd0a0e146819302e60bb40658282851b05cc2928475005e3d2415b82ed073609646ab845d098e0a346a742598a4a11d401781e10ada0b3c17b83f504b213d431542cf805e0fe41678710856f3d24059817305da0e6c1b1841108520fd41fc82590c56138408482b686c7133c141838d0836001423f8cf6850701ec0eb426f889a0bdc2a1417d875e0a241dc40b3857205cc2928475005e02cc6b084cf1a9a01ec6ae81a305da35640928d6304de00bc23f828902fa08046af40b382e602cc002802f050502ce0b9836307c20dbc7a480b304df0a0405e413584fa0f0410981cd042e04d40ae86588167068c002843b08fe02cc144826e87c300bc00284cf19d10b6e08b82da86c70a040b98f49005e0bb405e8e7700f639cc26783631c990a0e03d8cfe8453080426841f78512112a0c9c1e10ada04120b9c3e1000a0bb40b98c1507c20bb40b98005099e3d2426a819282e700140b982b9099e07dc7a485130f1e304c60f842d183905ce0028173099e174c1a883a506a60cbc1fd80c71a1e0fa467a41738066002c29284cf08c209447a484bf0506056c0ac851703ae079c114817288c3133c0028f4903ae11bc1998d0e889311bc72c43e58a6a21aa114c5b70b1a0f8c208844904520afc1f241f780f607da22ec4f11a9d114e229855d0ab235aa22dccf10aaa33da229cd570aaa35421f0c34d07c1112e21184f287c30ae40028cfb000a133c17683e109f233e4223c1451a090f862928af51a0633a467c812519fd0f3e00a824f05fd0e8e19a8dd71bc60e8c6ec4383879e0e0c6eb43b988fe120218bc3171bf615546fa438586d2378c2aa8ddc87070f3c2ab8ddc8297382c0a58d38866b0cd41f0855d1bf5064e2378d0682630b940c9411b807e15bc08d8383070a0ee4098440f8abe110a0f6c40f1cb21564740419383260e54197842503d9011e0238eee848f0e94223832e82f3091c0bc805488870ebc1e58b0b1d85010628a804083bb0ebc529402b8056077204bc4951426295c04b837c887f00547da4273824609ca21dc02f1a090f6e3fb8652865b11ec0d5418b8842144c50b818b06590cde19b8de4879f157c7a2432d87f6141419643b58346274a1d1c0991a590e6e292802481d3123c0744347850e375219dc0051a09077e2108edf0e4a1e340ef4323800a340a179c57707ed09ce1398c4e85db002c1c442ad9f260cba153c3a309fe127434b428f808e0a740d78a0b054d08c601e8a57074a06ec38e82a900c107262b38230837f08a41084045808a3ad2062c421079d02fe2af846e80bb107c1ca80c480970e54575401f876a0852001c04b000637941788df10aaa15746f58377068d000e0df804b0006375c00f828b1bf5007e0df804b0006375c00f8df30aaa37d42e98df9083e00e402780bf0f123aa429f8b7c80730a7438e401f85160bf42a98dfb0aaa37d45b685d305e60e9459281bd0b5a1512001cdc70ab215746fa8dfb024637e400182631be5000e2ae8dfb0ab2048c6fc8df50196013c001835100720d4c622832304ea34c2001c0cb07420e941a88003003e0ab402e418d880a0722062c18d065e0d4c1fd80c5067506fe0df804a846308c438e41bf837e0bc4147843d1bc50a3e178809f06d106fe2aa855d087a027c6ee404d838a0132025c04b01723792025c04b1b8e06fc6fc85210a2e27e42b68dd706ae0a3a0dfcdc70a2627e40df828f9d6631120dfc6f106ae375c17e804f05561754698404b837e012a118c39b046206ec14785a0837f06fc1998f371e4a313a0dfc06501b715ac04540958f1e0c2a025c0db1bfa372c0258f251891012e2b583db1aee0bc428989f90e0e0d5c6ed804b01a609f404a40db85da37242b583db0a2610ec0868dc31e4a30fc38383db1ada374c144803f012b3c9410083db037e3bbc04a846901b510ee1c0843e85db0bb42b5843d0876112c6ba844305e2143c701444b85e23c944fc8357185a3144144803f1e4a080462681bf012a11a41c88c4a88873c94623443f80963bbc06982c104023c9413e8469012a144c76f87070fee110c06d8c51189a0b5462540db887e036c69a83911a75110e6bf85870ca910fe6bd80db1a6d10f62b580411e7910ee1768dd90402377c79b8f25188235bc6f0808300fa34b2041c0ff01050bb62b58f251faa0e5c176832a886f0fec77a405f872e017c77a41198ab60462006c55f06c20034195832d07f60e1c5b04427897a371a207c55f0aae39921fec35307f9102605583148807068c05943ff8aba11921fec9f91e2e08ec75b846d10d50f8619a8dd687bf07344b943db892a01240df43d5800a34421e4c005183d0ef662b8031188902062a48080876b0ed410840fb88fe0a24380402f805e2a741cc80fa876708ec4454373981a001461f42d78d3219aa07dc00d10f603ec16b435d8476156c42243358abe156c6f1432586ae13a218bc5570ab63812186c1bd042e12ba17ec56d04ad09e62af855b1c3109ce0928c4a803314ac00c417784e6) (ReplayFast.packedGroup 6 0x37642b682571e7235d470080b10baa34ca036cdf300bb0084001403981060174036803900160ebc2b48517167637440f98f03010e0242041c03900ba01b400583271b8d0176036800b1ba601746e981e51ba2148423c8b6d1df2373202ec00b00da020c6e88dc7001601746e680a98aaa0cca041cf371b8d01b601c80190152020c036828b075e034404881f281a337842af826a81230dbc2af8383034e3782043c36f08d211ec0b082a3012218ba036c019007202a4041836f0a421a9c036812b063603442af83831a5a04b422f85990566021a095c36f08d211ec12e82a102c101b600c80a900da020a068c6a70a4215a41d7836f06620dec20d877708223a4429e8f3507a20342041c12b02b20dbc19a81f3010505662b683af06de020c78182570b4504ae79c836f02b502a6005808b00720cc400580a90256000c0108df9066a375c173830a8257002c19880bb9f2e000a054c3311676174c79c8f370a42375c0018637054e0fec054835306ca0e4c0958d3104a61262054c63706ce02ec0ae82531f1234c43098722807300e400c800b01523724061c2f104ee37ca054c0c3001600e4178808b015211bc2af838304c63782061c28b007102a6091803881170cc4537800280c300f41d2871d03760cbc03085a109820af434a4039811600e4290800b01523cbc2e9838513f23c5c39b80c31b8e29ec6eb40c393f21cdc78b83af03b6374c53d8de28153022c00c8e031bb2157406d80a881173ce401c4049875e3b0a01cc0db007200640458335009202a420f81f307e502a62378df2811738046fc8083882e382a024c0831bed00e62b6808b0016006401c8317015237cc6fb8df90186334a01cc3310072091c0014039875e00e47008e071c16335423c855b095500e61d780390091020e6ff81e51c1101262d18f0309b63b0a00cc201005e002c0248dc50032020c6ea802f05e2379409ac55f0689020e1458019801600641b7856b02b10066024802f1be2020c6ea802f0092002c00c8dc481073ce401780491bde37b46f88de5010637ac2c187bb0ce600bc0248ded19a215b40f88de90147189c4ca80a30bc90126024856b06de02fe017800b0295012602480bf058a3d7a05fc00b0092020c2b6815901530c5c237408385fa08c2024c00b0106048c024800b010614845b68383017e375c6fd8df501520d5c10b87d5040206f46fb83fb0fc902fe1c184428093002c041852116da0e0c00580488107020c1c180bf0886375a05fc08307060d1409a4083826a15840ac815b14de14ec05f8de11bb6377c06580bd010609d4696415b866a11ba0acc02f029707c400141359b86103c6e3410788520ff416f40e98b6a000a038c55b088501262218dc6805b03fc3fc40198aba0d12005c033001600642678c408033002c0198187009200b4623810700323084621807b1e920e140c54049801600cc03d8c4b0ab20124128825f1e9208a410a820118a209f414c8c4d02ea19cc2508edf0d360f6a024cf49001600cc1408c2d18a20a24176800b00663144616807b1896149423a8c4502f211fc1c88c4c8017002c15c802c801700bc019800b009208a40388dd50a4a11d403d80711a5a0bb46f084291bae0e0c1e540498a4a11d403d819305da0ae46eb802f1baa34b4065838513d63782005c52508ea01ec019818700160d0c02482ed1a6101261f384430091002e0c3828103d6149423a807b005e00cc0058deb05da00bc6f78de5024a00bc6f28d7101fe15646f88179051211fc7a18dec80170a0401980e91e920bb403d83690a4a013c6fa8df91bf60a241368ea50dde07341b8800b123503a60198f4900f60da422140499a6600bc697402d806600b462382ed188a3d2462884790ab60d3462180490137156c04c40499842093c12a809b037e302c0fc8c4c805b00cc1a6802d1bce036c6f98f4909b611ba016c34d0a4a00cc0168def0296064c0248df9026a0ebc7a48e0b08f203a469c824f04aa026c0df8e0709563352024c0490449052e019834d005a37bc2928d7d05da37e41d78f491c16052c00a824f079e056c1ef8de0805b0a0401640c599a237b4052c47903f100b61a68525006602947a4800b05da03141278255013605640ad81bf005a02da062cd2f1a76079469840a5869a00cc0528f49099e05f41cd833502e603141d181f71bf505f60198173066601741c241739ae237540fb8df0826b0cd457a838281672bd416b40338572149403d80b3030e00cc7a481891d3e3a8c3d687170066001460c81a3026a0ed2038c19305da01c2059c0330166064c22a40b381660dbc019817300e21152059c03301660bb40c98c66816705cc01982ed18ce01c67a4825880670ae414080710066061c0b9852508ea02cc03d82ed1e92114c0028443195905e6017826e80e300cc29280b300f60bb41cd8f49063a01c421480051a1e05f468f4071863a03fc0058457046a170a019c1730066094410a8283053209f479c82ed1e92097c29280b300f608040eb817509421a6c0bc8071082204061fa81010d8d05e60eb8e631cba397c33983db1dbd05d6100825105ba097c29288e502ea08cc0bc81170c72169c2a54071875e080412f82dd0fe2106c3b284690dbe0fe41fb8309060608cc18c82db039607340388508850705cc01982299e7207ae128821504be)) (q (ReplayFast.packedGroup 6 0x25600b809d012a02840398e4c814301cc050809d012a13e46748e57014a394a050c09d012a00740398e4e813b005c03980b3012a007427c809d19f239d411b81f918ea273427b409d888e051473e81f9046e17844e68c7e812b005c05f809d055e02547318ceb1cbe397420082d90133085c1e94095813a02fc15781d701ba0264220860501a6025204cc0dd014211e404c81f91aa5037623781470316044460740d388f2105c0fc8c6e817f0274157801d03ae11247598c68813b005c05982af03ae027406980bf1d0e0c1421082371ace110464340d3846e062c6098441195902fe05f84410c0a013c23e823703f2321205fc18b0666034c6b2409d828a053c050860508820272050ceb3014102ce00b82af03ae00740598eb3017d02ce059814f055e00741038eb30b62323464784cd1915034e0b180d181a204fc3ab81c302aa04e2068c22b044e05540ac40b3803a053c15780b31d66323a059c14f003a02cc0ae813b027a068410b8eb3191a322c2c187bb041102ce50c823507a602cc10a822705320562059c22b0525023e06883088077015409382c2803b007401d81bd14ae0f4c202822b044e05647c3829901de1234040c2d10101018e01d829d0af21cc44cf81b501a60bac02a401d87a608ac0a580630f66037400e8b4480c70f4c113822b037a101400b8eb300c6056405a81770166023c05580db85360bea059c24b0dfe10d41cf408f80be00bc03181d707a608ac11381591d66085c0de83fb0166005c0b1815b011e394c0bc8e54811f075c0ba817b01b61da43778ea9047610a450c886b011e0aac29a8c6a82f739847378e69136631c20bcc1f51ca105d66188443009d05ce2218c0e82c3054402a40b380be02ca0a6ce9f051211fc0a6899a829712ec17940b3802e06f452b83d3080a08ac113814b02b20a6c10a82ef01560c5428a80b28157295c24580ab05a21522076c29b042a0bbc2b480ec829708141e9822b044e0564759814b055e061c0eb81bd002e056c0b08769046e05cc6498e91193a00ec7778c2905be3adc11d842907c905ce00b818703ae05842898e9f046e30e464f8c971d96321423f8289029a0de20b0c18703ae0f4c10b81bd07f61eb411b87ab0bd605843398c9103ea32620b0cca103ea32520a5c2af030e075c1e98227045606f41028eb3029605640adc24d012210cc1cf415980aa04a416141558a42093435783e282970f4c10b81bd07f6005c017814b1cfa39d41928c7a829708dc13d833c826b051467b412b88f20fb2088c1111951044e355839c82230f1c65d41018aba157c68840e9876e33a206fccf70ab633aa06dcd4f08863092069c1ad027607fc0cb40d189fa137413840c58d5a02c205fce59046e3202058c30f0cdd02be2ab833281470444275806a814311bc0c58c2a813b321c0a38c3c812b398c0a38d9e806b060401a409182020842036c0111b910196032806c806704bc01940118022002a01cc52105e9006600c8039188e0804048828b00323134005809105e20ef4620855f012a006401c8c47012200bc62185b51892002c61f85d3189e09d4610842907650256005801901220bc41de8273188102460488019007208046234091803202446208095188a31440e480190072311c6268c4b0aaa3b7c3fb82c101a611a40aa4095803231440488c4100c200646268c4b0032160c3fb856d04ae30b423f82d504fa084c152821481230064628800b0072311c0488095005e03a204ac01918a200646268091181600e4623802f1886174c627855d001630fc55c85b518920b843d580a30cea19dc0de83fb03ea085c10c8213042209f411a8ea511160eec0e7841909b20ea410540918122006401c8c47188a15ac05f4091803231346258673001630fc01c8c47005e310c170855d1dbe1fdc3d5826d02ee302c0488c4f01463124089851903d206f41fd85e50bd6085c109821104fa08d432985ff0871024600c8039188e09b4605867305c20dbc3d586ef01c630840de83fb073217ac10b809d0142084c1088885046a17f406f8b05015d009e1ac8ecb0ce6157416a8edd004e1944142838b075a086a01cc0910072088c0058019012a310c04882f1077a00e462585830f1a02c4627841f0fe60c8461640b18246024204ac091016200e2048c039001615b404883310296006462880910ab600e42b68b3b0856313a048c01900e6310a01cc019007201cc62180910246098c627409180323104005803905e209cc1de403980160064039803900ba311201cc019188231442ae8019028a314200cc06d003200e40398de680db002c036803900e63712036c039001601b40398091012a0a2c6ea409585e2379404a8deb025a0fec345855f0ad21034205839d03820c2c150878f114a35c204ac569024a2cec6f740919be2024404a8de51dea0e5c2b2409588f215b417e8d71167617546f78d2f035625fc11d870104d237aa048cdf1012201746f2409188f237542ae81ab1bd60e9419783fb012a1f0a036c06d051601b401c82f10122379409a8dd48163148c7af40919eb201b2043c479048101862b3806080db01cc03680391be2156c062406d80da036c19a83451bad020e01f839706563bd47c083fb168e0df2036c039044201cc6f240398032002c01c8dc901863724198806d1c06156c1d7817b0616) (ReplayFast.packedGroup 6 0x14009c01d00260062007cb3b1a3d000e034800f003a009c29185210a321494020805d000601fc0468de1003a0064032847b139a0742032c01d0032273420f83ef0f123aa45be83531e060e9c00e806503a202bc180832b074a0c1a03fc00f003a010400c827f0a4a1464291800300ba01a4013852105fa0a7c2d1807f1c16026c0218d3880ff00740c380651e060e9c0578263060d0106002804100d2003c01385230a4201fc0508031015233dc67a80df085633aa054c10101a5028600e8cd3199e02362af80d280ff009c034808d001e007403f801919a609fc14f8cd70136010c652407f8a321454018807f1a3634440af82fd199611ec0b28f03196a0ebc0218c1e80ff01fc12b80a080ff107c1f787891d523a445be835306560e1c03f8d0902be175475b8cac811b1484013800f003a3354687803105fa347c227811880d3003c00e85230a2a01a466880311a0a0454674808d04ae32f2046c00f00d2148c013808d008233e2046c01d19a200c4682855b028d01a6002800f003a148c00c806900ea3752034c13901c9003e020800f0a4a02343f48525001e12f429285210a46009c054808d00d202fc2ab80af08de318205fce211c360cb411680bf0c0a34fa05fce250aae144c3c780be80d302a4292808d004e148c29080691c4a388470d85570a261e3c196822d078e34fc05fc37f024e04947134069801e01a429284bc80d3149404680270a42030c0078525011a01a42ab87e880d30ccc013400f8152149404680270a4614846e28dd11b9a003c0578dc6801f02a400c8525011a37342908dd10a463714013800f00d2370c23485591401023605480c500320d0401380bf0a4a02a429080c51ba200640468dc7199a040c096840d018e0f62081c0191b9e10042f3855f026e370a062c0c5000a14940208cdc818b023401380a9018a02fa063c12d081a1a2c205839d0226124422f40c58a4214941a883a504460d4c19783fb018a157c0638e16818b0d441d2832f07f60d4c1c983fb06de11bc2f381471a92075463040bf804e148c2928521011a01041d282231c360cbc70683fb0abe285c0a382cb0c0a08b2046c0270a4614940468e270172147c70d408d8082023401385210a4a02fc725855b082e051c63089cd020502fe1318026811b009c29085251c620d441d28353065e0fec2f3839307fe35047078605007a06ec592808d0e3902a605f80b90a4a0314013814f0a4238c471980a9055e38b2062c0b9018903ae0b38a51027d03160a780bf004e148428c85251c62056c0758a671c5e0314307815481d714642908525017e009c7188e2b029e107c0ad80eb002e38ba075c7870f561e243ec840112ae287411a8217013a04f409f80eb041d056e29280bf19b905561f583fb0bf233745338e2e829f148c29280bf0172386a061ce450aae030a05fc0270a4614940a78cdb02aa389c05f847903f2005c71141558a3214842928523029e389470f802702aa00ac710415599b6155c0a3822d002e1f3c711821706d9053e292814f0abe155c05f802b1c2602c411781d8817f156c2ab8279017e391a0a7c0270666149429080270187051c0c581030c0a3522013c5230a4a009c70e80c3029e00140368041005638a40f6846f1d6631620a7c525004e337a061c525004e030c0a5caf100d9030e28a8470804f010400e852103fa0074291814b07ae009c26a80310185052e00e85190baa04ec0a4c075003104ee01880051a0e3464689835d195d030e00e80c2827300742af855d1bca0bc46f8413585220a5c0264129803a37540188e56824f145411682571c1903ae14d80ea822b15740394111822203d40398f370719044679c80f500e6044401880050269044603980f5003a0f5c7598287000a05ca07ac01d01df3acc00c407380e6034a072c0d3003a0356762801881a7009c00e8eb300320354069805f0ad6007400c8005182a00fc77781df180d037600282011835009e7598027068a034e06e8c10804f3acc069801d0032009c06a801d003200c41e44027803a006406a80dd182a304c5528aa9003a009c00c40dd803a001400c40d3803a006401883450792034c100835106a6007400c8005183616d42e98c1706ea3072069c01d003227e439b80051826007400c800518320ed40c8827d070e08543fe8235108a305a013c5130f1e08fc23c8eed15ae00142548413004e0522050c4790141008e1fd8b01004501761b7801d0282017204ac2170129008e2ad8022818b05fc5a540a58aae0f3204ac3fb05b1014e01f8169092603d2015c053038e0abc1d283510ac600aa00ec017012a034c2b1801d018a0e54052809d1f1e1a3418a812701c9031604a80d3003a031201dc09d0076049c14a822b0d1e0b32062c09d0af6158c3a1803b05361ab418a8213042a19a47c782eb018a126c27d84df065e142c2e440c59f1e0b944e6849107860b442e48593065502c67af8571053e15e405885bd03b2066411381ad018a015201ac03502c5034e00b809501ba027409f81290386034a06ec0950456089c0ac80d3853603162b480c4817f06dc04e813f045600ec14b81e3022902562358094816715742ac8d1c814b0ab4195409581720252050c47d009d009e23c855f0a263b7c11f81db0f1e1fdc1e283ad15ae1e8c20f8783004e0e3a04ec2270ead))) (q (q (ReplayFast.packedGroup 6 0x1c74f404f88d6013a014c36f096e00a2027c4b31b9d00d666e808b006a02447144035800e337425e8dc7006a013c0328d411c5e100402e8e1b142e108c0568e30806b01940338e2d010e00d2032c4bd002e371a027c0071c56021400b8eef1c5238bc1018edf0f1a0194718807919ba0234560804f082203842c840659c3601947144085800e005c71780e3010902360038e2f019e02540468e29099607e204ac0270123021c0158e2c811b38bc0438e2d00ce001c71581bd07f6023471881f5042e087c1e98dc6811b021c2e98e2c810f021c7198427002e38bc044c3d3012a06f2043ccdd000a371c52b86450aea08040de80eb080a02ac1fc839f09ce12c4333408587a60c34718407f800e27fa03bc007130d01be7068e1703ca386202ec0070315016e003805d18b2016c6318077028a315a02dc05d004d005600a807700de3154056800700ee0054606806f18aa017462c840100b6316c62b8c6103ea07e400681a9043e11ec6298c63003230bc1a580b080ef001c1db805d18b20bc463187691d523b7c3c68c55023e308c18f8c2f086e265a037cc0d000e017462c8edf0f1a315c533812b18c2048c631405b94de016c00380f718aa017462c818b1845016e0038c6300ba316403e808718ad013600387ac806f001c289400b800e00bc01b804d0016017403781108017016c005404d806e3e5c003807f06de013401b807700ba0074017807318ca31c463985190a1a266c05e8605020e309203fc007006e01dc02e807300fe3e5c633407f804200da03bc0f3001501be7cb8037806e01dc037805d003a00640178201002a00146088c17183a063c2ea8c06806f01bc02e801d003200dc0af8b20806f001c037805d096a0ce4048842f019a10cc01b4077800e01bc02e801d003201cc22a4037842201bc02e801d091208041198117037a0c0c20382d1006e14e2037c00b07a608ac0b6806f049205aa037c00b07a6054c10a401580ee007462f807f02ae31ec003801d18be01bc6468015028e062c61c843f185101fe00e816f18bd01be003806f003a317c0268c9f002a0abc64b846b18de0a040a68c3880df037400c4015802a321202dc17100b5005600a805f1919005600a82f1193d0056003806f185201dc00e8c5f002a3f5461c847d086e3bb203bc019000a306a037c007076e062c63d405d86e601341578c5d01320134631820118be0b4c16c405b82da094412f81fb002e08540a18077094101367a4812314de01046308c5b0402317c003804d003206f41fd809903e901365888041803a00c400c403f82523832013c0031e51004e0f381d304cd003e00e805c800f3d3401f804d0026009c2aa8e33003a021400c8007001d009e009804d000e3d34716801d010a006401f800e802700fc003804d1e9a156c2ab8e47003a021400c800f800a01fa003c03f000e023404280270ab60104007801304c20cec00c400f8082009c003855b011a09840428019009a00fc2a98005001e16d40308eef04c6080409d4027804e01067a6804d000e0234130808501360062013c0070e3a001c2a9808d0142066c0e680410622009c00e80850032013414e80a300b60224256801d013e006420e89ab0e46180403780d6814700240648243016d02860dd80068083001c0468553026a0282013c08d007e001c2a980410142009c0dc82bf077d009e0e28026814306740cf81b90389010601f8183014e18ec0038553062206ec0204027804e067a04fc0bd004b000c012409b807e0014262408d807a001a035c06901ce07840cf80f10a4a14c4084404d800e154c238804d06ee001a026c04d0aaa021400c8005007e154c00383b71a0a0e5c2438389005203041d380091a3211a433d8cb4809b021400c8005076e001c2a98cff07120e5c2438029001203041d38d1503de32c2013c06b05d201340c180a70c72009a045c0051b8d021603a800680ff0294685855b1a3900fe01f8381000d00fe01f800700fe154c49d407f853e001a01fc00700ba001c111800700d200fc3f48557097901a6085800a80bb00c409b8018807f37342ab8dc6800f00fc02e801d0062006400382f107062db47d5800307420f6202ec05d007e01fc03480de80ff017401f801d013e0e14002845a80d300740028334805300a41cb876f067e109202ec03f00ba007419a855f0aba0f5202ec09f007e00741c28005016500fe01f80538a4a012e2528010807f00fc2af855900960ffc716805300b901965338cdc80bb000c57a40538abe156471683ff0aa600bc70d805305ca09d41d085d319ba01740de83f1062a162c154803b000a022a02ec18d07e9014e01785530c52069422c80530c0a11142908af480a7125c35582a10cdd012e025803f013e15642ae8e4707ce000c228404b807e15642ae805d00a6012c032821d1c91014e100805280cb177c098805380a6391a02ec5590aba000c71e8af51c6d00fe01f8e1100ba383c2ab8e13074201944e683d880cb3364002802b0031017601f8e110262384c2aa810d1c3100fe1f38003021e383401f8e1904f21554707809f1c2500fe1f38003007e383c2ab8af51c2500fe2a9803f02360e5c07e8eef06d60ca41d382391a7901061df85cb0109009e05186b100d5004e0098027076e3442013c361004d004e1b083510026155c0028d1c804f) (ReplayFast.packedGroup 6 0x4602e8d3c801f35546a98a6719510016005812f07ae003c00480110152001405c8cea8023003c004805d08aa110402b400f801604bc008800d00620cc40028cf700ce1e340748003069e33aa006c00f003200d40098015001a002200cc015076e002200ac0150882016c054807d0069005600280a7001d004e009851c801f002c57840098016002400c8e4f001e0054008851f007d006600c81150032007c018833a803f0054077401981860056242800b003a387405c803500160074013851f0131003e0078073001200aa007c0b900a600d2004c013003a052421e8013000a003c00a8cfd0ada050467c8b3b0011003e00a8013001e0014682852d087a00b467c40158016004c0a08b2f017d002675980091c4a0074191801880133acc004800b003a00640af809500e6000c00a8c650baa309a00ac037000a057c03b81cd009a1e941ee878f00ca1de4381801519d20dbc2b681050042036404380850fe622941d883ab082a04ca00ac15f06de001430685cf19d215b42e38105074e021c01040098016000c759801500ca00dc3c787790012007c0624009802e004c7068af51c42028c02c8d83001203b44dd40158026383403280371d461de43c78015024a02da00ac0c506fe02bc69f801500123ed46c1402180160074012401f80461f0a00ac01300b6006403781dd08063882005c201007a00e47598041002a04bc014800b012e00ec010801f008e33ba005c00b005e00540528005007a00a4675402f805e00a401e8287002900f603980388077001400a40398072014c759805b0152017c01a4039802a0014029802f19b500567598019037a0fec00e805307a6085c00a8035008600f40408053003a00d41e98217037a0fec01e8123018a0804290808f080a08ac759805b0052012401c82350c560fe420880a90076014c759801d00b600bc6c180fb1a7d00f60298201000e3acc02d802f0079012602980350402001c759805b005e0ce401ec0a90079010e759820500310056759801900a6080479b801d05e20314003801507a600840de821707f602240488e450c4e38fa01dc0531d66007402d802f00523834019c0b9009d00ae00e8346802b04c40158073008600ec15780110029002e759800a805701ec0198049005200ac6e1403382623acc0248043006602aa024c043005203d40028eb30262002c0528cea808f08d404d4043808600bc014807319d200bc014804300e600740028dd4808701ec0178cdb07ce00ac002806c807700ec077804305e2011c75980ac808f00c4060403d813a389201dc3a10ac6024c0de803d080a00ec17284088087149457a403d9f3a0b1c3614029808600a40528075001500a6023803d005e1754014403d802601d402380050062010c017800b0152341410080130ada00f4023803100c20b240a8804306de00740a0802f07ce0bf400580b503e2091403880ff19fa130c0af891d022e0612023c013003a0522021c05f002600740a0802f0176010c00280488087015402380130086063c0028f391a1d015600285d5195901267cb8d08808f080407c404380260074017805f066d00b62188cfc8027010c016816d00260004021802d0ada039c12d806a802700b4021854f0ada078417f8013027e06540cc4013805a14940f083550086153c0d981b700aa010c016856d0025010e034802d805a10f4021801705fa02cc04f4043808600b6016846b0295010e023804908d6031c21e8035003235b423d807f008610846954047800e011c2008049087a00d406580630032373413f811d04fa0be406240cb81260182023c0c7008e029e02e8ca68093031c21e8035000a012402389cd194e016c21080a6809304bc063843d006a027c23d804900ea016a063c2b519b600142358dc4805b10f401a802f018e080401640c7887a005601a8eb30029031604c802f1c4e02e40638034813302e401a8e3d018a389c59180991b21031605c80351c7a02a4062805a80d715b403540c9803a00d2063c0a91d66016a062cec50882389c02e8d4a8187004440440c1805e0d2205fcde7003a3872056cf49015902f60018f3a816f02bc71040b3814200d2058c0030949028e765878f014502be0158808805b11ac6e28eb3005a175469f402d807a06c462a80af1c4e04bc1478d8308fe001c0588c550362389c6c1802d04fa083410a40af800e00f40d88e27042606bc13e8d8308fe02bc69f802d016319cc0308e20815f084c148821105c6090c0b04081837a04842028407010101b6036802f1b8902b602080ab802a00d204ec08d1c3d024e013802b019500561008014809f02a401a401581520052014c0051955001e0278029006a00bc71180070155013e0038d8d1c72000c0878e2300ba18146a34007800e02e401a4007809e38540568e430126009c0038e488127024c7658036812702747248a57005e388c06781dd0562016c1c38092813b12cc6e780ad02ee0272056c4b30056373a055cd8d139a02a402d409d837a10143a1809d0156036c0ac4007800e0532039c00700e501260038048805b001c01640a9800e11ba053c0070795029600384428147001c40540a1800e051a04dc00710890266003835a812b001c11e4091800e0cf2046c00703e9022e00382ba810f001c4884085800e099203cc0071d91019e0038ede80cb)) (q (ReplayFast.packedGroup 3 0x344077800500120edc00b8053000a002400e800700020cac197835f06a60fec0058f59001d002e005801d00a638ec71a808d08e6022a007c053003a031419783fb03520322000c005000201440044001800a00241c38053019201e40058001003a014c7ac8fb509950016077801d00a63acc02d80a901720322001c003001602f2001c00b000600146ec801d01623842001c0130012005400e8003001e00cc02d400f802a004c004805d00ce1e3400b82b90036003a001c00b0006012c00a801d0026002400889cd006a02846c04011808a004200ac00501dd004e00280d5164614cc00e8d81006e02843c780830191) (ReplayFast.packedGroup 0 0x100e6000a000c053001a03bc10280ef002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30050 : (runProg 6 (evenMask 217) (s30050,get4 s30050 0) p30050).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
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
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [15] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [63] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h57 h68 h70 h73 h74 h89 h98 h114 h119 h121
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u68 Z141 68)
  have u6 := (R u70 Z247 70)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s30050 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3876,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 Z1238 96),Z5669,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2146,Z6704,Z2146,Z2146⟩,⟨Z3006,Z7550,Z3006,Z3006⟩⟩,⟨⟨Z348,Z4910,Z348,Z348⟩,⟨Z1476,Z5864,Z1476,Z1476⟩,⟨Z2318,Z7145,Z2318,Z2318⟩,⟨Z3179,Z7798,Z3179,Z3179⟩⟩,⟨⟨Z736,Z5167,Z736,Z736⟩,⟨(R u32 Z1634 32),(R Z6208 u74 74),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2476 112),(R Z7262 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3443⟩,⟨⟨(R u68 Z1031 68),Z5359,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R Z1920 u97 97),Z6398,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R Z2755 u50 50),Z7411,(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3672⟩⟩,⟨⟨⟨(R u68 Z175 68),Z4746,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R Z1329 u25 25),Z5720,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2204,Z7054,Z2204,Z2204⟩,⟨(R Z3049 u121 121),Z7600,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R u2 Z476 2),Z5049,(R u2 Z476 2),(R u2 Z476 2)⟩,⟨(R u89 Z1511 89),Z5943,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u48 Z2349 48),Z7172,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3234⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5217,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1656 96),Z6268,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u119 (R u113 Z2612 113) 119),Z7293,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3503⟩,⟨⟨Z1095,Z5404,Z1095,Z1095⟩,⟨(R u98 Z1967 98),Z6448,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R Z2785 u114 114),Z7453,(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4780,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u89 Z1388 89),Z5760,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2237,Z7083,Z2237,Z2237⟩,⟨Z3103,Z7620,Z3103,Z3103⟩⟩,⟨⟨(R Z586 u4 4),Z5068,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u96 Z1556 96),Z6120,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2387 112),(R Z7195 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z936,Z5258,Z936,Z936⟩,⟨Z1797,Z6300,Z1797,Z1797⟩,⟨Z2671,Z7324,Z2671,Z2671⟩,Z3564⟩,⟨⟨(R u70 Z1137 70),Z5480,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u119 Z2022 119),Z6580,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 Z2833 119),Z7487,(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3823⟩⟩,⟨⟨⟨(R u70 (R Z298 u66 66) 70),Z4857,(R u70 (R Z298 u66 66) 70),(R u70 (R Z298 u66 66) 70)⟩,⟨(R u32 Z1425 32),Z5830,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2279 112),Z7105,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3145,Z7665,Z3145,Z3145⟩⟩,⟨⟨Z658,Z5127,Z658,Z658⟩,⟨(R u32 Z1582 32),Z6160,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2430 112),(R Z7221 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3388⟩,⟨⟨Z996,Z5290,Z996,Z996⟩,⟨(R u98 (R u68 Z1848 68) 98),Z6340,(R u98 (R u68 Z1848 68) 98),(R u98 (R u68 Z1848 68) 98)⟩,⟨(R u119 (R u113 Z2708 113) 119),Z7368,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3642⟩,⟨⟨(R u119 Z1187 119),Z5573,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u112 Z2071 112),Z6626,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2958,Z7510,Z2958,Z2958⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3880,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u96 Z1245 96),Z5693,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u98 Z2170 98),(R Z7038 u74 74),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7565,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z353,Z4926,Z353,Z353⟩,⟨Z1486,Z5868,Z1486,Z1486⟩,⟨Z2332,Z7152,Z2332,Z2332⟩,Z3184⟩,⟨⟨Z740,Z5184,Z740,Z740⟩,⟨(R u32 Z1642 32),Z6234,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2482 112),(R Z7266 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3451⟩,⟨⟨Z1044,Z5368,Z1044,Z1044⟩,⟨Z1927,Z6414,Z1927,Z1927⟩,⟨Z2762,Z7417,Z2762,Z2762⟩,Z3699⟩⟩,⟨⟨⟨(R u68 Z185 68),Z4754,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u89 Z1337 89),Z5733,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2209,Z7065,Z2209,Z2209⟩,⟨Z3055,Z7605,Z3055,Z3055⟩⟩,⟨⟨Z519,Z5056,Z519,Z519⟩,⟨(R u32 Z1521 32),(R Z6103 u74 74),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2359 48),(R Z7176 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3250⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5231,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z6282,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u113 Z2616 113),Z7306,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3514⟩,⟨⟨(R Z1119 u6 6),Z5411,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1978,Z6464,Z1978,Z1978⟩,⟨(R u119 Z2818 119),Z7459,(R u119 Z2818 119),(R u119 Z2818 119)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4807,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u89 Z1397 89),Z5776,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u48 Z2247 48),Z7089,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3108,Z7631,Z3108,Z3108⟩⟩,⟨⟨(R u68 Z599 68),Z5072,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u96 Z1560 96),Z6136,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2401,(R Z7200 u74 74),Z2401,Z2401⟩,Z3322⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5262,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1812 u97 97),Z6314,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R Z2675 u114 114),Z7330,(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z3589⟩,⟨⟨(R u70 Z1141 70),Z5505,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u48 Z2039 48),Z6594,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 Z2837 119),Z7494,(R u119 Z2837 119),(R u119 Z2837 119)⟩,Z3830⟩⟩,⟨⟨⟨Z309,Z4874,Z309,Z309⟩,⟨(R u32 Z1432 32),Z5837,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2295,Z7111,Z2295,Z2295⟩,⟨(R Z3153 u121 121),Z7680,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R Z666 u73 73),Z5139,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1602 96),Z6168,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2434 112),(R Z7229 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3395⟩,⟨⟨(R Z1015 u4 4),Z5301,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u98 Z1858 98),Z6348,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u119 (R u113 Z2718 113) 119),Z7377,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3649⟩,⟨⟨(R u119 Z1193 119),Z5582,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6646,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7533,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3884,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5701,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2189,(R Z7044 u74 74),Z2189,Z2189⟩,⟨Z3031,Z7571,Z3031,Z3031⟩⟩,⟨⟨(R (R Z379 u4 4) u6 6),Z4933,(R (R Z379 u4 4) u6 6),(R (R Z379 u4 4) u6 6)⟩,⟨(R u89 Z1497 89),Z5872,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2337,Z7158,Z2337,Z2337⟩,Z3205⟩,⟨⟨Z748,Z5189,Z748,Z748⟩,⟨(R u96 Z1648 96),Z6244,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2487 112),(R Z7271 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3460⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5372,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u98 Z1951 98),Z6422,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2769,Z7422,Z2769,Z2769⟩,Z3706⟩⟩,⟨⟨⟨(R u68 (R Z189 u66 66) 68),Z4760,(R u68 (R Z189 u66 66) 68),(R u68 (R Z189 u66 66) 68)⟩,⟨Z1348,Z5745,Z1348,Z1348⟩,⟨Z2226,Z7070,Z2226,Z2226⟩,⟨Z3075,Z7610,Z3075,Z3075⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5060,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1532 32),Z6109,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2363 48),(R Z7183 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3260⟩,⟨⟨Z894,Z5242,Z894,Z894⟩,⟨Z1765,Z6290,Z1765,Z1765⟩,⟨Z2646,Z7312,Z2646,Z2646⟩,Z3521⟩,⟨⟨Z1125,Z5416,Z1125,Z1125⟩,⟨Z1992,Z6476,Z1992,Z1992⟩,⟨(R u119 Z2822 119),Z7463,(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3769⟩⟩,⟨⟨⟨(R u70 Z282 70),Z4821,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨(R u89 Z1401 89),Z5788,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u48 Z2255 48),Z7094,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3126 u57 57),Z7654,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z621,Z5097,Z621,Z621⟩,⟨(R u32 Z1574 32),Z6142,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2405 48),(R Z7206 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3331⟩,⟨⟨Z979,Z5266,Z979,Z979⟩,⟨(R Z1817 u97 97),Z6320,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R Z2680 u114 114),Z7338,(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3613⟩,⟨⟨Z1151,Z5526,Z1151,Z1151⟩,⟨(R u48 Z2047 48),Z6602,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2864 u55 55),Z7499,(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3843⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4884,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1446 96),Z5853,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2305,Z7116,Z2305,Z2305⟩,⟨Z3158,Z7769,Z3158,Z3158⟩⟩,⟨⟨Z677,Z5143,Z677,Z677⟩,⟨(R u96 Z1606 96),(R Z6181 u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2458 48),(R Z7233 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3428⟩,⟨⟨Z1019,Z5306,Z1019,Z1019⟩,⟨Z1873,Z6356,Z1873,Z1873⟩,⟨(R u113 Z2725 113),Z7402,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3658⟩,⟨⟨(R u32 Z1210 32),Z5597,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2110,Z6664,Z2110,Z2110⟩,⟨Z2988,Z7538,Z2988,Z2988⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4736,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1323,Z5707,Z1323,Z1323⟩,⟨Z2197,(R Z7048 u74 74),Z2197,Z2197⟩,⟨Z3044,Z7577,Z3044,Z3044⟩⟩,⟨⟨Z471,Z5007,Z471,Z471⟩,⟨(R u89 Z1504 89),Z5903,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2342,Z7165,Z2342,Z2342⟩,Z3210⟩,⟨⟨Z774,Z5203,Z774,Z774⟩,⟨(R u96 Z1652 96),Z6260,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u119 (R u113 Z2602 113) 119),(R Z7277 u74 74),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,Z3489⟩,⟨⟨(R Z1090 u81 81),Z5381,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u70 Z1959 70),Z6432,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨Z2780,Z7429,Z2780,Z2780⟩,Z3733⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4766,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1378,Z5749,Z1378,Z1378⟩,⟨Z2230,Z7079,Z2230,Z2230⟩,⟨Z3087,Z7615,Z3087,Z3087⟩⟩,⟨⟨(R Z560 u73 73),Z5064,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u96 Z1546 96),Z6113,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2377 112),(R Z7189 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5253,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6295,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7318,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3528⟩,⟨⟨Z1130,Z5430,Z1130,Z1130⟩,⟨(R u119 Z2017 119),Z6492,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 Z2829 119),Z7468,(R u119 Z2829 119),(R u119 Z2829 119)⟩,Z3793⟩⟩,⟨⟨⟨(R u70 Z293 70),Z4848,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨Z1411,Z5816,Z1411,Z1411⟩,⟨(R u112 Z2269 112),Z7100,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3134,Z7660,Z3134,Z3134⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5107,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1578 32),Z6146,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2410 48),(R Z7215 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3339⟩,⟨⟨(R Z986 u81 81),Z5280,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R Z1844 u4 4) u34 34),Z6328,(R (R Z1844 u4 4) u34 34),(R (R Z1844 u4 4) u34 34)⟩,⟨(R u49 Z2688 49),Z7362,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3617⟩,⟨⟨(R Z1173 u55 55),Z5541,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u112 Z2061 112),Z6612,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 Z2869 119),Z7505,(R u119 Z2869 119),(R u119 Z2869 119)⟩,Z3852⟩⟩,⟨⟨⟨Z342,Z4897,Z342,Z342⟩,⟨(R u96 Z1456 96),Z5859,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2312,Z7139,Z2312,Z2312⟩,⟨Z3166,Z7776,Z3166,Z3166⟩⟩,⟨⟨(R u70 Z706 70),Z5147,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u32 Z1629 32),(R Z6188 u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2471 48),(R Z7257 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3434⟩,⟨⟨Z1024,Z5310,Z1024,Z1024⟩,⟨(R (R Z1896 u5 5) u33 33),Z6376,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2748,Z7406,Z2748,Z2748⟩,Z3665⟩,⟨⟨(R u32 Z1219 32),Z5649,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z6680,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R (R Z2996 u114 114) u121 121),Z7544,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z3871⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z3877,(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨(R u96 Z1241 96),Z5671,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2162 u34 34),Z6708,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3009,Z7551,Z3009,Z3009⟩⟩,⟨⟨Z349,Z4916,Z349,Z349⟩,⟨Z1480,Z5865,Z1480,Z1480⟩,⟨Z2326,Z7147,Z2326,Z2326⟩,⟨Z3180,Z7802,Z3180,Z3180⟩⟩,⟨⟨Z737,Z5173,Z737,Z737⟩,⟨(R u32 Z1636 32),(R Z6212 u74 74),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2477 112),(R Z7263 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3445⟩,⟨⟨(R u68 Z1035 68),Z5360,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R Z1922 u97 97),Z6400,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R Z2756 u50 50),Z7414,(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z176 68),Z4749,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R Z1330 u25 25),Z5724,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2205,Z7055,Z2205,Z2205⟩,⟨(R Z3051 u121 121),Z7602,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R u2 Z479 2),Z5050,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨Z1512,Z5951,Z1512,Z1512⟩,⟨(R u48 Z2350 48),(R Z7173 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R Z3235 u55 55)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5224,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1657 96),Z6270,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u119 (R u113 Z2613 113) 119),Z7298,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3505⟩,⟨⟨Z1102,Z5405,Z1102,Z1102⟩,⟨(R u98 (R u70 Z1968 70) 98),Z6458,(R u98 (R u70 Z1968 70) 98),(R u98 (R u70 Z1968 70) 98)⟩,⟨(R Z2786 u114 114),Z7454,(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4782,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u89 Z1389 89),Z5764,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2238,Z7086,Z2238,Z2238⟩,⟨Z3104,Z7624,Z3104,Z3104⟩⟩,⟨⟨Z588,Z5069,Z588,Z588⟩,⟨(R u96 Z1557 96),Z6122,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2388 112),(R Z7196 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z941,Z5259,Z941,Z941⟩,⟨Z1798,Z6302,Z1798,Z1798⟩,⟨Z2672,Z7325,Z2672,Z2672⟩,Z3566⟩,⟨⟨(R u70 Z1138 70),Z5484,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z2025,Z6582,Z2025,Z2025⟩,⟨(R u119 Z2834 119),Z7489,(R u119 Z2834 119),(R u119 Z2834 119)⟩,Z3827⟩⟩,⟨⟨⟨(R u70 (R Z299 u66 66) 70),Z4858,(R u70 (R Z299 u66 66) 70),(R u70 (R Z299 u66 66) 70)⟩,⟨(R u32 Z1426 32),Z5832,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2280 112),Z7106,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3146,Z7666,Z3146,Z3146⟩⟩,⟨⟨Z660,Z5133,Z660,Z660⟩,⟨(R u96 Z1599 96),Z6162,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2431 112),(R Z7222 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3392⟩,⟨⟨Z998,Z5293,Z998,Z998⟩,⟨(R u68 Z1854 68),Z6342,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2712 113),Z7369,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3644⟩,⟨⟨(R u119 Z1189 119),Z5574,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u112 Z2073 112),Z6628,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2959,Z7511,Z2959,Z2959⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3881,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u96 Z1247 96),Z5694,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u98 Z2176 98),(R Z7039 u74 74),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7566,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z375 u4 4) u6 6),Z4929,(R (R Z375 u4 4) u6 6),(R (R Z375 u4 4) u6 6)⟩,⟨(R Z1487 u25 25),Z5869,(R Z1487 u25 25),(R Z1487 u25 25)⟩,⟨Z2333,Z7153,Z2333,Z2333⟩,Z3189⟩,⟨⟨Z741,Z5185,Z741,Z741⟩,⟨(R u96 Z1644 96),Z6236,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2483 112),(R Z7267 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3452⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5369,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1932,Z6416,Z1932,Z1932⟩,⟨Z2763,Z7418,Z2763,Z2763⟩,Z3701⟩⟩,⟨⟨⟨(R u68 Z186 68),Z4755,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u89 Z1338 89),Z5738,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2212,Z7067,Z2212,Z2212⟩,⟨Z3060,Z7606,Z3060,Z3060⟩⟩,⟨⟨Z522,Z5057,Z522,Z522⟩,⟨(R u32 Z1522 32),(R Z6104 u74 74),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2360 48),(R Z7179 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u119 Z3251 119)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5233,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z6284,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2617 113),Z7307,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3515⟩,⟨⟨(R Z1121 u6 6),Z5413,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1981,Z6468,Z1981,Z1981⟩,⟨(R u119 Z2819 119),Z7460,(R u119 Z2819 119),(R u119 Z2819 119)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4808,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u89 Z1398 89),Z5784,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u48 Z2249 48),Z7090,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3109,Z7632,Z3109,Z3109⟩⟩,⟨⟨(R u68 Z600 68),Z5077,(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R u96 Z1561 96),Z6138,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2402 48),(R Z7201 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3324⟩,⟨⟨Z967,Z5263,Z967,Z967⟩,⟨(R Z1813 u97 97),Z6315,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R Z2676 u114 114),Z7331,(R Z2676 u114 114),(R Z2676 u114 114)⟩,Z3591⟩,⟨⟨Z1143,Z5506,Z1143,Z1143⟩,⟨(R u48 Z2041 48),Z6596,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 Z2838 119),Z7495,(R u119 Z2838 119),(R u119 Z2838 119)⟩,Z3831⟩⟩,⟨⟨⟨Z310,Z4875,Z310,Z310⟩,⟨(R u96 Z1440 96),Z5840,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2300,Z7112,Z2300,Z2300⟩,⟨(R Z3154 u121 121),Z7681,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R Z667 u73 73),Z5140,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1603 96),(R Z6172 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2435 112),(R Z7230 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3397⟩,⟨⟨Z1016,Z5303,Z1016,Z1016⟩,⟨(R u98 (R u68 Z1859 68) 98),Z6350,(R u98 (R u68 Z1859 68) 98),(R u98 (R u68 Z1859 68) 98)⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7391,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3651⟩,⟨⟨Z1195,Z5583,Z1195,Z1195⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6648,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7534,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3885,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5702,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2191,(R Z7045 u74 74),Z2191,Z2191⟩,⟨Z3032,Z7573,Z3032,Z3032⟩⟩,⟨⟨(R u70 (R u68 Z380 68) 70),Z4935,(R u70 (R u68 Z380 68) 70),(R u70 (R u68 Z380 68) 70)⟩,⟨(R u89 Z1498 89),Z5883,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2338,Z7160,Z2338,Z2338⟩,Z3206⟩,⟨⟨Z749,Z5191,Z749,Z749⟩,⟨(R u96 Z1649 96),Z6246,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7272 u74 74),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3462⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5374,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u70 Z1954 70),Z6424,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨Z2774,Z7425,Z2774,Z2774⟩,Z3708⟩⟩,⟨⟨⟨(R u68 (R Z190 u66 66) 68),Z4761,(R u68 (R Z190 u66 66) 68),(R u68 (R Z190 u66 66) 68)⟩,⟨(R Z1359 u74 74),Z5746,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2227,Z7073,Z2227,Z2227⟩,⟨Z3077,Z7611,Z3077,Z3077⟩⟩,⟨⟨Z548,Z5061,Z548,Z548⟩,⟨(R u32 Z1533 32),Z6110,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2364 48),(R Z7186 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3264⟩,⟨⟨(R u2 Z895 2),Z5243,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨Z1770,Z6292,Z1770,Z1770⟩,⟨Z2647,Z7313,Z2647,Z2647⟩,Z3522⟩,⟨⟨Z1126,Z5417,Z1126,Z1126⟩,⟨(R u119 Z2006 119),Z6484,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 Z2823 119),Z7465,(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3771⟩⟩,⟨⟨⟨(R u70 Z283 70),Z4827,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨(R u89 Z1402 89),Z5810,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R u48 Z2259 48),Z7095,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3127 u57 57),Z7657,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z622,Z5100,Z622,Z622⟩,⟨(R u32 Z1575 32),Z6143,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2407 48),(R Z7207 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3333⟩,⟨⟨(R Z983 u81 81),Z5267,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1818,Z6322,Z1818,Z1818⟩,⟨Z2681,Z7340,Z2681,Z2681⟩,Z3614⟩,⟨⟨Z1159,Z5529,Z1159,Z1159⟩,⟨(R u48 Z2048 48),Z6604,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2865 u55 55),Z7500,(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3847⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4887,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1450 96),Z5854,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2306,Z7117,Z2306,Z2306⟩,⟨Z3163,Z7771,Z3163,Z3163⟩⟩,⟨⟨Z678,Z5144,Z678,Z678⟩,⟨(R u96 Z1607 96),(R Z6182 u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2461 48),(R Z7235 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3430⟩,⟨⟨(R u68 Z1021 68),Z5307,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1879,Z6368,Z1879,Z1879⟩,⟨(R u113 Z2726 113),Z7403,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3660⟩,⟨⟨(R u32 Z1215 32),Z5603,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2130 u97 97) u121 121),Z6668,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2991,Z7539,Z2991,Z2991⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u68 Z172 68),Z4737,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1324,Z5712,Z1324,Z1324⟩,⟨Z2201,(R Z7050 u74 74),Z2201,Z2201⟩,⟨Z3045,Z7597,Z3045,Z3045⟩⟩,⟨⟨Z472,Z5010,Z472,Z472⟩,⟨(R u89 Z1505 89),Z5922,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2343,Z7166,Z2343,Z2343⟩,Z3211⟩,⟨⟨Z775,Z5205,Z775,Z775⟩,⟨(R u96 Z1653 96),Z6262,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2603 113),(R Z7282 u74 74),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3498⟩,⟨⟨(R Z1091 u81 81),Z5389,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u70 Z1960 70),Z6440,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R Z2781 u114 114),Z7431,(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3739⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z4773,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1380,Z5750,Z1380,Z1380⟩,⟨Z2231,Z7080,Z2231,Z2231⟩,⟨Z3093,Z7616,Z3093,Z3093⟩⟩,⟨⟨(R Z561 u73 73),Z5065,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1547 96),Z6114,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2378 112),(R Z7190 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5255,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6296,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7319,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3533⟩,⟨⟨(R u70 Z1131 70),Z5448,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2018,Z6570,Z2018,Z2018⟩,⟨(R u119 Z2830 119),Z7469,(R u119 Z2830 119),(R u119 Z2830 119)⟩,Z3794⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z4850,(R u70 (R Z294 u66 66) 70),(R u70 (R Z294 u66 66) 70)⟩,⟨(R u32 Z1414 32),Z5823,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2273 112),Z7101,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3135,Z7661,Z3135,Z3135⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5110,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1579 32),Z6148,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2411 48),(R Z7218 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3341⟩,⟨⟨(R Z988 u81 81),Z5284,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u98 Z1845 98),Z6330,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u49 Z2698 49),Z7364,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3618⟩,⟨⟨(R u119 Z1178 119),Z5548,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u112 Z2064 112),Z6620,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u119 Z2870 119),Z7506,(R u119 Z2870 119),(R u119 Z2870 119)⟩,Z3854⟩⟩,⟨⟨⟨Z344,Z4900,Z344,Z344⟩,⟨(R u96 Z1457 96),Z5861,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2313,Z7142,Z2313,Z2313⟩,⟨Z3167,Z7781,Z3167,Z3167⟩⟩,⟨⟨(R Z720 u74 74),Z5152,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1631 32),(R Z6198 u74 74),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2472 112),(R Z7258 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3436⟩,⟨⟨(R u68 Z1025 68),Z5312,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R (R Z1897 u5 5) u33 33),Z6380,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2749,Z7408,Z2749,Z2749⟩,Z3666⟩,⟨⟨(R u32 Z1221 32),Z5652,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2136,Z6684,Z2136,Z2136⟩,⟨(R (R Z2997 u114 114) u121 121),Z7545,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z3878,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R u96 Z1242 96),Z5679,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u98 Z2164 98),Z6712,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3018,Z7560,Z3018,Z3018⟩⟩,⟨⟨Z350,Z4919,Z350,Z350⟩,⟨Z1481,Z5866,Z1481,Z1481⟩,⟨Z2327,Z7149,Z2327,Z2327⟩,⟨Z3181,Z7811,Z3181,Z3181⟩⟩,⟨⟨Z738,Z5178,Z738,Z738⟩,⟨(R u32 Z1638 32),(R Z6216 u74 74),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2479 112),(R Z7264 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3446⟩,⟨⟨Z1037,Z5362,Z1037,Z1037⟩,⟨(R Z1923 u97 97),Z6402,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R Z2757 u50 50),Z7415,(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z177 68),Z4751,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨Z1333,Z5726,Z1333,Z1333⟩,⟨Z2206,Z7056,Z2206,Z2206⟩,⟨Z3052,Z7603,Z3052,Z3052⟩⟩,⟨⟨Z512,Z5051,Z512,Z512⟩,⟨Z1516,(R Z6101 u74 74),Z1516,Z1516⟩,⟨(R u48 Z2351 48),(R Z7174 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R Z3236 u55 55)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5229,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1658 96),Z6272,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u119 (R u113 Z2614 113) 119),Z7299,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3506⟩,⟨⟨Z1104,Z5407,Z1104,Z1104⟩,⟨(R u98 (R u70 Z1969 70) 98),Z6460,(R u98 (R u70 Z1969 70) 98),(R u98 (R u70 Z1969 70) 98)⟩,⟨(R u119 Z2815 119),Z7455,(R u119 Z2815 119),(R u119 Z2815 119)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4796,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u89 Z1390 89),Z5765,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2240,Z7087,Z2240,Z2240⟩,⟨Z3105,Z7625,Z3105,Z3105⟩⟩,⟨⟨(R Z590 u4 4),Z5070,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1558 96),Z6124,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2389 112),(R Z7197 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3318⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5260,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1799,Z6304,Z1799,Z1799⟩,⟨Z2673,Z7326,Z2673,Z2673⟩,Z3572⟩,⟨⟨Z1139,Z5486,Z1139,Z1139⟩,⟨(R u48 Z2032 48),Z6584,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 Z2835 119),Z7492,(R u119 Z2835 119),(R u119 Z2835 119)⟩,Z3828⟩⟩,⟨⟨⟨Z300,Z4865,Z300,Z300⟩,⟨(R u32 Z1430 32),Z5834,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2281 112),Z7109,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3147,Z7668,Z3147,Z3147⟩⟩,⟨⟨Z664,Z5137,Z664,Z664⟩,⟨(R u96 Z1600 96),Z6164,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2432 112),(R Z7224 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3393⟩,⟨⟨Z1002,Z5298,Z1002,Z1002⟩,⟨(R u98 Z1856 98),Z6344,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u113 Z2713 113),Z7375,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3645⟩,⟨⟨(R u119 Z1190 119),Z5576,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u112 Z2074 112),Z6632,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7531,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3882,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u89 Z1281 89),Z5695,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u98 Z2179 98),(R Z7040 u74 74),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7569,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z377 u6 6),Z4931,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R Z1488 u25 25),Z5870,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨Z2334,Z7155,Z2334,Z2334⟩,Z3192⟩,⟨⟨Z743,Z5186,Z743,Z743⟩,⟨(R u96 Z1646 96),Z6240,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2484 112),(R Z7269 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3455⟩,⟨⟨(R Z1064 u17 17),Z5370,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨(R Z1948 u6 6),Z6418,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2764,Z7420,Z2764,Z2764⟩,Z3703⟩⟩,⟨⟨⟨(R u68 Z187 68),Z4757,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u89 Z1340 89),Z5743,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2217,Z7068,Z2217,Z2217⟩,⟨Z3061,Z7607,Z3061,Z3061⟩⟩,⟨⟨Z531,Z5058,Z531,Z531⟩,⟨(R u32 Z1523 32),Z6106,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2361 48),(R Z7180 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u119 Z3252 119)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5236,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z6286,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨Z2628,Z7308,Z2628,Z2628⟩,Z3517⟩,⟨⟨Z1122,Z5414,Z1122,Z1122⟩,⟨Z1988,Z6472,Z1988,Z1988⟩,⟨(R u119 Z2820 119),Z7461,(R u119 Z2820 119),(R u119 Z2820 119)⟩,Z3765⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4811,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u89 Z1399 89),Z5785,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u48 Z2253 48),Z7092,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3115,Z7652,Z3115,Z3115⟩⟩,⟨⟨(R Z614 u74 74),Z5083,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1570,Z6140,Z1570,Z1570⟩,⟨(R u48 Z2403 48),(R Z7202 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3326⟩,⟨⟨Z968,Z5264,Z968,Z968⟩,⟨(R Z1814 u97 97),Z6316,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R Z2677 u114 114),Z7334,(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z3593⟩,⟨⟨Z1148,Z5507,Z1148,Z1148⟩,⟨(R u48 Z2044 48),Z6598,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u119 Z2839 119),Z7496,(R u119 Z2839 119),(R u119 Z2839 119)⟩,Z3832⟩⟩,⟨⟨⟨Z320,Z4878,Z320,Z320⟩,⟨(R u96 Z1444 96),Z5849,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2302,Z7113,Z2302,Z2302⟩,⟨(R Z3156 u121 121),Z7685,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R Z669 u73 73),Z5141,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1604 96),(R Z6174 u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2456 48),(R Z7231 u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3399⟩,⟨⟨Z1017,Z5304,Z1017,Z1017⟩,⟨(R u98 (R u68 Z1860 68) 98),Z6352,(R u98 (R u68 Z1860 68) 98),(R u98 (R u68 Z1860 68) 98)⟩,⟨(R u119 (R u113 Z2720 113) 119),Z7398,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,Z3654⟩,⟨⟨(R u32 Z1206 32),Z5585,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6652,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2984,Z7536,Z2984,Z2984⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3886,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5704,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2192,(R Z7046 u74 74),Z2192,Z2192⟩,⟨Z3034,Z7575,Z3034,Z3034⟩⟩,⟨⟨(R u70 Z382 70),Z4971,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u89 Z1499 89),(R Z5887 u74 74),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2339,Z7162,Z2339,Z2339⟩,Z3207⟩,⟨⟨Z771,Z5192,Z771,Z771⟩,⟨(R u96 Z1650 96),Z6248,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2511 113),(R Z7273 u74 74),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3465⟩,⟨⟨Z1070,Z5376,Z1070,Z1070⟩,⟨(R u98 Z1956 98),Z6428,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2775,Z7427,Z2775,Z2775⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z4762,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨Z1360,Z5747,Z1360,Z1360⟩,⟨Z2228,Z7075,Z2228,Z2228⟩,⟨Z3078,Z7612,Z3078,Z3078⟩⟩,⟨⟨Z557,Z5062,Z557,Z557⟩,⟨(R u32 Z1534 32),Z6111,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2375 112),(R Z7187 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5247,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6293,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2648,Z7315,Z2648,Z2648⟩,Z3524⟩,⟨⟨(R u70 Z1127 70),Z5427,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u119 Z2009 119),Z6488,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2827 119),Z7466,(R u119 Z2827 119),(R u119 Z2827 119)⟩,Z3773⟩⟩,⟨⟨⟨(R u70 Z287 70),Z4833,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1403,Z5813,Z1403,Z1403⟩,⟨(R u48 Z2260 48),Z7098,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3130 u57 57),Z7658,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z628,Z5103,Z628,Z628⟩,⟨(R u32 Z1576 32),Z6144,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2408 48),(R Z7213 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3335⟩,⟨⟨(R Z984 u81 81),Z5272,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1826,Z6324,Z1826,Z1826⟩,⟨(R u49 Z2686 49),Z7341,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3615⟩,⟨⟨Z1160,Z5537,Z1160,Z1160⟩,⟨(R u48 Z2050 48),Z6608,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2866,Z7503,Z2866,Z2866⟩,Z3849⟩⟩,⟨⟨⟨Z332,Z4889,Z332,Z332⟩,⟨(R u96 Z1451 96),Z5856,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2307,Z7137,Z2307,Z2307⟩,⟨Z3164,Z7773,Z3164,Z3164⟩⟩,⟨⟨(R Z695 u6 6),Z5145,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u32 Z1627 32),(R Z6184 u74 74),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2462 48),(R Z7236 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3432⟩,⟨⟨Z1022,Z5308,Z1022,Z1022⟩,⟨(R (R Z1893 u5 5) u33 33),Z6370,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2734,Z7404,Z2734,Z2734⟩,Z3661⟩,⟨⟨(R u32 Z1216 32),Z5624,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6670,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R (R Z2993 u114 114) u121 121),Z7541,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z3869⟩⟩⟩,⟨⟨⟨⟨(R u68 Z173 68),Z4740,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1326,Z5713,Z1326,Z1326⟩,⟨Z2202,(R Z7051 u74 74),Z2202,Z2202⟩,⟨(R Z3046 u121 121),Z7598,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R u2 Z473 2),Z5011,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R u89 Z1509 89),Z5930,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2344,Z7170,Z2344,Z2344⟩,Z3224⟩,⟨⟨Z777,Z5206,Z777,Z777⟩,⟨(R u96 Z1654 96),Z6264,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2604 113),(R Z7286 u74 74),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3500⟩,⟨⟨(R Z1093 u81 81),Z5393,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u98 Z1962 98),Z6442,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R Z2782 u114 114),Z7432,(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3756⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z4776,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1381 u25 25),Z5751,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2232,Z7081,Z2232,Z2232⟩,⟨Z3099,Z7617,Z3099,Z3099⟩⟩,⟨⟨(R Z562 u73 73),Z5066,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u96 Z1548 96),Z6116,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2385 112),(R Z7193 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5256,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6297,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7320,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3534⟩,⟨⟨(R u70 Z1133 70),Z5453,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u119 Z2019 119),Z6572,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 Z2831 119),Z7477,(R u119 Z2831 119),(R u119 Z2831 119)⟩,Z3810⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z4852,(R u70 (R Z295 u66 66) 70),(R u70 (R Z295 u66 66) 70)⟩,⟨(R u32 Z1419 32),Z5826,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2274 112),Z7102,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3139,Z7662,Z3139,Z3139⟩⟩,⟨⟨Z653,Z5116,Z653,Z653⟩,⟨(R u32 Z1580 32),Z6157,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2428 112),(R Z7219 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3384⟩,⟨⟨Z989,Z5287,Z989,Z989⟩,⟨(R u98 Z1846 98),Z6332,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u49 Z2699 49),Z7365,(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3619⟩,⟨⟨(R u119 Z1181 119),Z5561,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u112 Z2067 112),Z6622,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2892,Z7507,Z2892,Z2892⟩,Z3855⟩⟩,⟨⟨⟨Z345,Z4903,Z345,Z345⟩,⟨Z1466,Z5862,Z1466,Z1466⟩,⟨Z2314,Z7143,Z2314,Z2314⟩,⟨Z3175,Z7795,Z3175,Z3175⟩⟩,⟨⟨Z724,Z5160,Z724,Z724⟩,⟨(R u32 Z1632 32),(R Z6200 u74 74),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2473 112),(R Z7259 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3437⟩,⟨⟨(R u68 Z1027 68),Z5353,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1899,Z6384,Z1899,Z1899⟩,⟨Z2750,Z7409,Z2750,Z2750⟩,Z3668⟩,⟨⟨(R u96 Z1229 96),Z5658,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2139,Z6686,Z2139,Z2139⟩,⟨Z2999,Z7546,Z2999,Z2999⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3879,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u96 Z1244 96),Z5692,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u98 Z2167 98),(R Z7037 u74 74),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7564,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z351,Z4923,Z351,Z351⟩,⟨Z1482,Z5867,Z1482,Z1482⟩,⟨Z2329,Z7151,Z2329,Z2329⟩,⟨Z3182,Z7816,Z3182,Z3182⟩⟩,⟨⟨Z739,Z5183,Z739,Z739⟩,⟨(R u32 Z1640 32),(R Z6230 u74 74),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2480 112),(R Z7265 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3447⟩,⟨⟨Z1042,Z5363,Z1042,Z1042⟩,⟨Z1924,Z6404,Z1924,Z1924⟩,⟨(R Z2759 u50 50),Z7416,(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3697⟩⟩,⟨⟨⟨(R u68 Z184 68),Z4753,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u89 Z1335 89),Z5727,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2208,Z7059,Z2208,Z2208⟩,⟨Z3054,Z7604,Z3054,Z3054⟩⟩,⟨⟨Z518,Z5053,Z518,Z518⟩,⟨(R u32 Z1520 32),(R Z6102 u74 74),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2352 48),(R Z7175 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u119 Z3248 119)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5230,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u98 Z1749 98),Z6274,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2615 113),Z7304,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3510⟩,⟨⟨(R Z1116 u6 6),Z5410,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨Z1977,Z6462,Z1977,Z1977⟩,⟨(R u119 Z2817 119),Z7458,(R u119 Z2817 119),(R u119 Z2817 119)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4802,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1395,Z5775,Z1395,Z1395⟩,⟨(R u48 Z2243 48),Z7088,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3107,Z7626,Z3107,Z3107⟩⟩,⟨⟨(R Z591 u4 4),Z5071,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1559 96),Z6134,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2390 112),(R Z7199 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3320⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5261,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1811,Z6313,Z1811,Z1811⟩,⟨Z2674,Z7329,Z2674,Z2674⟩,Z3578⟩,⟨⟨(R u70 Z1140 70),Z5500,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u48 Z2038 48),Z6592,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 Z2836 119),Z7493,(R u119 Z2836 119),(R u119 Z2836 119)⟩,Z3829⟩⟩,⟨⟨⟨Z308,Z4871,Z308,Z308⟩,⟨(R u32 Z1431 32),Z5835,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2285 112),Z7110,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3152 u121 121),Z7672,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R Z665 u73 73),Z5138,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1601 96),Z6166,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2433 112),(R Z7226 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3394⟩,⟨⟨Z1004,Z5300,Z1004,Z1004⟩,⟨(R u98 (R u68 Z1857 68) 98),Z6346,(R u98 (R u68 Z1857 68) 98),(R u98 (R u68 Z1857 68) 98)⟩,⟨(R u113 Z2714 113),Z7376,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3647⟩,⟨⟨(R u119 Z1192 119),Z5577,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2083,Z6636,Z2083,Z2083⟩,⟨(R (R Z2968 u50 50) u57 57),Z7532,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3883,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5696,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R Z2185 u74 74),(R Z7041 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3030,Z7570,Z3030,Z3030⟩⟩,⟨⟨(R Z378 u4 4),Z4932,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R Z1489 u25 25),Z5871,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2335,Z7157,Z2335,Z2335⟩,Z3193⟩,⟨⟨Z747,Z5187,Z747,Z747⟩,⟨(R u96 Z1647 96),Z6242,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2485 112),(R Z7270 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3456⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5371,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R (R Z1950 u6 6) u34 34),Z6420,(R (R Z1950 u6 6) u34 34),(R (R Z1950 u6 6) u34 34)⟩,⟨Z2768,Z7421,Z2768,Z2768⟩,Z3704⟩⟩,⟨⟨⟨(R u68 (R Z188 u66 66) 68),Z4759,(R u68 (R Z188 u66 66) 68),(R u68 (R Z188 u66 66) 68)⟩,⟨(R u89 Z1342 89),Z5744,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2218,Z7069,Z2218,Z2218⟩,⟨Z3074,Z7609,Z3074,Z3074⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5059,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1531 32),Z6108,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2362 48),(R Z7181 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u119 Z3255 119)⟩,⟨⟨Z883,Z5239,Z883,Z883⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z6288,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨Z2645,Z7311,Z2645,Z2645⟩,Z3519⟩,⟨⟨(R u70 Z1124 70),Z5415,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1990,Z6474,Z1990,Z1990⟩,⟨(R u119 Z2821 119),Z7462,(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3767⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4818,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u89 Z1400 89),Z5787,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u48 Z2254 48),Z7093,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3121,Z7653,Z3121,Z3121⟩⟩,⟨⟨Z618,Z5091,Z618,Z618⟩,⟨(R u32 Z1573 32),Z6141,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2404 48),(R Z7203 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3328⟩,⟨⟨Z969,Z5265,Z969,Z969⟩,⟨(R Z1815 u97 97),Z6318,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2678 u114 114),Z7335,(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z3595⟩,⟨⟨Z1149,Z5508,Z1149,Z1149⟩,⟨(R u48 Z2045 48),Z6600,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2840,Z7498,Z2840,Z2840⟩,Z3842⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4881,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1445 96),Z5852,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2304,Z7115,Z2304,Z2304⟩,⟨(R Z3157 u121 121),Z7687,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R Z670 u73 73),Z5142,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1605 96),(R Z6176 u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2457 48),(R Z7232 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3424⟩,⟨⟨(R u68 Z1018 68),Z5305,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1871,Z6354,Z1871,Z1871⟩,⟨(R u113 Z2724 113),Z7399,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3656⟩,⟨⟨(R u32 Z1209 32),Z5586,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6656,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2985,Z7537,Z2985,Z2985⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z4733,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1307,Z5706,Z1307,Z1307⟩,⟨Z2193,(R Z7047 u74 74),Z2193,Z2193⟩,⟨Z3035,Z7576,Z3035,Z3035⟩⟩,⟨⟨(R u2 Z470 2),Z5001,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u89 Z1503 89),Z5895,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2340,Z7164,Z2340,Z2340⟩,Z3208⟩,⟨⟨Z773,Z5197,Z773,Z773⟩,⟨(R u96 Z1651 96),Z6258,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R Z7276 u74 74),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121)⟩,Z3488⟩,⟨⟨(R Z1089 u81 81),Z5380,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u98 (R u70 Z1957 70) 98),Z6430,(R u98 (R u70 Z1957 70) 98),(R u98 (R u70 Z1957 70) 98)⟩,⟨Z2776,Z7428,Z2776,Z2776⟩,Z3724⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z4763,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨Z1369,Z5748,Z1369,Z1369⟩,⟨Z2229,Z7076,Z2229,Z2229⟩,⟨Z3080,Z7613,Z3080,Z3080⟩⟩,⟨⟨(R Z559 u73 73),Z5063,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u32 Z1535 32),Z6112,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2376 112),(R Z7188 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z920,Z5252,Z920,Z920⟩,⟨(R (R Z1787 u3 3) u33 33),Z6294,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R (R Z2649 u50 50) u51 51),Z7317,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3525⟩,⟨⟨Z1128,Z5429,Z1128,Z1128⟩,⟨(R u119 Z2015 119),Z6490,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 Z2828 119),Z7467,(R u119 Z2828 119),(R u119 Z2828 119)⟩,Z3774⟩⟩,⟨⟨⟨(R u70 Z289 70),Z4846,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1404,Z5815,Z1404,Z1404⟩,⟨(R u48 Z2261 48),Z7099,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3133,Z7659,Z3133,Z3133⟩⟩,⟨⟨Z634,Z5104,Z634,Z634⟩,⟨(R u32 Z1577 32),Z6145,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2409 48),(R Z7214 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3337⟩,⟨⟨(R Z985 u81 81),Z5274,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1843 u4 4),Z6326,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u49 Z2687 49),Z7342,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3616⟩,⟨⟨(R Z1172 u55 55),Z5540,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨(R u112 Z2058 112),Z6610,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 Z2867 119),Z7504,(R u119 Z2867 119),(R u119 Z2867 119)⟩,Z3850⟩⟩,⟨⟨⟨Z333,Z4896,Z333,Z333⟩,⟨(R u96 Z1452 96),Z5857,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2311,Z7138,Z2311,Z2311⟩,⟨Z3165,Z7775,Z3165,Z3165⟩⟩,⟨⟨(R Z697 u6 6),Z5146,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u32 Z1628 32),(R Z6186 u74 74),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2466 48),(R Z7237 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3433⟩,⟨⟨(R u68 Z1023 68),Z5309,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R (R Z1894 u5 5) u33 33),Z6372,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2736,Z7405,Z2736,Z2736⟩,Z3663⟩,⟨⟨(R u32 Z1218 32),Z5643,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z6672,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R (R Z2994 u114 114) u121 121),Z7543,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u68 Z174 68),Z4743,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1327,Z5714,Z1327,Z1327⟩,⟨Z2203,(R Z7052 u74 74),Z2203,Z2203⟩,⟨(R Z3047 u121 121),Z7599,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z475,Z5028,Z475,Z475⟩,⟨(R u89 Z1510 89),Z5934,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2345,Z7171,Z2345,Z2345⟩,(R Z3233 u55 55)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5211,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1655 96),Z6266,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2605 113),(R Z7292 u74 74),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3501⟩,⟨⟨(R Z1094 u81 81),Z5394,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u98 (R u70 Z1963 70) 98),Z6444,(R u98 (R u70 Z1963 70) 98),(R u98 (R u70 Z1963 70) 98)⟩,⟨(R Z2783 u114 114),Z7433,(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3758⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z4779,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1383 u25 25),Z5752,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2236,Z7082,Z2236,Z2236⟩,⟨Z3101,Z7618,Z3101,Z3101⟩⟩,⟨⟨(R Z564 u73 73),Z5067,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u96 Z1549 96),Z6118,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2386 112),(R Z7194 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5257,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1796,Z6298,Z1796,Z1796⟩,⟨Z2660,Z7323,Z2660,Z2660⟩,Z3536⟩,⟨⟨Z1134,Z5459,Z1134,Z1134⟩,⟨(R u119 Z2020 119),Z6576,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 Z2832 119),Z7482,(R u119 Z2832 119),(R u119 Z2832 119)⟩,Z3813⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z4854,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,⟨(R u32 Z1420 32),Z5827,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2275 112),Z7104,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3141,Z7664,Z3141,Z3141⟩⟩,⟨⟨Z654,Z5122,Z654,Z654⟩,⟨(R u32 Z1581 32),Z6158,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2429 112),(R Z7220 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3385⟩,⟨⟨Z993,Z5288,Z993,Z993⟩,⟨(R u98 Z1847 98),Z6338,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u49 Z2700 49),Z7367,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3620⟩,⟨⟨Z1186,Z5563,Z1186,Z1186⟩,⟨(R u112 Z2070 112),Z6624,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2946,Z7509,Z2946,Z2946⟩,Z3856⟩⟩,⟨⟨⟨Z347,Z4904,Z347,Z347⟩,⟨Z1475,Z5863,Z1475,Z1475⟩,⟨Z2315,Z7144,Z2315,Z2315⟩,⟨Z3176,Z7797,Z3176,Z3176⟩⟩,⟨⟨Z735,Z5164,Z735,Z735⟩,⟨(R u32 Z1633 32),(R Z6202 u74 74),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2475 112),(R Z7260 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3439⟩,⟨⟨(R u68 Z1029 68),Z5357,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R Z1918 u97 97),Z6396,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2754,Z7410,Z2754,Z2754⟩,Z3670⟩,⟨⟨(R u96 Z1232 96),Z5668,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2142,Z6688,Z2142,Z2142⟩,⟨Z3005,Z7549,Z3005,Z3005⟩,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30050 ok30050)
