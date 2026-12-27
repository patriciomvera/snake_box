import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s25088 : Store4 := (node (node (node (node (node (node (lf 122889) (lf 9371729702649489375262) (lf 122889) (lf 122889)) (node (lf 4228341811) (lf 141303216979980) (lf 4228341811) (lf 4228341811)) (node (lf 14564368537) (lf 4563566604) (lf 14564368537) (lf 14564368537)) (node (lf 140204578857147) (lf 9003056051943247773766) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 49481915793435) (lf 9372062974519473537064) (lf 49481915793435) (lf 49481915793435)) (node (lf 466993) (lf 891803994342080550) (lf 466993) (lf 466993)) (node (lf 14967070935) (lf 747675608032788494) (lf 14967070935) (lf 14967070935)) (lf 3473689)) (node (node (lf 10920940896786848227336) (lf 9150512902146787754038) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 128657491869899) (lf 1157560357721391178) (lf 128657491869899) (lf 128657491869899)) (node (lf 8389533741) (lf 1126010965704917012) (lf 8389533741) (lf 8389533741)) (lf 3473789)) (node (node (lf 102266796671155) (lf 9372062998708729348180) (lf 102266796671155) (lf 102266796671155)) (node (lf 50033618231379) (lf 909811792090447880) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028021) (lf 8560235097389424853030) (lf 139104933028021) (lf 139104933028021)) (lf 6715326497336932417564))) (node (node (node (lf 42334217707533) (lf 7896044219945569435678) (lf 42334217707533) (lf 42334217707533)) (node (lf 9224227824150620029082) (lf 945844441963970574) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608357357961242) (lf 801731996492808204) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8389566557)) (node (node (lf 85837127663781805736280076) (lf 8855419034664868462636) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105505) (lf 97867339956274) (lf 2105505) (lf 2105505)) (node (lf 106390194915959185433296928) (lf 1107963581578117134) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3391797)) (node (node (lf 499757) (lf 9298086856935755857978) (lf 499757) (lf 499757)) (node (lf 44535523139655) (lf 1157560360137310318) (lf 44535523139655) (lf 44535523139655)) (node (lf 140203907735787) (lf 891797393312874522) (lf 140203907735787) (lf 140203907735787)) (lf 7379400270195359711248)) (node (node (lf 16443187381) (lf 88521021857818) (lf 16443187381) (lf 16443187381)) (node (lf 51132995625029) (lf 909824986230177800) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528440148023) (lf 8560181060790966075442) (lf 66528440148023) (lf 66528440148023)) (lf 7379472334386467536924))) (node (node (node (lf 113261375897743) (lf 9150566932148176764958) (lf 113261375897743) (lf 113261375897743)) (node (lf 12685107357) (lf 130852689133588) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029609626) (lf 115454224400396) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 115457138711704186634747966)) (node (node (lf 1318945) (lf 9371846805035894243374) (lf 1318945) (lf 1318945)) (node (lf 14362935495) (lf 111055641018401) (lf 14362935495) (lf 14362935495)) (node (lf 1925349) (lf 891797393312530452) (lf 1925349) (lf 1925349)) (lf 3457359)) (node (node (lf 131404458746023) (lf 9150503904843137646664) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405532717255) (lf 127550328242184) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584161841) (lf 8781559990880253329434) (lf 7584161841) (lf 7584161841)) (lf 6862963493724590800912)) (node (node (lf 12819292339) (lf 97867339808776) (lf 12819292339) (lf 12819292339)) (node (lf 134155184308437) (lf 1071965570347876360) (lf 134155184308437) (lf 134155184308437)) (node (lf 1144050661371592886) (lf 945866977925742660) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 7896044218846057807900))) (node (node (node (lf 12215107736) (lf 8043681228427855724584) (lf 12215107736) (lf 12215107736)) (node (lf 4228243487) (lf 1157552657918656538) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 1071972167417741324) (lf 14832804045) (lf 14832804045)) (lf 2105599)) (node (node (lf 1876141) (lf 9372062977818008420398) (lf 1876141) (lf 1876141)) (node (lf 127557309112518) (lf 945864782056669254) (lf 127557309112518) (lf 127557309112518)) (node (lf 136904835899593) (lf 1098976173398310932) (lf 136904835899593) (lf 136904835899593)) (lf 3539297)) (node (node (lf 11879702697) (lf 8855392030659290234956) (lf 11879702697) (lf 11879702697)) (node (lf 5436465169) (lf 1125977980355592200) (lf 5436465169) (lf 5436465169)) (node (lf 16846315699) (lf 1071947978161815590) (lf 16846315699) (lf 16846315699)) (lf 7379409281792660979736)) (node (node (lf 4427475312559356444696) (lf 88521021014028) (lf 4427475312559356444696) (lf 4427475312559356444696)) (node (lf 9076798002144061571270) (lf 1108013059601661960) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812229816) (lf 1108016358136594500) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 9371927859933582409756)))) (node (node (node (node (lf 581647) (lf 8043591150937750011934) (lf 581647) (lf 581647)) (node (lf 3959840795) (lf 141303753916428) (lf 3959840795) (lf 3959840795)) (node (lf 1794139) (lf 130849265844236) (lf 1794139) (lf 1794139)) (node (lf 138004481663163) (lf 9224444002425929318470) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 120409073901723) (lf 7527109346167288709164) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564849) (lf 1157540564095877158) (lf 1564849) (lf 1564849)) (node (lf 14967038159) (lf 8560036925811680657422) (lf 14967038159) (lf 14967038159)) (lf 3473693)) (node (node (lf 128104984289447) (lf 9372026953419035902006) (lf 128104984289447) (lf 128104984289447)) (node (lf 42336231399437) (lf 1071972168693039186) (lf 42336231399437) (lf 42336231399437)) (node (lf 8322416684) (lf 1126027458379579412) (lf 8322416684) (lf 8322416684)) (lf 3383707)) (node (node (lf 133053390700723) (lf 9150666042126304673878) (lf 133053390700723) (lf 133053390700723)) (node (lf 6040502355) (lf 801731996492808200) (lf 6040502355) (lf 6040502355)) (node (lf 139104664461525) (lf 8781695105466144456742) (lf 139104664461525) (lf 139104664461525)) (lf 7600770212876601507868))) (node (node (node (lf 41784394874893) (lf 9297996769550045495326) (lf 41784394874893) (lf 41784394874893)) (node (lf 4094124085) (lf 1098966829294845966) (lf 4094124085) (lf 4094124085)) (node (lf 121510733439131) (lf 1044926379994693644) (lf 121510733439131) (lf 121510733439131)) (lf 1153060609606975708)) (node (node (lf 1302559) (lf 9372080991117006307372) (lf 1302559) (lf 1302559)) (node (lf 5100863557) (lf 1157533967831318578) (lf 5100863557) (lf 5100863557)) (node (lf 2105567) (lf 8560181040999756775438) (lf 2105567) (lf 2105567)) (lf 3391803)) (node (node (lf 3288719399) (lf 8855401027962940342330) (lf 3288719399) (lf 3288719399)) (node (lf 43435743043599) (lf 1157562559563251828) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507191861423) (lf 1071941381092048922) (lf 132507191861423) (lf 132507191861423)) (lf 6346391609265000529936)) (node (node (lf 65424767508531) (lf 141303619682337) (lf 65424767508531) (lf 65424767508531)) (node (lf 64327135158293) (lf 1107983372787269640) (lf 64327135158293) (lf 64327135158293)) (node (lf 567519531733008438) (lf 8560199075189475590194) (lf 567519531733008438) (lf 567519531733008438)) (lf 6862972507520915324956))) (node (node (node (lf 82209907429036952849072140) (lf 9298239963929923944478) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16980091061) (lf 801729254693158938) (lf 16980091061) (lf 16980091061)) (node (lf 6241869901) (lf 135247849619468) (lf 6241869901) (lf 6241869901)) (lf 140204578889967)) (node (node (lf 270353) (lf 9298086850338686091310) (lf 270353) (lf 270353)) (node (lf 57729259987013) (lf 115457378631748) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 91264028819476) (lf 16443580645) (lf 16443580645)) (lf 3424597)) (node (node (lf 1071961176731410598) (lf 9371873840927309676616) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 131406606491847) (lf 78066667864072) (lf 131406606491847) (lf 131406606491847)) (node (lf 1153054011731804368) (lf 9003056027753991962650) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 7822194185559232315408)) (node (node (lf 12819292327) (lf 141300532297736) (lf 12819292327) (lf 12819292327)) (node (lf 65426781003847) (lf 945866977925742600) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440393817) (lf 1107996566926999620) (lf 66528440393817) (lf 66528440393817)) (lf 9297996768450533867548))) (node (node (node (lf 14362787998) (lf 9150503887250951602216) (lf 14362787998) (lf 14362787998)) (node (lf 12819325103) (lf 1157559254988521498) (lf 12819325103) (lf 12819325103)) (node (lf 14832738461) (lf 1099009158747635724) (lf 14832738461) (lf 14832738461)) (lf 3416479)) (node (node (lf 30239724216359) (lf 9150503893848021368884) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 1157559257941311558) (lf 1663051) (lf 1663051)) (node (lf 132506789159081) (lf 130849266237460) (lf 132506789159081) (lf 132506789159081)) (lf 3539313)) (node (node (lf 16174686381) (lf 9150666036628746534988) (lf 16174686381) (lf 16174686381)) (node (lf 7583965201) (lf 4563566600) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867093) (lf 7453376409769309945894) (lf 68727597867093) (lf 68727597867093)) (lf 9297870665461944008728)) (node (node (lf 16711622839) (lf 10805084172) (lf 16711622839) (lf 16711622839)) (node (lf 5973385289) (lf 1126035154961088520) (lf 5973385289) (lf 5973385289)) (node (lf 69827377979483) (lf 1126035154961088580) (lf 69827377979483) (lf 69827377979483)) (lf 8043537107742221467678)))) (node (node (node (node (lf 4899086345) (lf 6863008537417445982238) (lf 4899086345) (lf 4899086345)) (node (lf 94905178124558541550665754) (lf 747675612126429198) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232909905995) (lf 801725399422943244) (lf 52232909905995) (lf 52232909905995)) (node (lf 9372081034554964132026) (lf 9002956974950468698186) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 119859250954395) (lf 7896107278036934131756) (lf 119859250954395) (lf 119859250954395)) (node (lf 1548465) (lf 1157555957258895398) (lf 1548465) (lf 1548465)) (node (lf 14966972575) (lf 7305712371992677990414) (lf 14966972575) (lf 14966972575)) (lf 3408159)) (node (node (lf 1044936280432255142) (lf 8043681238323460374586) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 44535388872717) (lf 1157562557281550418) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574799) (lf 7453232287984164061210) (lf 69826572574799) (lf 69826572574799)) (lf 3506559)) (node (node (lf 33538661834773) (lf 9298239996915272777818) (lf 33538661834773) (lf 33538661834773)) (node (lf 1089990970954121427) (lf 945847186716147720) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 9298276040563618513076) (lf 945853783786160178) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 8855148809891132719132))) (node (node (node (lf 43432789811215) (lf 8043699237328807100446) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094074925) (lf 1125988427059118094) (lf 4094074925) (lf 4094074925)) (node (lf 122610245066907) (lf 891810587452260364) (lf 122610245066907) (lf 122610245066907)) (lf 2089087)) (node (node (lf 10551816850933027127310) (lf 9150404811357684154414) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 47834058006599) (lf 1157552659529269298) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105565) (lf 9076707889463073259534) (lf 2105565) (lf 2105565)) (lf 3408193)) (node (node (lf 7449468967) (lf 9150566947541339553850) (lf 7449468967) (lf 7449468967)) (node (lf 61028197523471) (lf 1342275592) (lf 61028197523471) (lf 61028197523471)) (node (lf 1144046262788374734) (lf 7453376403172240179226) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 8043492064049366286352)) (node (node (lf 65425170161703) (lf 88520215609352) (lf 65425170161703) (lf 65425170161703)) (node (lf 102762974726248130400632852) (lf 127550328700936) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204444672215) (lf 9002956961756329164850) (lf 140204444672215) (lf 140204444672215)) (lf 9371729701549977747484))) (node (node (node (lf 114361021759633) (lf 8855256902879259574312) (lf 114361021759633) (lf 114361021759633)) (node (lf 9298010295745849426076) (lf 141297579491354) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8389369941) (lf 1044943972181000204) (lf 8389369941) (lf 8389369941)) (lf 9445881521099733975230)) (node (node (lf 1319057) (lf 9371900848231422787630) (lf 1319057) (lf 1319057)) (node (lf 57730333745221) (lf 141303619682372) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642313) (lf 1044926379994693652) (lf 66528037642313) (lf 66528037642313)) (lf 3490139)) (node (node (lf 3288719405) (lf 9150548940839411433544) (lf 3288719405) (lf 3288719405)) (node (lf 8191291231262545068174) (lf 78069889089544) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577896691) (lf 7453286337776762372134) (lf 16577896691) (lf 16577896691)) (lf 8043618164838932889616)) (node (node (lf 3825655833) (lf 141302814277640) (lf 3825655833) (lf 3825655833)) (node (lf 14564384967) (lf 1107996566926999560) (lf 14564384967) (lf 14564384967)) (node (lf 66528306077785) (lf 1098993765584617540) (lf 66528306077785) (lf 66528306077785)) (lf 8043699236229295472668))) (node (node (node (lf 84628054252200188107194376) (lf 8855401018067335692328) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819292319) (lf 1157562553523453978) (lf 12819292319) (lf 12819292319)) (node (lf 8523604059) (lf 945833992576466958) (lf 8523604059) (lf 8523604059)) (lf 3547567)) (node (node (lf 11678318759) (lf 9298239976024551850036) (lf 11678318759) (lf 11678318759)) (node (lf 6040420427) (lf 1126008767151816774) (lf 6040420427) (lf 6040420427)) (node (lf 1080992018976014504) (lf 945864778902454292) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3449251)) (node (node (lf 1466419) (lf 9372081008709192351820) (lf 1466419) (lf 1466419)) (node (lf 14027448465) (lf 127550328307720) (lf 14027448465) (lf 14027448465)) (node (lf 68177774944340) (lf 9002902911963730853926) (lf 68177774944340) (lf 68177774944340)) (lf 8043618169236979400728)) (node (node (lf 12416524441) (lf 111061479538700) (lf 12416524441) (lf 12416524441)) (node (lf 5973286937) (lf 78069889089548) (lf 5973286937) (lf 5973286937)) (node (lf 69277555056730) (lf 9002920943954426413126) (lf 69277555056730) (lf 69277555056730)) (lf 9297933719155262193694)))) (node (node (node (node (lf 40133852274697) (lf 7379535385880762466334) (lf 40133852274697) (lf 40133852274697)) (node (lf 138001528610995) (lf 891801246435426318) (lf 138001528610995) (lf 138001528610995)) (node (lf 67626072694859) (lf 1044919782924828684) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615733) (lf 9003056058540317540434) (lf 8389615733) (lf 8389615733))) (node (node (lf 33537051025429) (lf 9371864818334892130348) (lf 33537051025429) (lf 33537051025429)) (node (lf 1515681) (lf 1157560355305472038) (lf 1515681) (lf 1515681)) (node (lf 778273) (lf 945833992576860174) (lf 778273) (lf 778273)) (lf 3457321)) (node (node (lf 475180) (lf 8855355991966666555450) (lf 475180) (lf 475180)) (node (lf 120960239378634) (lf 1126027460996972648) (lf 120960239378634) (lf 120960239378634)) (node (lf 69276749652046) (lf 801725400631099418) (lf 69276749652046) (lf 69276749652046)) (lf 5829873768000938803216)) (node (node (lf 134702591025331) (lf 9372063014101892137072) (lf 134702591025331) (lf 134702591025331)) (node (lf 133055538446547) (lf 1107976775717404680) (lf 133055538446547) (lf 133055538446547)) (node (lf 9298276040562678857908) (lf 1107983372787417138) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 6862945485923151052828))) (node (node (node (lf 95668115996815) (lf 9298086841542593069086) (lf 95668115996815) (lf 95668115996815)) (node (lf 8389107757) (lf 17247535124) (lf 8389107757) (lf 8389107757)) (node (lf 138003407790235) (lf 1098976173398310924) (lf 138003407790235) (lf 138003407790235)) (lf 69827243663455)) (node (node (lf 105014032031887) (lf 9297996778346138517550) (lf 105014032031887) (lf 105014032031887)) (node (lf 47284235075655) (lf 1157562555134066738) (lf 47284235075655) (lf 47284235075655)) (node (lf 1777825) (lf 8781695092272004923406) (lf 1777825) (lf 1777825)) (lf 3522881)) (node (node (lf 97318524477583) (lf 9298239979323086733370) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967751) (lf 4563501064) (lf 131405666967751) (lf 131405666967751)) (node (lf 1144045712696787118) (lf 9002902905366661087258) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 9371657637358869921808)) (node (node (lf 12416639155) (lf 91270269943816) (lf 12416639155) (lf 12416639155)) (node (lf 120960776315090) (lf 137447141310472) (lf 120960776315090) (lf 120960776315090)) (node (lf 140204310192311) (lf 1071965570347876420) (lf 140204310192311) (lf 140204310192311)) (lf 7379535384781250838556))) (node (node (node (lf 46181367611413) (lf 9371783751342576058408) (lf 46181367611413) (lf 46181367611413)) (node (lf 8523341883) (lf 1157536165243994138) (lf 8523341883) (lf 8523341883)) (node (lf 14832853205) (lf 1071967769371164684) (lf 14832853205) (lf 14832853205)) (lf 1056895)) (node (node (lf 1482921) (lf 9298140893534214635566) (lf 1482921) (lf 1482921)) (node (lf 128107132035271) (lf 141304022384708) (lf 128107132035271) (lf 128107132035271)) (node (lf 65978214719560) (lf 97861098684436) (lf 65978214719560) (lf 65978214719560)) (lf 3440993)) (node (node (lf 3288702993) (lf 9372026963314640552008) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092016033906830) (lf 1044913185854963720) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846348531) (lf 891803990382641190) (lf 16846348531) (lf 16846348531)) (lf 5829873772398985314328)) (node (node (lf 8120639541) (lf 137449758998536) (lf 8120639541) (lf 8120639541)) (node (lf 14430134471) (lf 1098993765584617480) (lf 14430134471) (lf 14430134471)) (node (lf 136905775554793) (lf 1099005860212703300) (lf 136905775554793) (lf 136905775554793)) (lf 8855401011470265925660))) (node (node (node (lf 50029859676187) (lf 9298140890235679752232) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325151) (lf 91270270189606) (lf 17114325151) (lf 17114325151)) (node (lf 8523604047) (lf 693632412504244238) (lf 8523604047) (lf 8523604047)) (lf 3490065)) (node (node (lf 57727112241161) (lf 9297996782744185028662) (lf 57727112241161) (lf 57727112241161)) (node (lf 129207314800843) (lf 1044946175029739594) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943819) (lf 1126008766681628692) (lf 16040943819) (lf 16040943819)) (lf 3375485)) (node (node (lf 3892756531) (lf 9372081009808703979598) (lf 3892756531) (lf 3892756531)) (node (lf 16174948553) (lf 137447140917256) (lf 16174948553) (lf 16174948553)) (node (lf 139104664576213) (lf 8781559997477323096102) (lf 139104664576213) (lf 139104664576213)) (lf 6198817663272125448220)) (node (node (lf 4094124083) (lf 127550328414220) (lf 4094124083) (lf 4094124083)) (node (lf 16711885015) (lf 1098956382188716044) (lf 16711885015) (lf 16711885015)) (node (lf 140204713140459) (lf 9002956972751445442630) (lf 140204713140459) (lf 140204713140459)) (lf 8043564129339985739806))))) (node (node (node (node (node (lf 319497) (lf 6862999530218191224862) (lf 319497) (lf 319497)) (node (lf 4228341787) (lf 134148203487244) (lf 4228341787) (lf 4228341787)) (node (lf 16711885001) (lf 108856348934156) (lf 16711885001) (lf 16711885001)) (node (lf 140204578791643) (lf 9076843028238220197958) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 49481915809819) (lf 7527055302971760164908) (lf 49481915809819) (lf 49481915809819)) (node (lf 96718788214909369626001440) (lf 1157533967026012198) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070927) (lf 7305658328797149446158) (lf 14967070927) (lf 14967070927)) (lf 3490073)) (node (node (lf 11879653543) (lf 8855401025763917086774) (lf 11879653543) (lf 11879653543)) (node (lf 1679437) (lf 1157562556744679498) (lf 1679437) (lf 1679437)) (node (lf 7583932461) (lf 1044950569250865172) (lf 7583932461) (lf 7583932461)) (lf 3506557)) (node (node (lf 1089973376620331187) (lf 8855419057754612645974) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 49483795300435) (lf 945840589646282760) (lf 49483795300435) (lf 49483795300435)) (node (lf 136905641205973) (lf 8781596026274342125606) (lf 136905641205973) (lf 136905641205973)) (lf 6862900449926877265948))) (node (node (node (lf 42334217805837) (lf 8043618172535514284062) (lf 42334217805837) (lf 42334217805837)) (node (lf 1126004373065261210) (lf 1157540562485264398) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 104576584825608357357895706) (lf 91264028819468) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8389566525)) (node (node (lf 85837127663781805736230924) (lf 9298140892434703007788) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9445588753034933305504) (lf 97865192472626) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827037) (lf 1125977980356034574) (lf 1827037) (lf 1827037)) (lf 3359031)) (node (node (lf 368653) (lf 8043735281518988918842) (lf 368653) (lf 368653)) (node (lf 61028331806795) (lf 1126030759531855982) (lf 61028331806795) (lf 61028331806795)) (node (lf 132507192090799) (lf 909811792090791962) (lf 132507192090799) (lf 132507192090799)) (lf 7600761199080276983824)) (node (node (lf 16443220149) (lf 17247535137) (lf 16443220149) (lf 16443220149)) (node (lf 64327672045651) (lf 945853783786012680) (lf 64327672045651) (lf 64327672045651)) (node (lf 69826975031351) (lf 8781541989675883348018) (lf 69826975031351) (lf 69826975031351)) (lf 8043555121041219354652))) (node (node (node (lf 1187857) (lf 9298140884738121613342) (lf 1187857) (lf 1187857)) (node (lf 16980091067) (lf 141303216979988) (lf 16980091067) (lf 16980091067)) (node (lf 9224362949183415074970) (lf 127550328700940) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 115457138711704186634616894)) (node (node (lf 270367) (lf 9298077843139431333934) (lf 270367) (lf 270367)) (node (lf 14362984647) (lf 111059332055108) (lf 14362984647) (lf 14362984647)) (node (lf 1990885) (lf 909811792090447892) (lf 1990885) (lf 1990885)) (lf 3490127)) (node (node (lf 131403384938639) (lf 9298077857433082495048) (lf 131403384938639) (lf 131403384938639)) (node (lf 113813078204559) (lf 134148203315208) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279995991730552880) (lf 9076707896060143026202) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 7379472327789397770256)) (node (node (lf 12282388647) (lf 97865192325128) (lf 12282388647) (lf 12282388647)) (node (lf 1761367) (lf 1098987168514752520) (lf 1761367) (lf 1761367)) (node (lf 1144050111280234678) (lf 1044946171204288580) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 8043618171436002656284))) (node (node (node (lf 14362591384) (lf 9298059825442386935848) (lf 14362591384) (lf 14362591384)) (node (lf 8523341871) (lf 1071945232335880218) (lf 8523341871) (lf 8523341871)) (node (lf 16980353237) (lf 1098993765584617484) (lf 16980353237) (lf 16980353237)) (lf 2105597)) (node (node (lf 1876149) (lf 8043618184630142189620) (lf 1876149) (lf 1876149)) (node (lf 127557845983430) (lf 1157540566243360838) (lf 127557845983430) (lf 127557845983430)) (node (lf 136904835899561) (lf 108856349327380) (lf 136904835899561) (lf 136904835899561)) (lf 3457393)) (node (node (lf 11879702673) (lf 9298113888429124780108) (lf 11879702673) (lf 11879702673)) (node (lf 5436448841) (lf 84664140333064) (lf 5436448841) (lf 5436448841)) (node (lf 16309182643) (lf 1098969576328691750) (lf 16309182643) (lf 16309182643)) (lf 8043492068447412797464)) (node (node (lf 12416639157) (lf 91270269943820) (lf 12416639157) (lf 12416639157)) (node (lf 5973401685) (lf 1099009158747635720) (lf 5973401685) (lf 5973401685)) (node (lf 9445854497302006923448) (lf 1126030756914511940) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 9298239962830412316700)))) (node (node (node (node (lf 581671) (lf 8855247890182446678046) (lf 581671) (lf 581671)) (node (lf 8254873651) (lf 725164211931660302) (lf 8254873651) (lf 8254873651)) (node (lf 51133398278219) (lf 134148203380748) (lf 51133398278219) (lf 51133398278219)) (node (lf 9372081034555501134042) (lf 9076897071433748742214) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 102265185861787) (lf 8043618180232095678508) (lf 102265185861787) (lf 102265185861787)) (node (lf 1564833) (lf 1157552658723962918) (lf 1564833) (lf 1564833)) (node (lf 17114587351) (lf 8781397854696597929998) (lf 17114587351) (lf 17114587351)) (lf 3490077)) (node (node (lf 128105521160359) (lf 9298276005921082507318) (lf 128105521160359) (lf 128105521160359)) (node (lf 6241755211) (lf 1157555960211685458) (lf 6241755211) (lf 6241755211)) (node (lf 7516815404) (lf 6567788572444494970906) (lf 7516815404) (lf 7516815404)) (lf 3408255)) (node (node (lf 1482805) (lf 9298239994716249522262) (lf 1482805) (lf 1482805)) (node (lf 120410953392339) (lf 91264028819464) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664461493) (lf 9003056034351061729318) (lf 139104664461493) (lf 139104664461493)) (lf 7822131141761518780444))) (node (node (node (lf 1171471) (lf 9371783745845017919518) (lf 1171471) (lf 1171471)) (node (lf 4094124077) (lf 1157559254183215118) (lf 4094124077) (lf 4094124077)) (node (lf 138003542139035) (lf 1071947978161569804) (lf 138003542139035) (lf 138003542139035)) (lf 1153060609606975676)) (node (node (lf 34636696870927) (lf 7822230230848925761582) (lf 34636696870927) (lf 34636696870927)) (node (lf 5637734469) (lf 909824992068845618) (lf 5637734469) (lf 5637734469)) (node (lf 1826977) (lf 8781541969884674048014) (lf 1826977) (lf 1826977)) (lf 3506491)) (node (node (lf 3288719375) (lf 9298122885732774887482) (lf 3288719375) (lf 3288719375)) (node (lf 61029271330891) (lf 1126035157578367094) (lf 61029271330891) (lf 61029271330891)) (node (lf 140203773485263) (lf 1098962979258925082) (lf 140203773485263) (lf 140203773485263)) (lf 6641539514444890226704)) (node (node (lf 65424767508519) (lf 137449759055994) (lf 65424767508519) (lf 65424767508519)) (node (lf 48933972254741) (lf 108856349327368) (lf 48933972254741) (lf 48933972254741)) (node (lf 65978684325942) (lf 8781560004074392862770) (lf 65978684325942) (lf 65978684325942)) (lf 7527055294175667142684))) (node (node (node (lf 82209907429036952849072136) (lf 9298275992726942973982) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12684992669) (lf 1157522971104264218) (lf 12684992669) (lf 12684992669)) (node (lf 8389369947) (lf 137447141310476) (lf 8389369947) (lf 8389369947)) (lf 140204578824415)) (node (node (lf 1319071) (lf 9371873826633658515502) (lf 1319071) (lf 1319071)) (node (lf 40136939708425) (lf 141301337702468) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908965) (lf 891803990382395412) (lf 1908965) (lf 1908965)) (lf 3359067)) (node (node (lf 1071953480082833550) (lf 8855392028460266979400) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 122609439662223) (lf 693632409685573640) (lf 122609439662223) (lf 122609439662223)) (node (lf 1153054011731804336) (lf 9224416956638909235226) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 8043555114444149587984)) (node (node (lf 135802505322663) (lf 141300800765960) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441748167) (lf 1044946171204288520) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440393785) (lf 1126010965704917060) (lf 66528440393785) (lf 66528440393785)) (lf 9371783744745506291740))) (node (node (node (lf 31337759285257) (lf 9298077839840896450600) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819325087) (lf 1107974029354909722) (lf 12819325087) (lf 12819325087)) (node (lf 16980353181) (lf 747675606019375118) (lf 16980353181) (lf 16980353181)) (lf 3449251)) (node (node (lf 3691372583) (lf 8855364995867386429492) (lf 3691372583) (lf 3691372583)) (node (lf 50033081294923) (lf 1157560357452955718) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835670185) (lf 135247849619476) (lf 136904835670185) (lf 136904835670185)) (lf 3375481)) (node (node (lf 11879653521) (lf 9298239989218691383372) (lf 11879653521) (lf 11879653521)) (node (lf 14027448525) (lf 108856348934152) (lf 14027448525) (lf 14027448525)) (node (lf 68727597867061) (lf 7748524314949199642662) (lf 68727597867061) (lf 68727597867061)) (lf 7379454317788934766616)) (node (node (lf 12416622761) (lf 17247535116) (lf 12416622761) (lf 12416622761)) (node (lf 8120901717) (lf 78066667864076) (lf 8120901717) (lf 8120901717)) (node (lf 69827377979451) (lf 7748542346939895201862) (lf 69827377979451) (lf 69827377979451)) (lf 6862963501421172195358)))) (node (node (node (node (lf 2751668233) (lf 8043600158137004769310) (lf 2751668233) (lf 2751668233)) (node (lf 103916399648923) (lf 1157516373229092878) (lf 103916399648923) (lf 103916399648923)) (node (lf 52232909905947) (lf 84666958954508) (lf 52232909905947) (lf 52232909905947)) (node (lf 9298289549712696230074) (lf 9076743951245441122378) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 119859250970779) (lf 8855355984270085161004) (lf 119859250970779) (lf 119859250970779)) (node (lf 1548449) (lf 1098969576328445985) (lf 1548449) (lf 1548449)) (node (lf 17114587295) (lf 7453286324582622838798) (lf 17114587295) (lf 17114587295)) (lf 3490079)) (node (node (lf 3959808045) (lf 8855337977568157040698) (lf 3959808045) (lf 3959808045)) (node (lf 51132458639373) (lf 1157555961688080488) (lf 51132458639373) (lf 51132458639373)) (node (lf 69826572574767) (lf 8560036932408750424090) (lf 69826572574767) (lf 69826572574767)) (lf 3539327)) (node (node (lf 64325524299827) (lf 9298276025712291807322) (lf 64325524299827) (lf 64325524299827)) (node (lf 119861130461395) (lf 1044926379994693640) (lf 119861130461395) (lf 119861130461395)) (node (lf 9298276040563618382004) (lf 1044932977064706098) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 9150296715071022415900))) (node (node (node (lf 43433863553039) (lf 8855355976573503766558) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094074909) (lf 1157562552718147598) (lf 4094074909) (lf 4094074909)) (node (lf 138003407855819) (lf 945853783786012684) (lf 138003407855819) (lf 138003407855819)) (lf 69827243729007)) (node (node (lf 10551960982613844549658) (lf 9297978763947629002798) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 5302198343) (lf 1157555958064201778) (lf 5302198343) (lf 5302198343)) (node (lf 1810593) (lf 9224281842053018107918) (lf 1810593) (lf 1810593)) (lf 3440961)) (node (node (lf 7449600047) (lf 9298140900131284402234) (lf 7449600047) (lf 7449600047)) (node (lf 100949364644900102929465358) (lf 84664140267528) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1144046262788374702) (lf 7748524308352129875994) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 8855148803294062952464)) (node (node (lf 11437512784544570728498) (lf 84664610144264) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 134704738771155) (lf 130849266237448) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204444672183) (lf 909835981346619460) (lf 140204444672183) (lf 140204444672183)) (lf 6862999529118679597084))) (node (node (node (lf 29139004497941) (lf 9150404808059149271080) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228341815) (lf 891801247240732698) (lf 4228341815) (lf 4228341815)) (node (lf 6241820701) (lf 1098987168514752524) (lf 6241820701) (lf 6241820701)) (lf 9445881521099197104318)) (node (node (lf 12148121769) (lf 9150548926545760272430) (lf 12148121769) (lf 12148121769)) (node (lf 48933166948361) (lf 141303753916484) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642281) (lf 1098969576328445972) (lf 66528037642281) (lf 66528037642281)) (lf 3539291)) (node (node (lf 3288719377) (lf 8855419050058031251528) (lf 3288719377) (lf 3288719377)) (node (lf 8781587041621250719886) (lf 891790796242665480) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16846332147) (lf 7748434242956652068902) (lf 16846332147) (lf 16846332147)) (lf 7527172381168909221904)) (node (node (lf 8120639543) (lf 141303216979976) (lf 8120639543) (lf 8120639543)) (node (lf 16577667287) (lf 1126010965704917000) (lf 16577667287) (lf 16577667287)) (node (lf 113643749955258445950812216) (lf 1108000964973576260) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 8043708243428550230044))) (node (node (node (lf 118759605141657) (lf 9150548923247225389096) (lf 118759605141657) (lf 118759605141657)) (node (lf 17114325175) (lf 801732003941990438) (lf 17114325175) (lf 17114325175)) (node (lf 6376087583) (lf 1044913185855012878) (lf 6376087583) (lf 6376087583)) (lf 3375377)) (node (node (lf 12215189671) (lf 9372026952319524274228) (lf 12215189671) (lf 12215189671)) (node (lf 6040436811) (lf 1157562556476244038) (lf 6040436811) (lf 6040436811)) (node (lf 1117020815994978472) (lf 1071965570347876372) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3473785)) (node (node (lf 32439284441139) (lf 9150666037728258162766) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027432137) (lf 130849265844232) (lf 14027432137) (lf 14027432137)) (node (lf 68177774944308) (lf 9076689888258703278118) (lf 68177774944308) (lf 68177774944308)) (lf 9298239960631389061144)) (node (node (lf 16711622825) (lf 141300800765964) (lf 16711622825) (lf 16711622825)) (node (lf 8120901657) (lf 891790796242665484) (lf 8120901657) (lf 8120901657)) (node (lf 69277555056698) (lf 9224281872839343685702) (lf 69277555056698) (lf 69277555056698)) (lf 9371720695450234617886)))) (node (node (node (node (lf 40134926082057) (lf 7527109338470707314718) (lf 40134926082057) (lf 40134926082057)) (node (lf 138001260109979) (lf 1157533965415399438) (lf 138001260109979) (lf 138001260109979)) (node (lf 50033349713947) (lf 1071941381091704844) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732084797) (lf 9224416987425234813010) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 51129237069845) (lf 9298113870836938735660) (lf 51129237069845) (lf 51129237069845)) (node (lf 2105529) (lf 1125991177113255974) (lf 2105529) (lf 2105529)) (node (lf 761945) (lf 1044913185855406094) (lf 761945) (lf 761945)) (lf 3506473)) (node (node (lf 475182) (lf 9150503897146556252218) (lf 475182) (lf 475182)) (node (lf 120960239378634) (lf 1157562558757945448) (lf 120960239378634) (lf 120960239378634)) (node (lf 69276749652014) (lf 7305712378589747757082) (lf 69276749652014) (lf 69276749652014)) (lf 6346382602065745772560)) (node (node (lf 12685058227) (lf 9372081028500401651824) (lf 12685058227) (lf 12685058227)) (node (lf 1744981) (lf 1125991174495322120) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 1125997771565334578) (lf 2023543) (lf 2023543)) (lf 7822176177757792567324))) (node (node (node (lf 113260302041231) (lf 8043735266125826129950) (lf 113260302041231) (lf 113260302041231)) (node (lf 8389107741) (lf 108856349040660) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029675210) (lf 1125997771565187084) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 69827243663423)) (node (node (lf 12819095695) (lf 9371783754641110941742) (lf 12819095695) (lf 12819095695)) (node (lf 118211393167559) (lf 108856349327393) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105553) (lf 9003056021156922195982) (lf 2105553) (lf 2105553)) (lf 3547567)) (node (node (lf 131403519221927) (lf 9298276008120105762874) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858267791) (lf 108856348868616) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974385) (lf 9076689881661633511450) (lf 1974385) (lf 1974385)) (lf 7379454313390888255504)) (node (node (lf 135802102669491) (lf 91268122460168) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269854716114) (lf 909835981346619400) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1144050661371822294) (lf 1098987168514752580) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 7527109337371195686940))) (node (node (node (lf 46182978256917) (lf 7527172394363048755240) (lf 46182978256917) (lf 46182978256917)) (node (lf 4228309039) (lf 1157540563290570778) (lf 4228309039) (lf 4228309039)) (node (lf 14832853197) (lf 1098989367538040844) (lf 14832853197) (lf 14832853197)) (lf 1056893)) (node (node (lf 15369412777) (lf 9150666020136072118318) (lf 15369412777) (lf 15369412777)) (node (lf 128107668906183) (lf 1157536168196784198) (lf 128107668906183) (lf 128107668906183)) (node (lf 65978214719528) (lf 891810587452260372) (lf 65978214719528) (lf 65978214719528)) (lf 3473761)) (node (node (lf 3288670225) (lf 9298276015816687157320) (lf 3288670225) (lf 3288670225)) (node (lf 5436465229) (lf 1071934784021839880) (lf 5436465229) (lf 5436465229)) (node (lf 16577880275) (lf 909818389160558630) (lf 16577880275) (lf 16577880275)) (lf 6862891440528599253016)) (node (node (lf 3825541145) (lf 141304022384648) (lf 3825541145) (lf 3825541145)) (node (lf 16577650899) (lf 1108000964973576200) (lf 16577650899) (lf 16577650899)) (node (lf 136905775456473) (lf 1108013059601662020) (lf 136905775456473) (lf 136905775456473)) (lf 8855419025868775440412))) (node (node (node (lf 50031738724379) (lf 9371927866530652176424) (lf 50031738724379) (lf 50031738724379)) (node (lf 516153) (lf 141298384797734) (lf 516153) (lf 516153)) (node (lf 6375989279) (lf 7305604285601620901902) (lf 6375989279) (lf 6375989279)) (lf 3522833)) (node (node (lf 57727649128457) (lf 8855337975369133785142) (lf 57727649128457) (lf 57727649128457)) (node (lf 119860593524939) (lf 1157552661139882058) (lf 119860593524939) (lf 119860593524939)) (node (lf 16846250187) (lf 945866977925742612) (lf 16846250187) (lf 16846250187)) (lf 3391869)) (node (node (lf 102816619602099) (lf 9150666041026793046100) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027399313) (lf 747682203089190920) (lf 14027399313) (lf 14027399313)) (node (lf 139104664576181) (lf 9002920926362240368678) (lf 139104664576181) (lf 139104664576181)) (lf 6346391615862070296604)) (node (node (lf 4094124059) (lf 127554154201100) (lf 4094124059) (lf 4094124059)) (node (lf 14564384921) (lf 84664140333068) (lf 14564384921) (lf 14564384921)) (node (lf 140204713140411) (lf 9076743949046417866822) (lf 140204713140411) (lf 140204713140411)) (lf 8855220868584682405918))))) (node (node (node (node (node (lf 581641) (lf 7600869293167915466782) (lf 581641) (lf 581641)) (node (lf 8254906427) (lf 141303619682316) (lf 8254906427) (lf 8254906427)) (node (lf 14564270233) (lf 115454224007180) (lf 14564270233) (lf 14564270233)) (node (lf 140204578791611) (lf 9224416980828165046342) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 102815008792731) (lf 8855220876281263800364) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564861) (lf 1157536166049300518) (lf 1564861) (lf 1564861)) (node (lf 17114587355) (lf 7453232281387094294542) (lf 17114587355) (lf 17114587355)) (lf 3522841)) (node (node (lf 12416524455) (lf 9150666024534118629430) (lf 12416524455) (lf 12416524455)) (node (lf 5436448843) (lf 1157552661676752978) (lf 5436448843) (lf 5436448843)) (node (lf 8389238829) (lf 1071972167417741332) (lf 8389238829) (lf 8389238829)) (lf 3539325)) (node (node (lf 133053122248883) (lf 9298140915524447191126) (lf 133053122248883) (lf 133053122248883)) (node (lf 5772050515) (lf 1044919782924828680) (lf 5772050515) (lf 5772050515)) (node (lf 136905641205941) (lf 9002956955159259398182) (lf 136905641205941) (lf 136905641205941)) (lf 7379409283991684235292))) (node (node (node (lf 41783321034765) (lf 8855274911780210950174) (lf 41783321034765) (lf 41783321034765)) (node (lf 1126003273486450842) (lf 1157552657113350158) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 121510733439179) (lf 891803990382395404) (lf 121510733439179) (lf 121510733439179)) (lf 114852675792889672658288700)) (node (node (lf 120957017759898) (lf 9298239971626505338924) (lf 120957017759898) (lf 120957017759898)) (node (lf 46734412161093) (lf 141299190104114) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827033) (lf 7453376396575170412558) (lf 1827033) (lf 1827033)) (lf 3506487)) (node (node (lf 12617908397) (lf 8855392020763685584954) (lf 12617908397) (lf 12617908397)) (node (lf 44535523139599) (lf 1157562559160598638) (lf 44535523139599) (lf 44535523139599)) (node (lf 140203907735759) (lf 945840589646626842) (lf 140203907735759) (lf 140203907735759)) (lf 7822122127965194256400)) (node (node (lf 1098981675520925874) (lf 141300800765985) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 64327135158341) (lf 1044932977064558600) (lf 64327135158341) (lf 64327135158341)) (node (lf 69277286588502) (lf 9002902918560800620594) (lf 69277286588502) (lf 69277286588502)) (lf 9297933718055750565916))) (node (node (node (lf 9346855575561) (lf 9371927861033094037534) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685058221) (lf 141304022384660) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956382669815962) (lf 130849266237452) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 115457138711704186097745982)) (node (node (lf 270365) (lf 8855364992568851546158) (lf 270365) (lf 270365)) (node (lf 1646665) (lf 141300800766020) (lf 1646665) (lf 1646665)) (node (lf 1990891) (lf 1044919782924828692) (lf 1990891) (lf 1990891)) (lf 3539279)) (node (node (lf 131404458745999) (lf 8855365006862502707272) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609439694991) (lf 135247849160712) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507192074449) (lf 9224281848650087874586) (lf 132507192074449) (lf 132507192074449)) (lf 7527046280379342618640)) (node (node (lf 135801968418983) (lf 17247535112) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426915254355) (lf 1107994367903711240) (lf 65426915254355) (lf 65426915254355)) (node (lf 2039929) (lf 1071967769371164740) (lf 2039929) (lf 2039929)) (lf 8855274910680699322396))) (node (node (node (lf 14362787992) (lf 9371846801737359360040) (lf 14362787992) (lf 14362787992)) (node (lf 8523341855) (lf 1157555956453589018) (lf 8523341855) (lf 8523341855)) (node (lf 14832803997) (lf 1071984262045827084) (lf 14832803997) (lf 14832803997)) (lf 2105593)) (node (node (lf 125356406571176) (lf 9297996781644673400884) (lf 125356406571176) (lf 125356406571176)) (node (lf 1044953874766045382) (lf 1157552660871446598) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 136905372803273) (lf 111055641018388) (lf 136905372803273) (lf 136905372803273)) (lf 3482023)) (node (node (lf 16174686383) (lf 8855401037858544992332) (lf 16174686383) (lf 16174686383)) (node (lf 7583965261) (lf 91262015406088) (lf 7583965261) (lf 7583965261)) (node (lf 9224480056519836713138) (lf 1107976775717650470) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 8855148807692109463576)) (node (node (lf 12416639145) (lf 97867339808780) (lf 12416639145) (lf 12416639145)) (node (lf 5973401673) (lf 1126030756914511880) (lf 5973401673) (lf 5973401673)) (node (lf 9445854496202495295672) (lf 1108019656671526980) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 9372026939125384740892)))) (node (node (node (node (lf 1677860873) (lf 9150395795362336374814) (lf 1677860873) (lf 1677860873)) (node (lf 67623924949019) (lf 747675606019481614) (lf 67623924949019) (lf 67623924949019)) (node (lf 51133398278171) (lf 137447140917260) (lf 51133398278171) (lf 51133398278171)) (node (lf 9372081034555501134010) (lf 9224471024023693590598) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 119857371906203) (lf 9297996777246626889772) (lf 119857371906203) (lf 119857371906203)) (node (lf 2105535) (lf 1071947978161569825) (lf 2105535) (lf 2105535)) (node (lf 14967038111) (lf 9002758783581515202574) (lf 14967038111) (lf 14967038111)) (lf 3522845)) (node (node (lf 15637815465) (lf 9372080996614564446262) (lf 15637815465) (lf 15637815465)) (node (lf 5167996941) (lf 1157559258746617938) (lf 5167996941) (lf 5167996941)) (node (lf 8322121772) (lf 747682205102555162) (lf 8322121772) (lf 8322121772)) (lf 3441023)) (node (node (lf 31339638579221) (lf 9298276023513268551766) (lf 31339638579221) (lf 31339638579221)) (node (lf 133605361361107) (lf 891803990382395400) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664330421) (lf 891810587452407858) (lf 139104664330421) (lf 139104664330421)) (lf 7895918118056491204636))) (node (node (node (lf 3154255887) (lf 8043681222930297585694) (lf 3154255887) (lf 3154255887)) (node (lf 4094124061) (lf 1107974028549603342) (lf 4094124061) (lf 4094124061)) (node (lf 122610245066955) (lf 1098969576328445964) (lf 122610245066955) (lf 122610245066955)) (lf 1153060609606779068)) (node (node (lf 52228882915343) (lf 9297969756748374245422) (lf 52228882915343) (lf 52228882915343)) (node (lf 5637767237) (lf 1157536166854606898) (lf 5637767237) (lf 5637767237)) (node (lf 1810649) (lf 9002902898769591320590) (lf 1810649) (lf 1810649)) (lf 3522875)) (node (node (lf 7449485359) (lf 9371909862027747311674) (lf 7449485359) (lf 7449485359)) (node (lf 52232104534031) (lf 1157562559697469558) (lf 52232104534031) (lf 52232104534031)) (node (lf 140203773485231) (lf 1107970178647883802) (lf 140203773485231) (lf 140203773485231)) (lf 6862900443329807499280)) (node (node (lf 65425170161715) (lf 10804625416) (lf 65425170161715) (lf 65425170161715)) (node (lf 64327672045637) (lf 111055641018376) (lf 64327672045637) (lf 64327672045637)) (node (lf 69277219209270) (lf 9002920932959310135346) (lf 69277219209270) (lf 69277219209270)) (lf 7600842270470639566876))) (node (node (node (lf 82209907429036952849055752) (lf 9372080983420424912926) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16980091053) (lf 84666959011866) (lf 16980091053) (lf 16980091053)) (node (lf 6241869853) (lf 909835981346619404) (lf 6241869853) (lf 6241869853)) (lf 9445881521099734106334)) (node (node (lf 1319069) (lf 9150539919346505515054) (lf 1319069) (lf 1319069)) (node (lf 57729259986953) (lf 141302814277700) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007269) (lf 909818389160312852) (lf 2007269) (lf 2007269)) (lf 3391835)) (node (node (lf 1071961176731410574) (lf 9298113886230101524552) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131405532684431) (lf 747675606019325960) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153054011731607728) (lf 801731997700866086) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 9297933711458680799248)) (node (node (lf 16577388711) (lf 115459526115336) (lf 16577388711) (lf 16577388711)) (node (lf 14564384979) (lf 1071967769371164680) (lf 14564384979) (lf 14564384979)) (node (lf 66528440295513) (lf 1044950569250865220) (lf 66528440295513) (lf 66528440295513)) (lf 7527172387765978988572))) (node (node (node (lf 10330573028833030774804) (lf 8855364989270316662824) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 17114325179) (lf 1157560354500165658) (lf 17114325179) (lf 17114325179)) (node (lf 6376087639) (lf 78069889138702) (lf 6376087639) (lf 6376087639)) (lf 3482023)) (node (node (lf 29689901285415) (lf 8855419039062914973748) (lf 29689901285415) (lf 29689901285415)) (node (lf 49483258363979) (lf 1126008766681628705) (lf 49483258363979) (lf 49483258363979)) (node (lf 1117024664621449416) (lf 137447141310484) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3408249)) (node (node (lf 16174686377) (lf 9372026965513663807564) (lf 16174686377) (lf 16174686377)) (node (lf 14027448521) (lf 111055640625160) (lf 14027448521) (lf 14027448521)) (node (lf 66528305913909) (lf 8560181054193896308774) (lf 66528305913909) (lf 66528305913909)) (lf 7379481339386699038744)) (node (node (lf 12416622745) (lf 108862456250380) (lf 12416622745) (lf 12416622745)) (node (lf 5973385241) (lf 747675606019325964) (lf 5973385241) (lf 5973385241)) (node (lf 68727731871803) (lf 8560199086184591867974) (lf 68727731871803) (lf 68727731871803)) (lf 7527046288075924013086)))) (node (node (node (node (lf 4899151881) (lf 8855256897381701435422) (lf 4899151881) (lf 4899151881)) (node (lf 138001394393267) (lf 801729253887852558) (lf 138001394393267) (lf 138001394393267)) (node (lf 52232909840411) (lf 909811792090447884) (lf 52232909840411) (lf 52232909840411)) (node (lf 9372076526007534436538) (lf 9224471026222716846154) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1286173) (lf 9150503889449974857772) (lf 1286173) (lf 1286173)) (node (lf 2105533) (lf 1098969577201500198) (lf 2105533) (lf 2105533)) (node (lf 778329) (lf 891790796243107854) (lf 778329) (lf 778329)) (lf 3522847)) (node (node (lf 3892690988) (lf 9298059835337991585850) (lf 3892690988) (lf 3892690988)) (node (lf 5167947789) (lf 1157559260223012968) (lf 5167947789) (lf 5167947789)) (node (lf 62129856700463) (lf 8781397861293667696666) (lf 62129856700463) (lf 62129856700463)) (lf 6346364587667236257808)) (node (node (lf 64324987412501) (lf 9372063002007264231514) (lf 64324987412501) (lf 64324987412501)) (node (lf 133055269994707) (lf 1071947978161569800) (lf 133055269994707) (lf 133055269994707)) (node (lf 9150688575524852891828) (lf 1071954575231582258) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 9297870667660967264284))) (node (node (node (lf 43433863667727) (lf 8043708244528061857822) (lf 43433863667727) (lf 43433863667727)) (node (lf 8389107765) (lf 88521021014036) (lf 8389107765) (lf 8389107765)) (node (lf 120410684874907) (lf 1044932977064558604) (lf 120410684874907) (lf 120410684874907)) (lf 69827243728991)) (node (node (lf 10551960982613844549646) (lf 9371765740242601426990) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 5839069255) (lf 1157559256599134258) (lf 5839069255) (lf 5839069255)) (node (lf 1777873) (lf 8560235084195285319694) (lf 1777873) (lf 1777873)) (lf 3473729)) (node (node (lf 7449468943) (lf 9371927876426256826426) (lf 7449468943) (lf 7449468943)) (node (lf 100949364644900102929432590) (lf 91262015340552) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080995317913600174) (lf 8560181047596826542106) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 9150296708473952649232)) (node (node (lf 11437512784544570728486) (lf 84671052595208) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 134705007206611) (lf 134148203773960) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775308983) (lf 945864778902454340) (lf 136905775308983) (lf 136905775308983)) (lf 8043591149838238384156))) (node (node (node (lf 46731190542357) (lf 8043618178033072422952) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228341807) (lf 1157533966220705818) (lf 4228341807) (lf 4228341807)) (node (lf 8389369933) (lf 1126008766681628684) (lf 8389369933) (lf 8389369933)) (lf 9445881518900173848766)) (node (node (lf 1417385) (lf 9371909855430677545006) (lf 1417385) (lf 1417385)) (node (lf 57729259970569) (lf 137447141310497) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 1107976775717404692) (lf 62129453998121) (lf 62129453998121)) (lf 3375457)) (node (node (lf 7583703087) (lf 9150666034429723279432) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092566125297806) (lf 909805195020582920) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443662547) (lf 9002812839971183280166) (lf 16443662547) (lf 16443662547)) (lf 7600977371862391160848)) (node (node (lf 3825639465) (lf 141303619682312) (lf 3825639465) (lf 3825639465)) (node (lf 14967038163) (lf 1044950569250865160) (lf 14967038163) (lf 14967038163)) (node (lf 113643749955258445145505848) (lf 1126015363751493700) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 8043735265026314502172))) (node (node (node (lf 1269787) (lf 8855419032465845207080) (lf 1269787) (lf 1269787)) (node (lf 12819226783) (lf 1157522971909570598) (lf 12819226783) (lf 12819226783)) (node (lf 8523604055) (lf 1071934784021889038) (lf 8523604055) (lf 8523604055)) (lf 3440913)) (node (node (lf 12215238823) (lf 9298276004821570879540) (lf 12215238823) (lf 12215238823)) (node (lf 120410416455883) (lf 945866983227408458) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117024664621220008) (lf 1098987168514752532) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3506553)) (node (node (lf 3624304691) (lf 9298239990318203011150) (lf 3624304691) (lf 3624304691)) (node (lf 16174948557) (lf 134148203380744) (lf 16174948557) (lf 16174948557)) (node (lf 65978550091828) (lf 9224263840848648126502) (lf 65978550091828) (lf 65978550091828)) (lf 9372026936926361485336)) (node (node (lf 16711622809) (lf 115459526115340) (lf 16711622809) (lf 16711622809)) (node (lf 14564384981) (lf 945833992576417804) (lf 14564384981) (lf 14564384981)) (node (lf 68177976049722) (lf 8560235114981610897478) (lf 68177976049722) (lf 68177976049722)) (lf 6641611579735509680158)))) (node (node (node (node (lf 24740957921293) (lf 7600896314765679738910) (lf 24740957921293) (lf 24740957921293)) (node (lf 855787295844221082) (lf 909815644944941070) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 67626072694811) (lf 1098962979258581004) (lf 67626072694811) (lf 67626072694811)) (lf 8389615709)) (node (node (lf 33537051025421) (lf 8855401020266358947884) (lf 33537051025421) (lf 33537051025421)) (node (lf 1450145) (lf 1157562554328760358) (lf 1450145) (lf 1450145)) (node (lf 1056857) (lf 1071934784022282254) (lf 1056857) (lf 1056857)) (lf 3359023)) (node (node (lf 1417261) (lf 9298077849736501100602) (lf 1417261) (lf 1417261)) (node (lf 14765654221) (lf 1099009158747635745) (lf 14765654221) (lf 14765654221)) (node (lf 61580100878382) (lf 7748434236359582302234) (lf 61580100878382) (lf 61580100878382)) (lf 6420169578360718196752)) (node (node (lf 134702859460787) (lf 88520216551438) (lf 134702859460787) (lf 134702859460787)) (node (lf 48933972369477) (lf 97861098684424) (lf 48933972369477) (lf 48933972369477)) (node (lf 69827109511255) (lf 7453376416366379712562) (lf 69827109511255) (lf 69827109511255)) (lf 8043537106642709839900))) (node (node (node (lf 113261375783055) (lf 8043744273325080887326) (lf 113261375783055) (lf 113261375783055)) (node (lf 12685107381) (lf 111061479538708) (lf 12685107381) (lf 12685107381)) (node (lf 8191345281055680184474) (lf 108856349327372) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 69826975227999)) (node (node (lf 14966579343) (lf 7600959373956556062766) (lf 14966579343) (lf 14966579343)) (node (lf 117661570236615) (lf 108860308766788) (lf 117661570236615) (lf 117661570236615)) (node (lf 1712289) (lf 747682203089190932) (lf 1712289) (lf 1712289)) (lf 3457353)) (node (node (lf 131403519221903) (lf 9372062984415078187066) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405666967695) (lf 111055640559624) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584211049) (lf 9224263834251578359834) (lf 7584211049) (lf 7584211049)) (lf 6420241635954756255760)) (node (node (lf 12416639143) (lf 141298384551944) (lf 12416639143) (lf 12416639143)) (node (lf 134154915848402) (lf 945864778902454280) (lf 134154915848402) (lf 134154915848402)) (node (lf 1144050661371822262) (lf 1107994367903711300) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 7600896313666168111132))) (node (node (node (lf 14429905049) (lf 7600959370658021179432) (lf 14429905049) (lf 14429905049)) (node (lf 4228309023) (lf 1044919782924886042) (lf 4228309023) (lf 4228309023)) (node (lf 16980353243) (lf 1107996566926999564) (lf 16980353243) (lf 16980353243)) (lf 1056889)) (node (node (lf 1876137) (lf 9298239972726016966702) (lf 1876137) (lf 1876137)) (node (lf 1044953874766045382) (lf 945864778902454305) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 61579698176040) (lf 945853783786012692) (lf 61579698176040) (lf 61579698176040)) (lf 3490145)) (node (node (lf 7583703057) (lf 9372062992111659581512) (lf 7583703057) (lf 7583703057)) (node (lf 5436465225) (lf 1098956382188716040) (lf 5436465225) (lf 5436465225)) (node (lf 16577880243) (lf 945847186716393510) (lf 16577880243) (lf 16577880243)) (lf 8043483061248158040088)) (node (node (lf 8120639529) (lf 88520215609356) (lf 8120639529) (lf 8120639529)) (node (lf 14967038151) (lf 1126015363751493640) (lf 14967038151) (lf 14967038151)) (node (lf 136905775456441) (lf 1126027458379579460) (lf 136905775456441) (lf 136905775456441)) (lf 9150566931048665137180))) (node (node (node (lf 50031738740763) (lf 9298239969427482083368) (lf 50031738740763) (lf 50031738740763)) (node (lf 516145) (lf 891803990382395425) (lf 516145) (lf 516145)) (node (lf 8523603999) (lf 9002704740385986658318) (lf 8523603999) (lf 8523603999)) (lf 3408153)) (node (node (lf 57728185999369) (lf 9150485880549023481910) (lf 57728185999369) (lf 57728185999369)) (node (lf 128656686547147) (lf 1157555959674814538) (lf 128656686547147) (lf 128656686547147)) (node (lf 137454927306954) (lf 1044946171204288532) (lf 137454927306954) (lf 137454927306954)) (lf 3416479)) (node (node (lf 133602945179827) (lf 9298239993616737894484) (lf 133602945179827) (lf 133602945179827)) (node (lf 16174948497) (lf 84666958954504) (lf 16174948497) (lf 16174948497)) (node (lf 139104933028069) (lf 9076707902657212792870) (lf 139104933028069) (lf 139104933028069)) (lf 6420178592157042720796)) (node (node (lf 8254890043) (lf 127552006717452) (lf 8254890043) (lf 8254890043)) (node (lf 14564368585) (lf 91262015406092) (lf 14564368585) (lf 14564368585)) (node (lf 139105067163835) (lf 9224317901636362715206) (lf 139105067163835) (lf 139105067163835)) (lf 9150368773764572102686))))) (node (node (node (node (node (lf 319503) (lf 7822230222052832739358) (lf 319503) (lf 319503)) (node (lf 67624193450011) (lf 135250735710220) (lf 67624193450011) (lf 67624193450011)) (node (lf 16711884953) (lf 127550328307724) (lf 16711884953) (lf 16711884953)) (node (lf 140204578660539) (lf 9076870049835984470086) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 120409073885339) (lf 9297942734051098345516) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564857) (lf 945847192018108454) (lf 1564857) (lf 1564857)) (node (lf 14967070879) (lf 7748380186566983991310) (lf 14967070879) (lf 14967070879)) (lf 3391773)) (node (node (lf 15637749927) (lf 9298239977124063477814) (lf 15637749927) (lf 15637749927)) (node (lf 5167996997) (lf 1071972167417741345) (lf 5167996997) (lf 5167996997)) (node (lf 8322416716) (lf 1071984262045827092) (lf 8322416716) (lf 8322416716)) (lf 3359103)) (node (node (lf 133053390684339) (lf 9371927891819419615318) (lf 133053390684339) (lf 133053390684339)) (node (lf 6040485971) (lf 1107970178647539720) (lf 6040485971) (lf 6040485971)) (node (lf 136905641074869) (lf 9224317884044176670758) (lf 136905641074869) (lf 136905641074869)) (lf 7526983236581629083676))) (node (node (node (lf 41784394776589) (lf 9150422816960100646942) (lf 41784394776589) (lf 41784394776589)) (node (lf 1126004372998078618) (lf 1157555955648282638) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 138003542139091) (lf 945847186716147724) (lf 138003542139091) (lf 138003542139091)) (lf 139105067245757)) (node (node (lf 120958896832669) (lf 9372026947921477763116) (lf 120958896832669) (lf 120958896832669)) (node (lf 46184589230149) (lf 891810593559330866) (lf 46184589230149) (lf 46184589230149)) (node (lf 1827025) (lf 7748524301755060109326) (lf 1827025) (lf 1827025)) (lf 3359035)) (node (node (lf 1433647) (lf 8043744288718243676218) (lf 1433647) (lf 1433647)) (node (lf 61028197556295) (lf 1157560360539963508) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203907735727) (lf 1044919782925172762) (lf 140203907735727) (lf 140203907735727)) (lf 8043483056850111528976)) (node (node (lf 1499191) (lf 141303216980001) (lf 1499191) (lf 1499191)) (node (lf 46734814781461) (lf 1098976173398310920) (lf 46734814781461) (lf 46734814781461)) (node (lf 69277286588470) (lf 9224263847445717893170) (lf 69277286588470) (lf 69277286588470)) (lf 6715398554930970476572))) (node (node (node (lf 82209907356971112272592904) (lf 9150666011339979096094) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12685058205) (lf 747686059164614682) (lf 12685058205) (lf 12685058205)) (node (lf 6241869909) (lf 134148203773964) (lf 6241869909) (lf 6241869909)) (lf 115457138711701987074490430)) (node (node (lf 270361) (lf 9150512897748741242926) (lf 270361) (lf 270361)) (node (lf 48933166964805) (lf 115454224400417) (lf 48933166964805) (lf 48933166964805)) (node (lf 16242262244) (lf 1098962979258581012) (lf 16242262244) (lf 16242262244)) (lf 3391829)) (node (node (lf 855780697969049742) (lf 9150512912042392404040) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 131405532717199) (lf 137447140851720) (lf 131405532717199) (lf 131405532717199)) (node (lf 132506789224625) (lf 8781695098869074690074) (lf 132506789224625) (lf 132506789224625)) (lf 7600833256674315042832)) (node (node (lf 16577388723) (lf 108862456250376) (lf 16577388723) (lf 16577388723)) (node (lf 65427317907539) (lf 1126008766681628680) (lf 65427317907539) (lf 65427317907539)) (node (lf 66528440393833) (lf 1098989367538040900) (lf 66528440393833) (lf 66528440393833)) (lf 9150422815860589019164))) (node (node (node (lf 117659959279768) (lf 8855355982071061905448) (lf 117659959279768) (lf 117659959279768)) (node (lf 12819325111) (lf 1098966830100152346) (lf 12819325111) (lf 12819325111)) (node (lf 16980353229) (lf 1099005860212703244) (lf 16980353229) (lf 16980353229)) (lf 2105585)) (node (node (lf 1368103) (lf 7527172400960118521908) (lf 1368103) (lf 1368103)) (node (lf 127557846040777) (lf 1157555959406379078) (lf 127557846040777) (lf 127557846040777)) (node (lf 136905372803241) (lf 127550328700948) (lf 136905372803241) (lf 136905372803241)) (lf 3506545)) (node (node (lf 11879686289) (lf 8855419052257054507084) (lf 11879686289) (lf 11879686289)) (node (lf 5436416017) (lf 97859890479112) (lf 5436416017) (lf 5436416017)) (node (lf 2007157) (lf 1125991174495567910) (lf 2007157) (lf 2007157)) (lf 9150296712871999160344)) (node (node (lf 12416639129) (lf 4563673100) (lf 12416639129) (lf 12416639129)) (node (lf 5973401625) (lf 1108019656671526920) (lf 5973401625) (lf 5973401625)) (node (lf 2056315) (lf 1126034055449444420) (lf 2056315) (lf 2056315)) (lf 6862945487022662680606)))) (node (node (node (node (lf 2751602697) (lf 9297969747952281223198) (lf 2751602697) (lf 2751602697)) (node (lf 8254873627) (lf 747686058359308302) (lf 8254873627) (lf 8254873627)) (node (lf 67626206978075) (lf 747682203089190924) (lf 67626206978075) (lf 67626206978075)) (node (lf 9372081034555501002938) (lf 8560235117180634153034) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 981886983952629915) (lf 7527172396562072010796) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548473) (lf 1071947979437228070) (lf 1548473) (lf 1548473)) (node (lf 17114587343) (lf 801718803561332750) (lf 17114587343) (lf 17114587343)) (lf 3359007)) (node (node (lf 15637881001) (lf 7527172404258653405242) (lf 15637881001) (lf 15637881001)) (node (lf 5436448837) (lf 1157560358258262098) (lf 5436448837) (lf 5436448837)) (node (lf 1957999) (lf 7305658335394219212826) (lf 1957999) (lf 1957999)) (lf 3473791)) (node (node (lf 64325255864371) (lf 9150666044325327929434) (lf 64325255864371) (lf 64325255864371)) (node (lf 133605361377491) (lf 909818389160312840) (lf 133605361377491) (lf 133605361377491)) (node (lf 9298276040563618513108) (lf 909824986230325298) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 8043492070646436053020))) (node (node (node (lf 25840603766799) (lf 7600977379558972555294) (lf 25840603766799) (lf 25840603766799)) (node (lf 8389107771) (lf 1157560353694859278) (lf 8389107771) (lf 8389107771)) (node (lf 138003676356819) (lf 97861098684428) (lf 138003676356819) (lf 138003676356819)) (lf 1153060609204125884)) (node (node (lf 52231030431771) (lf 7896026214343152943150) (lf 52231030431771) (lf 52231030431771)) (node (lf 1630279) (lf 1157540564901183538) (lf 1630279) (lf 1630279)) (node (lf 1810641) (lf 9224263827654508593166) (lf 1810641) (lf 1810641)) (lf 3375425)) (node (node (lf 3154436111) (lf 8855419042361449857082) (lf 3154436111) (lf 3154436111)) (node (lf 61028197556239) (lf 78066265194504) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203773255855) (lf 1125984577425801242) (lf 140203773255855) (lf 140203773255855)) (lf 7526983229984559317008)) (node (node (lf 65424633258023) (lf 17247076360) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135043605) (lf 115454224400392) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775538391) (lf 8560235103986494619698) (lf 136905775538391) (lf 136905775538391)) (lf 8043564128240474112028))) (node (node (node (lf 96767761850510) (lf 7379517376979811090472) (lf 96767761850510) (lf 96767761850510)) (node (lf 16980091037) (lf 88521021358106) (lf 16980091037) (lf 16980091037)) (node (lf 6241820749) (lf 945864778902454284) (lf 6241820749) (lf 6241820749)) (lf 9445881521099734106302)) (node (node (lf 1319065) (lf 9298113871936450363438) (lf 1319065) (lf 1319065)) (node (lf 44535120437257) (lf 141303216980036) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 945847186716147732) (lf 1908841) (lf 1908841)) (lf 3473755)) (node (node (lf 1071961176664227982) (lf 8855401035659521736776) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8781650092566125297862) (lf 801718802353078280) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153054011328954544) (lf 7305712385186817523750) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 7527055287578597376016)) (node (node (lf 9076653869361651925158) (lf 141301337702408) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415303) (lf 1098989367538040840) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440295481) (lf 1071972167417741380) (lf 66528440295481) (lf 66528440295481)) (lf 8043681221830785957916))) (node (node (node (lf 10330573028833030774792) (lf 9150512894450206359592) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819292335) (lf 1125988427864424474) (lf 12819292335) (lf 12819292335)) (node (lf 6376087631) (lf 891790796242714638) (lf 6376087631) (lf 6376087631)) (lf 3514795)) (node (node (lf 100617059377319) (lf 9150666023434607001652) (lf 100617059377319) (lf 100617059377319)) (node (lf 5235114059) (lf 1126008769299300422) (lf 5235114059) (lf 5235114059)) (node (lf 1117024664621449384) (lf 909835981346619412) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3424633)) (node (node (lf 16174686353) (lf 9298276018015710412876) (lf 16174686353) (lf 16174686353)) (node (lf 16174948559) (lf 115454224007176) (lf 16174948559) (lf 16174948559)) (node (lf 68727329169461) (lf 8781541983078813581350) (lf 68727329169461) (lf 68727329169461)) (lf 7379517368183718068248)) (node (node (lf 16711622837) (lf 141300532297740) (lf 16711622837) (lf 16711622837)) (node (lf 8120901705) (lf 801718802353078284) (lf 8120901705) (lf 8120901705)) (node (lf 69827243499579) (lf 8781560015069509140550) (lf 69827243499579) (lf 69827243499579)) (lf 8043555122140730982430)))) (node (node (node (node (lf 22541666230281) (lf 9297978755151535980574) (lf 22541666230281) (lf 22541666230281)) (node (lf 105015911276699) (lf 1157522970298957838) (lf 105015911276699) (lf 105015911276699)) (node (lf 67626341195803) (lf 945840589646282764) (lf 67626341195803) (lf 67626341195803)) (node (lf 2072701) (lf 8781695129655400267858) (lf 2072701) (lf 2072701))) (node (node (lf 15944730714125) (lf 9298077842039919706156) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515697) (lf 1157559255793827878) (lf 1515697) (lf 1515697)) (node (lf 778321) (lf 909805195021025294) (lf 778321) (lf 778321)) (lf 3424553)) (node (node (lf 376876) (lf 8043699252721969889338) (lf 376876) (lf 376876)) (node (lf 120960239378634) (lf 1157560359734657128) (lf 120960239378634) (lf 120960239378634)) (node (lf 69826438094895) (lf 9002758790178584969242) (lf 69826438094895) (lf 69826438094895)) (lf 7379382255796850196496)) (node (node (lf 11363716799950966136852) (lf 9298276037806919712880) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 133055538430163) (lf 1098969576328445960) (lf 133055538430163) (lf 133055538430163)) (node (lf 9298262528114529304756) (lf 1098976173398458418) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 9371657643955939688476))) (node (node (node (lf 113811198828687) (lf 9150512888952648220702) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094009373) (lf 97867339808788) (lf 4094009373) (lf 4094009373)) (node (lf 138003407855771) (lf 1071954575231434764) (lf 138003407855771) (lf 138003407855771)) (lf 69827243728959)) (node (node (lf 10671579279) (lf 8043618181331607306286) (lf 10671579279) (lf 10671579279)) (node (lf 5839118407) (lf 1157560356110778418) (lf 5839118407) (lf 5839118407)) (node (lf 2105561) (lf 9002956941965119864846) (lf 2105561) (lf 2105561)) (lf 3506497)) (node (node (lf 91277957943850287122137102) (lf 9150666026733141884986) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858300559) (lf 97859890413576) (lf 114912858300559) (lf 114912858300559)) (node (lf 1144046262788145326) (lf 8781541976481743814682) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 9297870661063897497616)) (node (node (lf 101717107957927) (lf 91262015512584) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269854716114) (lf 135247849619464) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204310421719) (lf 1044943972181000260) (lf 140204310421719) (lf 140204310421719)) (lf 6863008536317934354460))) (node (node (node (lf 46732801155093) (lf 9297996775047603634216) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228341791) (lf 909815645750247450) (lf 4228341791) (lf 4228341791)) (node (lf 8389369885) (lf 945866977925742604) (lf 8389369885) (lf 8389369885)) (lf 2105473)) (node (node (lf 15369347241) (lf 8855419035764380090414) (lf 15369347241) (lf 15369347241)) (node (lf 99135164195684672269221896) (lf 137447611514948) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66527500509225) (lf 1125991174495322132) (lf 66527500509225) (lf 66527500509225)) (lf 3408225)) (node (node (lf 3288703017) (lf 9298239987019668127816) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125265038) (lf 945833992576417800) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662515) (lf 9076599816266155704358) (lf 16443662515) (lf 16443662515)) (lf 9372026932528314974224)) (node (node (lf 3825639449) (lf 141303753916424) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164807) (lf 1071972167417741320) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955257345633878072) (lf 1071984262045827140) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 8043744272225569259548))) (node (node (node (lf 32437673631771) (lf 9150566937645734903848) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325167) (lf 91264028819489) (lf 17114325167) (lf 17114325167)) (node (lf 6376054815) (lf 1098956382188765198) (lf 6376054815) (lf 6376054815)) (lf 3457297)) (node (node (lf 1384489) (lf 8043618185729653817398) (lf 1384489) (lf 1384489)) (node (lf 129206509478091) (lf 1157540566511796298) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846282987) (lf 1107994367903711252) (lf 16846282987) (lf 16846282987)) (lf 3539321)) (node (node (lf 3892740147) (lf 9372062995410194464846) (lf 3892740147) (lf 3892740147)) (node (lf 14027432081) (lf 135247849226248) (lf 14027432081) (lf 14027432081)) (node (lf 68177573347380) (lf 7748542329347709157414) (lf 68177573347380) (lf 68177573347380)) (lf 9298275989428408090648)) (node (node (lf 1531963) (lf 141301337702412) (lf 1531963) (lf 1531963)) (node (lf 14564384969) (lf 1044913185854963724) (lf 14564384969) (lf 14564384969)) (node (lf 69277487677498) (lf 8781596043866528170054) (lf 69277487677498) (lf 69277487677498)) (lf 6862972508620426952734)))) (node (node (node (node (lf 42333143965709) (lf 7822257243650597011486) (lf 42333143965709) (lf 42333143965709)) (node (lf 1126004373065261234) (lf 1157536164438687758) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 67626072629275) (lf 1125984577425457164) (lf 67626072629275) (lf 67626072629275)) (lf 8389615677)) (node (node (lf 85837127663781805736280084) (lf 9150548925446248644652) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2105521) (lf 97861098684449) (lf 2105521) (lf 2105521)) (node (lf 729121) (lf 1098956382189158414) (lf 729121) (lf 729121)) (lf 3457327)) (node (node (lf 401453) (lf 8043708259921224646714) (lf 401453) (lf 401453)) (node (lf 1695823) (lf 1157559260625666158) (lf 1695823) (lf 1695823)) (node (lf 69276682272814) (lf 8560090975604278968346) (lf 69276682272814) (lf 69276682272814)) (lf 6862891436130552741904)) (node (node (lf 16443154611) (lf 10805583892) (lf 16443154611) (lf 16443154611)) (node (lf 64327403610195) (lf 891810587452260360) (lf 64327403610195) (lf 64327403610195)) (node (lf 69827109511223) (lf 7748524321546269409330) (lf 69827109511223) (lf 69827109511223)) (lf 6862963500321660567580))) (node (node (node (lf 927837191354318991) (lf 8855419026968287068190) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12685107373) (lf 141301337702420) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029675162) (lf 111055641018380) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 69826975227967)) (node (node (lf 8191210140627843104910) (lf 8855337970971087274030) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13826064583) (lf 141300532297796) (lf 13826064583) (lf 13826064583)) (node (lf 9445732885817342951584) (lf 84666958954516) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3359055)) (node (node (lf 105015105872015) (lf 8855355999663247949896) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439695047) (lf 115454223941640) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584161873) (lf 7748542322750639390746) (lf 7584161873) (lf 7584161873)) (lf 6641602564839673528336)) (node (node (lf 105015642841255) (lf 97859890585608) (lf 105015642841255) (lf 105015642841255)) (node (lf 134155184283858) (lf 1044943972181000200) (lf 134155184283858) (lf 134155184283858)) (node (lf 1117028513516011702) (lf 1126008766681628740) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 7822257242551085383708))) (node (node (node (lf 14429905055) (lf 7896107275837910876200) (lf 14429905055) (lf 14429905055)) (node (lf 8523341879) (lf 1044923634571608090) (lf 8523341879) (lf 8523341879)) (node (lf 14832853149) (lf 1044950569250865164) (lf 14832853149) (lf 14832853149)) (lf 1056881)) (node (node (lf 15369412781) (lf 9298276001523035996206) (lf 15369412781) (lf 15369412781)) (node (lf 118761216090310) (lf 945864784204152902) (lf 118761216090310) (lf 118761216090310)) (node (lf 65977744687144) (lf 1044932977064558612) (lf 65977744687144) (lf 65977744687144)) (lf 3514795)) (node (node (lf 11879702701) (lf 8855365009061525962828) (lf 11879702701) (lf 11879702701)) (node (lf 7583965263) (lf 1107963581577674760) (lf 7583965263) (lf 7583965263)) (node (lf 16846315731) (lf 1044926379994939430) (lf 16846315731) (lf 16846315731)) (lf 6862900447727854010392)) (node (node (lf 8120639513) (lf 17247141900) (lf 8120639513) (lf 8120639513)) (node (lf 16577650887) (lf 1071984262045827080) (lf 16577650887) (lf 16577650887)) (node (lf 9445854497302812360888) (lf 1099009158747635780) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 9298140883638609985564))) (node (node (node (lf 31887850700827) (lf 9372026945722454507560) (lf 31887850700827) (lf 31887850700827)) (node (lf 1056831) (lf 891803996489564198) (lf 1056831) (lf 1056831)) (node (lf 4649007398023202455582) (lf 6567788565847425204238) (lf 4649007398023202455582) (lf 4649007398023202455582)) (lf 3424537)) (node (node (lf 89464347826477860678582280) (lf 9371864823832450269238) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128657491853515) (lf 1157559258209747018) (lf 128657491853515) (lf 128657491853515)) (node (lf 8389533773) (lf 1098989367538040852) (lf 8389533773) (lf 8389533773)) (lf 3441021)) (node (node (lf 133603213615283) (lf 9372026969911710318676) (lf 133603213615283) (lf 133603213615283)) (node (lf 1728595) (lf 891797393312530440) (lf 1728595) (lf 1728595)) (node (lf 139104933028053) (lf 9224281855247157641254) (lf 139104933028053) (lf 139104933028053)) (lf 6641539521041959993372)) (node (node (lf 67624059232283) (lf 141302814277644) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711885013) (lf 97859890479116) (lf 16711885013) (lf 16711885013)) (node (lf 139105067032763) (lf 8781695123058330501190) (lf 139105067032763) (lf 139105067032763)) (lf 9297942726354516951070))))))
set_option maxRecDepth 524288 in
private def p25088 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a1c25b887f00361bb4173401b8cc2199c150829b096e01cc3ba805311e612ec14f80510eae256400d89af01a60074453487f8cc2199c25d829f054201443ab86631336115c06284b110fd2666330866709760a7c15080510eae1a1c331899b08ae03142588ebf10ff266443f4ebf8cce198425b82a10536015475f49af8cc2199c25d829f054201443ab84b7053626bc00c8ebf80e61dd2376c96d097612dc37682de9333007c18e88988ddb12dc25882a1053601cc1dc83c107b238d475f80648cfb198433380c50cca266432b84bb096e12c4150829f0cfa1bb4770877507e6077c037806d00aa01444bf87570032256417383c10ace133c2eb4ee1896e0a8414d80729dbf29842e38a6c9dbb199433081c50aba16f234cc6e50d313b6e2aa858e8cff1bc433f46b38d660a0a454c8a911313b660638071009a3b5e33f86f10ce93b5609a8a908d471c2435146dd8dba0282341c6df0d053b4e1648ad307922b2a711ce2315153b46541813115cd3b3e567813114f53b363338661028614ca765cae515f60c9c58949c5839a16f243fc23b01451af635e89c490cb199c330886509a221fa432c6670cc221944ac46ff8d1e1b5233bc67f0de21b62336c66d0ced1a3e384868e8d931bfc36449c5957e2b3416689c49d93069c2d64ec7841a05e2762c6650cc215442dd8ec387860e1275cc6650cc23ae2760c4cd0b213afe332866105360a340e785511d730f7c2dd4eb7856a0aaa35ec6bd05aa3ae2454c6670cc6198475b88a913353af620c838890ff135c43f4ebb95a60c1c580486589a62192454c50311513ade33386611d6d3ae61658ae48037199c33284f50cc226643ba887f12b2135c00d89d09d6f13fc28288a68cf719c433d49d583ee04624e4c43914c125c63328663096e12c42c885930aaa0ee24b6c4cb0cce199408384ee921b13bc08389d500062a5a44cc295053e1984333896d0cc625c4280812511311b8e33686e28d7b27244e282c913a1166637286bc8b2716642618592921312ec258831c91ff198433389090cc6243425d84b109fe0c7447f4eb581a613ba759c41f15ed1bee37e86fa9d6312ec150829f00a13abe1d886c70dd93ab62aa84c68dff1bc437f46858ce21a12755cab104162c6a754cb2904162ad2753c56104360622752caf3064e2c9271ac4cd0aae38d2751c21b01153a8605b808c9d1f199c33286611d1e14c274fc30905e13a761ec82c28f4b047408b479f8f3e08bc11587a48f3f1e7c11c87c89d37128432186a10da93a66066824104ce0a8a74bc15f0249153e33383790a9d3a564f489eb05453a4e333854e8d631ac41414e918a7a1472747c4c50b753a360c385630aae0eea745c393072a157c22047078e0e0a0a744c4fd098d3a1e2ac85ba8ddf19c4370466b8cd61bba36ec4a10d0e1bf436b46c78dfa1b1a337c66f0dba1282383c6af0d431c243834197832e0a0c35086fd0d613a1620185e29d0715840c44e8189d6179273fc559098d39f62b084c69cf719242e146a78e121a9a73cc4f7098d191e32c86469cef196c22b828301461ac473ac6fd0d0d39ce32f854305061b8c37286b49ce3196c32f85089cdf128436587090da939b626684c692f3157426346bf8e121afa461c6670cc619844bc851312e922163318885118539a614f828d09f2052271bc55b1c6d399e18f82f29217199c3328e68916b002c48588b509ee198c33085610c1610240738667053e0a342988533063e051c1a3834d05e62b6a485c8b509ee199c330890b0a61391e19482f292170a3445a84f70cc6198414a890b116a399c1a383411c8d39ae2a9858e9ccf0a3445a84f70cc6198425884a9052a399c21e49058cce199426a84d7120939a626a84d71311399e2af8e549c6713dc717c6670cc214c2485c21d0c2122d63318661052a0a3471788b50c22182c2b0821c916b38bc3318661081238cc45a84c30c1a242c5858acf1cca133458f490b83ee3892468c303055922d648584b11c66102471780e70cca198425b829f05360a340a484c70aa615642b083b7156e073c5578ab3156a2a9409883a5116a23442cf88cc9ccb0e941c34e63812e0202730c3c30711395e2b78386921738cc72b85530ab2242c4e7c003139d242e4858a69164e39661048e44921739640738171051a0a6c0e7890a9cbf04c408b4e5d874a0ab2485c4090cca198c0ba890b070d22d63328661026222d44588e5b8b3a0e2272cc1af164e1024728ce51070d395e0b88e2f0cc6198414a828d1cab08743064e53964e39461d28ad29c6738bc33186610abe10cc719860c9c9f002c56d490b8ada15bc4854e4d861a0bc2725c4b709620f02724c09700b5391e003800b143539160d781789c8706540bb4e418b46238271fc5a112ed38d63328663033e1642442c6670cc638d44424e3383ee389457e840905e20c1c5674e2f8cc6198426284fb1c5e183c719840901ce0a3414f814905e20c1c71f8131159d38fe71a81169c7b0c1c1784e3b8cca19841eb85ba9c7308240bc4e378cca19841ed85ba9c6b199c33185030a0a2372719cafd0262221e08b812313e5221644384ff110938be0fb8e251c5d38c6193851c9c5f07dc716c1191c57048c5004e29812e00a2713c3d907313896098811a9c4704c45894e21961604c45444e1f897612dc70ec2bb05b9) (q (ReplayFast.packedGroup 6 0x3cac6124f2d860e0ab2795c123061a1432794c2f11e4f0c346124f2589ee0f0c73682c305820c7c16282f305de0e041868c2d1e47171c2b884ff09b13a0618682c31b170c7c1774d898ac2086c0c34c899b12322427b8e6d1b160e141d48cd099130f0c1e48d6d05860d347408c889cdb154c7364f13861a0bba095c11702561ac437d86250a193a060008b929cef0c1c1544e6784363a9c0d386e49c8318c42d248d589ee3c4c29c84091ccd1c262b081868dfb106c1c446e58b5a0e2431884090c2919de06386768dc3031473b46df87da390236dc8d500351aee3328e808baf19742eb45d58cba1752050c0c50141027e062809e8147031405146438cb2190a322c6590c89190632c8640808f032402345d38cba174a026c0c900990126064804880e3031c038406d818e01b2037c0c700dd189632d86248d5b1aec356468d8d761a32368c6df0da11b0e36f86c28d271b7c34946c18dca1b0234fc6e50d3d1b3637e86cc8d531bf435446cb8e121b2a250c6e109411b6636d84a08daf1b6425046d58dae128235bc6d509410a0e35b82828d6b1ad414140b3818602ca058c0c30161012e064804a816b030c05a4efb89f63bea469c66111a53a163328e8494e308fc74b493d819224f2461c44d14e11bc63aa88c280a30344028404f81a2013a052c0cd01491536333854c8a97199c2a545498cce1522039c0cf00e518be331862e8bcb19942f246558cc219522f1c6650bc5178633285e08bbf19942ef40bf819602fa329c6610ca5194633086508c9f1984327464d8cc21932316c6630c5918ae331862a8c53198c31442bd8a6a0af429d82c509b11a5e37886969e43185c30946ef8a760c7c29a46b98506128437786b89e3f16b41c4863108123c4a357c6af05053c7614186bb0d713c6e05b803a9e2f3c5c78cc4091df93c5e1798f15863e3bba789c4f70c22185c2848f118a7614ca787c4dd1e1b14ec29a4f0b869a0b0a775c34d1ddd0d660bc8eeb07110d4e20c82f2829f0d6425383528297052c144814e9dff3bfc548469d8e121a72784c307157d3c1e0048a169e03199433085bd034e3c024dec00513793c160048a1e9e07106c1794f0182f23ba41c44a4b8cc619845254e3f8cca198471f467d8cfa023277fcab3035e2c8277ec0b701253bee3318661087215643054ef98ade263271fc55d109f071c2de45a1909e1682480c4bb096e0b7247fc6650cc2240471f88fe920316742d189009def14f457349478b8e16aa42fc6190ae12176333885d10be135c269894490bf199c332897309aa251a427c84f10bd3bd621a83009de7198c33084330c15213e2d1884e9de310e445a4ed58b4605e2758c87316412176333866510b9263e21c860a92172bcc4858b2c90cb219454c487795ca2c5c1e48b0490c3199443048759d62263c573486190ea21dc26888609d6704bc76a42a1854212dc14d807300c5219654183c91511217e332886510bd3ac6197833115b526560048ae492170f24588487395ce0f2458548658cca21944858872931f0ca457e49519d6200e242fc86512a2134c42f4985930a3acc52d4985883a106452c487b8cca198400d899509a621ea4bbc6670cc6006c4c885eb125d25762048388925b18642fa492b8cce198445e49038cc619844818ee9125a17a449549538c6617da482c41f05e5240e3318661130a249a47ec1f702f121d6333866512a6263c26b887491f721442e048c792ee231c289897291ab199c33289890b3e240a432c66710c9232e0e18068915f049c08d487d863e049c29b48718cce1994331887c90cb21c4485894e8b431994330801b10ca168426a895c910302dc03448538a26046a428c1a702f1213e3338665109e241447d84d311f9213e333866510a2214c268884e90df198c33088cb119221b62f482f290bb21b443784d110b91686332866110ca220228fc6330a3d0b8e332866105c616842cf859d115d1686330866505c623fc2d088d49ddf02dc0204987964204c454c487389a221ca4c2c9850bd6261a776c1f702353bae2d185f690fb265c43e84d712ad3ba62f788589dcf083c08d4a51860e294248cc9190a022472727ce4f1509299616482a89147222c2f588a28eab145c28a801a8e9f29941078b248e5f1d3c3aa80350e5d3b9601880330ff1252620f82f0917b22f44a4851312893906062805503b601c22bcc5790b12131a469c4850ca90b8e4588e4111a50b8617084b505c53b8e1b9845b097d150e32f85429dc3198c0f785810bc1029e06680a682cf059c0924ebf8aba0e6271dc0c306b600d437fc4a10dfe02d2538c0c5045a01ec04f467783be0fcc250867700d9292e2ac860c90b30a7c14a890910b126be5158a250b8e28ba4cdc1dd020126662ad8e3a92ff1b9c33cc6df0cf124f60ae8369009124d62a888f38992131a454c3d900c5229e2a88ec50736163a3f0c7030d171b7c34547cb8aa2131a3abc7570fc21f2c03e87968eaf1d5c4158079126921fe532853d14c1216609288a88fcb155471346958fca083c1048ab88ce319c434a47e594e2082c525477580361994330893d09a621623abc07b00ee2112376c20f02311a1e5458b17035e2ac233ec29509620a84053401b852a12c415086610cce006c05387e48cd30a5414684fb0445006e33386610cfa19a44cc897f0976) (ReplayFast.packedGroup 6 0x183a215c3d11dfa10ac25f4f5f826a045a7aec41106560bca16bc53d0b323d7408f812106160b5a7aec1330c7e146a2ccc53d0232045c284850b04aa04b422a822f05af0c1435c86d90b9e166426c84db01fa0b5a7abc00516693d5619382b89ea30bbc28a850a9e9f1a4c1414f499e2a31fa78bcd211e2e325279fc3350d831b0436c4f3d85d60e22797c3f90bc13c8e0008b8a9e3f10241784dff8b56169432c825f0dca191268bc3071b720e2417582b9059a2eca683c3c91e7e36e265dc30718d30bbc5fcc31f14070afc1628e7689332c7454982f105de1044205831f057e0b1424c8a0302463d242e38c688933179c58e8a9305de0c7c15f82c50dfa154c266849902460aa46224b1d87860b0c18f82ef15270c341838c4494072a5473881170232142c286812704aa14fc11780f101ee137c2e385cd0b9e2c7435c4499952a045c08c812701ea069c2d585c51ea214341178498864b0cb427b8a931e96049c08b832509ee2fe42e38f4b028628345018d1519ea002463b4bf98b563d3c0d380f701e5280e6dd8009193d0c9627b8f4b024e046c08b81431e9219742e385cd0b9e28340fb81210246047c65d830705e20bbc208840b191630e45018bf904020c9265dca0d188d2fde16a8b7e95272a4c1e484f717ee0bc41778381063e345c09182ad18792fde1868307187915d62e3857495270f0c50682c105860b1418f82f305de0e0418683071e46311a196c32d17ee37fc1e48a9297ef0cb454983c305860c7c177830d18c92a4e6eb8d151a0d27fe05b803891ab0c1c72e45a9842a061a196c32d0b52283419684f71e960e140a188d505de0c1c6db8009193523564ff83a511aa36da4ffce01065232ea4fecdb71a6a27ee18389f988360bc246ac329193516a61e48db70b523cf2196ca0d065a3d7418f82c3078627fa196c32d13f227ec09188d493f30f0c1618a931b150cb67aa8a0d1e3e047c0918121065a069c0d681a901ea319c0a1838507120e7c1d184111e5e0bbc4fe89f917ee0c9619286b89e3f3d5478f4f53832a05d22d4c30d18a10cb60908123023e28347ad84f71ea60afc2a785350a6227f44fc8c67028618c40bc8bf7040216a42e485cb1eae0c9419686b908160c2c1784f5785de0bcc185830508221ae27a9c123069a3d4a6a4c46b049e029a4ffc6fd1a920e141d28d2693f727fc4fd8f5718693d7617782f3060e106c6934a93860e2a4a7adc13b1eb3040c0784f5789ee15847538d89036e06fc263819b01b60a8c09d80f09eab0f0c161834d063e0bbc1868f5397ee00045a04f51870a05d41cd818b0b293d3e2d284db0c6214ec2818f4d9b1614c27a5c0f501e2069c2d686310a7214cc7a3c36f1e8d3d262d581a701e603dc26f84db058a140c354cd8b057d12662d685ab0cb209642e782110d4e1aa4357870b093219127a3c16d1d25235608c811703ee049c46a4f45860e3d0e1d382ac91ab235407a8ec98c623b22788c5a709b618c47884f1f8232045c0fb81271e3e3d060d380f49e7f0c1c79ecf3105593cee37e8f2985e60f0c7944f39828603c279bc2bf1e6b0b141544f33869a0afa377c11705de142c09386ee9e5f0c341838c429e430ea41c24f0d824e045a740c1a71ccf046c09380f49c770b146aac31f057d345e08b850b024e3c3268ac3a70709342e0e180f4991b07dc645c5611913070c0c44c7f860e0bba549cd93151f070c7534a8181ee284609380f0941b13dc736412b991204ac5088a0d1a2a106c178830d1855283650686fd1a1615841c286fd07362a04266819f0b2e185c7958c0e94fb0e941c24a0d879229f4178841b141a343a53ec3c9060e28346ac4a11825629f45478d150836082437e82f105e6020c08d83c5078e284253ec12b14fa1bf45498384952b150408f850a952713dc7368a819a2e0e946864a7d87920f141e38a0d1a1e2a0420d820905e20bcc041811b14230c2c1308e3a941b0f0c27b8e6d05820b0c162831f05e60bbc20d83811e46345a095c12b1d020e242048c2b1e4a048c1778117063e1a7c6458033004d1b96337871086430b1415f42318ac2399a095ce81025608c47978f2505e20bbc204831f06521a7c63f83211d4e171c0d385aa8d3f3bbc77e81271dd90c8663f8c8d033e3622118c4f71cda3c9417882ef08120c7c15f82c51526171c6aa8c2d0ac2086c7908f2a825713dc740812b1e4a0bbc18f832102f205dc08c811b035a06a4118811f0246049c777869f0652309234fca11141a04dc34f86b486430bbc1c4840903ee07e41008efd0642171c2d585a502e618c42b986170c210c861c4840b0822102453e8329064228445068c8d0aa61b9253ec389081610442048a8114fa35c46418553064a1b9630986150dca185c31881a90a0e16942a085cd0d7104ae1c4840b081213dc7368f2505de0c7c15f82c51526171c61681231e56046411781f704023bf40954a938b4a1364318853b0a6104ae2f38a95185a32345498123022e04ac09381a91e3d3c96186830718453a061e183c91e4a35bc7408c2a9e530c7c1614f2587923ca47928f2e9e630e041784f2f9a9e36240c5819f1ae2332c2e383a90ae93ca6794811902460f247928c249e5307dc27b83c91e4a3ca46b885c71e4e0bc420483810ae215d430b81730c2218c42d34f298aa63ca420486130c2e))) (q (ReplayFast.packedGroup 6 0xafc6b54abd98822ebc64c830d008a009a551ccbb1b9927de09586ef11ab317c59f8fab18811b0e4fb89f5054504ae118812b022e048c55e41ab8b8e137a095c1ab001604aa192c5530b1a184a095c1ab046204ac08b86ef00120474192810718463d145fe4325899613dc072818b098e15843618c21064a2fba361c175034e00140798b34864b050c24c41ab84620c940d586c309ee3d9c0018bab11aa2f0a361c4f70996131c2b08a0d022e1bbc08e86c301ee03b400181af174e23545ce46c381ca062c36182ef063e0afc79a8cd28d870c1c66946a780062e7a0d5c1ab0dde06c661e8f45180506ae11883250bce045c08d86ef023e04840fb80070d8603dc07681a7036206bc0d58b0905de0bc418f841b057e08441628e830d4e0aa45518a9f0d5d2c26183850316120afc1628e8309ba364a361c121023a1bbc27b8c7905de0bc418f84090822106c16182bf07860b1436184c301ca062c154856119a72c1c61746c383ee179c30a86130c62185c2d68507036206bc1af8211066a1b0c3554c798dde0c1c63ac00316712c1e0d781748b5306bc0764325846204ac5838c7902860c943778c74864b16a46348325197b048c08b4c7998f21bbc6124c7999761bbc6114b1d87c2018a583c499160e3e8c58e4c7597e6000459d4601861a0c1c61745a9861a0c1c192cbf100022ce2185c3a519a50af62b0819b0b5104ae192812a846308c415e860106152a4e0b4854c8c03049c54986009577131c2b08c329527002c24c8d5d1f162e42300c12709320cb46b54231824e0c2c24c82bd046218040058499000a2e52300c1271ade04bc54986008463049c18584990462002c1e486fd157634347a28cbc95770024377812715760c7c7778bec957731fc182c005171508c615e830b024e2aec58e823118ea0ce420d86fd05e20f141e3830498eb31fc179841b1a4108c6377823117e52c7624c8f2719060bc478a841b1a1d2aee0938499025e3e8a185c2bd024e0c2c67984f71576002c63a8b1d1e9603c407b8c791a2f31fc683c005175d2aee6fa8abb1b6933ce70b8df71f12373a655ce6f084131e618f82b11e1d31d66e68f8b17a92c766ae8f891b012aee7d58bbc865b000c5de430b86160cb430083c90dfa351c7c48d288c0334dc4fd8db8865b0c2c0938601065a04ac097800b152736e47a48caa865b0cb468b82ef063e2a4c0048abb007a010c0138abd988a3d146044abb993a3d1463a4a939b723d1467946019a0e0c2e192812b025e049c3008a9306161bf4005869e93fb0b2c5c2469f93fa34847d58b7e86170f241e283c713fa1a7c20d82f105e60c161858307060a2aec55e8f3e8d3f34845fb869e9527002c118cb1d09ee08c403a8f4915252c7603a83c91e923c5c10d83c915273c5c7c28d8c8d3f0c1c79882a68c031bbc192812b025e10ae0058bf28673000c5bf42bd857a0ce42158cbb1b9d10ae26584f7098e158409386ef085604bc65d8c991b223bac72c8d24885712646134339824e0af424c8339085604bc300464b86de0afa300cb1d0dfa2a4c17782f1063e102415f82c51cee327434f8d28885732ec6b04339824e1264583812f0996126427b84c7160e0ce43778cbb0ac213dc58482c30a7238bc1e186310c96180437e85ad035e2a84647842b1a312c261a68bf0960f28343778c23060e3e7a24cc10701e10af624c82bd160e360c0018bd6960f126415e8b091c2e2c1c63c83071b9d31e609380f5034e03c407b85e705e20bbc54a846f063e0afc16182c50786137c76485ad0b9e048413187078e0e191215ec12709ee283463c80e7025e3ea47bc8cb5196e31fc2e3831f057a14e41e18e4098f3283427b8c79060e31fc18f82bf058614d429c82c5078614ec31882a70b4a3d2c28385691b0931e66ae8dcd1e22374224ccfa5093231e27d5c2d51ced126624c832c9f4b0c9463cc12b025e049c7d28c79197634a458e86fc98fb067c0c24c79941a3ea463c830718fe0c7c15f82f1058a106c15383a518f93ea627b834d057e0b0c29a83f706f20b9a63ccc791e77106c79d4fa787860b0a7d2c12f1976049c7d28c9d163a2a4c1c482ef08120c7c34f4fa59dd61bbc5f84f159e4e3c541774fa380022e327d0c3af1e59009e09180269f3f30b461183a5054e3e761c28f9b858a0f0c1604f9985de140c28e4f97860e0abc29e8f6909b60b141f782bf05ae0c7c31e85189f2b0c7c28b82c3078616b27c9c5cd064213627c8c2c51ed110be1ec8e9d05820db41608f7705b610ba7c7c6130c1a09cc4694f8d83d2178219cc33905b20afa7c5c2cb1ced3e261648e769e23171c07880f501ee069c7884f818abe3e027c3c2091c853e160fb8e448ddf13dc091830d0ddd3e0e18382f108123e061cb839b05593dfe1ec82c09efb0c7c74e4f7b800a2e42217c427085e12fa7bccd5d025e32627bbc55f07313cde18f8f369eeb13dc7b3410b82163dce0de80f29ee3062c0ba4f6f864e0bba7b5c1170232049c0fb80f5034e16b431885170a263dac1794f6d81ee3da2764c2f1022e04642868409024e07dc30b80f51d92183a7b5c4090c1e185c2844f698a7a1372084c10901e132fe69583a9197d3d9e2a988f29ecb17142774f6388360e1a7b0c53d0a360bc408d85070c6210240fb86170c1d1846283851b0c2e18c4307c611098a) (q (ReplayFast.packedGroup 6 0x33cc45b4d818df61b524a8c0b712a135c6371868899e7144c6794d4794ee2ab2470cf9b09bd231e47086670cca19844634d378a22237268bcee9023133ce2f588d8953b2a7400189da99a72a7459681af157132ee58283a5162928fe1d283af147d32e655a820914d131d61ef82c2919f0b9c7bf48cd87be0b02455c8cd119e15ac4554c63961e18cc5884bf9963618cc58b4b9784163912572c3df0b81286e19783271435284e09a813114252b260058a84958f10240fb860e92570b944954aa38b8e2baa470c7550cce199433088db0a22238254fcafb14f32b6c1648ac49257199c330892b0eaa22fc28888c094ef082c0bc49d195ca00144e84a5d8a5e1952140c1e90bc5032606486d90dae19b433f804b050201c2526c459088127ae0b2854c8297052c0a6816101e527a613a80be93cf07c403940f9825608c4526813102aa0c9c07c8c63022e048c61e89eb13d210ba07cc1310a7a3d841868b390a3603e44f34a4d825608c453d8a791e4a308c0918a031abe29340aa8327085e3562526c12b1e4a308c0918f50940714f428549e781da167c26d46118abe10dc1cb432b8c62146216ccd71000a2e5a16bc5c709b508c609582d709960cac0838499024e08c4183811b05e207dc20486110a760aa416284f0846312640938155064e0b641188db485b3126409389e7060e31fc79b82d893cf1264093823105b3045c0918f99064e06c2118c10701e6069c24c81270996143c118811702463e6418f82bf05862fc416c83c3027216ac2a68f6491ab010434fc03b02c60142195c12b06561a7c63f831f064e2354501832c91ab280c6b5469f865635741e2c003175d0cae095832b18fe0c9c1e28117024632ec0d843c586560c1c0958c7f064e04c47a8812317f23092195c12b0656045c7cc8327078a17366ac859980062eaa1e2c12b0656045c7cc831f05860f0c37e83c51a1a102e0018b7c878b04ac08b8f990646046c0fb8121023e3d7479e82f10812102c308865f0a2216b42d281a704a6074c753838507d61ae453b81af153d0cae0958231024e04c46408abd063e0c9c6ac82c307861bf47778d0c85af04ac1e285cd05ae0c1c63f83270b323d84195459998fe0c9c1958fab0b322ef2195caa31be90b5e2e6812b078a37345648ac70a7a1a7c28e8f61063e0c9c19582d71f2636d234fcac715921a7c6da83271a2d1a7e09380f501e2069c07b8f951f2e0bba2e6c12b078a23542e6830718fe0c9c34f8f611be917366e68d5d0b9a14f40988e3091ab04ac1e282af0b9a1a7c08b812311a91a7e0988d811f562e422e6cdcd15922b1c6ae853d026214747b0832b05ae173426d80f9175d16667ca81271e810f1609589e7078a31d434f43c5878a279c0958a5d0b322934091811b191a334a34fc2ef05e20c9c20d869e985300145be4a4d824e03c407a80f7034e3e541778503060e0bcc28c841b0cb2349c5268f9694bb04ac7ae8cb9023e0484614811b1f3207dc1008209063e0c8c16183c3070a0e24223840905d618447b0865f0a22349c52e85ad073a06a435c4cb98256045c08c8f6b024e3d4410483c301e20c1c16080f71f22349a4f3c12b19720f144f3859902462a3c669cc2f1e8a2ffa4f3c3c50256279c65ccc7505de0c9c0d8812318f33d4408b4c75861a0c1c0d88c65800a2ce24f3c12b0b32048c6148f99063e0b0c15f83c3058a0e241758f610552310a2ccc2af0256045c7388f51061a0c1c62189e70b3130a609381130da12af679282ee878b04ac55e8f251ede0f1255ec1310006045c0918b311e8a2ce21e2cf2505de0f140918abd18510f167ae81171ce23d4418382eb14ee357c1c483c505ad2c26247834e952b0b141604a8d80c20fee1fd80728df3343c0028b7a8d9f00145c446cb8c4a1bec35846ab8a7a13642ce85188b3304ac7ae8599078a3daa118c32f026a05567cc811682571aac26782310256157c1bf85e71f0631146748123061a38a40aa4421820e03ca0aac123061a0bbc0aa82f086bf048c08c415588de045c286850b089605541af84210a861b8c36746ab8d961aaa368c85101e91b2e18382f1025610247c046ab961208c4095837f0bce33a46228123061a3cac014811702321b4454a82ef05e208bc22b809704aa07dc23786cb0d551b4637c81168d57084421086d10d551be6178840902263b241e18f768d9710242f38e710a1a185c225860f084218c436586d10df218942e385a7035e06a45468282961308c46328dd702460c3463f831f004e045c0218033024e00f465c42318256157c27b82310723132c263423189ee04ac1188c7502361bbc0fb855f1cda131c0718187161207dc6238c2f0722082421b8c1298eb13dc7368c630dde3cb460383af18cd318e65e8c428723171c2af86150c2618c430b85a50ae20f0c1cd8390957710dc7bb423182562aec377823109ee39b463a8b099f563cb45a183af166108c6377812709ee157c1188abd98463eac59a4abb89ee39b43778c6718863e8460349f79efa31fa118c0f101ba131a095c9f7025608c408b812318c127de0958231157a27dc26584f7022e046c377811d03ee2aec07b80ed0006069c0d78e8317452aee0728abb03162c1a55ec4f7025627dc584849902863d9c55e86ef1e5a2fbe60283af18c52c266ae8c7f063e2e4473b82c50596) (ReplayFast.packedGroup 6 0x198c2c7839b0b5603a425d84a9069e22845678307054d228626784bb096e045c093892a90b7034c42d45ab81d22b6c4508b010b560c7c476891b15fa199c330853700162a140048143143d246e07486650cc614f47b4801b09b203dc2cf85c700162bfc542859101e6241e0c5817503862ab2476c6670cc213142988afd0a7a136400d85c70c662bfc2a98b02914316ac18f8adb01d2199c33084b109520a5414688a1098a15642ae855b0a622c0c10f843b15fa3db43ba48a18cca19842de800b039a2a122d5c0e9099e199c25d84b7095216ac1a78afd0a7a0b744a2487b824e04c443d46dd8b3a0ae2354cafd160613f43198619098e2c042a88afe8b572b6c78285ab1606002c542814301ea069c0e18d468b5713dc7668ac881d3199c33084bb095201d407485ab09ee14cc2988127063e0d4476688611c9d16ae03a8085097612a41a785ab01d229e446381270cce1994331853d132e3d8428281168b5701d44e98ae681d31b7403ac2c500ea03a41f786a9160503e616083c307be16ac59640e9858a03a4333866109ee14cc16083c31c5e0c7c09380f910c21f8c57b40e981d2228416282bf063e31fc56740e9810a0b1429e8d5501d23a4426d812701ee03c4098885715312286162808515fa355429e8e9109b6049c09880f710f703c454240f98abe39e404282c510f603a40958afc81d314f46aa82c11d22136c1e1812701ee16ac07880e9150a31fc07c487b8abe39e44cc887b0a7a2c8243dc55f1332021416284db098e03dc27b8b211aaa3a4409381311cdd21b67598a2690c3198c330811b158e0bca3f1c6630cc2046c3eccac7071102163ec8f35010a01d41628a9d0812198c330860f0fc6215e2ac8eb88fc70a5414687e3116a087454c8e350b8e28fa3f1c4bb09520a7c14682bf0fc60d540a489508fc7199c330829f051a0d3427b81470a651f66042840900ea1f6409386630cc21f8c776860e8fb33cd416282bf058212ec254829f01ea215c1aa80510fb1215e03a86670cc214cc27b87e393b60b5456c47d980be00e236ec07515e60b344ed467182f22ad21c1caa315d102162688075058a133c1c1850707de0214179831f057e1af2042c4cf058a199c3318991153e2b14152897d05820f0c1c5808515ed0e0e1c185051e62187e183811705e621f43aa8ace87df2c0c1838ad887070bc425d84b1062e01d458184d1058a133c33386650cc6259c54f8ac505820f0c0428af70abe26641c5858f10ae2c02042c6650cc60e0c718839b1cd62bfa03ac6670cca198c25d84b10952179c48d801b0ce217a430c8075010a0c5c4b3843b07de0bc476d8afe87df199c25d84b1062e12a44b3843b00361994330839b071a21ec2dd89650b3a0ab456940858cce199425d84b1063625a203ac6710c32246c00d85eb0bce199c3328075126e0a54146821f1c6a3cfa03ac6711236006c2f485e7096212a414a828d010a01d4220822312ed021e3198b1e810b246c338801b010a11e4043801b10da2b12043c307062a27ca042c6710c3e1b741f783630c3a195c36a80851cea021a36ec9a3060e269230fca5114b1021e25885e709520b1448d801b0ce217a430e861f010e10ec30c84cf0cca198c36e8307153e2bfc2aa858f10f60b0236ec4b1095210ec00d86670cca198c3308ac515a20c342aa858f014221ec2dd87d90b3a3aea043c6670fb6028418a830d15890216338861d07de195c1b186b70d1e19bc26b85050c32246c00d85e90bce0b1433384b109521b74043843b12ee021475d883f0c6e02ca043c6711236006c2f486670fc60214043883f04ca02ca3f1c6710c32246c00d85e90bd6179c33386650cc625dc75d859d12520e3c43d858f124a0a9456846dd8dea1c4400d85e7096212a42cd85d304f60764323850f0dba10ec2ad8e888dbb199c43088a101a623b2338c91b0036179c33386650cc6195c25884a9132e0fbc79e843b13223ba42388985127201d4283850906c6112436e87e3010a19c442446dd818a08dc01186dc8ce3030c13286708ee7199c33184b10bce12a421d89910892261403a801b08e219944cb86571d7618dc2cf859d120e262c02e805f0ee621240638671816619c42504f3f95fe0c1c5684f3d858a3dfc79ac4cf0d79246e7988f3509a214f4280861909fe3cfc2f58f3d0bce0a54146891b1c6a087a48dc665097612c418b891a9e7f12ec258831711313cf668b8b1e9e6b3cc426886650cc612ec2588f350a060c5c4b74f378cce198417782f1063e3ba445785369e6b14f42868307159e345e68b887d8cce198408b887d05e53cc656282d513952a5e105811a947f2a5c45a8b2893a70b344e94a39947e2b2c1d48a389e4f03bc2de487b896212a41c5843a90f3070c07948578b8e2bfa3bac8570eea3ba443d48578cce199433188791dd217a449c893b09a6215a43cc66312ee264c26988790bd621524c9c6650cc6264c2f589309e2f0a7c14680f302913c561a3800914453c4658982c915cd3bee3338661053e0a340a48147068e14c2525c295051a292c77d821c9e1f171c2d24ef38abe3bca775c4b1052a10d4053808c9d93199c33083410a6128ae515800915d139c618182a89cdf03c454c4e41896e12c41c583b69157199433188aa9c630e941c14e178ad20aaa6c1c96d153933ce33189770a26)))) (q (q (ReplayFast.packedGroup 6 0x199c3328663096212a429e80df060e2b4406d81dd132e171c75d899902ae2b2c56c843b083226420eec307099a2b4404084c30982198c33085050c320fbc30584090c3d055e33086630982130c30584090cca16ec4cc83c307122b2a06fc53d003612ec04084b1062e132c26684c30cce19943308657096e03844b4886703ba135c49f82dd01be26a4227896107d611440ab8b270ba616ec37a8e1f12be11e4191866e82af0774319863f140608e40ab86ca889f2b441cd82a681bf199c3328969096e12c42e3811f0ad20edc4cc82a715a5020e04084c3098219943318661097612c457e80831626037c59085bb099a0c5c5678b1f060e038430c8b250c16183472081f7023e140408c411f8cce19944b4856912c1038633386650cc625ac43584d312dd037e0418b1301022bf433386650cc612ec2588acf062e0c1c2668b1f0b8e25bc43489690a02135444a82a701be15bc4744083959e199c33284f5058a020473b8afc81030384260811f1d920204041844f099a2b3c53e8b1e889f047c25d84b707860b0426582e6823f020426086670cc2047c5738533024e045c09189ee823f020c04084c30982199c3328661089e14cc08f85bb1c7e292c1e18ab31e022c9208fc0810982199c330844f0a66216c08f8083096e12a41f08eb109ba227427f86ab09922b3c72e8b1e8d57199444f8667113a2c4c48084d11121137633384bb096e140426582dd159e3c444a7444f823e020c42d84c30982199c25d84b709623bec0908f0d089e0f2428084cd09960b741db8e5310ee3b4c4a5444f823e3c342808667095212dc42d84c309823bec09083e10a0a259400d86630cc2113c298834705ea182c4c180090bd228ca227c0811c55047e42d8663097612dc258811f099a132c56682dd076e32ec35e894c8243199433089c4823f13043338661099e047c09085310a660c7c2608efb099e020c42d84bb096e12c426683b705ba3cd442c84c30cca198c330895b129a1b742698e531e4e218a090c0830102216c33184bb096e12c42668acf076e0b7458f8f11074a253208fc4cf0cce198c25d84b705ba1af44ab408390b613040408b0b1d922b8c33086671e2a14c2040c08110b61aac14f829b052a0a340414081899a020435588ef10fe14f4283801b0c7618e442d86630cca199c4cb84b709620edc4be811f0242113c51c8ad0889f113c1f58657074a0c3c15289a90d72077426e48ef810221fc29e801b0c66186447784cd164d23be29e801b0bd223ba43fc4cb10fd242e42c86670cc634dc464487f8102130c332866110b218cc58b85bb07863c044278ab08d57216442d80810d56132c582853d0a1218642668b0c8d571aac43f808111de17a428648ef898619843328e610b7521fe26186610cca1aac2dd83c309820c0c4ae82fe8d57020442c8633099a2c9c30c84cb0d232c5c29e8508878f18cc42c413383160e6c2c9408190b6130c26086630cc2020430583c702662cb21e3c4c30cc219942dd83c30102216c3308663098613043058b11099a2b6453e8b2881031aac04041339622199c33284b7096213342658ad9076e2ca458d83a5014714f42e3897a8103242c48a840910b6130c26086630cc212c4254843f0c1a02040fb885b053e0a6c14a828d0232020e09186c28103243c26681f70a1e132c0408a6110fe29a476f82d709b203dc16286630cca199c4cb83891cae0f0c477817b0b4102061c4811b070e04640418081078e04d409984530242048c05a86911cea028c1d383a915a1243e2668e51164d242e42d84c30982198c33084b109520a5414686ab1caa10fa355c9150812216c4878b11165a0e241c383c312160b0416182c5063e2b6435583a51636132459449158812216c26186650cc216ec1e1891507122c4248ac4c30982292c427c6650cc2213a487c4c30982198c330898e921310d417f48e78bd220aa42dc4c110b612ec258831d05f9216e47383d90982216c487838b12120bfa487c4c11de6130c1cb843505ea132c70f86bd0d2a0a54146821f0cce198c489891509fe243a473c4cd11cd23ae17382c091cf130c42ece4b0729216e07184c11de6130c14a828d030e0614111805f1dd5036e28784bb096212a4174834f01b60c9c18b885a81b7143c17485ab097612a41a7853d099e199c332866312ea25cc2b588eb1202036c42e487d8c461ae242dcf090cce198c77b8ae712d6257c30c87551ec23a922d5c5ab10fa03a426786670cca12ec25b84b1062e0b7447383c310b62b44183893f1132250429e859d163e2c9c6c58e8e90b712ec2588317096e133c16e885b1236198c330861f081204640fb8ee90c1e0fba473c0e9097612c418b84b7099e0b7443e85ab1252216c1838abf11ce246e33386631249239e30f82eb0571216e33386650cc624fc4a18941123615ac269888f10b6239a494c4b70976133c16e829f052a2b44183891b024a223a43ec0e9099e199c33184bb096e12c443e831705ba246c492c5030a0a255a48dc6670cc624fc280894292070f241c248ed96163ac41c248a18a0625da43ec0e90cce198425d84b7096212a414a828d10fa13142a885530aaa155c1f0843b043e045c0938533069e22847588903164921f633185ab0cce19844768d17022e046443e812703ee102429b860f063e0fbc17748ed8cca) (q (ReplayFast.packedGroup 6 0x221408e8114878f04cc06d81211dd2102428786650cc20f1c4e28350878f036c03a86670cc60a7c14684dd1272053433480b70cf90d4642c853d12da2fe2099c0db10b218cc0908ee90cce198c14a828d024e04c42898939043e342c4278a9882430484427813286471bc448541338242020426380db10b218cc28780750cce198c14f828d1c6a2c9c30c813313220be4378890b029225b418786908267143c03a8663053e0a3429e85130a222fe44b6814911920be446c412181b6048442c8633052a0a3410f86650cc224b41058695156e16ec2de83c3026614f42898ab10102199c33284ef01ee036c10581a701da25b453a413381b601d44bb8435155e38c4552412181b6020433286630cc204842dd81330b22062c1e38ab705bb082c0bb423985ee131a090c0810cca198c09081330b22062c06d823904160f1c55b423981b6254c0bb8ab68267036c5938ea912a5048633286610b7a069c0908ea90ce1048633286610b7a0a54146821f0a1e020433184b109520a7c2c7839b0242052471b805f026608e421f8695116d08e62588295014e022a099ce370a1e3b1471040e980ea13e476440db8d52036c6c18b1a81b7036c26280e9026638d459485c7109e2cb2099c0e900ea036c27c8b250a7a006c26280810cca198c55c8133165a171c2cf8b291ee21642074c07501b613e4592853d01d104ce06d84c51d71036e11c8ab901b6266458884f5165204cc0ca8a4482672ae40ba81a7064503e61a1830081b708e455c80751d922c9429e801b165a036c07c859d0b3e0b740998b1085bb020475641338cca198c1c2813302e903e611c80751d922c9429e829f051a136416282bf01f20d0c0d38cd3029a03d206dcb2d052a0a3411c821f00ea3b24592853d0102199c3328b290b8e24dc26386950aca3bd418f80da847301d47648b250a7a020426385570aba2ca459685c701d3136416282bf1aaa036e1a18e91026a28ca042c301058610247304075897612c418b80e901b60fbc07480db00ea021411c407581d201d406d80e9058a08e61548ad8810b03a406d80810cce1994162808509da2c6a074c351047203a42af844f01b216ac16e444f897612dc11c835101d20204333866509de233a16ec3d910b908e625d84b1063503a61a880810cce199425d84b705ba03a406a84ef05ce1fac15f40e985ba113c09186ab10b203a4333823904622c846c58e328d57215c1a8444f85ba21640748667089e08e41188a010d562822227c28d053e0a6c14a86c30cce198c25b84b11d2a277c1dc83a7089d0b7616e80e890b70ea41c3483188fa099474d47ef84ca19123f5c31f05de03a203ac0db06a20204333866509da250403a8b1a8fa31f444188077122d1dce21b808c8dbb1dec3f7807b0fd51af6050893d0cda1a2231fc53d1615187e4eb8003153116ae04089708a0b065452144f58102199433188a681b7036c07486670cc612ec258829f052a0c5c16e8125113217a444b896b05de144479b8e2a81b703a42f38351096212a427a80db087513d607482f101d2135c30f81f71141135e08c85050be90d463338351024e198427a80e7010216ac35e8e230a6e0c7c074863f05dd0d4604085ab06a21af458d84f501ce03a425d84a9053e0a3426b834f02923b2c43744d781d202042d586bd06a22c6c31f8f3686a303a4333866106a238cc27b8533024e0c7c430435186a213d445a80e7097612a414f828d069e0524777435189ea03a425d84a906a238cc36e80e7053e0a340a386670cc60fac26b88c88dbb03a450d8875144d1af604086670cca12ec25b82df09d91aa6579800513b518fe0748307159913d627a80810b56274227ac96d137a2a0a26bc2ef09fe23121f5ca1310d90c3e0918a0881d32b1426b8afd0c7e2bec29e808101d2199c3328663097612dc1878aff05ce255470b8956861f135c57e863f15f614f400d808101d2199433182ab05520e6c187858f07d6154c35443eb8cc619943338997097612c418b896b01020e6c1f5858f0aaa15442a987731605135e27a84d712da2bea26bc6670cc2135c29984f71606020407484c509ea03d40d380f101ee137c35e8b011dba351a35ec081034e13d433286630b8e2bfc48385908d5702042ac8e788c7f25b427aca850006272a26ec6670cc6006c46e85e911ad0c8e332866115c9020e49980770fbd020604083230106198426086670a66135e093888689ab22bc299444f92c614044b0432385ba198426086671e9a020a16ec29f05360a54146830d060e3a52153c1c300c108e644981dd8a220bba0abc6650cc625bc280889481070374041411f8cd61b5a070c3210555037e1d282aa81b73df417940838102132c266808301b62bec29e80df15f62bfc56286670cca198c25d84b70962265c43885c705ba2c044cc8af7076e0e944be40df81022b1425d84b1062e133457f84cb15f614f406f84c30982198c33085050c322c0c30681f710f6045206fc6670cca03844b488670ad2135c15340db8976020425883170996133404184c30982199c33286630cc2036c58a8acd060e22640ab80df162e18cc58d860b03ba25ac4b4811f0b3a39044b241dd8cc2198c26184c10c16102428882ec82af02042658ecb05dd037e26186610cca16ec1e184cb159a13344cc8b0519760e1206dc4cd0102) (ReplayFast.packedGroup 6 0x38c20abc075022a017427d8ef10262002c180834315cd04a608a807500ba13ec0438a4b130d048606d807500ba13ec0438a4b0242187a06dc0e9010e01d402e84fb1de6292c3318661096e12a44b68ab1010a0f8443b87d901b5021608a80e900ea017427d829f051a03d40a683430109048603a805d09f6021c52580e90cc63bec17183c302422ac45458687070a2c1c2b788b2824303a404086670cca13bc07b8a7d010e2a942d48a7a822b01747198075068e021c0908115142d0486043807500ba13ec764811500122aa208ac07500ba198c33084fb0cce14cc093808701d2292c08d81f70c1e10e476482090fc629b41e48a5481d3017403a84fb1de6021c33386630cc22abc0748533024e046c0fb82090c1e10e452d40e980ea017427d8ef301d22b8c25484b7010e292c1f080b30aa62c345878115160a171c333866505360a34585863f09b613644c480f7058a0ac42d08e911422073a074c07500ba13ec77980b30aa62c340438a4b161e045458285c701d22c2c31f84d9058a0afc6aa83431d2204d4511411580ea017427d8ef312da273c54440db8cca198c0bb83850ada3be2059c08700ea017427d86630cc20a54146860b0c1a10e410e408780ea017427d80811cf9017603a8121098a199c330805d0a663bec4b6808701b6082c03a8121098a017471783471d9202cc7838aa881670484262807500ba3b242ab8e2f068e28ac09084c500ea0174764855d0aae036c0438ee903ee199c3308533024e38bc33286630c32216405981150706265c4c981170a060bd408e8156822b0484262807500ba3b242b180db0c3212a425b855d07c2155c71783470cca198c00489af145e288c1e4898c8167048403a805d098a38bc1a38ec9132a2892043c121098a199c33084d500bb21641e3812100ba15742a880db010e186455a85e90bd619943308389078623ea043c087078602cc06d8ee907120f1a043c075024201742ae80b3010e131408a8eab0a7a141c284830305fa0c7c0898e90822b0174332807502421574059869501b63ba40438295051a087c0408667053e13bc4b68149064633cc17a80ed1426035444240ed816e0a82059c0db010e18ec31c8295051a048402e855d043e199c331829f1272144c28888b9124205240a680e7005600dc41481cd0cc6199449d859b11f2074c0da80b50d261a92043c295051a048402e855d043e15441e380db0cca198c58f8ab30c32082c49d86650cc205e40d385c102ee0f0c2b6838480bb0f1c06d8121098a01d40768b21016601742ab80870c32396c20482f705fd01760768b210166167c02e80db02f20fba059c05d01da04843328663052a0a340598b1f0aae087c08a893a816703b41e380db0c3215c41d28ace80bb036c0768b210c6a18dc1e3812103ee3ba42f581fd041e082c5598557010e396c02e8181031615ca02ecb21078e0dfc09080750cca198c14f828d02fa23d402e898d10e6070c161814906860fac46f405d934e19943318657053e0a3402f805d0386212c3bb8149152202cc0eb88df02523d3a08ac0ed078e048406d85e90c320d642ab8b1e81db036c090863301da2c9c2ab83ef0416045409381310da22a6208ac0db0c660c3c06d8633024203b4593855707de082c08a40ed81b618cc33386630c3205fc0fb80ed06a2113c18788a4889f02043338665023a3ad4348435182420f1c1bf85670aca036c30c84b709623a3426e40ed81b605fc0fb8121078e0dfc2b385650c66020433386650a2612ec27780f706a206040d380ed12da2a621a8c56701b618640c58e530aed05fe09083c706fe159c2b280db0c32199c331829f051a113c0bf89390a260d440a488b8889f0f1c06d8619089e1994331829f051a13742898351029222b4455856d11bd137633386650cc6265c478856d12f9113e2b3837f096e12c41db43c78242036c42c83c70aaa156c2278087810e2c9a227c85902420f1c2ad80db0ac60fbc1058295051a087c33386650cc6186449d8939089e12ec59085c7162512ee29e8bf887df0fbc559444f852a0a3409083c70ac6087c2ad88590cce198c14f829b127225b40a481cf117223e42898efe878f216406d81210cce198c14f8295051a2c2c1e385510aba2c3410f8aaf0c32082c49c85130c7e22e4582896d02910fbe3198ab6878f318c58543bb8106210a1accb2106b22aca1b2c0790f9104ce45c88bb0bd222da090c13302420204263807509f238b217bc3031c561432099c121010204cc26380db053e0a5417b812503ee01d404084c709f21d3c06d8ee91c56216403a8081098e13e406d8663096e12c44518435161638d458f83bb14860ea444d42f780ea13e430c8e35163d04ce04084c7024201d427c80db0266186458f8ab30cca0204331859103160b7406d4133824201d427c80db1566082c14a828d043e04cc2fa866301b6082c44686651276199c49c885900ea13e44d380810cae102423882f7123a11241b283c70eea1504069859111ca045458f818f0326098c2e886b8878f198c333893910b201d427c89a70102199458984ef12da034c7348a910b22239445c8129163e063c0c982631ce50bde181850c826701d409984f91c5504ce04084c68243020426380db024204cc2f488588267036c0908ee90a1e01d414f828d02660f1c0a4832305ee))) (q (ReplayFast.packedGroup 6 0x24cc3e1877108fa115c05a83e302b205740ad8153114624bc42a813315263a4c27384e90a5224c4488891f07e600641b380310db203243368097008d0f8e06687c309660a4c2f3862d1266115c11d80cb104611f413280cf0ee203443a88659018212f414e83e31e3a1c4c37b86470b361d3c4978e93099e1d5449884e512220d9c1f886b88eab12cc14985e70c5a24cc067877107e618642eb474f81823c7437480cf0ee203443a884b905320da431a86b9099e0fcc2f1893087c7032c411847d04ca033c3b880d10ea2196425c82990182076c0e881df03ae215447b893111c61d0c49783690e9e178c0f7859b0b6a248c323892707c61b923a7c4cf09d6150c48886e707e219ba3a1c4bd053a139c74940b589660a4c2f3862d019603343ab83bb0e761f0c499823b104611f413280d10ea2196425e829d0a1e1534497851302ba0da409980cf0ee203443a880cb1046030414e828b0292053401580b511ee03bc42a801703b61ad6025866d0d6902d60e88f4f01690eee06580cd0bde17ac1dd473b819603342f4836586ca20a2390ca57061a278238bc3c91e411bc62cf80808db73b0c16146d18426061a365c6bb11d5147609a851c8d8719447ba865483df07bc2c385e48d770b041b682c28d570bfc1b58300804b009402c46a9874e0aaa249c4930ca11a960cf85570b2d1a56262839885c70dac2af80b30abe3ddc17183968d270e9c1c3469189f20c02343c10709e119f606580cf039a0182338c0d101960d0c01d46698196033c45446678bb21642332c6190a19198e33f86b28caf08ec312417b82f60182325c5570309004e32b80d10196033c03086630c9626b4000801313ba1cec07780388cc7195c00689ac8caf034406580cf0e2e1d8432586630cae1dbc3b680ef0ed6003c4d646638196033c330465781a2032c32b464b8c96278a330c1a700c1181630286528caf049c017803913b9192e00189ac8c7f07ac0f180f28c7704fc10e4639816e3bf431bc08b08be029a31ac15d06d2150a30fc1df07e601bc76b804a8c1b00bc13080b48ba307940b080ef022116ee0ef85d28b57001c7d145a98ac616ac0c4826b017e0f542d445ab8ac609c402f80bf0b53121c1cc45a1883a0e1a2cfc3fd07ea0b021e7c5c30b7a0f3c2f2459d84e6122c2dc86548b1f0d0c17e457b858614d429b84f70449153e2a7864b1d2515de15f82c307ee0b9a2b7c4f9068e0bf22b6c1c901e9013e7ad804e8acb0dd44f5454986de1522197c62b0c5e128c22e86550c290ca6194832f06623672194cdab0652368a29cc279092602fa299c45d0c59148e1b880508a0f03640784505820e07a407944f5899a1f2a276c277078d137630786150aa618ba26ac2730ca1120615f82c3010f120404344bf86120aa225dcd810c4912de20c8386896311a405344a988ca029a24fc2d5055112460a180f4889f36841658d92885f0f7c03243ef891e194a1f5c2cb05510f1e2478a5c874707c4030439f85920aaa043c3f7010d053e248814f06aa0db402f82c08707107c2fb4359875e0aaa1a8c10709e50a9e06580cf054d0c8e10f808a861f158c1ca42f7800a002c5c742f586f21522171c3f505af122404042b18a6614e47a380f0854710cc17f42a189f60bfa14fc5b51f190a6e1fc85e2852b126c24e849f0bd60964365428d87b6156c1ca422783e61aea0ecc1d90ad6174a112c48b04e616e43284025801a00920fec40703ea01ca0e9c1d3003e008c3a141d38f42008439041b582de01420bfc3f7080a01920bec5230a99055e749854d025318b4090c4f7022b3d9c31740ed880e1792074c4cb01c9036e2bd8249098e13dc31640b388b611841cb401b803610ba043c01b1dc5021600d8e988103006c25f407580360a8a02ec225050a089a00dc05d0166154c04280810cce199406d801b121a2c5200dc05d0166154c08a8085163e01d427d8a0306060bfc074808700ea017427d8a4b0166154c08a8085163e14f400d8ab5164e102421c838919723b5206dc05d0166154c04281231409021603a805d09f6021c52586630cc20a6c1468085034e073c4b680ed01b62adc0bc81f70412183c21c8a6c81db01d402e80870cc61984558817903ee08244e4860e81b7021c04281a7022a036c29e8ab30a0a05d206dc0e9010a069c043807500ba13ec525894707920f0c2e3829b051a073c08a829f05ae136407b82c501e20b040a68aa901da05e41048a54810b0454333866501b604a40ab85c7010a14f416b88db01ee3c5a042c12902ae171c09080e9010e01d402e84fb1de6292c08a85e7096e12a44d3808507c223b4439839f07461b6c78783890a7e11c46ff4121822a01d402e84fb010e292c33386651df6236c09088b082af021c03a805d09f6292c08a8b211d220c7c0ab8a991de20c020abc31f01d2021c03a805d09f6292c08a8b21010a2bac18080f3081203dc1c482b11ed104a6093815701ea04a20abc12701ea171c093811500ea017427d83eb02ae0d0c46383011de22a420abc0e9010e01d402e84fb1de6292c08a84b709520f8476883c90db6251c090c53d1dfd036e043807500ba13ec7798a4b022a0204333866501b604841f58e2309da0b140ab8a910eaa05f45418865057105f608a80e900ea017427d83eb0252055c548875506863b3c18088ff0812) (q (ReplayFast.packedGroup 6 0x159c59586250e021c0c371866f0c7a18d2101c4b909560a6414585b30bc61b0c7c6415984060562293c4ab05320a2c32881cf0ac2184a23cc4bd053a149c2a64159816a01dc0cb80d101961cc402380c1019a0a4c25e84b3053a05640a9815d0ff220fc0be854d08ee143c2948527105a20d43ab84dd06ce11e4316864502661b920acc0b500ee065c06880cb0e6208b408f80470972030478e86b305061c1433f8679081e20b40ac88090c42210411385670b0204cc323c6251085188605a807701960564404811f01a21cc40608197045a1acc33f82830cf2103c4168477107e3c74382829309661884317858d0c8220ea0acc0c1016a01dc0cb822d0d6619fc08f805302b201c2320c055001a01c2310c0b5045a01dc02380cb019a04cc42186250ad6140440480d30db911de25e829d09d23a4a207c01906ce0f8e03883c7812e01320cbc0cb0cbe197441f87431081056605a80cb00ee047c068800d0e6102d608f80d101960304066829309661e3c3938257016a1f7c317856702b216042bf87b50faa08a40eb805707da267c115879d0e861f6c0ae81968457005c0ad866300e105662598293019a02d43ef862d0c5e154c065878f04ae047c25e829d0fba077c1f981591d261f6c11585f9078e08a43da858b098d0f1e06680d10e4e05741f981df0cba159c0608f1d0d5e0a0c37b868f0cf2175c2dd84d10f9e0f1c06680cb0f1e12e425e847b08ee1f4c70e87d6878f0a2c2cd80cd01a21c9c065878f0c1a1ebc08b83c702461f4c018893c845703340688727053a12f405a87df023e1f740ef83f302b23a4c3ed815d0cba12cc149862f0ace032c3c78257008e03043ab847d03f63c7438986f70c8a14f42eb4159819a1f7432e84b3052618b4317856701961e3c12b80d10e4e030425e829d099e3dd426485d70a9a1bdc3ed815d1e3a08ac11487a31d6a1ed209bc4ab051617e449a86c2816b032c066878f04ae0344393811f097a185c11780b50fba077c1f9840f0c1e1884267813702b2054c0ae87a30f5e1f6c2938a92826f185c30783f303be196c06680d10e4e032c3c784ab01820a2c78e86af0dee1b14374869d0baa166c32a850f07c639cc3ed85250a4e1f4c3d7847b00620cd400581368c43033414e84bd1d261f6c06584ff0fa2186e25e84b30639103e32d80cd01a21c9c065878f008e12ac06084bd053a0a2c20786510eae11f430d84cf1d261f6c0ae853d0e0d186e06580cd0f1e11f432d80d10e4e030430d87db02ba0da478e86b90dee18842eb461b819603343c7847d0cb6034439380c1097a0a742a6850f0c8a1c3438887130cd63c742eb81530c421ebc337852906c21f4a207c65b019a034439380470196030425e859b081e133c2ea86eb0dee1a8478e815902a605743d187af0fb62a4c293850f0c821d5a207c59b008e196c06680d10e4e030425e829d1d262c643ed815d09a6140478e879d0f461bdc0ec80d30f6909fe2ae81890b723afa05ac22f0cb6185c06580cd0f1e095c0688727023e011c25c8299018212f414e80b50c1e1d5c13f8e930bc6179458c87db0b36159c29e815d0c821c2c38986fb1e3a18940eb84510f6a161c3ea427f808e0334068872713b2006400b87cf09d61e720d9c01713b102d630b84b909560a6414580b50caa19442f084f70aa6184a05ac0cb019e06ca023c4ab01960a2c06785e7008e194405a81b38b6616c403340b5808e12cc14985e70c5a032c06680b5036601f403d85ed0f2906ce2f384ab051619442cd865301a2033430e81b3081e09fc03c871f06d20d843e285250f79103e0ff83f303be12cc14985e70c5a0d9432d8417081e034406080cd097a0a74064866f099e1bd474985d30c361ae41dd80790e3e05743e243bb81a2032c396815d104906ce25982930bce18b41b281ff09560a2c32986510b360eec0d9461d8196033441380790f8d0d9606580cd06c90eee06880cd04fe01e4130871f0f520da429387c484ff0344065872d06d20d844128525103907fe06580cd019e1d6c03c875e836709ec13f8417081e03041f9866f0dea06ca05ac5e709560a2c02386510b3612cc149862d01a2032c06084bd053a033c05a8e930c8e07fc411875112661dc4498892f0cb608ec0ef83f302ba0eec33d86851e3a02ac103c93d012e01b20ffc0d1019603040ff8207023e01dc42088430e62187441f464781a2030406680cf0f861f7c3ee87270eba1f6c0ff82070c3b196c0ef83f302ba3c741ddc6f7036718642e940b58bce12ac14580470ca2166c32984b3052618b406580cd099e02d410681ff040e0eec0d987dd00ee21020d9c11f0b36034406080cd0cba077c1f985d50dd61bcc37b86a30dc63c7430e80c90c8e01dc23d84770e4e1f4c3eb81b302a614bc2dc87a68c8f143c06880cb0e6218d40a9883f0a4e1fe230ec50f01a2032c1f180770e6218d41b0883f0a4a20d21f1c50f01a20334393863506c21f6c29287d2877712cc14985e70c5a032c06681330c3a1f7a099c07708ae210a08fc0cb019a033c3b180770eb9032632e81df07e6047c2ea40b58a1e034406580c1019a033c411875112661f0c3b889310cb6115c0ef83f30baa1bcc37a86e30c6a24bc292891f08f60d84337404789660a4c2f3862d01a2032c06080cd097a0a7406787570cb20eec39d88230ea2) (ReplayFast.packedGroup 6 0x207c40181d70c81019e03681ff01a2032c06080cd052612cc03c84730e3e019c3ab865900ee1f141b480710c5a18bc26e856709f6026c30e857f0b021efc3d9844707da015c36a8a3d0d8e106c1d8409b89660a4c038862d00ce137427d80cd00da01e425e809d019a01b403c80770f8a11cc06580670eae1964068871f06d207fc1f98047018219bc38888530135027622483170f7501c604e80d1019a01b403c871f00ee1f141b4815d0196019c3ab865900e211cc0ff804701820d94307844b164614f458c80ad0c3a077c1f986b90cde188c37a85d6815b0344066871f13b2006400b87b909d61e6204ec0d1019a01b403c871f00ee1f141b4815d0196019c3ab865900e211cc0ff804709720a6406082930966143c322870f0e221b8c2a184cf015618b41b2844b0cde0fcc30e809d0bc902ae14984b309ee137204ec5670e161bec38880c1019a112c312866f046a0fb43d985870f7d01de06580cd00ce1d5c32c807101a201b403c871f08e607fc02384bd053a1534749850f099e026432283650c1e1c343888713089619ac03b861d0e8606cc3cc407781a2033438f80c103be0fcc2eb866f0c460d8478e87bd02a614a43d4406780e20344066806d00f21c7c239804709720a6406580c1097a0a7403387c50a9a3a4c23c85250a4202643d487bd007e02741b28153005e0d84518865b0c923dd451685e1145218742e485cb10f9019e03680cb019e01dc05580670c3902ae06880cd00f21c7c3d483690cbe11cc0ff80c107e602ac35b868f0c1902ae06682930966112c3e480af0c5901de038806d00f212ac066828b00ee1954329859b01561874056844b0f9202be2fc809c815b01b40ff83f303be034406680790e3e0da40ae865f00e211cc06082930966032435c866f09a61bd43cc85d30ace18bc1b2879f046a034c3d940ab8196033c033c20302b2019a03bc0d1019a01e438f83690cbe11cc0ff80c10a1e14b429787bd0062027403b861d02b21f041f386fe80ef0fcc03b409d819a0a4c259844b088e1f243df80838af218ba03bc0d1019a1c7c1b4815d0cbe12e406084bd0cde1adc37386bf0a860cd426784d1055e0b943dc407181a2033403680790e3e07fc065827d04ca02ac130825d0eae1ea43db847904061f1430e8369001a187a036c0cb019a01c4411806d125e01dc13282610eae11e445b4077819a01c43e180cb104612f414e806d125e15347498099010608ec22b850f019e1dc403b893107e6077c05a80d10ea2011c060809d0eae11f432287110e2619bc78e836102a6247c29488b6813b12f414e854d01a21d440658823018211e429288b7123e054c23d83610d71026e23e87ee81330a4c259812880db033c038877100ee24c41f981df016a03343e180d10ea2032c41180c1052612cc0ae8369015e020c316862f013601b4119823701320274471888b1db2005c06988548137033c3b880d10ea2032c41180cd04ca02ac130825d0eae187c45b88f7026e005c2e8885480db02b41b4815d0d720a0c04d868300d902b60ae80ac815f05741f981df04760404056c0af015a0a0c33c8683040d040611d845706d205741f981df0d721284055867b127a025c33b4077816a01c40678771019a1f0c06887510196208c02384b90532030414984b3032e01dc0ed81d103ae215447b88e30e86080c497875706d211f4080862f0bc2089c041859b1222115c1f888308203033c3b880cd0f86032c41180c10ace161c2c089230106114c1f684ba816b01c40658823008e033414984bd09660a7432f86590cb626ac4978757010617e408a8e9280ef01c4115819700ee033c3b880cd0f8603443a880cb1046011c25c829901820a0c35886b30d061bec34b813310aa005c36f8923016a17942678100826701c4115819700ee011c099422b8196208c066826504ba1d5c10188f6832f033403887c30196208c14984b3046608ec4718621010504ce0678771019a1f0c06887510196208c25c80c105061ac434186fb023e244411380b512460fb402a806c823f1a0c33c83f1081d02d62b3857f0106115c312407781a21d440ad815d10aa1d0c4974071808e034406580c1019a047c05a8077045a1cc40388495093a126c1f683e707e20fcc41d883d105a210409981590eae065c1158f1d02b605743f48477107d08ae25c80cb03b6075c3f488090b0e089a0cbc4b90532032c38987050c86166c2f085670afe191a0acc4b909560a6414585b10bc61b0c2f041338196033412982591026080c3ab4071819602d403b80d10e6208b408f80470182033409987e9002e056c0ed81590eae065c41f865f06d208ac1298813040621042698071009a19d434b899a80e3076c0ad8017012e01c43408699133508ae0ed815b002e0a0c1158679078d065e06880cb0e62030425e829d0a9a149423c8835007e1fe41b08ee504aa267435a4159823e076c06880cb00ee1cc40ad8017045a030425e829d0cb209641158f1d0506025c3898679009a125c1b48645107e143c2a64133819602d403b80d10e62047c02380c1019a0a4c259819702b209ec0e881df03ae204c42088090e8620fc1b482030eae16cc2cd85b5107a11d432187110cde04cc310c5810c5d16ce06580cd00ee080c3ab80d10e620da411684b90532030477085e31f1a04cc421860f099e))))) (q (q (q (ReplayFast.packedGroup 6 0x7643bc80d30efd00362678071019a0344065871906d2197c067875909720a642f1879303be01bc06680d101961c64067800d0eb101be06680cb019e1d6406084bd096601bc33f86d708920c743c340799432002c507406780320334036804900fa0344065807b0e32005c3c8836902ba197c0678759008e12e414c8293097a12cc033862f0f2a112c11780790eae183c12c8b2309fe144429e87870f122c6404183e707e20fcc3c687850f26178427085af04720c5a041c0cb019e03343ac84b901821adc35c86a103a2077c32187810f26166c7c64079819a01b4024807d019601ec25982930c5e1e5400b8791095612f414586550ca6156430984fb09fe0c6c3c34071819a032c067875907ce0fcc3c681590f25019e00c80cd00da012403e80d1019601ec38c80170f220da40ae865f019e1d6402380c10ace019c3ca844b045e1894381866f07da0f9c1f9878b0f1a1e4c2c381590efe1d5c0eb829480cf0064066806d009201f406880cb00f61c6400b879106d2057432f80cf0eb2030414984b30c5a154c03385810b1a162c3c9878b098e077c1f984470bf219bc3ab825903f60a0a033c4b3052618b400c80cd00da012403e80d1019601ec38c80170f22057432f80cf0eb2011c06084bd053a0a2c3bf822903ae019c3ab84dd04b213ec1418f1d0cf21c4c32285130efa0534015893d063604943c380210db9019e06680cb0efe12cc149862d0aa6034438c8369019e1d6425580c1051619542fc859b098e15e42be878b0f26111c02b80c90a7a290200cc06d009201f406680cb00f6033c3ac84ab052612cc145846d08e21054209846f0f1a1d5c3c480190caa194c2dc85b7015e1e0427d84c70c2618bc2c4858b0f161dfc0c1805702e628da00cc0cd00da012403d807d01960a4c2598019045e08a43ca877f0c5e01362c580da80330124036807d00f6032c06684710eae11bc3c4852f0efa0954295850f019e1d64236878d02b21e4c0ef80d10e32005c3c8836902ba011c0608e7309a21e1415d8083044a2bbc07a800b1535005e036804900f601f406580cd097a0a742a6801708e211bc3ab85250f11005e036804900fa01ec033804d0196033425e829d0a9a3a4c04c8795045e112c32d80d10e32033c3ac804709720a64060866f0e061a6c3128567002e1e1400c80710f2617844ec86490c1d01c62b380cb019a12e4259856907821e2a00bc0cb019a12f414e8e93099e034438c80cf0eb201e423b87930ef2005c0ad899a80cf032c06780cd0eb20fc41f9878500f21e4a026c049019601b403e807b019a12f414e854d1d2602643ca822f0cb6143c0688719019e1d6402380c1092e0d841b387890f0a01c429480790eae1df43c9825902a6077c383404980da011c06880cb0182033414984bd09660a740ff80670f061cb4056804d0c3a077c024849706d20d84412881d0a9a01c429481570a1e1d5c3fb836504c6054c11d8706809301b40ff804d0c3a0fcc0ef80ad019603340338783089a03443968047018212f414e80490eae11c433784a10e2219ec342809b0a9a143c322827d081e02d440c801708ee1f9a04dc06d03fe013430e83f30182032c06680670f06113405680490eae11c406b4049815a01b40ff804d0c3a0fcc06580cd00ce1e0c22680c10136128433d80d10e5a03fc40e810108f21fdc0a98033013a0122080c0cb00ce02b403681ff009a18741f980cd0f061134060809b01af12840ef80d101ae1cb207fc0ad00da07fc026861d07e6032c06680670f061134060809b0942077c068872d00e2035e1dd800d016b1a1433d83e2813701b4026861d019603340338783089a07fc02384ab052612cc145846d082a104c2378821103a01c4412809b016a14ac07f80830c5a194458c83650a0216dc26986dd098e035c3f340838c92020a07fc0cb05760d0440c84d115f1020e25c84ab052612cc1f0855f0c26020c1cb40b587e6032c066878309560a4c259828b0caa194c2cd85b7015e13ec30984c70c5e162c2b38589100616ec40f80531d5d02be25584bd069e0f5c57a409b80ce032c036846f103a01c41dd846d104207fc026861d07e6077c068872d019a1e0c2558293097a12cc14584cf01361954329859b0b6e175437a811f10320aec58484fb126a18bc309409b80ce032c412806d01320d9427f861b103501c625e829d0a4a1532026c0ad0196019c03680cd01360134038846d08e220840ac8756815b032c0338047019a0a4c25e84b3053a197c32c865b135620943ab88291d2604dc317404d8196019c066878300da07fc25c829907da0f9c1f8881f104220640ac875700f20eec04e804d0bc617940f785b50afe200c4088365046a014c0eb825f0dc1013603c83bb0196209404d80d10e5a0a7414584cf09d61f9c00b81db009a19d433c86970dce03fc2a180e70a1e144c0a487f6813b032c068872d019a1e0c03bc4bd0966007c03b4079897a0a7403c409b8196034439684bd053a0da41b38825103201e62728e9280e301b406580cd00ce1e0c22680d10e5a07fc06084bd053a19bc25087030cf61a1403888251d261d0c27287e71032056c0ed840e80e301b406580cd00ce1e0c22681ff008e0a4c25e84b300e2159c317836509fe01de18e881a80e3032c068872d019a1e0c14984b30cae20a4317857f0b02) (q (ReplayFast.packedGroup 6 0x3d2033c55d038e061202bc5570b2901560b0826f01de051a029c607090a194a026c55f098d012606580cf00c5011e2ad83db073100661a38690802f18cc2d6400d8032003406580cd011e034414984bd09660a744f081250246005c18d87210e89005e06580cd011e003400c829d052604944f0812301a21d043a580470bce1c6c116844d002e11cc12b80cf0e2a0a6417484fb08461b4c356868d0422027c0b8805300aa1cfc3a483250349011e0688293096618b453785ed0e99006606580cd011e003400c80cb019a023c00680471416045c06880cb00ad011e00b802f022d00ae20c82f0802f011c02480170bf212cc1498e6d0c5d006609189e0802f005c0268049008e006400684ab0516019c32a85590c2613ec015806d09fe032c14984bd09660a7418d81250fd901b60658293053a04943f8402b845a0344065829d05161404089812310861cdc3ff844d0d7a00ac0a64067802e013411680490c62011c00c80cb019a023c00689a109720a6406080cf0a1e192427b8a6b0c26130c2b0855f0aa61784533806714be171c2a0853f10821d9c22685a71e1e094c0e8846d07ce1ae2033ca67045a14ec06880cb019e133c277806d00ce21043b3880d0e6a113402986351ae2027a036ca490316041c5838a4680cf034406580cf00ce210c39b8769101e18d402986e70d16230a033c4b9019612cc2b58569076e201a026c0cb01a21cb400b800d019a023c03b89e08093011c00c800d019603340478293096602ac26e84fb00920134415404981960334047800d0032011c0558a630a7a297c14984b309ba13ec00b80d1053a0a2c1168049089a013439c8067029a00ac35e801d024a1fca033c0cb100204c424c8a46809b298c52b8a4f060e0772024ca6314ae032c42285130a220552023c00d0196033404784ab051629bc02480470ca601342f685eb108901364738822808f032c066808f001a29bc024861914ce12ac145804700ce208c3fb85e9009a20aa033c4ab01960a2c2f685eb0ff22114026c6510a5a13d2023c0cb019a023c0068a6f0092186453384ab01a20a2c03385ed0bd61cc442280470ca2013441a406781960334047800d14de012430c8a670956034414588230e5a17a4023882b103a1944026c52b09e9012606580cd011e003453784b3052618b400c80171342210c414844d0bde08b44268049040a032c068873702ba0304141868b0142007400f850c8093033c065876903a2077c40b82031095011e09380d101960c7c0234019801a032c066808f01a20a4c25e84b3053a00643168a6f00921534026884310521cdc2f7884d08f2149403780470ffd013614e84bd019612cc14980190c5a0034066808f14de0124749854d09560a2c30c8a6700ce208c2f4804d1055019e25580cb051617b42f58845009b194429089348093209441f85ed109100660338019002e003406580cd011e0a4c25980cf00da0124037876510920134317406f819612f414e8e930a4a026441c404989ee192406580cd011e12e414c82930c2e184c2b085530bc2299c0248525106e15ac0d2880480db019c00c800d01960334047832b14c5019e00c800d0196033404782930966137427d8a570e420bba00cc017001a032c066808f052612f4259829d003201b405584dd0a9a13ec033883e80db0c7c06880cb097a0a74036854d1d2611e401f8a0b00de1cdc01987fe80df0a4c259812080db0c7c06880cb0e6601b43fd8047807e011a036c4b30526032c424862f019e1d9431881270a36298c026c04d1016014c51a4019801a032c066808f095612f4259829d0516185c30780190a9a195441f85590c2613ec033ca5705d60c6c41940198c2e183c18f800d0196033404784b90532034432484f714d6184c2b085531492178400c8a0b007e11e40a18a470a4e06bc40a401981960334047800d14ce0a6406582930032012423c87fd0ad606943fa40498532032c14988470ad60694405401985320344065829300661cd42b581a50e55005e00680cb019a023c06884bd053a1e0c3c78719002e1e442a68e9301321e542f68a6f0c1e11e42928048802f032c066878f0f06023c00684ab097a12cc145801700321e542f684ff14de1e1c30786550ab2184c27d831a80af049c01c401981960334047800d002e298c29e8a5f052612cc316862f026e1e5c26e85130a2213ec0aa8a56802f0334065800d011e005c00c879480931df401f8789008f00cc505401989660a4c31684f70c5e033406580cf0eb201342bc877f0f16015c51a40178a76032c066878f0f06023c00684b90532185c2f6850114de1dec307864909ee184c53584c30aa6178453387930ad6171c3bf8eb514bd003625c829901a2032c06080cd052612cc067804700da012403e807b0eb21c6400b87910cbe05741b4801900ce143c00687570156096431686450f2a1c2c38786a1089608bc37d86e30d6e18942a183f30ace133c2f28792801b019c2878019019a01b4024807d01a2032c03d8719002e1e441b4865f01820a4c2598071001a18d4373866f0896111c3ca878b0c5a18bc2fc8578801b01b4024807d00f601c40338019019a03440658719002e1e441b4865f008e12e414c80c1052612cc267800d0b3619243168795089608bc28086d50dae1b7437d866b0c4a159c2f2879309a6) (ReplayFast.packedGroup 6 0xf6c0e745ef8bde18f201ac035055e182430e867d006a18c406580cf00c60f0c303461d806a0abc30480cf019605c403183c305260a2c10e800d08120e2430e4609897212ac06580cf163900d601a80cb019e018c1e186070c122574006460982e20a4c145821c8c0f032c066895d011900d606580cf15be198401a43238c123d9a01ac607144219c447e8034822b045406580cd05260a2c19141158956045230ec0cb019e018403181cd07be2a1c0058ade806b12ac06580cd09660034045843c8063393450e40238196033c3144021861a048c332401f81a2032c30e801f0042008c39480350e79008606880cb019a1c7401a8718803f032c06680210062007c3bd461d8c8a007c30e464581a203343a380230e45190e14c8293053a0a2c4d689ed05963a52320c1270f4918f60048005136118c60058a868c5b12e425580cb019e018c03383e08c5700144dc4629838e0182310c003138d187e0038a7e8c3b032c06687ad005e1e22306c4ab052612cc145860c8c370344065834d007511f6255829309660a2c23e461581960334149828b0ee60c8a306c22308820032092c293053a049223ec21d08f9181e00089cc8bf7000c4d845f98002001c4dc45f5868e05222f7c4ab01a2032c25e80390076050c1a740a9815201fa2cdc10501e5015e0cf84cd00ad09ae2b1826b0b3517a624280d68bcf18ac317842708c616c22f1c5e305360ffc1ca45d781e6058407a45d58c5614cc2dc862c8ba71954469848b01ad172e0b5805084e309c403245c98bf619422ddc2150e11108e36a86cd0845058e0b1853688d711ac317408f80be023a2dcc3b50af516de09c8f588adb05042b641878aae061a2dac5b50b6e106c20e8dca8b6f375420f8dc08b6b34bc69284191a4516ce3788356845b08b42d8c563072d080e0b9820286df0dbc29489ea8b5f067c26680e48ae718642b945ad87b6071c03445ab861635746b183a919910c2e2d5830b199d16ae1d783a71b09166e13881888b17158c0c245898aba06222bfc0e5098606122bec55d0ac2193a2bdc555072d0fd6137816500e9032608384cb01ca032424c43d187a201cc030420387ea080a0f4c1e303d216422b5c34304f9150e1d382e48a831aac234831c8a7f14cc2cb446186da1182060c4fb0181138626484e088e31324238416d82da153a29dc30918a9149e0018bba8a4b0c7417d452186f22a4a280c37907ee0b7a27fc1a71c7113d627d8f6689cb0d0c15f44e18aa2199a26ec3c91a290a9619383851eaa0a9417744d3800a2d7a268c00116fd133e1e48a7c876f13ec1db427d89f609f2063c0c5018e01620e5c1cb027e03d2250c4191c7912761cd83ef82ee0fbc2fa449b89f2153224bc3271e051256245864c8927001c5ab448189f639b223ec43d001911ee20c8f291d79088620c8e64822b0a2c25982930442045223cc20b040d11de245865286430aa41a6832088eb0d0c7d3447386860b0a233c39b08cd11c626285d91d0e17e42c844678b8a1652230c4af094e0dcc21f82fa88871544221445d883a216a226c3a70db5112e1a182bf05860b141e18389081239c417d444589f639fa221c5d90b2910562b08e7880f7165403d8590881f13ec73e43f388ce0c721f8c34d028615ec248408789f2021a1f7c61707dd013627d804c87df062c2cb43ed8c2e036a1f3c4cb1be90f8e26183df0b7d0f2e13b852f07dd0f1e1d28120877f08240bc80eb02350ef616183bb863e31fa1d5ce3b1ed10b4616883ab05550ede21c82fe87470c540918a0286fb0dfc1184365834e3dc2094c67102510d861d38f9d0d5104a62c7834302510d460028bac8683002464b42b385660aa219ac3a51ec50cbe1658bca8657192430a431b824638a218bc12719790bb6104835e85cb0c5415642e3874e0b5e75b83848577050c15842a3874e0e94605429f862a299214ac3a91c910a0e18a8bea84fb10e4180427b80163dea13cc00317690996004800b1901098e0208487087d098669782091b35097e104811884bb0b245d240ff874e03fc3494259800a2d4212bc1cd01e50956165835884a70ebc156424d838a16fa11cc3a5074e33d211bc32f1f1d08d61d48f6284670fd41dc422f89062932116c3f5078108ae20d86fd056e0bca114c40505cd089e0028b568227040408941f584ce07d2108c209040f3a040bc420386021aac16b41ff837a0e8c07941f584d203d20f7c4a3094a0f020efc4af096a0f020eec395073211641e041db87960b6c16041d984ee194a0ebc45d0c51074616582c916b106d610481768367070c0c2419789c216fa0abc00b02ad060e1078e2482fb0b6c1e882c082e7116423082fe82b70c1c176415980062d5a0abc00316a5051e1e68394826f0b240d54133800a2d32090cec3024104a62408300818310cc06082e30601048654a82aa823f0efc25683bc822b10fc006408786820afc16182fd010e0c02089cc71075e32da080c3a5074e31da07fc2ad08120c0c17f40ed88ae195a06dc4cd0d49035e2b1839881a700242d540c982be05f2060c4fb054502d62658350815f156473d405384da014a056c279092502ae0fa80ec81430fe414f409d86fa06d204dc563031102662b181868107155c63e407d85aa0aaa03dc24d00ef118c3164071899a068c072406f888a128c221406d839a))) (q (ReplayFast.packedGroup 6 0x3d4079812701ee0eac748424f849e11aa17ac2f50a920afa2c2c0011759160e0008baa8aff00045d7457d991e00045ce452582461492296cc6d00022da2097c12f0a5a3202097c12f026a3582295c42500e90a062c8859707fe0a02264c5c711c2251a1e8c4b303110d9e1e88068853b0de416f42998ace14aa149c299053908ee11d829280230d9c008447d899211f2221c4c9088512c612184b086d7116c1b5455985960b240b74539808a14ce18a80268a5f002c67a452d82623272295c4e307520ebc6c8448f8246397a145c46f05150526148814888af0c547b744518412046a145c28b08921b02149c0ed08ae0a4a1d8c02307290c963538d4e84ff002c6b0405388a20ec2019c1c700660f6c02985630b8506760e3855d0066123c2634199833206740244273886e18446c4821b1d4e1634192860f04e613dc13f85d28a4b0c34501451b826a2a5a177c55b07310ace18482b305dd05860b0826f01de052213ac1c30bae09d4024437386e6100e20182de83e707cc07244ff97662dcc1d78be289c7337467083a519b112c62ff853282a7091c25840118022054c016804a88ef158c0e1847689470b241ac43d78ab60f5a244c42d094e128c06b84890a4912f6041828100ad11de0c284b3013509b62df85bd04da11da259c23d03ea175c31f80488783157c1e0437b86da0dec01d448b898616fc2c2818484833a8477e8241014d121e2ae806580ca07f42df427789fe03ca0e5c1cb0bae0122126c141056209cc07a42158abe39e209dc1c3036e12cc126813b05d609dc024823f0afe14b40a182130a72085406e89790915093613b857d036e121c32984770c9e12940e2824d0842020c2f24487896609dc243816110f112ce13b84b30afa322225ccca1192e0df464c44b3991609dc0db813b0092066c0d982770aba02b4245c6510916232a243c215009205240dbc1b70b3501be24384b3087e01bc01b845b05f912ce24389e887af0f5c255c39909070e5416186bb090611642cf8074891f131416185c3091e09b429586048763189436483b086d7120c1b58074891b100c2f0447d8bb2154422184630b21113e18a81230a1910f6049808d048212c21f5c31507d510ee27d8553098d10ce01c81730081100620082c913f910065fb8d3486670ccc29843f5862a0aa21e5c2c907950f8614f8b3e87970b545de403589860f6c01a828c878310cc1cb40c181ae03042d84371811216a42d64355861a19921a7c285052205320afce9702be0a140a6433384ee1942101c003178d05be31a897f0405058e0b781628657082c6df431984da1722101c369040509d607a82750c7e01841fd806885d708f41348048859b048c79585ed023105ce1b885ca810f1aac1ec807906860cfc1c98173010d0a9e05b8060853b2e741648b9e84bb0a745ce825d173d0a762278299859a0b546c6427184e202fa149c7e1013d0a2e1ad82eb066508be1178c3b0412307a117c20f0416304210ec0b70115080e0ae804a83e70a4414b81a483b3120c161402380c601a4200802283a702dc03140898b5a0f6c019808901ad05ee0468241043d034674e8e2707b2006c0be848301a21aec2148074824b121c24680d6802707341ef82c3058203d407981250d9613ac00983cb0b81049625284030026170429781d8822b14f428d41118ab213dc19540d1872a08bc1cc40cf860e246444440cd89f604a2065c189030a07d411e8048801b00341fa40c1801a080a043c00d0b65020600680c080f30034043401b801a006a03ac00d010101260068074806b073407985bf09c607cc2c183ff0bc900ce0e38588806302dc440802f80c6008e0f38072803f106c726401d89f225e2009c5590b7d0036017800d01960334149828b00260a9c0244013897a12e406580cd006a00bc046801f055e0b7c149800d05160874306812509560344259829d019e018c01183e10b620f042668319002610543218149069e00e400e8078803f00d4092802f001a12e42558299052612cc14e828b043a18342b0811500ce00c408885af01ca0f0426083970c5e18b430586550c36007a018c293005e0034145821d006a183403381250956034406584bd09660a7426584150632052401c8355006619a40bd801d143a2884018841b141505ee4fa89f106fa281a08ac293005e0034145821d0196033c0bd4035822a0a9c01a801e822b00bc00680cb019a0a4c1458049811a087201ac02f001a034406580cd05260a74145803900760d1c0a482a7011a18ea017c0d101960a741458035054e01240e9802e8067187c50c402f806a0a9c00fc01f0bf2283a00fc0070bf5007606880cb019a007c397802f110600743d5402f805e00cc4174049806a12ac06580cd0966012421e8ea30875012602486690c42002c024c035054e19a453f82a70c5500d60248115006a11f45504115886a10e408a447d806a27942048e9f15550126024847d006a2a9c304867d001629ca23ec035009211f43388a1500022702024c0350cd22a9c00289c0806b012401a86690196033c03081a702e2185471c8a5283a700ec2fa80388027004c06880cd03a61f343a9801d111d012601a86690c0e012406580cf00c217bc0d38433000a29dc4ec4607852600340b8828b043a032c066808c809300d40b8829901960a2c067804900c2) (q (ReplayFast.packedGroup 6 0xb0e198851c8067158c1ed803307310a2616d803080870c7c0218f1a84df03ac5ee41d987520762016c02d004d08ee11d802883cf0c3401541db88323a7a0ecc1950ae903ae54b80eb14ed05f61ef83bc80c712ac1ec806308e6076c0be81d90035076e1ec806303a60b04202803083b305f4161841f07ae05f416183cf1efe0b140ec806307ae0f64785817d079e356c6be8d7f03b608341c985f683b318bc7228003041a2f4a0bec4ab13ee05f41ff817d01ce076403183d707b202dc0e9888103ce073c144826f008200e419d805083b305f41e783d70816076400181af176d07660bc820d02ff000c5dc417d93ee0f642f282e9079e018c1eb83d91e160b0c6b38d611aca35340ec8d6302fe357c0be8e9d063e00c44828d0c82ff18cc23581a711023434106817e83b30f3c1ec80630aaa1f941ca81d90697293405b802285870f6403182c3069605f424c80370b950d2e1ec806305860b04365834b095a167c20281d31d15107e2cb8d508707107c72642e78b6e01220edcd790c6635fa0bfc6330705053e1848948810f021c28f8e911bb5021e7488ddc80c7018c25581db010e053c1eb8cb0829f021c0ed8c93029e32141e78b971965053e0ed8087079e32cc10583d9029e0b04365885102fd021e00382e7029e076c04342e7800e0f5c0ed84590956076c1e782e71ab6076c2418d7b07b20b04162835919990b9e0ed848305ce363c6d48dad0b8e0bbc1ec82c1024e0b1408b84d90a060aa2173c1db07b20b0435d82e702fe069c53b8e151ea6340222cc00117a10cfe24a85e90c99030621a80c081a322bc177408780022e3a031c3d901a21aec7bf8e9d098a0cfc043843500c614aa1c5c48d09dd023e047818883b712ac1eb83cf0716076c22c89f719462e5c6474459871627dc650438b800e076e25581da80c7101403142ef81ea03c40d380f70991076e1e781db05de0e2c4fb8c8e87170e2c4fb8ca287170f6435d8f7f05ce05fc1adc1a714ed0bbe00082ef13ee2e72177c00105de27dc23c8bb8829f132c0a741db89960ba4177814f820e076c21080f107ae042c74e84830b9617840a7852909dd0bbe4fb859c838b0714177428b86b60a2a043c0871d390c3e22c838a8113022418745ef886a17ba329c4cb0d0d030e06186fe890f071c243464f80022ee2214c4290b7108a61ef88cd03a61aec1144649886e1194308464786f61702322c0031679190e0018b688c7b002c6d9432d80160cb2271c00317910a662718299074e36c231dc00b0a4d11967508465048118de0058baa8b8302dc2e0463583ee3c62318c21b1b1202dc31c82471d4518be0018bd08c5b000c5e7462b86fa2eda314c00b0b3118860018bac8c3f000c5b6459780062e8227bc637012509ce55d843704e6086c2cb84f68c3b0e9c67e461b80062d7a30ac3a7074a33fa309c31517e91836001800716a1056600381588c17001c5f982e5192918261d385f48c0f00145a54605838612421c0c0f710f1042609c810885e70c9c15282d707020bca1f8c3a700f905b679983f102da3ce201ac3db006916b618485ac89170c9c0aa40ab891602aa0cec55d04da06220cbc55d038e0f7c46681970339122e1ef81c709160672187c3db061d180e0988a968bff0f2475e45f586120ab21c9c40905560e6c1c945c38aaa3e0a241c3d9090516b615682f1073610242d843cf8abe0342177c0f50aba04ec1e7401b9a46006c6618543182907ae2ae81c503d502ae1ef80ab033900d62ad828d039a00d417785c3098e12143018a4c8963158c266819f010602642588280861f035c1878033038e16b405785f48bf7062c0d94501820e13bc28080b480372e0400d80051a61006e00d8d3f0bf60b0436584ad094a0ff474544838aaa120c3f245fb87b234fa255c56301a30f64255401b9a7e132c1ec80d102fa006c161855b0aaa351418f8d430bf63444083842109323e3409384ef0a3e14a46a045fb80062e022fcc1c30105109e21385b887e70bfc35583f287170e2c119439387b20e4a138c20b023105ee0bd8092843f0a24148821e80c709c403145f5824a29322e5c3d9005d09a62e58908829309a40a482228bdf1a544844077848601da1f7c40907dd179e1ea80bd004517962b184aa87ef0ff41fb830e8baf065416e402f805e01a20b5c16b06ee01422e9c5d30412083c6d345d39a36082c69e4301898a0c020f7c399072615540f745cb898a0e5a2e4cd9b0c6636522e0c69f1ddd16f62e3885e8b7700245f644e987b63c7c177416d89d205b20c2c189047a0612295c42d0a5516ce09186ec84c309842d4c20f041634622d3c3af05c916767918c808b37040c0828048885f154c313859084c715bc00c834708b63bbc13143ff80062e7208ac63302290f761ff830e83b30f740ec40ab838e02aa1f1c00b18a502ae21780ab07c510ae003842a89ef15840c486130c1e13dc2ce45978bce09242dd4153843636241db843902a602422c6c3a505ad162632d865d0ae1117e1848c688197070c06543d1814a117c2dc41eb87a206120f2c1e503d6162a012c09700490f9e5de83e7000635aa1f3c3e71bee162465380dd1e7116260008bbc87cf36d41f383cb099a37e429e8f6901ee13642e382571bf515262668eac88d7171c2d340cb8bae130c065863f03090c6e186831a8757) (ReplayFast.packedGroup 6 0x7dc09880070006389403c828716b504c6098860c81c301bc0cf84cd0042061c0fb80e102fd00c612084ad006103862ab84c680df036c010806f0306000c0cb8b6916ea0d0c1d280e0832f001c0018b488307008403780db0306001c0018bb9050e2d820c1c0db004201bc00380030306183459783cf16b9060e14381318686000c03c8bb302623b9c5be81638b8202dc1bd82be80df01bc2cb41578016000c0b1862880df01bc06d86290016000c0ab8bc1178617240c18b7e82ff002c001864680df0084047815709f20c8400c856f04c6116c037819681b7008406d80790173023c0018b3f091e2f5a010c0210c3e0084310821b074e008431082e50c8a008601086430172000c59881db16f102e6047822c804302e47a280b90042036c0cf818703ee023c0018159167e2f740a78b83069a38945eb40db811e0cb205cc0db02fe10640018e4d1671008605c862d0042094c1e3822084a7188405cc02101723d14129800316e9094e1d285f5096e303205cc0210c8609e4294817e807302e401c4221804208842bb80210442094c2c6852684a7008431e822184a60a142978221001633e2142c2850a82076c1f142858b1a0e9c25b853b0559094e129800b19c5094e129800b1b75094e1d484b705e108b60018b6e8437023c2714149875e01f45e440db811e0f12060c3af05560f2c5ea8df504aa3732010c08f09c6023c0018b3f17b200845ee408f8ac6052410180c10ac6086c3088437157612a404740c18ac6052410180db086a16c424484a9018202320d7c1b50b5d036e0a481af0b6210242b182030baa036c0058063050a08b471e8df0845b018c1428253075e08b431c81f71e5a0d7c62642859b7e36cc61e80211b75094e19d8cf8835f0e6c00581490ac606bc116c0630c1506be1de80b7061e0ec2060c4350b62035c06084f90ac6018c134805f010606bc0ef80b306ae0bea114c30d059900fe19e803e8407066c36841b581b20434368804882cf04342d781671d2e00f20a4c149001616640018063167602042d68bba8293002c0a4806306710526031800b0452080c116813101ce000c287806316762f0c5b58097033e0f440da8099178a0cfc0a486330f6108b603182030006158c0318b3b17862f0426684c707062eea114c0630b3208a40c182028453000c0318b3b16d62f040ab825306060c242b78bba836b0f6c243416385122cea09ec3831b7d00fe09e8163007d06be11680d681d7000c0758b9d077e000c075800b175606d45d98131000e2d440d7845116f906be07380b704522edc0d7817903ee18e4142828f039e0d9a0dacb69141a2ed40ca8007036a2d441a68b7c877f03ac00183bf00c618da1dfc00b17562ee40038b5104160efc7128bb2877f2ebc03c834d1e1616d4730433b99de00846014321868e15bc00c833b0b8103ae00180eb099613341df806306422cc45a18b3f075e0482190c0eb099a132c00183bf099a018c00382e5091e0c54089832109fd0efe1df8b3b16622d0c2518b40877f002c144cb6b0b4e2f0a137c315093d08a61ef88cd051208a2075c00b000609bc075800300160efc30184450cb2124c5a28e59000e2ccc2b58b2e8cb32ddc72c800716c615ac5a444938a86018c5ed84931cb215ac5c146038c06196432fcb311e8a2cf232cc6590cbb117c5b6465986c2180e0318b3f08be2f221dfcb6b077e02045de83a7070e0ab420483d6877f2cec5b58bbb06123d0c5de81570c920efc5bf40eb8006002c075826f966e2d9c5cf80630a862e8a075c00b0006196413780eb168e082c0038b2f068631d47228b4481d7180c0758b788c07018c03c854317ba180c5eb426f8016000c32c826f01d62d1a137c06304de03ac5bc860917a5191e7128bc0869b02dc799834d0c8d19660758bc68caf2d3c0028c908cab1024732464d86f213ba325cc3500fa2cda178c00b1b7d0b3616682f08c5f0b945f9459980c6166230bc6171b19186e6c780791b29185e0048c8e8bef08c45c345e98a7a142426d86170b8a3b022f2c00317760df45de45d9846236f22e5cdb3025636f22e4ce650c6a38922cec0070c35125624a8cae8b2f002c1014157800e055a2bbc00b1be115060058e0c838b06dc0e245018996140219dc4b5067512ee32d84ba8a5713e406045298832216a28fc1c3075513b627680f4898f13e4263451d800a2d7228bc00516a91446004800516c112ae0028b48892b00045e3448d89f610e41db85410121120e2bf8c9888e7161464b446b8b063252232c55511e511867098e110992383a22cc2311ba511361e58df4887f0c9c789443d800a2eda20fc0051739102e2e48d98880b00145a24173828602dc020803902e603c21c5c00517d10d161c584f081270d1c0a180930add0cbe164832e82d705ac45f88c10a2222f20b5c127117a145c28a8958812700f40b580f0810b024c042808c832f10fc253834511a902ae0cb80aa87ff101403943d9824e342a1ebc30305410a5e15f84610aed0a1e1a1844c83330a1c14b81b903310f3e1d282e4828f15541d98146877b11941cb4269886a02dc21e846504d10e4e1cd84090af506660cc864a86d70edc21c843c86770ddc1b58f1a80cb156c0e683db00c907fe0e180b7110207fc54642db82463d7a138c12304e1011630c8123008a1d32136c5d904d9)))) (q (q (ReplayFast.packedGroup 6 0xb142728132842715541d9859507f20e52082c10504250ae618a8c24815702ac151cd7500c6361c6b3828b074e335a14ec34302c50a2e6ba8063051506d608781b484db1544136417f885605fa143c4cd050d060e27d818280af07a402b429b80c6118214bc04d09710a2e0908d86819b0d0c0668296851308d46dd4287834610ba142c2850246308a142cd650c6609e40a586191ebe1bb40998d0d0be618d42f84279833e27540c34275940614f428484550c49098e5c58f2d074e2d9212ccc31078e30e20f9cda1186236346ce8293097d040e08181f284a7041c329837309dd08de329840309dd089e6dd8db719c636d40ec8dbc84330c2459d4217855a0aa411c844c807304fc01c41af8042155c10b81ae82fb0abc0be8cd51996018c6678bfd1d3e10641188cd681c3000c07042138a0a13ba107c00301b507d600481e880870c3401380431e2507160408063184a35d40e2852b0b66343a0e2c08100c635d40fa8409086a07141078d0e83eb16c41cd82e4838b018c6b78953006635ca0a5c1c5029636120e2c37f1ac616ac1728c2c8297018c16c4113800a309206dcd5b05ee35a4666806306c235da065c4b50bc202d202bc1eb00ae08642fc8101044e134c38b84aa80af032c0db8057033609d202bc1c300ae03540794057836e039408181070a9e06cc262805701ea060409d81f5029601242988213069227a41b34057820e03dc02b8171034e0714089812101b5071608081c50992326a02bc1eb036e155c0cf8237049a015c2c8859f08c60ee2126c29b1d0a0b0211bc19f020e12640748a71030d08ce0e184208433329c5f98219192908b608083a50c5d086e083806501e2042c210834f001a0d120e2cca1038a323a10cc31505ca0f3c091850d07360fb40804133990231ac05d8c8702660d8464141f18a2e170c12c41ed809a11e428841e986e207a40f88063036e07b408384cb068a07f405a820d87ee0a720fecf2f07ba17820f8c1ed020207c40fe81d1000a0aac1d78b4883fb09640f8c063192a32a40f6810100c62d4c63783af00f907b62fc81e9800602ea09bc13700c6195a09bc063026e181c63d4137809a000c05d8063026e10840d381e91d8e14420f4cec7195d04de026855500c6133409b8caf041a07b41cd83ef0af504de002804d16c21334106855516a22d640e8813707260aaa080cc9f0a3a32b40318cb70202048209bc2c9093a0aaa05dc063017501360018063017604dc02681e883db2d4c64a807d195107a62af81e9000a2d447c18b5483d3157c0318c951f06329209bc4cb099a018c0f480f101ee01b409b8b53192a2fcc1378ca8826f00145af8b5d16b204dc5a841e9824e018c0f48005034107a665e8b2e834332f45f94159820a0562030c063042a37ca003c06100d20fec0f6800683133d6c2b68049037a06220cbc5d1086506262b6859b01e50616777852313fd060e2af83908283050424c824c82ff16ec6124167820a3dca0acc63f01c9055e03180d2829300245a84131800a2e4a07cc2c907920e14004839d07120ae414582a881d7332c070c00516c902ee0998c8281730c146ac40ab800a2e6a047c2a317dd01ce0c2818900d2220405d822280cf01cc0fe83d30b7d011e14683db008e179c1a54031899a131a010c4cd0342043c072401f87861024018400783e20392001c0eb0042007c27d8e6d0042007c27d815700ce001c001819716d22dd432a80f8800f019c0ab80ab003e000c003808f074e0a1c1568315165d023e5d9848f1671019e0ab80670156008400f84fb011e02e46828e2503ee0af40bf81308173023c010801f09f6000c0ac8baf17b2163c1d788d080cf02e407180668173007c22280208157007c03c8156803f02ac010808f0172007c0708003030605245b68361175905260558021003e023c070819f01723d9c00184cb0ac218ac1318083030e0af410c85fd03d201241dd8166803f02e400f822c8263158411b8e8281c3067c270844308fa15e411984708173008405c808f04a6138a05cc08f043502ae09880e1015602e430f83a700060b9459e40b98042000c7a2837d16ed02ae01080ab141a02e2098c0e10262188401080030c5504c60478dc1011e038422c802081c302ac0cf806681570384047801f015618541558385058a0f0c160863a81c3007c31040ab9c22383c67d81491b81007e00f80ab04f20384001813084f300840718d8884c70df42ce40ab811e00840558253800608c45ed40ab811e02ac10d422d80062f3c5d6858d078e149a055c0030156002c3148bc304430f3c59d421b81560cb2098cb7516c60cd45b4401f8262008400f821b00062f3471281f70e1104c610d801f017204c40108d8901c1086e20a80208307000c0c14131800604c2070c00301c105fe10c81c11d050386010808f0016086c2fb80ab16fd007e001817f01c2062c00f801b16da2cf414a8bce803f05fc0708021011e007c20a8131015617dc10dc9fb046a2ed200fc00b16fe007c59d4183801617945e2417f8042105400180070c622d6c2478b2e82632cc42478b7281c3008420a80b881b7044c30982ac80df2da45da8bab0e2e2eda010c02100de067c07080db030e07dc03c80031c4a2dca06dc02101c201e4037819f01b6061c0fb80031c4a2f9206dc0db00420384037819f030e) (q (ReplayFast.packedGroup 6 0xc0318c2502460ba47af8133008209a43768d0e8097000c03180db184a048c1868c78804f012c0138063010e36346188da307463682043c4770161012e01380630162039c07680bb010e012a076c0631b6e3144172827105da0e6c70286111a6902ee03180bb187a03b46268fab167503b6031808108f2315205dc53d00c6048c29282710a160c546df80b9810236ca058c02700c6000c6b68d6f1ab214f461282b90246142a04fc0811899021e01380631ade0194703812b010237ba025ce0908f200be0018d6e8053069c7a940278096011c0178065009600a401380870686328c1388bf0810f04d4198808680a7175c5a4404b8052009c0258053013e364c6178d9b024602046c786011405027e013804b00a600a404f8209016202041348260816302c43248c4b0086372a058cd271826149400d409f86be319203ac35f1895014e0258029004e014c6c98c2f06be14942d482691b1d014e23c802e809711dc017c02700160c12014c02700523654622827f06be07dc0e1809a8053002464e8c4505da09c469486491bc5009e0138011000a2d02013c01100c60b2401484c50986158c2aa855b0abe009c1708f8914ca0c0c017804b0a0614f461b8c5904be242460d404b89b2012c484822f00ba244a025cc5d0b8e316a017c54b02d2040a013c003184230ac055851b004d00a60148011000a3e2459e82c901020aac532839b072e102421a822f09ae2d1a014c011000a11dc0018b34804f00bc099401182460c54025803f05ca0aa428683ad075e188c0138029013e1a24336801080970c54091802905ca00fc227831500960aa407687010cda14cc008c0111979012e0918315004e142c1af85eb0bda081418a82a9058e0fac1b4815d0cb6114c0628cbd0012012c2ac86730cda145434786d901620ad423f403f862a0ab401f80750b660dfc18a81230232143415481fb058e38a40294075800a0c5409182e514ca14341548569004e32f42858009056a05bc28985a4807f001403a803f00ca0bb41af8c8d175101d601f80650b660e2a01fc00b0b66010401f830909d20bb46ab403f800600fc2d680da807f16cc001803e80e7070c039402f805e002c6b08c2304e210fc020402f801600bc06d82b31ead00be00582e9008209a4011802f000a26ec5c98b99136e2e545bd8b3516ca29dc10582dd152e29940d4895305a206b40c8812d06220c4c20b86b8805f002c017802300ca0a341cd839f026100be03283048047002c0118005005e0ba4020820b06be2cd2017c023000a00bc06d8b9508ae2cd201dc649015500be00183050047018c00480b90b6e043c011842109320f541e6805f00ea0dec329809d06de00ea011c02f00ca041c26584990216008c1ca84c50aaa0d141b7856505f9008e00480b9005e1264011803701760c041cc40bb8932002405c810b005e01942db8077024e041c265838d0722044c1a281df093500be00480b90176018c03285b70216126403b810f024e041c265802f017a3a2c089834503be1532089c7a500e1043e25684af05be1534329402f805e008c25684a51d1502ee21081c9021605c413480b70c9205ec05d81d3005e0ffc20380b481770e3c27e8390817310840e484cb093205c4031814d069e086c026816508ca04dc27e821f04a617bc02f84f68113100425f801a80f70b2c1648b4080ef04e409f804880c30d7c611404780120132020c0db007f0204055403586b61082016c035005a062408384990c8201c2016c00300c602e401a8f75000602ac1078061007e02ec183802c807f00d421481470aaa022403a85451eea133401f80b7067a011c1bd804109e2279c0a2810f039e0a9a030c20f0006018c37c8f25129100d601a820f0b8601da01ac07700c2133401f8555006a062410a828f0346178c2ca807b076a01c4089813700c600240008bbb16762dfc0a78bc68227050c24885e70866017c220839880ef0184001803f00ee363c06d8211003501de03084cd00c601dc0028c3d1a42085409e407796fa2ce410a838317710186266855500c6044c0c48215051e068c03285e30b2a3b046a48077043a02442048061024a05fc0318e4d187905fe72381f0824b0d046d94061822606240d18555051e133403285e31d8235242ca821500ee0244204839b007e018c71e82ab065e36740308271189900b6031817f005a32f2089c003041e10a4792815702663c7c120408987aa10c41cc403f8aaa02240cc8003099a17e4041819f01b6070404c8213024a044c14084bd08c6090c18c8075009200fc1398076807f1554041800300c612c41cc805f007e07a40048ccb06363092089c555011217e400180db033e02642668213010607040cc80631eea02ac0da82d90226018c0028ccb06370c6c6874125824a0f541d841b58106133410181b5035e0124538816909e20b7c1b684a709aa14da1a6c30500c617321a5c009026d0d260318324868707a4647433b80c607a4648433980de2eba0ddc1bb0bba06720dec1bd0392012219ac5550b72109c1da853e82b3056459e8543179105667a28b3f17aa12fc22f83ca820b04140ac432d800a2dc2193c3790a99032e08284cb020e0d1429080cb15250c8625a85e0820b132c08285050a4202d2187c32715790bc66118f8b16690b665c58b35029e2dea166c2a90002) (ReplayFast.packedGroup 6 0x2dac5d583a704320ab2018c02f002e00cc0188bd0806700bc01e8033045607fc5c34033805e0f2437e802f007a00cc01f81ff136626d407c8b7c807f0f2448182a503fe17e465f403d805e00cc5d489bf13862e7417980f8806700bc001803300772e345c58b9909ba2d92019c02f002e00cc5cf8ba9173a13745b34033836e00cc5dd8bbf09322eac03b8b3b03b60af45e34033806608cc3028bde806700cc1198be0806700c424b81ff038610845c24031975a13745b6402f8016000c5c88ba3177a00bc1198bd4805f17e40058bd916de128c5d740178062005c0058bdb178a0b8c5bb4017806200bc001803b0066005c5b285431669005e26583c9012610840d384dd16ce2dcc207801716f100ee0058b9104662e8a019cb8d04662e7a018c00300162e2c0188bae805f00bc0198003171a2e64005800317222d9426e8b8a8067002c0198ba316de2ef45d784a30bf22f62019c03316762dac2a18baa806700cc5d48bb70b1a17e45f34033806213742678b670bf22dd2018cb9d0bf201ba017c00b16e22efc5f08bd509ba2ec2016c00b1932325c23d82971945009e04384208047041c07882bf06de194a010cce918da04d465e8c008033041c12b401183ee1232006c09508120242005c003001a002c0ab81328017000c0058019001a0824105803b0021006600680630232048c7ab8c24802300340318c0f1a1a0044687400b801a0d34005800d0042036c2b78019084a0c741bb8375085a02041a384f90046002c199803c8047002c006802101b615bc00c8425063a0dd41818435068e13e402080630ab60e4429a8127004607146a74023801a29947738d128043003400582e9005a052c0108c2302460d5437780aa804300840068063004616b46124023801a00441784021801a30840088348801b019423b800b00c6003401084cb020e085479c8027004610840d38175006a38340ca8cf88047018c01140278042002c0838f39004e00bc0048342804f001423b8021001a002c2658215020e3ce401380090202014c5b0402780222cda010c47700c60084013803104ba00cc1548081000a0c1c5d0403388ee0034018806304ba365c6c98c2f1b3232f454081aa8063009c018843d00221012018c00b0042009c0318031000a0844004804d012619240448b328063009c01080050016143c09580811759009e010802708ee00c40198063007e07cc1768c4c807f11dc03183c104220e6c12e82aa806700cc031809e8067018c172831507360aa430884008063018c05c40278042157c1748f830016143c03185ca8043002c0188027012613e4079814101ba131c010842d086a0e3c05f80688043002c01884f90282009c079859b01aa00841f986ab05fe0c74234825103ee399c013c00b006213e40a080930042009c158812700aa00cc35582ff063a02cc26187a501c900ce23b800b006210d427c8141004e017421280a5001a075c1588127004206243d28250804f089401386508063002c0188f390922050c21980ad057613140b9805f017a0e545268398806311dc031803103e611e424a403188ee1444004800508f22d3a010c02101b203ca017c00903d900860718020804f12140f7402188ee003400581e3034a092412281a70316018c2838143004205d4011cb9f1862363429c833a804305d4005804f08ee003410a802100222ffc61c8255166d00865ce8c2f1b2e0d0c0228d9a801b002c2aa80310059002e00680210136162c2598033005e002c0248081015600bc00680210b16026c0fb8005004618cc2f98619033e052a011c00d0042162c0c5809b004e2e64055819d04da17142b9814a804300bc0028021001a009c017802308422e22010c00b005d003600680210067000c01782f7005e0c3c0244021804e132c0108563000600340178033007e067c040809901560cfc0fb8267008e03a40d781610446090c76084eb09ce1524024804b0732102417c816b050a0b2c59a8b651cc62dea025c05f086607d2024c02f1ac200446154047833e02641338081047e088c19a8435014e035c02f808c807f008401f8033037207f4023403f8042158c01381e5021a00fc1018435009209ac042403f804e043401081e5001a000c01781c10092066c04c81f700c200145bd803f166900ce0198020808f009c265806309e608342774021801a000c013802f00461b3a006c02700c611dc00680870ab6011c05a850100420ff41ca40478ab602842ed81dc804302d407382de801b009c0178477020e132c031804b008e02c401080e900e2141c006865304a6032c1b682fb086a0d2a058c02702be1262023c027005e012c232804709f9012e01381070996041424c8127022601da017c04b005e1084013404b805e019401780270096021c23280630162032c4f585070191032e08384cb046d02c6031802f004e012c08380870aaa132c07380b1052204242a3825301e2049c74b81a101d2161c2c083970196060c21a85d30235032e204802708ca018c27e8323086e033c06584d0819f018c65e8c4c8197018c2c180cf02b6082419440b1804e00bc02580870162032a073c1070996193405a40cb805e009c05dc1070996039408e8f0d093102c60d181bc810f041c26580cb020603a40f18345010e0c842a64087868a0c9c279404b88ee00be031802f0096))) (q (q (ReplayFast.packedGroup 6 0x98427a801a806f08cc0838b9d1b1e13d40788d9b024e00140008ee7000e323c14e8d18803b08cc0838f3904ae00742be8f75020e3ce40128031806a328a012c0350c9d007600581071e72120c0838f390a5a0074003843d003a001c0838f3912060ea40128bb4803b143c11984210c3601e40d38f531b8d0056005811f03d606dc1268dc91b8e370c67283a905de171c1c2813b1302168c1c084c880070074018820f0006308c0918037029609e46a6811903ee082c10480151acd00de00580031846048c6ae8117006e2e2c0028cc9000e11d47904037825e099401b40318016000c00e8d5d060a001c13180011e7604cc686804318450076018803d000602ac10784fb007603fc5b28bfd079e0c540a5849f003900ce2c68032807b00c401d8f45000605f40708006807700ec01e800b0006036c22f8c26807b002c01e403b8016000c055803b007b09ec003403b8016000c5c884fb00060004099858f06060b3201bc079000d00c6018800b0006309c01b82711aa500de0058003184e0b941af830b03ee067c0c34031806e00c201cc2cb000d00de01b820f074e000c5b280eb0002112c09940378942002c0018229184d00360bb81f7070e003402d40338242001a018c12105ae001a017c3a70d5204841648006805300a4210401f800a001a00ec4f519a100562468d0c800f00540038c3d000e300c0058003000e309459d8c4f074e01f41198c50800f002c003801d003e00bc0188deb1b3e0c245de849f046637d2018c007006233bc019802f002a007c184803119f227e45478cc08067076c00f4031802a00c401785f90466002c00f8309042d00c600f83a7005e00740038bbb1b3a01f41198dec805f002c00f80070006036c6b586091995007e0018d59002a007c5d5800b1b6a338c01d8d210bf20a2200fc0071b6500560058015003a367c6c68f4519b5007600a801d00162b8456e8c4f1b6a048c18682e51c7a31fc08c82a90452111c237820906ba0fa4655401d802a06c400a801f005e000400e8c951c9a106c0218d20803b0f3c00e402f97560f3c5e1401f802a0c340918567003e2eac7a289fb045208ec286401f802a00bc00f81e70a4a36fc3778db8805f159c00e401f8016000c6ac8db7006a00642ec8dbe803b0c340918f451e5a38f41548a3b073a0e8411481190a1a104416781f90975005600580071bd631346d982e5074e33ba003c015000e00bc2fc8c31000e005401785f91b1a007c2a1801c805f000c612801d003e150c6ac4007803e007400180071ab20e9c1728c24800f007c174801d002a001c240802f074e1aa43498385055a031c1b183e508da112423c8030805f30f4195835e803f001c660801f002a000c66585f919b5007e5b58c03000231bc05b836b04e233e200ec00b002a000c6b585f91b3e2ef40038d33189e000465380b706d609c46fe40158016001c00180151ad634cc6fc801d003e367c1f381951ea6390c16e81a703ee37f427d827d087239fc048824f09da183a00fc00b002a37e400e80071a66000c6b581eb02a637ec6fe8619003e37d42e38571075e36d200fc00b000608cc6b5401d801633c400ac01d002a001c174802f0126007c11c82ad05560e141c3830308920b141b183e508da102415082fb066e16dc028854d0ca60974200803902f600dc07a81a714ee2bb4018caf10845007e01780071a4236ec671801f1e4100be235802f045a0004110402f978600960008100803b000c66580070006343c0a5801d05460edc1818e5d1ab10076001814b002a175c192401580060054012802f0062132c1198d730aba00740dd80d30266071c03382a6806300bc01881eb1c1633dc0f58e03178a36f41d4807c8063000c019402f800600bc01880339ada332c0018b8d07e23562018c02f004a0054018803300762f1c2de8bbe807707fc000805680672f0c6dd807d1c0100c60188cf500620e94671403187520e9c6dd402f800608cc017814a803f007c42d402f800630941e78d58804b005400380031a1e34e40f58d3b19820ea411980071a7234f42de8d34802b001c27d81530ac22dfc1c88d3519820fc46904007801600bc2668003002a35ac2fc8d9f041204640bc811d034e33c40038c4e802b009400a8c3d05da363200ac025005e133400a8b9f1676082408c817916d604740d38007812e02a40034015804a005466d82ed1805005601783a70d520e1c03e8015083a016404b8c5509ea3142012c02f000617e45c68d59184a332c1d382b9004900be01780330062002c6fc800302962f0c0e18cf508420fc47004031806605c4017800300760e942d0803d171a2f1c0f58561002e00c201eca7d0786399420483a50b42000472e8303007a0a84145403d80ae0a8417f84c500e500ee00580031ad6070c6788421018100ce019802f001600ec6cf8e650812107472e83d71b4d00ee0058f8719e208240bb818f032611440bc825b04be0544001803b04222e3201dc3a50b12399420684130002037c16982cf01861ae4062807e8067002c0178003029637e45e18da50412046c09384991c020fc467a402f9b76002c0018d5919c636d41d4845d1b7e13ec7c38d8d03d615841c8802e8063015c00081b316762dac0c58294805f002c6de82271b6e36342ba85610bf5005e0178003007600bc00b80311776) (ReplayFast.packedGroup 6 0x4c0078491002a0eac5eb40158242112c1d38b6d08be2cc2009c00b001e10840098bd506c22dc2009c00f0842004c00a800f0842004c22f844b0c3a00b200ac361180d004e009800b001e10846818c5f002a169c70c40158016003c2108167049a03d403b8083050e36bc23c8e1a8023000c006800f0842005400380050022001a00ac00d0006003c2108015000e005c16486a9000a0a7c5984017800e005c1d3832c802f0aac48182cb17c1005600780f5024e03cc07b81670396001c2108015099a068c2a88005002e0b2426f8467055500560078421002a006e18b80f4802f32f45a0400f802e003c0d185b70379003e00b8167001e06fc0cd82e6801f002c00780170316069c0b381a5047a091c00e801f0532006c0058299043a01f466f8e491a3d007e1b28016803b002c04781750c95003e005801702ce126403b81a30336062c08482eb048e047c00e81070996069c0e6821d068a027400f800f02ea002c14c802d1a39003e0058e390532003c0168cdc801f025c3cd800f0e49007e005801f1c7230cc0028258803f3074608802917f500760c581a702ea002c14c801b974e00cc5d140178176002c01381c30042069c00d84cd004a017c00f802b002e305c0178c18802f07340138021038616dc0de801b099a069c012805f003e007468f812304e2005c3138d4a803b009c01081c3003613340d3802500be007c015826f003900ae6628b6304de2fea00fc01f005608445b3826f19bd00ae1088bfe803f002c00f8211003a30d41f88c32803f38e400f83f5058a0b04149401f8016150c6d7401b803e03dc01381cd038600840d380dd004a017c00d802b003b002c00e8b8304222e8a00ec02f170a08445d2401b8016006c0168299074e0e941088cc68037002c0028007019a0b0400d82c5003a0d64602402d8556048401c402b96ce08445b1401f8042039407884c1003d009e01080b7032e009426084cd01e2007e18b801e804b039407784328043047408b812701aa03c200fc00b011e005400e8007078e04a47968c568037117c14d86150241005e0d38167099a0a042a98021003e001c0028011002e0a7c2a1801a804309342c9839b05ca007e1178118803b002c0478b4300fa319a00dca771a110056005808f00f60aaa008c00b07c22f52006c00b0006003400880151b2200740038baf003e32640b68dcf188214946e68107006a09dc00d8dd4803f002c2bf401d8016341a00ac003002a007c00a800d1e7611ec00e801b8016004c00682e9046234b4000829702da16dc0b1801b1bc10076009800d05d234bc000802d02da16dc0b18de30037061418f812702a90056006801b000e11ec009801480370074006802100da0734093801b09160f0c5d98479015e2ee2010c00d0c562edc2ff8bb8803b00445ce800b0022003400280070026366430082310056366a00dc011001a2e7400c8bb108f2081c5dc81f7071210240888bb30a4a2ce200ac62b1771004600581eb001a00446e982311baa08a462040118bf208cc0f5800d002237646ed8bb119ce0df46ee845d0002349c0ff8056802307ac2fc800d0022379467581eb0a5208d46f48a8f1a5900462fc800d00220df46f3847b1d7a0d4c15b80068023070c006801106fa33b41148c0080231c5c1d480070aea03440c581f703010036005801b001a07ac0088dc11b9233942fc8dc7002a1c5c0034011803600340f58011003a001c010851f1bb50086005801b001a07ac2fc801d000e008408f80110a1e0bd40db85df004a30046238c430752028a012c00d07b232f2010c00b1ba237346e98c41062e0bba00ec00d000a0abc0f58171002e0072008c01b001a00445d980790126001c00ec00900ad00460058001000a015c00381ff019900360068021002200740128007000a2ecc0498148804b133403c843b188a09c46f1401d802200746e240118042003400d8011004a37240188bac804b370c29e8027006e069c1d58024806f370c5608ac314ee05e40ba8dcb03f208040c58553175a00dc2f48123187d00de266856701ee03ec07286b1023a1bec13a40278b9e06a426d81d502e9004600880270ace120423c8de918962b5c56a8075024607e41008275197a1bec0968ced17721ac40c685cf01fa01ac0d481e0804f004c00384cd088a00145dc827116710086006801b1b26363c0108027173a00c6009801e804f14f428784cd1b32009c21d8d9b081630bc08a851906be04d418f85a902c6323a013c0070586001400b8c8e8043363c6ca861b0126185a006c00d0036365c6c98c2f197a049c0368d9905de107c003400d8036009c0108007001a00c41768c2880630844609400d801600c46208c47001a3002018c00b000e32f4002812700da0ce2008cc4304e20bb41af8ddd0022349a010c0790026084401880370042375c6938c43053a32f409a8c9a806f01e46f08d2d18920a7465e8135194100c603c8ddf1a56311c14e8cbd026a0402010c2ef024e32f400580791882304c0ec829d0041009e00d8dc31b8e00940098dc905de049c65e8c3e803b0074012c351000d00760b68472801b0ea40ca800c8037041c119801d0036095c013401b806e006c01284f50b09006e01b8233020e042c078801b0076325c27a8030807701dc05b8071049608fc045401b820e03cc0d381790412)) (q (ReplayFast.packedGroup 3 0x744165801916ae2d2426e8b5e8003000c006800f0016004c00a82c50046006c00b8123062a00045b78bd514062f5c03c81588037002c5ab82d51969005e0098015058a008c0058b3f05aa317a00ac00b00260fd400a8001167d00560058bf48027005400983611692005c63940138932049c00940178506127a00ac015002e0d8403c800105b62dca00bc361002d005600a83610932049c65e801780022cc200ac0010cbe002c0ac865c8027045c1b0812317d500463548b48801f000c0068011001e03d40938cbd002e004c00a82d5001e03cc07b84910d523da460440178016004c007849100360eac63040158016) (ReplayFast.packedGroup 0 0x3001a003c00080070012001c0098005001600445ab40138016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25088 : (runProg 6 (evenMask 217) (s25088,get4 s25088 0) p25088).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 12] [63] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h66 h68 h75 h82 h85 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have u98 := (R u82 (R u66 (R u65 Z71 65) 66) 82)
  have u11 := (R u75 Z512 75)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u156 := (R Z3585 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u175 := (R Z3752 u196 196)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s25088 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5234,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R u21 Z1477 21),(R Z6088 u70 70),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u112 Z2281 112),(R (R (R Z6907 u70 70) u74 74) u98 98),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3144,Z7784,Z3144,Z3144⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5416,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1636 32),Z6415,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2428 112),(R Z7097 u98 98),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3436⟩,⟨⟨(R Z1015 u18 18),Z5684,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R (R Z1923 u69 69) u97 97),Z6624,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u54 Z2749 54),(R Z7271 u74 74),(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z3877⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5851,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2084,(R Z6785 u68 68),Z2084,Z2084⟩,⟨Z2985,Z7612,Z2985,Z2985⟩,Z5061⟩⟩,⟨⟨⟨Z263,Z5262,Z263,Z263⟩,⟨Z1515,Z6142,Z1515,Z1515⟩,⟨Z2318,(R Z6960 u70 70),Z2318,Z2318⟩,(R u54 Z3175 54)⟩,⟨⟨Z695,Z5499,Z695,Z695⟩,⟨(R u96 Z1657 96),(R Z6494 u98 98),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2471 48),(R Z7135 u98 98),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3564⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),Z5730,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨Z1978,Z6696,Z1978,Z1978⟩,⟨Z2815,(R Z7444 u98 98),Z2815,Z2815⟩,Z4758⟩,⟨⟨(R u82 Z1348 82),Z5895,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2141,(R Z6831 u68 68),Z2141,Z2141⟩,⟨Z3009,Z7699,Z3009,Z3009⟩,Z5092⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5304,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1548 96),(R Z6218 u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2345,(R (R Z6994 u70 70) u98 98),Z2345,Z2345⟩,Z3233⟩,⟨⟨Z777,Z5550,Z777,Z777⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6537 u98 98),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u113 Z2507 113),(R Z7193 u74 74),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3684⟩,⟨⟨Z1192,Z5758,Z1192,Z1192⟩,⟨Z2015,(R (R Z6725 u68 68) u70 70),Z2015,Z2015⟩,⟨(R u54 Z2853 54),Z7464,(R u54 Z2853 54),(R u54 Z2853 54)⟩,Z4802⟩,⟨⟨(R u75 Z1398 75),(R Z5986 u68 68),(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨(R (R Z2188 u74 74) u98 98),(R Z6852 u68 68),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨(R Z3050 u115 115),(R Z7741 u98 98),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z5142⟩⟩,⟨⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5377,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1580 32),Z6328,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2385 112),(R Z7018 u70 70),(R u112 Z2385 112),(R u112 Z2385 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u82 (R u66 Z928 66) 82),Z5585,(R u82 (R u66 Z928 66) 82),(R u82 (R u66 Z928 66) 82)⟩,⟨(R (R Z1867 u68 68) u98 98),Z6575,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨Z2668,(R Z7245 u74 74),Z2668,Z2668⟩,Z3764⟩,⟨⟨(R u96 Z1232 96),Z5798,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2039 48),(R Z6747 u68 68),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2937 113),(R Z7593 u98 98),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4927⟩,⟨⟨(R Z1437 u156 156),(R Z6042 u70 70),(R Z1437 u156 156),(R Z1437 u156 156)⟩,⟨Z2236,(R Z6872 u68 68),Z2236,Z2236⟩,⟨Z3101,(R Z7764 u98 98),Z3101,Z3101⟩,Z5186⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5242,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u21 Z1483 21),(R Z6096 u70 70),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2295,(R (R Z6913 u70 70) u74 74),Z2295,Z2295⟩,⟨Z3151,Z7793,Z3151,Z3151⟩⟩,⟨⟨Z660,Z5455,Z660,Z660⟩,⟨(R u96 Z1645 96),Z6424,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2432 112),Z7101,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3455⟩,⟨⟨Z1022,Z5704,Z1022,Z1022⟩,⟨Z1931,Z6639,Z1931,Z1931⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R Z7282 u74 74),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩,Z3881⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z5857,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z6807 u68 68),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2989,Z7619,Z2989,Z2989⟩,Z5065⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5266,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1520 32),Z6158,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2328,(R Z6965 u70 70),Z2328,Z2328⟩,(R Z3205 u118 118)⟩,⟨⟨Z724,Z5508,Z724,Z724⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z6500,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2475 112),Z7139,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3591⟩,⟨⟨(R u21 Z1149 21),Z5739,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1990,Z6708,Z1990,Z1990⟩,⟨Z2823,(R Z7449 u98 98),Z2823,Z2823⟩,Z4769⟩,⟨⟨Z1364,Z5942,Z1364,Z1364⟩,⟨Z2146,(R Z6837 u68 68),Z2146,Z2146⟩,⟨(R (R Z3022 u57 57) u187 187),Z7706,(R (R Z3022 u57 57) u187 187),(R (R Z3022 u57 57) u187 187)⟩,Z5104⟩⟩,⟨⟨⟨Z377,Z5308,Z377,Z377⟩,⟨(R u96 Z1558 96),Z6306,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2350 48),(R (R Z6999 u70 70) u98 98),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3248⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5564,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1821,(R Z6543 u98 98),Z1821,Z1821⟩,⟨(R u113 Z2550 113),(R (R Z7217 u74 74) u98 98),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3710⟩,⟨⟨(R Z1196 u85 85),Z5767,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2020,(R (R Z6731 u68 68) u74 74),Z2020,Z2020⟩,⟨(R Z2887 u118 118),Z7476,(R Z2887 u118 118),(R Z2887 u118 118)⟩,Z4806⟩,⟨⟨(R u75 Z1403 75),(R Z5996 u68 68),(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2203,(R Z6856 u68 68),Z2203,Z2203⟩,⟨Z3055,(R Z7746 u98 98),Z3055,Z3055⟩,Z5146⟩⟩,⟨⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5387,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1600 96),Z6340,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2389 112),(R Z7031 u70 70),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3331⟩,⟨⟨Z941,Z5622,Z941,Z941⟩,⟨Z1871,Z6592,Z1871,Z1871⟩,⟨Z2673,(R (R Z7253 u74 74) u98 98),Z2673,Z2673⟩,Z3832⟩,⟨⟨(R u96 Z1242 96),Z5811,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2050 48),(R (R (R Z6754 u68 68) u74 74) u98 98),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2958,Z7597,Z2958,Z2958⟩,Z4935⟩,⟨⟨(R u96 Z1446 96),(R (R Z6062 u70 70) u98 98),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2253 48),(R Z6883 u68 68),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3108,(R Z7768 u98 98),Z3108,Z3108⟩,Z5203⟩⟩⟩,⟨⟨⟨⟨(R u3 Z148 3),Z5247,(R u3 Z148 3),(R u3 Z148 3)⟩,⟨Z1489,Z6119,Z1489,Z1489⟩,⟨Z2306,(R Z6935 u70 70),Z2306,Z2306⟩,⟨Z3155,Z7800,Z3155,Z3155⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5467,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1649 96),Z6436,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2436 112),Z7119,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3462⟩,⟨⟨(R Z1040 u68 68),Z5712,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1937,Z6652,Z1937,Z1937⟩,⟨Z2795,Z7415,Z2795,Z2795⟩,Z3885⟩,⟨⟨Z1313,Z5864,Z1313,Z1313⟩,⟨(R Z2130 u97 97),(R Z6811 u68 68),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2994,(R Z7690 u98 98),Z2994,Z2994⟩,Z5069⟩⟩,⟨⟨⟨Z309,Z5280,Z309,Z309⟩,⟨(R u32 Z1530 32),Z6166,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2334,(R Z6983 u70 70),Z2334,Z2334⟩,Z3211⟩,⟨⟨(R Z745 u11 11),Z5529,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨Z1770,Z6512,Z1770,Z1770⟩,⟨(R u112 Z2479 112),Z7150,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3615⟩,⟨⟨(R u21 Z1161 21),Z5744,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1996,(R (R (R Z6714 u68 68) u70 70) u74 74),Z1996,Z1996⟩,⟨(R Z2834 u115 115),Z7453,(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z4779⟩,⟨⟨Z1378,(R Z5958 u68 68),Z1378,Z1378⟩,⟨Z2159,(R (R Z6842 u68 68) u98 98),Z2159,Z2159⟩,⟨Z3031,Z7715,Z3031,Z3031⟩,Z5114⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z5359,(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨Z1570,(R Z6312 u98 98),Z1570,Z1570⟩,⟨(R u48 Z2360 48),(R Z7003 u70 70),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3260⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5571,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1832,(R Z6560 u98 98),Z1832,Z1832⟩,⟨Z2645,(R Z7221 u74 74),Z2645,Z2645⟩,Z3739⟩,⟨⟨(R u32 Z1203 32),Z5776,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2025,(R (R Z6738 u68 68) u98 98),Z2025,Z2025⟩,⟨(R u113 Z2921 113),Z7580,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4854⟩,⟨⟨(R u32 Z1419 32),(R Z6008 u68 68),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u75 Z2224 75),(R Z6861 u68 68),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3066,(R Z7751 u98 98),Z3066,Z3066⟩,Z5160⟩⟩,⟨⟨⟨Z591,Z5404,Z591,Z591⟩,⟨(R u96 Z1604 96),Z6348,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2404 48),(R Z7046 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3339⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5648,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6599,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R Z2677 u115 115),(R Z7258 u74 74),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3861⟩,⟨⟨Z1254,Z5816,Z1254,Z1254⟩,⟨(R u112 Z2065 112),(R (R Z6758 u68 68) u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7602,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,Z5007⟩,⟨⟨(R u96 Z1456 96),(R Z6070 u70 70),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2260 48),(R (R Z6891 u70 70) u98 98),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),Z7773,(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩,Z5220⟩⟩⟩,⟨⟨⟨⟨Z159,Z5258,Z159,Z159⟩,⟨Z1505,Z6134,Z1505,Z1505⟩,⟨Z2312,(R Z6940 u70 70),Z2312,Z2312⟩,⟨(R u54 Z3163 54),Z7820,(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨Z677,Z5480,Z677,Z677⟩,⟨(R u96 Z1653 96),Z6444,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2460 48),(R Z7130 u98 98),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3512⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5721,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R (R Z1972 u70 70) u98 98),Z6670,(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R Z7434 u98 98),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,Z4751⟩,⟨⟨Z1337,Z5870,Z1337,Z1337⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6816 u68 68),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2998,(R Z7695 u98 98),Z2998,Z2998⟩,Z5077⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5290,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1534 32),(R (R Z6196 u74 74) u98 98),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2341,(R Z6989 u70 70),Z2341,Z2341⟩,Z3225⟩,⟨⟨Z764,Z5540,Z764,Z764⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z6532,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2483 112),Z7159,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3619⟩,⟨⟨Z1180,Z5748,Z1180,Z1180⟩,⟨Z2009,(R (R (R Z6721 u68 68) u70 70) u98 98),Z2009,Z2009⟩,⟨(R Z2839 u115 115),Z7458,(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z4783⟩,⟨⟨(R u75 Z1389 75),(R Z5978 u68 68),(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R (R Z2184 u74 74) u98 98),(R (R Z6847 u68 68) u98 98),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3044,(R Z7737 u98 98),Z3044,Z3044⟩,Z5138⟩⟩,⟨⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5372,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1576 32),Z6320,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2375 112),(R Z7012 u70 70),(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u82 (R u66 Z923 66) 82),Z5579,(R u82 (R u66 Z923 66) 82),(R u82 (R u66 Z923 66) 82)⟩,⟨Z1850,(R Z6568 u98 98),Z1850,Z1850⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R Z7238 u74 74) u98 98),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z3760⟩,⟨⟨(R u32 Z1215 32),Z5785,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2029,(R Z6742 u68 68),Z2029,Z2029⟩,⟨(R u113 Z2930 113),(R Z7588 u98 98),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4904⟩,⟨⟨(R u32 Z1426 32),(R Z6026 u68 68),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u75 Z2230 75),(R Z6866 u68 68),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3080,(R Z7756 u98 98),Z3080,Z3080⟩,Z5179⟩⟩,⟨⟨⟨Z622,Z5410,Z622,Z622⟩,⟨(R u96 Z1608 96),(R Z6410 u98 98),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2409 48),(R Z7072 u98 98),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3397⟩,⟨⟨Z999,Z5661,Z999,Z999⟩,⟨Z1911,Z6606,Z1911,Z1911⟩,⟨(R u113 Z2719 113),(R Z7264 u74 74),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3873⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5837,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u112 Z2073 112),(R (R Z6763 u68 68) u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2978,Z7608,Z2978,Z2978⟩,Z5057⟩,⟨⟨(R u21 Z1471 21),(R Z6077 u70 70),(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u112 Z2274 112),(R Z6898 u70 70),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3133,Z7779,Z3133,Z3133⟩,Z5230⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5236,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R u21 Z1480 21),(R Z6089 u70 70),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2285 112),(R (R Z6908 u70 70) u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3145,Z7785,Z3145,Z3145⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5422,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1642 32),Z6416,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2429 112),Z7098,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3437⟩,⟨⟨(R u82 Z1016 82),Z5694,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1924,Z6628,Z1924,Z1924⟩,⟨(R u54 Z2750 54),(R Z7272 u74 74),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z3878⟩,⟨⟨(R Z1302 u81 81),Z5853,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z6786 u68 68),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z2986,Z7614,Z2986,Z2986⟩,Z5062⟩⟩,⟨⟨⟨Z267,Z5263,Z267,Z267⟩,⟨(R Z1516 u85 85),Z6144,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2319,(R (R Z6961 u70 70) u98 98),Z2319,Z2319⟩,(R u54 Z3176 54)⟩,⟨⟨Z697,Z5501,Z697,Z697⟩,⟨(R u96 Z1658 96),(R Z6495 u98 98),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2472 112),(R Z7136 u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3572⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),Z5733,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨Z1980,Z6698,Z1980,Z1980⟩,⟨Z2817,(R Z7445 u98 98),Z2817,Z2817⟩,Z4760⟩,⟨⟨(R u82 Z1351 82),(R Z5914 u98 98),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2142,(R Z6832 u68 68),Z2142,Z2142⟩,⟨Z3018,Z7701,Z3018,Z3018⟩,Z5097⟩⟩,⟨⟨⟨Z353,Z5305,Z353,Z353⟩,⟨(R u96 Z1549 96),(R Z6220 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2346,(R (R Z6995 u70 70) u98 98),Z2346,Z2346⟩,Z3234⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5557,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6539 u98 98),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u113 Z2508 113),(R Z7194 u74 74),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3686⟩,⟨⟨Z1193,Z5759,Z1193,Z1193⟩,⟨Z2016,(R (R Z6728 u68 68) u70 70),Z2016,Z2016⟩,⟨Z2865,Z7466,Z2865,Z2865⟩,Z4803⟩,⟨⟨(R u75 Z1400 75),(R Z5987 u68 68),(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨Z2189,(R Z6853 u68 68),Z2189,Z2189⟩,⟨(R Z3051 u115 115),(R Z7742 u98 98),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z5143⟩⟩,⟨⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5380,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1581 32),Z6334,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2386 112),(R Z7019 u70 70),(R u112 Z2386 112),(R u112 Z2386 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u82 (R u66 Z929 66) 82),Z5603,(R u82 (R u66 Z929 66) 82),(R u82 (R u66 Z929 66) 82)⟩,⟨(R (R Z1868 u68 68) u98 98),Z6576,(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨Z2669,(R (R Z7248 u74 74) u98 98),Z2669,Z2669⟩,Z3829⟩,⟨⟨(R u96 Z1235 96),Z5800,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2041 48),(R (R Z6749 u68 68) u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2939 113),(R Z7594 u98 98),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4932⟩,⟨⟨(R u96 Z1440 96),(R Z6050 u70 70),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2243 48),(R Z6878 u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3103,(R Z7765 u98 98),Z3103,Z3103⟩,Z5188⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5243,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u21 Z1484 21),Z6110,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2300,(R (R Z6914 u70 70) u74 74),Z2300,Z2300⟩,⟨Z3152,Z7794,Z3152,Z3152⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5459,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1646 96),Z6428,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2433 112),Z7103,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3456⟩,⟨⟨Z1024,Z5705,Z1024,Z1024⟩,⟨(R u54 Z1932 54),Z6640,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),Z7412,(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩,Z3882⟩,⟨⟨Z1307,Z5858,Z1307,Z1307⟩,⟨Z2110,(R (R Z6808 u68 68) u98 98),Z2110,Z2110⟩,⟨Z2990,Z7620,Z2990,Z2990⟩,Z5066⟩⟩,⟨⟨⟨Z300,Z5267,Z300,Z300⟩,⟨(R u32 Z1521 32),Z6160,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2331,(R Z6967 u70 70),Z2331,Z2331⟩,(R Z3206 u118 118)⟩,⟨⟨Z738,Z5514,Z738,Z738⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z6502,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2476 112),Z7141,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3595⟩,⟨⟨(R u21 Z1151 21),Z5741,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1991,Z6710,Z1991,Z1991⟩,⟨Z2827,(R Z7450 u98 98),Z2827,Z2827⟩,Z4771⟩,⟨⟨Z1369,Z5951,Z1369,Z1369⟩,⟨Z2151,(R (R Z6839 u68 68) u98 98),Z2151,Z2151⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7708,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,Z5106⟩⟩,⟨⟨⟨Z378,Z5310,Z378,Z378⟩,⟨(R u96 Z1559 96),Z6308,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2351 48),(R (R Z7000 u70 70) u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3251⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5565,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1822,(R Z6544 u98 98),Z1822,Z1822⟩,⟨(R u113 (R u82 Z2552 82) 113),(R Z7218 u74 74),(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩,Z3733⟩,⟨⟨(R Z1197 u85 85),Z5770,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2021,(R Z6733 u68 68),Z2021,Z2021⟩,⟨(R Z2888 u118 118),Z7478,(R Z2888 u118 118),(R Z2888 u118 118)⟩,Z4808⟩,⟨⟨Z1404,(R Z6000 u68 68),Z1404,Z1404⟩,⟨Z2217,(R Z6857 u68 68),Z2217,Z2217⟩,⟨Z3056,(R Z7747 u98 98),Z3056,Z3056⟩,Z5147⟩⟩,⟨⟨⟨Z579,Z5388,Z579,Z579⟩,⟨(R u96 Z1601 96),Z6342,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2390 112),(R Z7040 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3333⟩,⟨⟨(R u3 Z953 3),Z5628,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z1873,Z6596,Z1873,Z1873⟩,⟨Z2674,(R (R Z7255 u74 74) u98 98),Z2674,Z2674⟩,Z3858⟩,⟨⟨(R u96 Z1244 96),Z5812,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2058 112),(R (R Z6755 u68 68) u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2959,Z7598,Z2959,Z2959⟩,Z4942⟩,⟨⟨(R u96 Z1450 96),(R (R Z6064 u70 70) u98 98),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2254 48),(R (R Z6884 u70 70) u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3109,Z7769,Z3109,Z3109⟩,Z5211⟩⟩⟩,⟨⟨⟨⟨(R u3 Z149 3),Z5253,(R u3 Z149 3),(R u3 Z149 3)⟩,⟨Z1498,Z6120,Z1498,Z1498⟩,⟨Z2308,(R (R Z6936 u70 70) u98 98),Z2308,Z2308⟩,⟨Z3156,Z7801,Z3156,Z3156⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5477,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1650 96),Z6437,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2437 112),Z7120,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3465⟩,⟨⟨(R u21 Z1044 21),Z5713,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1942,Z6660,Z1942,Z1942⟩,⟨Z2796,Z7417,Z2796,Z2796⟩,Z3886⟩,⟨⟨Z1314,Z5866,Z1314,Z1314⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6812 u68 68),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2995,(R Z7691 u98 98),Z2995,Z2995⟩,Z5070⟩⟩,⟨⟨⟨Z310,Z5281,Z310,Z310⟩,⟨(R u32 Z1531 32),Z6168,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2338,(R Z6985 u70 70),Z2338,Z2338⟩,Z3222⟩,⟨⟨(R Z747 u11 11),Z5530,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u3 Z1772 3),Z6520,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u112 Z2480 112),Z7151,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3616⟩,⟨⟨(R u21 Z1163 21),Z5745,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2001,(R (R Z6716 u68 68) u70 70),Z2001,Z2001⟩,⟨(R Z2835 u115 115),Z7454,(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z4780⟩,⟨⟨(R Z1383 u11 11),(R Z5969 u68 68),(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2165,(R (R Z6844 u68 68) u98 98),Z2165,Z2165⟩,⟨Z3032,(R Z7733 u98 98),Z3032,Z3032⟩,Z5116⟩⟩,⟨⟨⟨Z471,Z5360,Z471,Z471⟩,⟨(R u32 Z1573 32),Z6314,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2361 48),(R Z7006 u70 70),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3261⟩,⟨⟨(R u82 Z920 82),Z5574,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1833,(R Z6564 u98 98),Z1833,Z1833⟩,⟨Z2646,(R Z7224 u74 74),Z2646,Z2646⟩,Z3741⟩,⟨⟨(R u32 Z1209 32),Z5779,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2026,(R Z6739 u68 68),Z2026,Z2026⟩,⟨(R u113 Z2924 113),Z7581,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4859⟩,⟨⟨(R u32 Z1420 32),(R Z6016 u68 68),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u75 Z2225 75),(R Z6862 u68 68),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3075,(R Z7752 u98 98),Z3075,Z3075⟩,Z5167⟩⟩,⟨⟨⟨(R (R Z617 u68 68) u74 74),Z5405,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R u96 Z1605 96),Z6406,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2405 48),(R Z7047 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3392⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5649,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6600,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R Z2678 u115 115),(R Z7261 u74 74),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3862⟩,⟨⟨Z1255,Z5832,Z1255,Z1255⟩,⟨(R u112 Z2067 112),(R (R Z6760 u68 68) u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7603,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,Z5052⟩,⟨⟨(R u96 Z1457 96),(R Z6072 u70 70),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2261 48),(R Z6892 u70 70),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7775,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩,Z5221⟩⟩⟩,⟨⟨⟨⟨Z161,Z5259,Z161,Z161⟩,⟨Z1511,Z6136,Z1511,Z1511⟩,⟨Z2313,(R Z6942 u70 70),Z2313,Z2313⟩,⟨Z3165,Z7822,Z3165,Z3165⟩⟩,⟨⟨Z678,Z5492,Z678,Z678⟩,⟨(R u96 Z1654 96),Z6446,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2461 48),(R Z7131 u98 98),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3514⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5722,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R (R Z1974 u70 70) u118 118),Z6672,(R (R Z1974 u70 70) u118 118),(R (R Z1974 u70 70) u118 118)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z7435,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,Z4753⟩,⟨⟨(R u82 Z1338 82),Z5871,(R u82 Z1338 82),(R u82 Z1338 82)⟩,⟨Z2136,(R Z6817 u68 68),Z2136,Z2136⟩,⟨Z2999,(R Z7696 u98 98),Z2999,Z2999⟩,Z5081⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5293,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1535 32),(R Z6197 u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2342,(R Z6991 u70 70),Z2342,Z2342⟩,Z3226⟩,⟨⟨(R u75 Z767 75),Z5541,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1796,(R Z6533 u98 98),Z1796,Z1796⟩,⟨(R u112 Z2484 112),Z7160,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3620⟩,⟨⟨Z1181,Z5750,Z1181,Z1181⟩,⟨Z2010,(R (R Z6722 u68 68) u70 70),Z2010,Z2010⟩,⟨Z2840,Z7459,Z2840,Z2840⟩,Z4789⟩,⟨⟨Z1390,(R Z5979 u68 68),Z1390,Z1390⟩,⟨(R Z2185 u74 74),(R Z6848 u68 68),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3046 u115 115),(R Z7738 u98 98),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z5139⟩⟩,⟨⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5373,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1577 32),Z6324,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2376 112),(R Z7013 u70 70),(R u112 Z2376 112),(R u112 Z2376 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u82 Z924 82),Z5581,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1852,Z6572,Z1852,Z1852⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z7239 u74 74),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z3761⟩,⟨⟨(R u32 Z1218 32),Z5786,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2032 48),(R Z6744 u68 68),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2933 113),(R Z7589 u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4910⟩,⟨⟨(R u32 Z1430 32),(R Z6028 u68 68),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u75 Z2231 75),(R Z6867 u68 68),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3086,(R Z7757 u98 98),Z3086,Z3086⟩,Z5183⟩⟩,⟨⟨⟨Z628,Z5411,Z628,Z628⟩,⟨(R u32 Z1628 32),(R Z6412 u98 98),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2410 48),Z7073,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3399⟩,⟨⟨Z1008,Z5668,Z1008,Z1008⟩,⟨(R (R Z1919 u69 69) u97 97),Z6608,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2724 113),(R Z7265 u74 74),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3874⟩,⟨⟨Z1281,Z5847,Z1281,Z1281⟩,⟨(R u112 Z2074 112),(R Z6780 u68 68),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2979,Z7609,Z2979,Z2979⟩,Z5058⟩,⟨⟨(R u21 Z1474 21),(R Z6078 u70 70),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u112 Z2275 112),(R (R Z6902 u70 70) u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3135,Z7780,Z3135,Z3135⟩,Z5231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z5239,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨(R u21 Z1481 21),(R Z6092 u70 70),(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u112 Z2286 112),(R (R Z6910 u70 70) u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3146,Z7786,Z3146,Z3146⟩⟩,⟨⟨Z647,Z5427,Z647,Z647⟩,⟨(R u96 Z1643 96),Z6420,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2430 112),Z7099,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3439⟩,⟨⟨(R u82 Z1017 82),Z5702,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R u54 Z1927 54),Z6632,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u54 Z2754 54),(R Z7274 u74 74),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z3879⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5855,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z6787 u68 68),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2987,Z7615,Z2987,Z2987⟩,Z5063⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z5264,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨(R Z1517 u85 85),Z6148,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2326,(R Z6962 u70 70),Z2326,Z2326⟩,Z3181⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z5504,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨Z1723,(R Z6496 u98 98),Z1723,Z1723⟩,⟨(R u112 Z2473 112),Z7137,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3578⟩,⟨⟨(R (R (R Z1145 u70 70) u85 85) u118 118),Z5734,(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,⟨Z1981,Z6700,Z1981,Z1981⟩,⟨Z2821,(R Z7446 u98 98),Z2821,Z2821⟩,Z4761⟩,⟨⟨(R Z1356 u74 74),Z5922,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2144,(R Z6833 u68 68),Z2144,Z2144⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7702,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,Z5100⟩⟩,⟨⟨⟨Z354,Z5306,Z354,Z354⟩,⟨(R u96 Z1556 96),(R Z6232 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2347,(R (R Z6997 u70 70) u98 98),Z2347,Z2347⟩,Z3235⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5562,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1818,(R Z6540 u98 98),Z1818,Z1818⟩,⟨(R u113 Z2515 113),(R Z7196 u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3688⟩,⟨⟨Z1194,Z5764,Z1194,Z1194⟩,⟨Z2018,(R (R Z6729 u68 68) u70 70),Z2018,Z2018⟩,⟨Z2872,Z7467,Z2872,Z2872⟩,Z4804⟩,⟨⟨Z1401,(R (R Z5992 u68 68) u98 98),Z1401,Z1401⟩,⟨Z2192,(R Z6854 u68 68),Z2192,Z2192⟩,⟨Z3052,(R Z7744 u98 98),Z3052,Z3052⟩,Z5144⟩⟩,⟨⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5381,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1582 32),Z6336,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2387 112),(R Z7023 u70 70),(R u112 Z2387 112),(R u112 Z2387 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u82 (R Z931 u81 81) 82),Z5606,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨(R Z1869 u68 68),Z6580,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2671,(R (R Z7249 u74 74) u98 98),Z2671,Z2671⟩,Z3830⟩,⟨⟨(R u96 Z1236 96),Z5803,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2044 48),(R (R Z6751 u68 68) u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2942,(R Z7595 u98 98),Z2942,Z2942⟩,Z4933⟩,⟨⟨(R u96 Z1444 96),(R Z6058 u70 70),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2247 48),(R Z6880 u68 68),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3104,(R Z7766 u98 98),Z3104,Z3104⟩,Z5189⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z5244,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨Z1485,Z6117,Z1485,Z1485⟩,⟨Z2302,(R (R Z6916 u70 70) u74 74),Z2302,Z2302⟩,⟨Z3153,Z7795,Z3153,Z3153⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5462,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1647 96),Z6433,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2434 112),Z7104,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3458⟩,⟨⟨(R u82 Z1028 82),Z5707,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u54 Z1934 54),Z6644,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R Z7413 u98 98),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩,Z3883⟩,⟨⟨Z1310,Z5860,Z1310,Z1310⟩,⟨Z2115,(R Z6809 u68 68),Z2115,Z2115⟩,⟨Z2991,(R Z7688 u98 98),Z2991,Z2991⟩,Z5067⟩⟩,⟨⟨⟨(R u3 Z306 3),Z5272,(R u3 Z306 3),(R u3 Z306 3)⟩,⟨(R u32 Z1522 32),Z6162,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2332,(R Z6968 u70 70),Z2332,Z2332⟩,(R Z3208 u118 118)⟩,⟨⟨Z739,Z5519,Z739,Z739⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z6504,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2477 112),Z7142,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3596⟩,⟨⟨(R u21 Z1152 21),Z5742,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1992,Z6712,Z1992,Z1992⟩,⟨Z2828,(R Z7451 u98 98),Z2828,Z2828⟩,Z4773⟩,⟨⟨Z1373,(R (R Z5954 u68 68) u70 70),Z1373,Z1373⟩,⟨Z2153,(R (R Z6840 u68 68) u98 98),Z2153,Z2153⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7709,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,Z5107⟩⟩,⟨⟨⟨Z379,Z5312,Z379,Z379⟩,⟨(R u96 Z1560 96),(R Z6309 u98 98),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2352 48),(R Z7001 u70 70),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3258⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5569,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1828,(R Z6548 u98 98),Z1828,Z1828⟩,⟨(R u113 (R u82 Z2557 82) 113),(R Z7219 u74 74),(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩,Z3735⟩,⟨⟨(R Z1198 u85 85),Z5772,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2022,(R Z6735 u68 68),Z2022,Z2022⟩,⟨(R Z2890 u118 118),(R Z7578 u98 98),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z4811⟩,⟨⟨(R u75 Z1406 75),(R Z6002 u68 68),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u75 Z2219 75),(R Z6859 u68 68),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3060,(R Z7748 u98 98),Z3060,Z3060⟩,Z5148⟩⟩,⟨⟨⟨(R Z588 u11 11),Z5393,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1602 96),Z6344,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2402 48),(R (R Z7043 u74 74) u98 98),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3335⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5643,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z6597,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R Z2675 u115 115),(R (R Z7256 u74 74) u98 98),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3859⟩,⟨⟨(R u96 Z1245 96),Z5813,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2061 112),(R (R Z6756 u68 68) u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2962,Z7599,Z2962,Z2962⟩,Z4969⟩,⟨⟨(R u96 Z1451 96),(R Z6066 u70 70),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2255 48),(R Z6888 u70 70),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3115,Z7770,Z3115,Z3115⟩,Z5213⟩⟩⟩,⟨⟨⟨⟨(R u3 Z150 3),Z5254,(R u3 Z150 3),(R u3 Z150 3)⟩,⟨Z1499,Z6126,Z1499,Z1499⟩,⟨Z2310,(R Z6938 u70 70),Z2310,Z2310⟩,⟨Z3157,Z7816,Z3157,Z3157⟩⟩,⟨⟨Z671,Z5478,Z671,Z671⟩,⟨(R u96 Z1651 96),Z6439,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2457 48),(R Z7128 u98 98),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3467⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5715,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨(R u54 Z1943 54),Z6664,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2797,Z7419,Z2797,Z2797⟩,Z4736⟩,⟨⟨Z1317,Z5867,Z1317,Z1317⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6814 u68 68),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2996,(R Z7693 u98 98),Z2996,Z2996⟩,Z5071⟩⟩,⟨⟨⟨Z320,Z5287,Z320,Z320⟩,⟨(R u32 Z1532 32),(R Z6174 u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2339,(R Z6986 u70 70),Z2339,Z2339⟩,Z3223⟩,⟨⟨(R Z749 u11 11),Z5531,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u3 Z1774 3),Z6524,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u112 Z2481 112),Z7152,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3617⟩,⟨⟨(R u21 Z1164 21),Z5746,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2002,(R (R Z6718 u68 68) u70 70),Z2002,Z2002⟩,⟨(R Z2836 u115 115),Z7455,(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z4781⟩,⟨⟨(R Z1385 u11 11),(R Z5971 u68 68),(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2168,(R (R Z6845 u68 68) u98 98),Z2168,Z2168⟩,⟨Z3035,(R Z7734 u98 98),Z3035,Z3035⟩,Z5122⟩⟩,⟨⟨⟨Z472,Z5368,Z472,Z472⟩,⟨(R u32 Z1574 32),Z6316,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2362 48),(R Z7008 u70 70),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3262⟩,⟨⟨(R u82 (R u66 Z921 66) 82),Z5576,(R u82 (R u66 Z921 66) 82),(R u82 (R u66 Z921 66) 82)⟩,⟨Z1834,(R Z6565 u98 98),Z1834,Z1834⟩,⟨Z2647,(R Z7225 u74 74),Z2647,Z2647⟩,Z3758⟩,⟨⟨(R u32 Z1210 32),Z5783,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2027,(R Z6740 u68 68),Z2027,Z2027⟩,⟨(R u113 Z2927 113),Z7585,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4868⟩,⟨⟨(R u32 Z1424 32),(R Z6020 u68 68),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u75 Z2228 75),(R Z6863 u68 68),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3077,(R Z7753 u98 98),Z3077,Z3077⟩,Z5173⟩⟩,⟨⟨⟨Z618,Z5408,Z618,Z618⟩,⟨(R u96 Z1606 96),Z6408,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2407 48),(R Z7049 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3394⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5650,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1899,Z6602,Z1899,Z1899⟩,⟨(R Z2679 u115 115),(R Z7262 u74 74),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3863⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5833,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u112 Z2070 112),(R (R Z6761 u68 68) u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7604,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,Z5053⟩,⟨⟨(R u96 Z1458 96),(R Z6074 u70 70),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2269 112),(R Z6894 u70 70),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7776,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,Z5222⟩⟩⟩,⟨⟨⟨⟨Z261,Z5260,Z261,Z261⟩,⟨(R Z1513 u85 85),Z6138,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2314,(R Z6943 u70 70),Z2314,Z2314⟩,(R u54 Z3166 54)⟩,⟨⟨Z679,Z5495,Z679,Z679⟩,⟨(R u96 Z1655 96),Z6448,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2466 48),(R Z7133 u98 98),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3536⟩,⟨⟨Z1095,Z5723,Z1095,Z1095⟩,⟨(R (R (R Z1976 u70 70) u98 98) u118 118),Z6689,(R (R (R Z1976 u70 70) u98 98) u118 118),(R (R (R Z1976 u70 70) u98 98) u118 118)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z7437,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z4754⟩,⟨⟨Z1340,Z5883,Z1340,Z1340⟩,⟨Z2138,(R (R Z6829 u68 68) u98 98),Z2138,Z2138⟩,⟨Z3005,Z7697,Z3005,Z3005⟩,Z5083⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5298,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1546 96),(R Z6202 u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2343,(R (R Z6992 u70 70) u98 98),Z2343,Z2343⟩,Z3228⟩,⟨⟨(R u75 Z768 75),Z5543,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6535 u98 98),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2485 112),(R Z7189 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3656⟩,⟨⟨Z1184,Z5751,Z1184,Z1184⟩,⟨Z2013,(R (R Z6723 u68 68) u70 70),Z2013,Z2013⟩,⟨(R u54 Z2841 54),Z7460,(R u54 Z2841 54),(R u54 Z2841 54)⟩,Z4799⟩,⟨⟨(R u75 Z1394 75),(R Z5980 u68 68),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R (R Z2186 u74 74) u98 98),(R Z6849 u68 68),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨(R Z3047 u115 115),(R Z7739 u98 98),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z5140⟩⟩,⟨⟨⟨(R u75 Z548 75),Z5374,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1578 32),Z6325,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2377 112),(R Z7014 u70 70),(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u82 (R u66 Z925 66) 82),Z5582,(R u82 (R u66 Z925 66) 82),(R u82 (R u66 Z925 66) 82)⟩,⟨(R Z1865 u98 98),Z6573,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z7241 u74 74),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z3762⟩,⟨⟨(R u32 Z1221 32),Z5787,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2035 48),(R Z6745 u68 68),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2934 113),(R Z7590 u98 98),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4916⟩,⟨⟨(R u32 Z1431 32),(R Z6030 u70 70),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u75 Z2233 75),(R Z6868 u68 68),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3087,(R Z7758 u98 98),Z3087,Z3087⟩,Z5184⟩⟩,⟨⟨⟨Z634,Z5413,Z634,Z634⟩,⟨(R u32 Z1629 32),Z6413,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2411 48),Z7079,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3433⟩,⟨⟨Z1009,Z5669,Z1009,Z1009⟩,⟨(R (R Z1920 u69 69) u97 97),Z6616,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z7266 u74 74),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z3875⟩,⟨⟨Z1284,Z5848,Z1284,Z1284⟩,⟨(R u112 Z2076 112),(R (R Z6783 u68 68) u98 98),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2983,Z7610,Z2983,Z2983⟩,Z5059⟩,⟨⟨(R u21 Z1475 21),(R Z6079 u70 70),(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u112 Z2279 112),(R (R Z6904 u70 70) u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3140,Z7781,Z3140,Z3140⟩,Z5232⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5240,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1482,(R Z6094 u70 70),Z1482,Z1482⟩,⟨(R u112 Z2287 112),(R (R Z6911 u70 70) u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3147,Z7792,Z3147,Z3147⟩⟩,⟨⟨Z654,Z5429,Z654,Z654⟩,⟨(R u96 Z1644 96),Z6422,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2431 112),Z7100,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3452⟩,⟨⟨(R u82 Z1019 82),Z5703,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u54 Z1930 54),Z6637,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R Z7279 u74 74),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩,Z3880⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z5856,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z6791 u68 68),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2988,Z7617,Z2988,Z2988⟩,Z5064⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5265,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R Z1518 u85 85),Z6156,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2327,(R Z6964 u70 70),Z2327,Z2327⟩,Z3191⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z5505,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6498,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2474 112),Z7138,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3589⟩,⟨⟨Z1148,Z5738,Z1148,Z1148⟩,⟨Z1989,Z6704,Z1989,Z1989⟩,⟨Z2822,(R Z7447 u98 98),Z2822,Z2822⟩,Z4763⟩,⟨⟨Z1360,Z5938,Z1360,Z1360⟩,⟨Z2145,(R Z6836 u68 68),Z2145,Z2145⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7704,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,Z5103⟩⟩,⟨⟨⟨Z375,Z5307,Z375,Z375⟩,⟨(R u96 Z1557 96),Z6298,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2349 48),(R (R Z6998 u70 70) u98 98),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3236⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5563,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1820,(R Z6541 u98 98),Z1820,Z1820⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R Z7199 u74 74),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3708⟩,⟨⟨(R Z1195 u85 85),Z5765,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2019,(R (R Z6730 u68 68) u70 70),Z2019,Z2019⟩,⟨Z2885,Z7475,Z2885,Z2885⟩,Z4805⟩,⟨⟨(R u75 Z1402 75),(R Z5994 u68 68),(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2201,(R Z6855 u68 68),Z2201,Z2201⟩,⟨Z3054,(R Z7745 u98 98),Z3054,Z3054⟩,Z5145⟩⟩,⟨⟨⟨(R u75 (R Z563 u67 67) 75),Z5386,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u96 Z1599 96),Z6338,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2388 112),(R Z7024 u70 70),(R u112 Z2388 112),(R u112 Z2388 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z936,Z5608,Z936,Z936⟩,⟨(R (R Z1870 u68 68) u98 98),Z6588,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨Z2672,(R (R Z7251 u74 74) u98 98),Z2672,Z2672⟩,Z3831⟩,⟨⟨(R u96 Z1241 96),Z5807,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2048 48),(R (R Z6753 u68 68) u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2946,(R Z7596 u98 98),Z2946,Z2946⟩,Z4934⟩,⟨⟨(R u96 Z1445 96),(R (R Z6061 u70 70) u98 98),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2249 48),(R Z6881 u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3105,(R Z7767 u98 98),Z3105,Z3105⟩,Z5197⟩⟩⟩,⟨⟨⟨⟨(R u3 Z147 3),Z5245,(R u3 Z147 3),(R u3 Z147 3)⟩,⟨(R u21 Z1486 21),Z6118,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2305,(R Z6933 u70 70),Z2305,Z2305⟩,⟨Z3154,Z7797,Z3154,Z3154⟩⟩,⟨⟨(R Z668 u69 69),Z5464,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1648 96),Z6435,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2435 112),(R Z7118 u98 98),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3460⟩,⟨⟨(R u82 Z1030 82),Z5708,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u54 Z1936 54),Z6648,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2787,Z7414,Z2787,Z2787⟩,Z3884⟩,⟨⟨Z1311,Z5863,Z1311,Z1311⟩,⟨Z2121,(R Z6810 u68 68),Z2121,Z2121⟩,⟨Z2993,(R Z7689 u98 98),Z2993,Z2993⟩,Z5068⟩⟩,⟨⟨⟨Z308,Z5277,Z308,Z308⟩,⟨(R u32 Z1523 32),Z6164,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2333,(R (R Z6982 u70 70) u98 98),Z2333,Z2333⟩,(R Z3210 u118 118)⟩,⟨⟨Z740,Z5526,Z740,Z740⟩,⟨Z1765,Z6508,Z1765,Z1765⟩,⟨(R u112 Z2478 112),Z7144,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3614⟩,⟨⟨(R u21 Z1160 21),Z5743,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1993,(R (R Z6713 u68 68) u70 70),Z1993,Z1993⟩,⟨Z2833,(R Z7452 u98 98),Z2833,Z2833⟩,Z4775⟩,⟨⟨Z1375,(R (R Z5956 u68 68) u70 70),Z1375,Z1375⟩,⟨Z2156,(R (R Z6841 u68 68) u98 98),Z2156,Z2156⟩,⟨Z3028,Z7712,Z3028,Z3028⟩,Z5110⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u70 70),Z5353,(R (R Z400 u68 68) u70 70),(R (R Z400 u68 68) u70 70)⟩,⟨(R u96 Z1561 96),(R Z6310 u98 98),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2359 48),(R Z7002 u70 70),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3259⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5570,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1831,(R Z6556 u98 98),Z1831,Z1831⟩,⟨Z2628,(R Z7220 u74 74),Z2628,Z2628⟩,Z3738⟩,⟨⟨(R Z1200 u85 85),Z5775,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2024,(R Z6737 u68 68),Z2024,Z2024⟩,⟨(R Z2892 u118 118),Z7579,(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z4817⟩,⟨⟨Z1408,(R Z6004 u68 68),Z1408,Z1408⟩,⟨Z2223,(R Z6860 u68 68),Z2223,Z2223⟩,⟨Z3061,(R Z7750 u98 98),Z3061,Z3061⟩,Z5152⟩⟩,⟨⟨⟨(R Z590 u11 11),Z5394,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1603 96),Z6346,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2403 48),(R Z7044 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3337⟩,⟨⟨Z967,Z5647,Z967,Z967⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6598,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R Z2676 u115 115),(R Z7257 u74 74),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3860⟩,⟨⟨(R u96 Z1247 96),Z5814,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2064 112),(R (R Z6757 u68 68) u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2965,Z7601,Z2965,Z2965⟩,Z4992⟩,⟨⟨(R u96 Z1452 96),(R Z6068 u70 70),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2259 48),(R Z6890 u70 70),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3121,Z7772,Z3121,Z3121⟩,Z5217⟩⟩⟩,⟨⟨⟨⟨Z158,Z5256,Z158,Z158⟩,⟨Z1504,Z6128,Z1504,Z1504⟩,⟨Z2311,(R Z6939 u70 70),Z2311,Z2311⟩,⟨Z3158,Z7819,Z3158,Z3158⟩⟩,⟨⟨Z676,Z5479,Z676,Z676⟩,⟨(R u96 Z1652 96),Z6440,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2458 48),(R Z7129 u98 98),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3510⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5720,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R (R Z1971 u98 98) u118 118),Z6668,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨Z2807,Z7420,Z2807,Z2807⟩,Z4741⟩,⟨⟨(R Z1333 u18 18),Z5869,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6815 u68 68),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2997,(R Z7694 u98 98),Z2997,Z2997⟩,Z5072⟩⟩,⟨⟨⟨Z346,Z5289,Z346,Z346⟩,⟨(R u32 Z1533 32),(R Z6190 u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2340,(R Z6988 u70 70),Z2340,Z2340⟩,Z3224⟩,⟨⟨(R u75 Z761 75),Z5537,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u3 Z1783 3),Z6528,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u112 Z2482 112),Z7155,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3618⟩,⟨⟨Z1173,Z5747,Z1173,Z1173⟩,⟨Z2007,(R (R Z6720 u68 68) u70 70),Z2007,Z2007⟩,⟨(R Z2838 u115 115),Z7457,(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z4782⟩,⟨⟨Z1388,(R Z5977 u68 68),Z1388,Z1388⟩,⟨(R Z2183 u98 98),(R (R Z6846 u68 68) u98 98),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3037,(R Z7735 u98 98),Z3037,Z3037⟩,Z5127⟩⟩,⟨⟨⟨Z475,Z5371,Z475,Z475⟩,⟨(R u32 Z1575 32),Z6318,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2364 48),(R Z7009 u70 70),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3264⟩,⟨⟨(R u82 Z922 82),Z5577,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1840,(R Z6567 u98 98),Z1840,Z1840⟩,⟨Z2648,(R Z7226 u74 74),Z2648,Z2648⟩,Z3759⟩,⟨⟨(R u32 Z1212 32),Z5784,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2028,(R Z6741 u68 68),Z2028,Z2028⟩,⟨(R u113 Z2928 113),Z7586,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4900⟩,⟨⟨(R u32 Z1425 32),(R Z6024 u68 68),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2229,(R Z6865 u68 68),Z2229,Z2229⟩,⟨Z3078,(R Z7755 u98 98),Z3078,Z3078⟩,Z5178⟩⟩,⟨⟨⟨Z621,Z5409,Z621,Z621⟩,⟨(R u96 Z1607 96),(R Z6409 u98 98),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2408 48),(R Z7050 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3395⟩,⟨⟨Z989,Z5658,Z989,Z989⟩,⟨Z1900,Z6604,Z1900,Z1900⟩,⟨(R u113 Z2718 113),(R Z7263 u74 74),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3864⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5836,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u112 Z2071 112),(R (R Z6762 u68 68) u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7605,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,Z5054⟩,⟨⟨Z1466,(R Z6076 u70 70),Z1466,Z1466⟩,⟨(R u112 Z2273 112),(R Z6895 u70 70),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7778,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,Z5224⟩⟩⟩,⟨⟨⟨⟨Z262,Z5261,Z262,Z262⟩,⟨(R Z1514 u85 85),Z6140,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2315,(R Z6945 u70 70),Z2315,Z2315⟩,(R u54 Z3167 54)⟩,⟨⟨Z694,Z5496,Z694,Z694⟩,⟨(R u96 Z1656 96),(R Z6493 u98 98),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2467 48),(R Z7134 u98 98),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3540⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),Z5727,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨Z1977,Z6692,Z1977,Z1977⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z7438,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,Z4757⟩,⟨⟨(R u82 Z1342 82),(R Z5887 u74 74),(R u82 Z1342 82),(R u82 Z1342 82)⟩,⟨Z2139,(R Z6830 u68 68),Z2139,Z2139⟩,⟨Z3006,Z7698,Z3006,Z3006⟩,Z5091⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5303,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1547 96),(R Z6208 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2344,(R (R Z6993 u70 70) u98 98),Z2344,Z2344⟩,Z3229⟩,⟨⟨Z774,Z5547,Z774,Z774⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6536 u98 98),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2487 112),(R (R Z7192 u74 74) u98 98),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3680⟩,⟨⟨Z1191,Z5757,Z1191,Z1191⟩,⟨Z2014,(R (R Z6724 u68 68) u70 70),Z2014,Z2014⟩,⟨(R u54 Z2852 54),Z7461,(R u54 Z2852 54),(R u54 Z2852 54)⟩,Z4800⟩,⟨⟨Z1397,(R Z5985 u68 68),Z1397,Z1397⟩,⟨(R (R Z2187 u74 74) u98 98),(R Z6850 u68 68),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨(R Z3049 u115 115),(R Z7740 u98 98),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z5141⟩⟩,⟨⟨⟨(R u75 Z557 75),Z5376,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1579 32),Z6326,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2378 112),(R Z7016 u70 70),(R u112 Z2378 112),(R u112 Z2378 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u82 Z927 82),Z5584,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R (R Z1866 u68 68) u98 98),Z6574,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z7242 u74 74),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z3763⟩,⟨⟨(R u96 Z1229 96),Z5792,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2038 48),(R Z6746 u68 68),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2936 113),(R Z7591 u98 98),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4926⟩,⟨⟨(R u32 Z1432 32),(R (R Z6036 u70 70) u74 74),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u75 Z2235 75),(R Z6870 u68 68),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3100,(R Z7763 u98 98),Z3100,Z3100⟩,Z5185⟩⟩,⟨⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5414,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1631 32),Z6414,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R Z2427 u175 175),Z7096,(R Z2427 u175 175),(R Z2427 u175 175)⟩,Z3434⟩,⟨⟨Z1014,Z5679,Z1014,Z1014⟩,⟨(R (R Z1922 u69 69) u97 97),Z6620,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u54 Z2748 54),(R Z7269 u74 74),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z3876⟩,⟨⟨Z1287,Z5849,Z1287,Z1287⟩,⟨Z2083,(R Z6784 u68 68),Z2083,Z2083⟩,⟨Z2984,Z7611,Z2984,Z2984⟩,Z5060⟩,⟨⟨Z1476,(R Z6080 u70 70),Z1476,Z1476⟩,⟨(R u112 Z2280 112),(R (R Z6906 u70 70) u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3141,Z7783,Z3141,Z3141⟩,Z5233⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25088 ok25088)
