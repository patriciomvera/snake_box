import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s41067 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326211) (lf 7305604284502109274124) (lf 90117)) (node (lf 12819226791) (lf 6862891436130552741904) (lf 9002956961756329164850) (lf 12819226791)) (node (lf 50033081294923) (lf 7379508371979579588652) (lf 50033081294923) (lf 50033081294923)) (node (lf 1056857) (lf 909815644810723340) (lf 1056857) (lf 1056857))) (node (node (lf 783713206245908614) (lf 3277107) (lf 7748326143371455447054) (lf 783713206245908614)) (node (lf 11437260579666835947558) (lf 7822230218754297856024) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 122609439662223) (lf 7527109350565335220276) (lf 122609439662223) (lf 122609439662223)) (node (lf 9150666052579048063176) (lf 945846087204503585) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 102265185861787) (lf 3408225) (lf 7453232287984164061210) (lf 102265185861787)) (node (lf 8389107741) (lf 9150566931048665137180) (lf 8389107741) (lf 8389107741)) (node (lf 52232641470535) (lf 8043699252721969889338) (lf 52232641470535) (lf 52232641470535)) (node (lf 1675405039931916340) (lf 1044946175029739594) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 100617059377319) (lf 918813493921341456) (lf 9076689887159191650340) (lf 100617059377319)) (node (lf 1728707) (lf 7600869298665473605672) (lf 1728707) (lf 1728707)) (node (lf 122610245066907) (lf 9372062999808240975958) (lf 122610245066907) (lf 122610245066907)) (node (lf 68727732002875) (lf 134151425392676) (lf 68727732002875) (lf 68727732002875)))) (node (node (node (lf 1351813) (lf 3440913) (lf 7231871351402665394188) (lf 1351813)) (node (lf 16174686383) (lf 7600959357463881646096) (lf 9002920942854914785348) (lf 16174686383)) (node (lf 113263389532354) (lf 9371783753541599313964) (lf 113263389532354) (lf 113263389532354)) (node (lf 2105553) (lf 1157516373229092878) (lf 2105553) (lf 2105553))) (node (node (lf 12147957893) (lf 3473729) (lf 9076545759876487626766) (lf 12147957893)) (node (lf 3825655849) (lf 9371900836136794882072) (lf 3825655849) (lf 3825655849)) (node (lf 14027448521) (lf 9371864822732938641460) (lf 14027448521) (lf 14027448521)) (node (lf 16980222125) (lf 1157536166049300518) (lf 16980222125) (lf 16980222125))) (node (node (lf 1302559) (lf 3391851) (lf 8560172040397571784730) (lf 1302559)) (node (lf 4228309023) (lf 6863008537417445982238) (lf 4228309023) (lf 4228309023)) (node (lf 16577650899) (lf 9298276008120105762874) (lf 16577650899) (lf 16577650899)) (node (lf 69827109511255) (lf 1126027458849489000) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 128104984289445) (lf 878304192522305566) (lf 9224480012531250675748) (lf 128104984289445)) (node (lf 117111747289221) (lf 8855274917277769089064) (lf 117111747289221) (lf 117111747289221)) (node (lf 6241869901) (lf 9396297740) (lf 6241869901) (lf 6241869901)) (node (lf 140204578660539) (lf 127555295051826) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 42334217674763) (lf 3522845) (lf 7305793435686459179020) (lf 42334217674763)) (node (lf 102266796671155) (lf 6346436649659320827928) (lf 9076707920249398837318) (lf 102266796671155)) (node (lf 14832738507) (lf 8043735273822407524396) (lf 14832738507) (lf 14832738507)) (node (lf 15638241445) (lf 1107963582316724238) (lf 15638241445) (lf 15638241445))) (node (node (lf 14429659271) (lf 3424585) (lf 7453376396575170412558) (lf 14429659271)) (node (lf 12416524441) (lf 9297870667660967264284) (lf 12416524441) (lf 12416524441)) (node (lf 133605361377491) (lf 7527109351664846848054) (lf 133605361377491) (lf 133605361377491)) (node (lf 139654084739278) (lf 1157540564901183538) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 270361) (lf 3277175) (lf 9224416956638909235226) (lf 270361)) (node (lf 516153) (lf 8043681222930297585694) (lf 516153) (lf 516153)) (node (lf 8120901657) (lf 9371909869724328706120) (lf 8120901657) (lf 8120901657)) (node (lf 136905775308983) (lf 135249326424076) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1351112876781576228) (lf 900818886352986164) (lf 7748524314949199642662) (lf 1351112876781576228)) (node (lf 113812943986823) (lf 9150503887250951602216) (lf 113812943986823) (lf 113812943986823)) (node (lf 16980353229) (lf 11946696754) (lf 16980353229) (lf 16980353229)) (node (lf 16980549853) (lf 137452242026566) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 918828891648401540) (lf 3326247) (lf 9076707888363561631756) (lf 918828891648401540)) (node (lf 134702591025331) (lf 7822194189957278826520) (lf 9076843030437243453514) (lf 134702591025331)) (node (lf 12322848423588720623686) (lf 7527172397661583638574) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 15503777959) (lf 1157562553523453978) (lf 15503777959) (lf 15503777959))) (node (node (lf 1777817) (lf 3539279) (lf 9076897040647423164430) (lf 1777817)) (node (lf 12819325083) (lf 7379535384781250838556) (lf 12819325083) (lf 12819325083)) (node (lf 119311307530437) (lf 9298122883533751631926) (lf 119311307530437) (lf 119311307530437)) (node (lf 16846332147) (lf 1157560357318737988) (lf 16846332147) (lf 16846332147))) (node (node (lf 99517413531813) (lf 3506557) (lf 7748434241857140441124) (lf 99517413531813)) (node (lf 2105533) (lf 7600833269868454576168) (lf 2105533) (lf 2105533)) (node (lf 52232909905947) (lf 9150666037728258162766) (lf 52232909905947) (lf 52232909905947)) (node (lf 113643749955257345633878072) (lf 97866870046746) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 34637770711055) (lf 1144026463994478627) (lf 7453367409167124955186) (lf 34637770711055)) (node (lf 12101532535098593321030) (lf 8855419032465845207080) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 17114587355) (lf 17248977012) (lf 17114587355) (lf 17114587355)) (node (lf 1056893) (lf 5682236762817187397644) (lf 1056893) (lf 1056893))))) (node (node (node (node (lf 1161964990027087876) (lf 3482023) (lf 9076491715581447454732) (lf 1161964990027087876)) (node (lf 3288719401) (lf 6862900443329807499280) (lf 9224416969833048768562) (lf 3288719401)) (node (lf 50032947060747) (lf 7896017206044386557996) (lf 50032947060747) (lf 50032947060747)) (node (lf 1827037) (lf 1157552656979132428) (lf 1827037) (lf 1827037))) (node (node (lf 927837191354310790) (lf 3424565) (lf 6125057700878335901710) (lf 927837191354310790)) (node (lf 135802102669491) (lf 7896026202248525037592) (lf 135802102669491) (lf 135802102669491)) (node (lf 1712209) (lf 8043618184630142189620) (lf 1712209) (lf 1712209)) (node (lf 9150666052579047833768) (lf 1157559255659610148) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 119859250970779) (lf 3514795) (lf 9076545766473557393434) (lf 119859250970779)) (node (lf 16980091067) (lf 9372062967922403770396) (lf 16980091067) (lf 16980091067)) (node (lf 12618104422856315822162) (lf 8043735281518988918842) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 139104933028053) (lf 1157560357721391178) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1035923583082487942) (lf 981868287690563608) (lf 9002920925262728740900) (lf 1035923583082487942)) (node (lf 46734143692805) (lf 9371756729744811786280) (lf 46734143692805) (lf 46734143692805)) (node (lf 138003407855819) (lf 9372026973210245202010) (lf 138003407855819) (lf 138003407855819)) (node (lf 69827243499579) (lf 107763280150566) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 11208351879) (lf 3375385) (lf 8560036924712169029644) (lf 11208351879)) (node (lf 16174686377) (lf 8043744265628499492880) (lf 9002956971651933814852) (lf 16174686377)) (node (lf 44535388921925) (lf 7896107278036934131756) (lf 44535388921925) (lf 44535388921925)) (node (lf 876579) (lf 882794047180668942) (lf 876579) (lf 876579))) (node (node (lf 14295474309) (lf 3178821) (lf 7453286324582622838798) (lf 14295474309)) (node (lf 3825639449) (lf 6198817663272125448220) (lf 3825639449) (lf 3825639449)) (node (lf 16174948557) (lf 9298086853637220974644) (lf 16174948557) (lf 16174948557)) (node (lf 138554572898476) (lf 1157560355305472038) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 10551960982613844549658) (lf 3375473) (lf 7748524308352129875994) (lf 10551960982613844549658)) (node (lf 8523341855) (lf 7379535385880762466334) (lf 8523341855) (lf 8523341855)) (node (lf 16577650887) (lf 9150503904843137646664) (lf 16577650887) (lf 16577650887)) (node (lf 1684415537923154006) (lf 1157562559697469558) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1044931881915957412) (lf 981891931754414110) (lf 7748434242956652068902) (lf 1044931881915957412)) (node (lf 8412634141899923931268) (lf 7527172394363048755240) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8389369941) (lf 9530515470) (lf 8389369941) (lf 8389369941)) (node (lf 1144052860663316666) (lf 108864805060676) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 42334217707533) (lf 3490079) (lf 9002893890470824935436) (lf 42334217707533)) (node (lf 133053390700723) (lf 7379454317788934766616) (lf 9076743949046417866822) (lf 133053390700723)) (node (lf 14832738501) (lf 9371927868729675431980) (lf 14832738501) (lf 14832738501)) (node (lf 16443547845) (lf 1157516374034399258) (lf 16443547845) (lf 16443547845))) (node (node (lf 14429905055) (lf 3195211) (lf 9076689875064563744782) (lf 14429905055)) (node (lf 67624059232307) (lf 9150341751067296202780) (lf 67624059232307) (lf 67624059232307)) (node (lf 1089990970819895490) (lf 9150422830154240180278) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 139653413453998) (lf 1157562555134066738) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 1319065) (lf 3424633) (lf 6567788577942053109796) (lf 1319065)) (node (lf 466993) (lf 8043735266125826129950) (lf 466993) (lf 466993)) (node (lf 14564384921) (lf 9371927884122838220872) (lf 14564384921) (lf 14564384921)) (node (lf 135805189939383) (lf 91268994875406) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 11879686285) (lf 981891933365026870) (lf 9002920926362240368678) (lf 11879686285)) (node (lf 8486466157489772093634) (lf 8855364989270316662824) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 6376087639) (lf 13288874054) (lf 6376087639) (lf 6376087639)) (node (lf 115457138711704186634616894) (lf 135253487173706) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 25840603766799) (lf 3440941) (lf 9076743917160580661260) (lf 25840603766799)) (node (lf 12148170917) (lf 6715398552731947221016) (lf 9224480033421971603530) (lf 12148170917)) (node (lf 14027448523) (lf 9150485876150976970798) (lf 14027448523) (lf 14027448523)) (node (lf 62129453998121) (lf 1157516374705487908) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 50029859676187) (lf 3277139) (lf 6567779565245240213530) (lf 50029859676187)) (node (lf 138001260109979) (lf 8855274910680699322396) (lf 138001260109979) (lf 138001260109979)) (node (lf 14832804051) (lf 9150666024534118629430) (lf 14832804051) (lf 14832804051)) (node (lf 16577880275) (lf 1157536168196784198) (lf 16577880275) (lf 16577880275))) (node (node (lf 125906229502117) (lf 3408255) (lf 9224173767756588924964) (lf 125906229502117)) (node (lf 1450145) (lf 7379481348182792060968) (lf 1450145) (lf 1450145)) (node (lf 50033349713947) (lf 9372081009808703979598) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905641238745) (lf 115459056353306) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1360121175547961358) (lf 1144031961552699427) (lf 9076680887656518287410) (lf 1360121175547961358)) (node (lf 128106595147973) (lf 9150666016837537234984) (lf 128106595147973) (lf 128106595147973)) (node (lf 14967038111) (lf 17249026170) (lf 14967038111) (lf 14967038111)) (node (lf 2105597) (lf 7231763265011608305676) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 13020217476) (lf 3178765) (lf 7305649320498383061004) (lf 13020217476)) (node (lf 3288702993) (lf 7379472327789397770256) (lf 7453376426261984362564) (lf 3288702993)) (node (lf 58829979607051) (lf 7822239236948668891180) (lf 58829979607051) (lf 58829979607051)) (node (lf 1826977) (lf 1157559254048997388) (lf 1826977) (lf 1826977))) (node (node (lf 10035389090458612408334) (lf 3522871) (lf 7748371179367729233934) (lf 10035389090458612408334)) (node (lf 12282388647) (lf 8043618169236979400728) (lf 12282388647) (lf 12282388647)) (node (lf 5436465169) (lf 7822320306140008218676) (lf 5436465169) (lf 5436465169)) (node (lf 16980517093) (lf 1157562554194542628) (lf 16980517093) (lf 16980517093))) (node (node (lf 10478020867438799962124) (lf 3228003) (lf 7748434236359582302234) (lf 10478020867438799962124)) (node (lf 12684992669) (lf 8043537107742221467678) (lf 12684992669) (lf 12684992669)) (node (lf 14564384979) (lf 9298122885732774887482) (lf 14564384979) (lf 14564384979)) (node (lf 139104664461493) (lf 1098993768604794962) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 26940786663461) (lf 783712101566103580) (lf 9002956954059747770404) (lf 26940786663461)) (node (lf 11953868501719538221060) (lf 7822239234749645635624) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9224371956933029675210) (lf 9298276037806919712880) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13946306040904549089338) (lf 127554489745446) (lf 13946306040904549089338) (lf 13946306040904549089338)))) (node (node (node (lf 13356032135) (lf 3490073) (lf 7231925394598193938444) (lf 13356032135)) (node (lf 11289668611578937106466) (lf 5829873772398985314328) (lf 9076843027138708570180) (lf 11289668611578937106466)) (node (lf 12249052440094493458444) (lf 7822338316140471222316) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1876163) (lf 891790800202547214) (lf 1876163) (lf 1876163))) (node (node (lf 116558702772356) (lf 3293509) (lf 9076599803072016171022) (lf 116558702772356)) (node (lf 8120639513) (lf 7379409283991684235292) (lf 8120639513) (lf 8120639513)) (node (lf 1728595) (lf 8043744285419708792884) (lf 1728595) (lf 1728595)) (node (lf 16175128751) (lf 891810591411847218) (lf 16175128751) (lf 16175128751))) (node (node (lf 12819095707) (lf 3482023) (lf 9224263834251578359834) (lf 12819095707)) (node (lf 17114325179) (lf 8043618172535514284062) (lf 17114325179) (lf 17114325179)) (node (lf 5973401673) (lf 9150512912042392404040) (lf 5973401673) (lf 5973401673)) (node (lf 140204444672243) (lf 91268860657676) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 12550791341) (lf 1080956277062393896) (lf 9224173768856100552742) (lf 12550791341)) (node (lf 47834058006599) (lf 8043681228427855724584) (lf 47834058006599) (lf 47834058006599)) (node (lf 8389369885) (lf 10335821850) (lf 8389369885) (lf 8389369885)) (node (lf 68727732084829) (lf 134153572876356) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 95117487743109) (lf 3260709) (lf 7748524300655548481548) (lf 95117487743109)) (node (lf 64324987412517) (lf 7895963151853741735960) (lf 9224416980828165046342) (lf 64324987412517)) (node (lf 8117504253868195217548) (lf 7527082325669036064814) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577798375) (lf 1157533966220705818) (lf 16577798375) (lf 16577798375))) (node (node (lf 117659959279768) (lf 3342667) (lf 9002920913168100835342) (lf 117659959279768)) (node (lf 67623924949019) (lf 9297933718055750565916) (lf 67623924949019) (lf 67623924949019)) (node (lf 51132995625029) (lf 8043681236124437119030) (lf 51132995625029) (lf 51132995625029)) (node (lf 13577380161131920359472) (lf 1157536168062566468) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 417827) (lf 3219847) (lf 7748380198661611896868) (lf 417827)) (node (lf 1564861) (lf 9150566932148176764958) (lf 1564861) (lf 1564861)) (node (lf 16711885001) (lf 9372062992111659581512) (lf 16711885001) (lf 16711885001)) (node (lf 9150697582724241866934) (lf 111060204470286) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1417381) (lf 918836583665786938) (lf 9224317884044176670758) (lf 1417381)) (node (lf 8486466157489704943750) (lf 7896161319033439420456) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6376054863) (lf 13557047370) (lf 6376054863) (lf 6376054863)) (node (lf 140204578889919) (lf 135254024044626) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 9961593097067841052682) (lf 3359023) (lf 9224416948942327840780) (lf 9961593097067841052682)) (node (lf 12685058213) (lf 7600842268271616311320) (lf 9224471030620763357266) (lf 12685058213)) (node (lf 14027448463) (lf 9150666020136072118318) (lf 14027448463) (lf 14027448463)) (node (lf 1621357445551554600) (lf 1157522971775352868) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 50031738707979) (lf 3424597) (lf 7748371185964799000602) (lf 50031738707979)) (node (lf 4094124077) (lf 7527172387765978988572) (lf 4094124077) (lf 4094124077)) (node (lf 14564368581) (lf 9372080996614564446262) (lf 14564368581) (lf 14564368581)) (node (lf 16309182643) (lf 1044943973859000390) (lf 16309182643) (lf 16309182643))) (node (node (lf 1026919682362613892) (lf 3539327) (lf 8560172045895129923620) (lf 1026919682362613892)) (node (lf 1597507) (lf 7895990182247599030312) (lf 1597507) (lf 1597507)) (node (lf 121510733439179) (lf 9372062998708729348180) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445854497302812229816) (lf 137449289236506) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 11879702671) (lf 1144034160575987747) (lf 9002902918560800620594) (lf 11879702671)) (node (lf 128107668906181) (lf 9372062974519473537064) (lf 128107668906181) (lf 128107668906181)) (node (lf 778333) (lf 738678858970333196) (lf 778333) (lf 778333)) (node (lf 3187075) (lf 8559928838321111941132) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 4630814725) (lf 3293455) (lf 9002749775282748817420) (lf 4630814725)) (node (lf 7583703057) (lf 7379517363785671557136) (lf 9076689904751377694788) (lf 7583703057)) (node (lf 99740291233316286277107722) (lf 7527109346167288709164) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1810593) (lf 1157562552583929868) (lf 1810593) (lf 1810593))) (node (node (lf 936845490254913678) (lf 3350935) (lf 7305658328797149446158) (lf 936845490254913678)) (node (lf 16577388711) (lf 7822320290746845429784) (lf 16577388711) (lf 16577388711)) (node (lf 7583965257) (lf 7600977391653600460852) (lf 7583965257) (lf 7583965257)) (node (lf 16174915757) (lf 882796797234806822) (lf 16174915757) (lf 16174915757))) (node (node (lf 10537361549) (lf 3178857) (lf 9224173762259030786074) (lf 10537361549)) (node (lf 4228341807) (lf 6862972508620426952734) (lf 4228341807) (lf 4228341807)) (node (lf 122609976631495) (lf 9298140900131284402234) (lf 122609976631495) (lf 122609976631495)) (node (lf 9150688575524852891828) (lf 1157562557281550418) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 89464347826477860678582308) (lf 981870486713819164) (lf 9076843009546522525732) (lf 89464347826477860678582308)) (node (lf 112713432342661) (lf 9371765736944066543656) (lf 112713432342661) (lf 112713432342661)) (node (lf 9224362949183415074970) (lf 88520082333708) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 139105067229403) (lf 107764085456946) (lf 139105067229403) (lf 139105067229403)))) (node (node (node (lf 1812062219) (lf 3326235) (lf 8560090967907697573900) (lf 1812062219)) (node (lf 102816619602099) (lf 9371648634557661675544) (lf 9224480030123436720196) (lf 102816619602099)) (node (lf 114912724082829) (lf 7822347323339725979692) (lf 114912724082829) (lf 114912724082829)) (node (lf 133056343867586) (lf 1157540562485264398) (lf 133056343867586) (lf 133056343867586))) (node (node (lf 10671562887) (lf 3227975) (lf 7748515294555805351950) (lf 10671562887)) (node (lf 16711622839) (lf 7895918118056491204636) (lf 16711622839) (lf 16711622839)) (node (lf 1522266157712302146) (lf 9372026952319524274228) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 17114652879) (lf 909824989921361970) (lf 17114652879) (lf 17114652879))) (node (node (lf 8191210140627843104910) (lf 3277173) (lf 9076743924857162055706) (lf 8191210140627843104910)) (node (lf 12819226783) (lf 9371783745845017919518) (lf 12819226783) (lf 12819226783)) (node (lf 8120901717) (lf 8043744296414825070664) (lf 8120901717) (lf 8120901717)) (node (lf 140204444672215) (lf 111060070252556) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1523884) (lf 918829986596020270) (lf 9002893904764476096550) (lf 1523884)) (node (lf 1468220762355195970) (lf 7600977385056530694184) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 14832853149) (lf 17248321572) (lf 14832853149) (lf 14832853149)) (node (lf 14020102025499227422780) (lf 115462009143366) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 112711552835717) (lf 3211559) (lf 9224263826554996965388) (lf 112711552835717)) (node (lf 11363716799950966136882) (lf 6715389545532692463640) (lf 8560235117180634153034) (lf 11363716799950966136882)) (node (lf 44535523106831) (lf 7379517380278345973806) (lf 44535523106831) (lf 44535523106831)) (node (lf 1892551) (lf 1157552657918656538) (lf 1892551) (lf 1892551))) (node (node (lf 1261056277933719577) (lf 3539277) (lf 9076743918260092289038) (lf 1261056277933719577)) (node (lf 138001394393267) (lf 6863008536317934354460) (lf 138001394393267) (lf 138001394393267)) (node (lf 64327672045637) (lf 9371864823832450269238) (lf 64327672045637) (lf 64327672045637)) (node (lf 16175145137) (lf 1157552660737228868) (lf 16175145137) (lf 16175145137))) (node (node (lf 10773132750418941878306) (lf 3391869) (lf 9224119724561060380708) (lf 10773132750418941878306)) (node (lf 2105535) (lf 9372062969021915398174) (lf 2105535) (lf 2105535)) (node (lf 51133398278171) (lf 9372062994310682837068) (lf 51133398278171) (lf 51133398278171)) (node (lf 66528440393833) (lf 135249460641806) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11611185293) (lf 1080973869248479299) (lf 9076897053841562697766) (lf 11611185293)) (node (lf 57729259987013) (lf 8043744278822639026216) (lf 57729259987013) (lf 57729259987013)) (node (lf 6375989279) (lf 15570108449) (lf 6375989279) (lf 6375989279)) (node (lf 17114783935) (lf 137454523727976) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 113811198713999) (lf 3506479) (lf 6125012664882062114830) (lf 113811198713999)) (node (lf 1499191) (lf 6862999526919656341528) (lf 9224480056511715786868) (lf 1499191)) (node (lf 14966972619) (lf 6863008549512073887796) (lf 14966972619) (lf 14966972619)) (node (lf 136904835899593) (lf 1157533966891794468) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 102815008792731) (lf 3539287) (lf 9224110711864247484442) (lf 102815008792731)) (node (lf 4094074909) (lf 8043708243428550230044) (lf 4094074909) (lf 4094074909)) (node (lf 16443416773) (lf 9150485882748046737466) (lf 16443416773) (lf 16443416773)) (node (lf 68727597867061) (lf 1126008769299300422) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10846928735012546469922) (lf 774698303698001936) (lf 7453376408669798318116) (lf 10846928735012546469922)) (node (lf 680003) (lf 9297942731852075089960) (lf 680003) (lf 680003)) (node (lf 121510733373595) (lf 9371927891819419615318) (lf 121510733373595) (lf 121510733373595)) (node (lf 69827377979499) (lf 108862657576996) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1433767) (lf 6641512492847125954576) (lf 8560199075189475590194) (lf 1433767)) (node (lf 1044953874296258756) (lf 7527055302971760164908) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 761937) (lf 801729253753634828) (lf 761937) (lf 761937)) (node (lf 3252619) (lf 6051225687487578062860) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 548869) (lf 3350935) (lf 7748326142271943819276) (lf 548869)) (node (lf 11745419407) (lf 7379400270195359711248) (lf 9076743938051301589042) (lf 11745419407)) (node (lf 58829174317131) (lf 7527082324569524437036) (lf 58829174317131) (lf 58829174317131)) (node (lf 1056849) (lf 909804099200434188) (lf 1056849) (lf 1056849))) (node (node (lf 927828394321764486) (lf 3309875) (lf 8559982882616152113166) (lf 927828394321764486)) (node (lf 93696104730989123407855654) (lf 7896017195049270280216) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 13893165199) (lf 7600896326860307644468) (lf 13893165199) (lf 13893165199)) (node (lf 9150666052579048063144) (lf 945846090358997028) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 119857371906203) (lf 3440993) (lf 7748380193164053757978) (lf 119857371906203)) (node (lf 12685107381) (lf 9298140883638609985564) (lf 12685107381) (lf 12685107381)) (node (lf 65427317907539) (lf 9371864826031473524794) (lf 65427317907539) (lf 65427317907539)) (node (lf 1675407238955171892) (lf 1157552661139882058) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 96218610196615) (lf 927820693310300176) (lf 9224263839749136498724) (lf 96218610196615)) (node (lf 1613893) (lf 7822230227550390878248) (lf 1613893) (lf 1613893)) (node (lf 138003676356811) (lf 9372081014206750490710) (lf 138003676356811) (lf 138003676356811)) (node (lf 68727731871803) (lf 135250937036836) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 1613957) (lf 3457297) (lf 7305658327697637818380) (lf 1613957)) (node (lf 11879686313) (lf 7896107262643771342864) (lf 9076707919149887209540) (lf 11879686313)) (node (lf 119860459299010) (lf 7527172396562072010796) (lf 119860459299010) (lf 119860459299010)) (node (lf 1712289) (lf 801729253887852558) (lf 1712289) (lf 1712289))) (node (node (lf 14295441541) (lf 3506497) (lf 9224119712466432475150) (lf 14295441541)) (node (lf 3825655833) (lf 9372026936926361485336) (lf 3825655833) (lf 3825655833)) (node (lf 16174948559) (lf 7822347327737772490804) (lf 16174948559) (lf 16174948559)) (node (lf 138554573095116) (lf 1157540564095877158) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 34636696870927) (lf 3457387) (lf 9002893898167406329882) (lf 34636696870927)) (node (lf 8523341879) (lf 7379517371482252951582) (lf 8523341879) (lf 8523341879)) (node (lf 135804653068487) (lf 9372062984415078187066) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827109511223) (lf 1157562558757945448) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 128105521160357) (lf 927828389891694622) (lf 7231925408891845099558) (lf 128105521160357)) (node (lf 125907840311429) (lf 9150422822457658785832) (lf 125907840311429) (lf 125907840311429)) (node (lf 8389369947) (lf 17248124940) (lf 8389369947) (lf 8389369947)) (node (lf 138005018534075) (lf 134152364916786) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 15944059559941) (lf 3359007) (lf 7453367388276404027404) (lf 15944059559941)) (node (lf 1089973376620331187) (lf 6420223625954293252120) (lf 9224281872839343685702) (lf 1089973376620331187)) (node (lf 121509793849485) (lf 9371900847131911159852) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007269) (lf 1157560353694859278) (lf 2007269) (lf 2007269))) (node (node (lf 14429905049) (lf 3457353) (lf 7748524301755060109326) (lf 14429905049)) (node (lf 16711622825) (lf 9371657643955939688476) (lf 16711622825) (lf 16711622825)) (node (lf 8929206034056162730178) (lf 7822257256844736544822) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139654084739246) (lf 1157552659529269298) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 270353) (lf 3309943) (lf 9076897047244492931098) (lf 270353)) (node (lf 516145) (lf 9150485867354883948574) (lf 516145) (lf 516145)) (node (lf 14564384981) (lf 8855419050058031251528) (lf 14564384981) (lf 14564384981)) (node (lf 140204310421687) (lf 137448349712396) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1351112876781576204) (lf 963869282075574307) (lf 9224263840848648126502) (lf 1351112876781576204)) (node (lf 127008023109831) (lf 9371864816135868874792) (lf 127008023109831) (lf 127008023109831)) (node (lf 14832738461) (lf 17248436274) (lf 14832738461) (lf 14832738461)) (node (lf 9445872513900345000124) (lf 115462277578826) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 918828892453732493) (lf 3375401) (lf 9224281840953506480140) (lf 918828892453732493)) (node (lf 103915996995749) (lf 7895981166252251250712) (lf 9224416983027188301898) (lf 103915996995749)) (node (lf 12322848423588720623630) (lf 7600959373956556062766) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1908841) (lf 747687700647411745) (lf 1908841) (lf 1908841))) (node (node (lf 14564139161) (lf 3162451) (lf 9224470993237368012814) (lf 14564139161)) (node (lf 16845889723) (lf 7527109337371195686940) (lf 16845889723) (lf 16845889723)) (node (lf 134704738771155) (lf 9371909859828724056118) (lf 134704738771155) (lf 134704738771155)) (node (lf 16443662547) (lf 1157562556342026308) (lf 16443662547) (lf 16443662547))) (node (node (lf 125905692598437) (lf 3539325) (lf 8560090981101837107236) (lf 125905692598437)) (node (lf 1515697) (lf 7822194198753371848744) (lf 1515697) (lf 1515697)) (node (lf 52232909840411) (lf 9372026966613175435342) (lf 52232909840411) (lf 52232909840411)) (node (lf 136905775554793) (lf 107762474844186) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11142112670088899641358) (lf 1144026463994478659) (lf 7748515314347014651954) (lf 11142112670088899641358)) (node (lf 12101532535098593321028) (lf 9150566937645734903848) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 14967070879) (lf 16510099574) (lf 14967070879) (lf 14967070879)) (node (lf 1056889) (lf 6051171644292049518604) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 6125057699778824273932) (lf 1106053)) (node (lf 3288719377) (lf 7379409277394614468624) (lf 9076897060438632464434) (lf 3288719377)) (node (lf 58829040082955) (lf 9371756731943835041836) (lf 58829040082955) (lf 58829040082955)) (node (lf 1827033) (lf 1098955282677243916) (lf 1827033) (lf 1827033))) (node (node (lf 26939175854093) (lf 3359031) (lf 6567779558648170446862) (lf 26939175854093)) (node (lf 12416639143) (lf 8043600154838469885976) (lf 12416639143) (lf 12416639143)) (node (lf 5436465229) (lf 9371783757939645825076) (lf 5436465229) (lf 5436465229)) (node (lf 9150666052578913616040) (lf 1107975676205760545) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1286173) (lf 3539297) (lf 9224119719063502241818) (lf 1286173)) (node (lf 12685058221) (lf 9372080982320913285148) (lf 12685058221) (lf 12685058221)) (node (lf 12618104422856315822150) (lf 9371900854828492554298) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 139104933028021) (lf 1157562556744679498) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1035927981128999046) (lf 711654507528044572) (lf 9076707901557701165092) (lf 1035927981128999046)) (node (lf 46734412128261) (lf 6863008542915004121128) (lf 46734412128261) (lf 46734412128261)) (node (lf 120410684874907) (lf 9298276025712291807322) (lf 120410684874907) (lf 120410684874907)) (node (lf 67627146502203) (lf 108862791794726) (lf 67627146502203) (lf 67627146502203)))) (node (node (node (lf 13355835527) (lf 3408153) (lf 9002758782482003574796) (lf 13355835527)) (node (lf 16174686353) (lf 9372026932528314974224) (lf 9076743947946906239044) (lf 16174686353)) (node (lf 51132458688581) (lf 8043681230626878980140) (lf 51132458688581) (lf 51132458688581)) (node (lf 194620672196642) (lf 882783600947789838) (lf 194620672196642) (lf 194620672196642))) (node (node (lf 14295670941) (lf 3195205) (lf 7748434229762512535566) (lf 14295670941)) (node (lf 8120639541) (lf 6346391615862070296604) (lf 8120639541) (lf 8120639541)) (node (lf 14027432081) (lf 9371873829932193398836) (lf 14027432081) (lf 14027432081)) (node (lf 138553767592108) (lf 1157562554328760358) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 86441664369572614550798350) (lf 3408241) (lf 8560181047596826542106) (lf 86441664369572614550798350)) (node (lf 12819325111) (lf 7527109338470707314718) (lf 12819325111) (lf 12819325111)) (node (lf 9076798002144061571270) (lf 9371864833728054919240) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1684415537923153974) (lf 78074720927756) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1044936279962468516) (lf 900812289283219496) (lf 8560090982201348735014) (lf 1044936279962468516)) (node (lf 8412670170696942895236) (lf 7600959370658021179432) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6241820701) (lf 17248141326) (lf 6241820701) (lf 6241820701)) (node (lf 1135045111048782010) (lf 111063828348996) (lf 1135045111048782010) (lf 1135045111048782010)))) (node (node (node (lf 42334217805837) (lf 3522847) (lf 9076680866765797359628) (lf 42334217805837)) (node (lf 1482805) (lf 7527028270378879615000) (lf 9224317901636362715206) (lf 1482805)) (node (lf 121509793800333) (lf 9372026947921477763116) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443547813) (lf 1157522971104264218) (lf 16443547813) (lf 16443547813))) (node (node (lf 14429905031) (lf 3244363) (lf 9224263827654508593166) (lf 14429905031)) (node (lf 67624059232283) (lf 6862963500321660567580) (lf 67624059232283) (lf 67624059232283)) (node (lf 1089990970954113218) (lf 9297996782744185028662) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1974385) (lf 891820483057057825) (lf 1974385) (lf 1974385))) (node (node (lf 1319057) (lf 3449251) (lf 7231871364596804927524) (lf 1319057)) (node (lf 1056825) (lf 9371900839435329765406) (lf 1056825) (lf 1056825)) (node (lf 14564368585) (lf 9298239987019668127816) (lf 14564368585) (lf 14564368585)) (node (lf 9372063017957968363734) (lf 97866064740366) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1450157) (lf 1144014369366392867) (lf 9076707902657212792870) (lf 1450157)) (node (lf 7896134315035445444742) (lf 9150512894450206359592) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6376087631) (lf 17248600134) (lf 6376087631) (lf 6376087631)) (node (lf 14093889002893577273406) (lf 137452510462026) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 43432789811215) (lf 3457325) (lf 9224317869750525509644) (lf 43432789811215)) (node (lf 134702322573477) (lf 6862972505321892069400) (lf 9003056058540317540434) (lf 134702322573477)) (node (lf 114912858300559) (lf 8855401021365870575662) (lf 114912858300559) (lf 114912858300559)) (node (lf 66527500509225) (lf 801730896981164065) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 50031738724379) (lf 3293523) (lf 7231862351899992031258) (lf 50031738724379)) (node (lf 16845856923) (lf 9150422815860589019164) (lf 16845856923) (lf 16845856923)) (node (lf 134704470319301) (lf 9372026953419035902006) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880243) (lf 945864784204152902) (lf 16577880243) (lf 16577880243))) (node (node (lf 810742502202318980) (lf 3441023) (lf 7305793448880598712356) (lf 810742502202318980)) (node (lf 2105521) (lf 7527055300772736909352) (lf 2105521) (lf 2105521)) (node (lf 67626072694811) (lf 9371909876321398472788) (lf 67626072694811) (lf 67626072694811)) (node (lf 136905641238713) (lf 127553684439066) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11142112670088899641358) (lf 1080983764853276707) (lf 7453376416366379712562) (lf 11142112670088899641358)) (node (lf 128107132035271) (lf 9298239969427482083368) (lf 128107132035271) (lf 128107132035271)) (node (lf 17114587343) (lf 725157614727577612) (lf 17114587343) (lf 17114587343)) (node (lf 2105593) (lf 7305550241306580729868) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 1089541) (lf 3244301) (lf 7453223273088327909388) (lf 1089541)) (node (lf 7583703085) (lf 7379481334988652527632) (lf 7748524331441874059332) (lf 7583703085)) (node (lf 99740291233317385855918146) (lf 8043600165833586163756) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1810649) (lf 1107974028415385612) (lf 1810649) (lf 1810649))) (node (node (lf 10035389090458612408332) (lf 3359035) (lf 9076536752677232869390) (lf 10035389090458612408332)) (node (lf 16577388723) (lf 9371783742546483036184) (lf 16577388723) (lf 16577388723)) (node (lf 5436448841) (lf 7896107282434980642868) (lf 5436448841) (lf 5436448841)) (node (lf 16175112365) (lf 801732003941990438) (lf 16175112365) (lf 16175112365))) (node (node (lf 10478164982626875817996) (lf 3260771) (lf 8560090975604278968346) (lf 10478164982626875817996)) (node (lf 16980091053) (lf 9150341752166807830558) (lf 16980091053) (lf 16980091053)) (node (lf 135804250415303) (lf 9371909862027747311674) (lf 135804250415303) (lf 135804250415303)) (node (lf 9298276040563618513108) (lf 1108000967859552338) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 31338833174565) (lf 837755297094647836) (lf 9076743930354720194596) (lf 31338833174565)) (node (lf 11953868503918561476612) (lf 7896026211044618059816) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 8191345281055680184474) (lf 9372063014101892137072) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140204713140467) (lf 134151559610406) (lf 140204713140467) (lf 140204713140467)))) (node (node (node (lf 1006739467) (lf 3522841) (lf 7305712370893166362636) (lf 1006739467)) (node (lf 1378131176279400482) (lf 6420169582758764707864) (lf 9224416979728653418564) (lf 1378131176279400482)) (node (lf 12249052440094493409292) (lf 7896125292435443646508) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1990887) (lf 1157533965415399438) (lf 1990887) (lf 1990887))) (node (node (lf 116560313417880) (lf 3342661) (lf 9224173755661961019406) (lf 116560313417880)) (node (lf 12416639157) (lf 7526983236581629083676) (lf 12416639157) (lf 12416639157)) (node (lf 50033618231379) (lf 9150548929844295155764) (lf 50033618231379) (lf 50033618231379)) (node (lf 17114734799) (lf 1157533967831318578) (lf 17114734799) (lf 17114734799))) (node (node (lf 122606218076303) (lf 3506545) (lf 9002920919765170602010) (lf 122606218076303)) (node (lf 12819292335) (lf 8855274911780210950174) (lf 12819292335) (lf 12819292335)) (node (lf 8120901719) (lf 9298086864632337252424) (lf 8120901719) (lf 8120901719)) (node (lf 136905775538391) (lf 97865930522636) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 12483674284) (lf 1116985074618228776) (lf 7305793449980110340134) (lf 12483674284)) (node (lf 12027664488512367419458) (lf 9150485872852442087464) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 14832853205) (lf 17248239642) (lf 14832853205) (lf 14832853205)) (node (lf 14020102025499227619420) (lf 135253084520516) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 95118293082253) (lf 3309861) (lf 8560181039900245147660) (lf 95118293082253)) (node (lf 64325255864357) (lf 9371702677753190219800) (lf 9076897071433748742214) (lf 64325255864357)) (node (lf 1695823) (lf 7600869301964008489006) (lf 1695823) (lf 1695823)) (node (lf 15638257863) (lf 909815645750247450) (lf 15638257863) (lf 15638257863))) (node (node (lf 117659959230598) (lf 3391821) (lf 9076707889463073259534) (lf 117659959230598)) (node (lf 11584834534455804051482) (lf 8043564128240474112028) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 64327672045651) (lf 8855337975369133785142) (lf 64327672045651) (lf 64327672045651)) (node (lf 1974505) (lf 945863682545041476) (lf 1974505) (lf 1974505))) (node (node (lf 1351717) (lf 3244411) (lf 8560036937906308562980) (lf 1351717)) (node (lf 1564857) (lf 9298140884738121613342) (lf 1564857) (lf 1564857)) (node (lf 14564270233) (lf 9372081006510169096264) (lf 14564270233) (lf 14564270233)) (node (lf 9372063017957162926262) (lf 115458251046926) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12684992653) (lf 981886979388424227) (lf 9003056034351061729318) (lf 12684992653)) (node (lf 1646665) (lf 8043735271623384268840) (lf 1646665) (lf 1646665)) (node (lf 8523604055) (lf 17248632906) (lf 8523604055) (lf 8523604055)) (node (lf 17114816735) (lf 137453047332946) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 9961593105863934074890) (lf 3408175) (lf 9076897039547911536652) (lf 9961593105863934074890)) (node (lf 16443220149) (lf 7822203197156533583896) (lf 9076897090125446414440) (lf 16443220149)) (node (lf 122609439695047) (lf 9372026949020989390894) (lf 122609439695047) (lf 122609439695047)) (node (lf 1621361843598065704) (lf 882795691481792545) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 10404368998033204142090) (lf 3359063) (lf 8560027925209495666714) (lf 10404368998033204142090)) (node (lf 4094124061) (lf 7896107269240841109532) (lf 4094124061) (lf 4094124061)) (node (lf 16443449557) (lf 7896107285733515526202) (lf 16443449557) (lf 16443449557)) (node (lf 9224480056519836713138) (lf 1157552660871446598) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1026919682631049348) (lf 119859854393379) (lf 9002893903664964468772) (lf 1026919682631049348)) (node (lf 565315) (lf 8043564134837543878696) (lf 565315) (lf 565315)) (node (lf 138003542139091) (lf 9372081013107238862932) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445854497302006923448) (lf 91270471270436) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1450159) (lf 1117024657037197379) (lf 9076689894855773044786) (lf 1450159)) (node (lf 8560262142083443769540) (lf 9372080988917983051816) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 778329) (lf 1157515273583230988) (lf 778329) (lf 778329)) (node (lf 3195139) (lf 9002650696090946486284) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1155205) (lf 3326223) (lf 9076536751577721241612) (lf 1155205)) (node (lf 11879702701) (lf 9371765723749927010320) (lf 9224263857341322543172) (lf 11879702701)) (node (lf 99740291233317385788735498) (lf 7600896322462261133356) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1777873) (lf 725164211931660302) (lf 1777873) (lf 1777873))) (node (node (lf 936845490254913676) (lf 3375425) (lf 7453232281387094294542) (lf 936845490254913676)) (node (lf 9076653869361651925158) (lf 7896107267041817853976) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5436416017) (lf 7822338320538517733428) (lf 5436416017) (lf 5436416017)) (node (lf 16980418765) (lf 1157532867514368038) (lf 16980418765) (lf 16980418765))) (node (node (lf 14832345243) (lf 3211625) (lf 7305793443383040573466) (lf 14832345243)) (node (lf 4228341791) (lf 7379481342685233922078) (lf 4228341791) (lf 4228341791)) (node (lf 14967038163) (lf 9371927876426256826426) (lf 14967038163) (lf 14967038163)) (node (lf 9298262528114529304756) (lf 1099005861085216872) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 97318121824421) (lf 981891931620196380) (lf 9224416962136467374116) (lf 97318121824421)) (node (lf 125908377215173) (lf 7379535391378320605224) (lf 125908377215173) (lf 125908377215173)) (node (lf 9224371956382669815962) (lf 141303753916449) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067229371) (lf 108863597101106) (lf 139105067229371) (lf 139105067229371)))) (node (node (node (lf 5033287691) (lf 3391773) (lf 9002812825677532119052) (lf 5033287691)) (node (lf 133602945179827) (lf 6198817661073102192664) (lf 7748542346939895201862) (lf 133602945179827)) (node (lf 121509793849541) (lf 8043708252224643252268) (lf 121509793849541) (lf 121509793849541)) (node (lf 1908965) (lf 1157552657113350158) (lf 1908965) (lf 1908965))) (node (node (lf 12282224793) (lf 3260743) (lf 8560172033800502018062) (lf 12282224793)) (node (lf 12416622761) (lf 8043492070646436053020) (lf 12416622761) (lf 12416622761)) (node (lf 1522266157846519874) (lf 9372062981116543303732) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 17114652847) (lf 1157536166854606898) (lf 17114652847) (lf 17114652847))) (node (node (lf 1318945) (lf 3309941) (lf 9224317877447106904090) (lf 1318945)) (node (lf 17114325167) (lf 7527172388865490616350) (lf 17114325167) (lf 17114325167)) (node (lf 5973385241) (lf 8855401035659521736776) (lf 5973385241) (lf 5973385241)) (node (lf 140204444672183) (lf 115458116829196) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1523886) (lf 927837185984806947) (lf 9076680881059448520742) (lf 1523886)) (node (lf 1468220762757849154) (lf 7822338313941447966760) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 14832804045) (lf 11140382753) (lf 14832804045) (lf 14832804045)) (node (lf 14020102025498824769596) (lf 127556637229126) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 112711552966797) (lf 3227943) (lf 7748542315054057996300) (lf 112711552966797)) (node (lf 11363716797751741530148) (lf 7379472332187444281368) (lf 9002956974950468698186) (lf 11363716797751741530148)) (node (lf 43435743043599) (lf 7896026214343152943150) (lf 43435743043599) (lf 43435743043599)) (node (lf 1892519) (lf 1098962979258638362) (lf 1892519) (lf 1892519))) (node (node (lf 1261056277933719577) (lf 3359055) (lf 9003056021156922195982) (lf 1261056277933719577)) (node (lf 12685107355) (lf 8043600157037493141532) (lf 12685107355) (lf 12685107355)) (node (lf 12544200349672429731908) (lf 9150512902146787754038) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16174948529) (lf 1157559257807093828) (lf 16174948529) (lf 16174948529))) (node (node (lf 10773096719422698307588) (lf 3416479) (lf 7231925407792333471780) (lf 10773096719422698307588)) (node (lf 1548473) (lf 9372080983420424912926) (lf 1548473) (lf 1548473)) (node (lf 67626206978075) (lf 9372081008709192351820) (lf 67626206978075) (lf 67626206978075)) (node (lf 66528305946681) (lf 137448483930126) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12684992653) (lf 1117002666804314147) (lf 9224471006431507546150) (lf 12684992653)) (node (lf 57729796874309) (lf 8855401018067335692328) (lf 57729796874309) (lf 57729796874309)) (node (lf 8523603999) (lf 15570575464) (lf 8523603999) (lf 8523603999)) (node (lf 9445881521099733975230) (lf 135256305746036) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 113810124955783) (lf 3162419) (lf 6567734522651896659982) (lf 113810124955783)) (node (lf 31339772796967) (lf 7379508360984463310872) (lf 31339772796967) (lf 31339772796967)) (node (lf 122609439694991) (lf 7379517383576880857140) (lf 122609439694991) (lf 122609439694991)) (node (lf 136905372803273) (lf 909817289648668705) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 120407194837147) (lf 3391835) (lf 6567788572444494970906) (lf 120407194837147)) (node (lf 8389107765) (lf 8043735265026314502172) (lf 8389107765) (lf 8389107765)) (node (lf 9003002018649834406084) (lf 9298059835337991585850) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528305913909) (lf 1157562556476244038) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1324083581899038754) (lf 783705503086960656) (lf 7748524313849688014884) (lf 1324083581899038754)) (node (lf 1614019) (lf 9371729708147047514152) (lf 1614019) (lf 1614019)) (node (lf 138003542139035) (lf 9150666042126304673878) (lf 138003542139035) (lf 138003542139035)) (node (lf 69827377979483) (lf 111061680865316) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 12819226767) (lf 7379382255796850196496) (lf 9002920932959310135346) (lf 12819226767)) (node (lf 1044953874766045382) (lf 7600842279266732589100) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1056861) (lf 891801246301208588) (lf 1056861) (lf 1056861)) (node (lf 3260675) (lf 6125012663782550487052) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 286731) (lf 3416479) (lf 8559982881516640485388) (lf 286731)) (node (lf 1450033) (lf 8043483056850111528976) (lf 9003056040948131495986) (lf 1450033)) (node (lf 43435877294091) (lf 7600869300864496861228) (lf 43435877294091) (lf 43435877294091)) (node (lf 663585) (lf 1044912086343491596) (lf 663585) (lf 663585))) (node (node (lf 927837190414786694) (lf 3326259) (lf 9002704740385986658318) (lf 927837190414786694)) (node (lf 101717107957927) (lf 9371756720948718764056) (lf 101717107957927) (lf 101717107957927)) (node (lf 14966972559) (lf 7822257255745224917044) (lf 14966972559) (lf 14966972559)) (node (lf 8855486620552901755048) (lf 1157540563961659428) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 981886983952629915) (lf 3473761) (lf 8560036932408750424090) (lf 981886983952629915)) (node (lf 12685107373) (lf 9371927859933582409756) (lf 12685107373) (lf 12685107373)) (node (lf 65426781003847) (lf 8043708259921224646714) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104933028083) (lf 1107996566926999585) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 819750800968704134) (lf 963849490866135056) (lf 7748542328248197529636) (lf 819750800968704134)) (node (lf 46734412161093) (lf 7896017203845363302440) (lf 46734412161093) (lf 46734412161093)) (node (lf 122610245001371) (lf 9150666044325327929434) (lf 122610245001371) (lf 122610245001371)) (node (lf 69827243630683) (lf 137449960325156) (lf 69827243630683) (lf 69827243630683)))) (node (node (node (lf 13221798021) (lf 3490065) (lf 7453232280287582666764) (lf 13221798021)) (node (lf 11879686289) (lf 9150485859658302554128) (lf 9224281871739832057924) (lf 11879686289)) (node (lf 119860593516738) (lf 7600959372857044434988) (lf 119860593516738) (lf 119860593516738)) (node (lf 9445732885817342951584) (lf 1157522970298957838) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 14295670937) (lf 3522881) (lf 7231925395697705566222) (lf 14295670937)) (node (lf 8120639543) (lf 9372062965723380514840) (lf 8120639543) (lf 8120639543)) (node (lf 14027448465) (lf 8043708256622689763380) (lf 14027448465) (lf 14027448465)) (node (lf 138554573095084) (lf 1157552658723962918) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 52228882915343) (lf 3506539) (lf 9076680874462378754074) (lf 52228882915343)) (node (lf 4228243487) (lf 8043600158137004769310) (lf 4228243487) (lf 4228243487)) (node (lf 14967038151) (lf 9372080998813587701818) (lf 14967038151) (lf 14967038151)) (node (lf 66528440148023) (lf 1108019656671526945) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 828759099802173604) (lf 963857187447529502) (lf 7305712385186817523750) (lf 828759099802173604)) (node (lf 8412670172896167502018) (lf 9297996775047603634216) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6241869853) (lf 9529729038) (lf 6241869853) (lf 6241869853)) (node (lf 1144052860663513306) (lf 135251876560946) (lf 1144052860663513306) (lf 1144052860663513306)))) (node (node (node (lf 24740957921293) (lf 3408159) (lf 7748515293456293724172) (lf 24740957921293)) (node (lf 133053122248883) (lf 6641584554839210524696) (lf 8560235114981610897478) (lf 133053122248883)) (node (lf 13758980237) (lf 8043744281021662281772) (lf 13758980237) (lf 13758980237)) (node (lf 1876165) (lf 1157562552718147598) (lf 1876165) (lf 1876165))) (node (node (lf 12282224775) (lf 3490121) (lf 8560181040999756775438) (lf 12282224775)) (node (lf 16711622809) (lf 6862945485923151052828) (lf 16711622809) (lf 16711622809)) (node (lf 981902380739748034) (lf 7896044233139708969014) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 131956832059566) (lf 1107983372787269665) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 1319071) (lf 3342711) (lf 9224470999834437779482) (lf 1319071)) (node (lf 499769) (lf 8043699237328807100446) (lf 499769) (lf 499769)) (node (lf 14564384969) (lf 9150566955237920948296) (lf 14564384969) (lf 14564384969)) (node (lf 135805995245751) (lf 84671925010446) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 11068316686594672459788) (lf 981883680853491747) (lf 7748542329347709157414) (lf 11068316686594672459788)) (node (lf 118211393151111) (lf 7822347321140702724136) (lf 118211393151111) (lf 118211393151111)) (node (lf 16980353181) (lf 13154656324) (lf 16980353181) (lf 16980353181)) (node (lf 2089087) (lf 127556905664586) (lf 2089087) (lf 2089087)))) (node (node (node (lf 918828892453707908) (lf 3424553) (lf 8560235083095773691916) (lf 918828892453707908)) (node (lf 12685058227) (lf 9371720692151699734552) (lf 9076897073632771997770) (lf 12685058227)) (node (lf 12322848423588720590862) (lf 7822320302841473335342) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 66528037642313) (lf 747687708901818404) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1269787) (lf 3195219) (lf 9224480000436622770190) (lf 1269787)) (node (lf 12550824091) (lf 7600896313666168111132) (lf 12550824091) (lf 12550824091)) (node (lf 14564368595) (lf 9298140897932261146678) (lf 14564368595) (lf 14564368595)) (node (lf 16443662515) (lf 909835981346619425) (lf 16443662515) (lf 16443662515))) (node (node (lf 125906229469349) (lf 3359103) (lf 9002812838871671652388) (lf 125906229469349)) (node (lf 1515681) (lf 7895981175048344272936) (lf 1515681) (lf 1515681)) (node (lf 67626341195803) (lf 9298276019115222040654) (lf 67626341195803) (lf 67626341195803)) (node (lf 136905775554745) (lf 108861986488346) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1360121175547961382) (lf 981897974504865827) (lf 8560172053591711318066) (lf 1360121175547961382)) (node (lf 114912455614661) (lf 9298140890235679752232) (lf 114912455614661) (lf 114912455614661)) (node (lf 14967038159) (lf 17248993398) (lf 14967038159) (lf 14967038159)) (node (lf 1056881) (lf 6124958620587021942796) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 6567779557548658819084) (lf 1597573)) (node (lf 7583703087) (lf 8043492064049366286352) (lf 9224471013028577312818) (lf 7583703087)) (node (lf 58829979639883) (lf 7379517379178834346028) (lf 58829979639883) (lf 58829979639883)) (node (lf 1827025) (lf 1098966829160628236) (lf 1827025) (lf 1827025))) (node (node (lf 44531361898509) (lf 3424567) (lf 7231862345302922264590) (lf 44531361898509)) (node (lf 16577405111) (lf 9371765728147973521432) (lf 16577405111) (lf 16577405111)) (node (lf 5436465225) (lf 7527172400960118521908) (lf 5436465225) (lf 5436465225)) (node (lf 8255266891) (lf 1157560355171254308) (lf 8255266891) (lf 8255266891))) (node (node (lf 33537051025421) (lf 3162467) (lf 7231925402294775332890) (lf 33537051025421)) (node (lf 12685058205) (lf 6420223629252828135454) (lf 12685058205) (lf 12685058205)) (node (lf 119311441748167) (lf 8043744288718243676218) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641074869) (lf 1044950573076250706) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1035927981531652230) (lf 878288799225069596) (lf 9224281854147646013476) (lf 1035927981531652230)) (node (lf 11953868503918762827842) (lf 7379517376979811090472) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 138003407855771) (lf 9372063002007264231514) (lf 138003407855771) (lf 138003407855771)) (node (lf 13946306041455445884986) (lf 111061815083046) (lf 13946306041455445884986) (lf 13946306041455445884986)))) (node (node (node (lf 1368199) (lf 3424537) (lf 9076545758776975998988) (lf 1368199)) (node (lf 1466419) (lf 9372062961325334003728) (lf 9224317900536851087428) (lf 1466419)) (node (lf 42336231399437) (lf 9371846803936382615596) (lf 42336231399437) (lf 42336231399437)) (node (lf 1892581) (lf 1157532865903755278) (lf 1892581) (lf 1892581))) (node (node (lf 14295670917) (lf 3227973) (lf 8560090969007209201678) (lf 14295670917)) (node (lf 3825541145) (lf 6420178592157042720796) (lf 3825541145) (lf 3825541145)) (node (lf 16174948553) (lf 8043735278220454035508) (lf 16174948553) (lf 16174948553)) (node (lf 17114734823) (lf 1157532868319674418) (lf 17114734823) (lf 17114734823))) (node (node (lf 10551960982613844549646) (lf 3441009) (lf 9002902905366661087258) (lf 10551960982613844549646)) (node (lf 12819325103) (lf 7600896314765679738910) (lf 12819325103) (lf 12819325103)) (node (lf 1777753) (lf 7896134315027861192776) (lf 1777753) (lf 1777753)) (node (lf 1684412239320891446) (lf 84671790792716) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1044936280432255142) (lf 900827139132686376) (lf 9002812839971183280166) (lf 1044936280432255142)) (node (lf 8412670172895966150788) (lf 7822320299542938452008) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8389369933) (lf 10335035418) (lf 8389369933) (lf 8389369933)) (node (lf 1144052310303523002) (lf 115461874925636) (lf 1144052310303523002) (lf 1144052310303523002)))) (node (node (node (lf 81000834017446539126980612) (lf 3178789) (lf 9224254819355742208012) (lf 81000834017446539126980612)) (node (lf 31339638579237) (lf 7600815246673852039192) (lf 9003056051943247773766) (lf 31339638579237)) (node (lf 13758931085) (lf 9372062976718496792620) (lf 13758931085) (lf 13758931085)) (node (lf 15369543845) (lf 1157532866709061658) (lf 15369543845) (lf 15369543845))) (node (node (lf 100066162573446) (lf 3260747) (lf 7748542316153569624078) (lf 100066162573446)) (node (lf 34638576115739) (lf 7379472334386467536924) (lf 34638576115739) (lf 34638576115739)) (node (lf 1744981) (lf 7822320307239519846454) (lf 1744981) (lf 1744981)) (node (lf 1657395039200477232) (lf 891820487016497220) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 303139) (lf 3506553) (lf 7305658340891777351716) (lf 303139)) (node (lf 1056817) (lf 8043744273325080887326) (lf 1056817) (lf 1056817)) (node (lf 16711885013) (lf 9372026963314640552008) (lf 16711885013) (lf 16711885013)) (node (lf 9372063017957968363702) (lf 107761669537806) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 12684992677) (lf 1144014369366499382) (lf 9224281855247157641254) (lf 12684992677)) (node (lf 8486430125394151096454) (lf 9298086847040151207976) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523604059) (lf 13556596769) (lf 8523604059) (lf 8523604059)) (node (lf 14093889002893308837950) (lf 127557442535506) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 43433863553039) (lf 3506477) (lf 9003056020057410568204) (lf 43433863553039)) (node (lf 16443154611) (lf 7379481339386699038744) (lf 9076843034835289964626) (lf 16443154611)) (node (lf 14027448519) (lf 9150548926545760272430) (lf 14027448519) (lf 14027448519)) (node (lf 1621361844068098120) (lf 801730904430362660) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 50029859659787) (lf 3342675) (lf 7305649328194964455450) (lf 50029859659787)) (node (lf 9224227824150620029082) (lf 9297996768450533867548) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14295916741) (lf 9298276005921082507318) (lf 14295916741) (lf 14295916741)) (node (lf 16846315731) (lf 945864782056669254) (lf 16846315731) (lf 16846315731))) (node (node (lf 1026919682631073957) (lf 3473791) (lf 7453367401470543560740) (lf 1026919682631073957)) (node (lf 2105505) (lf 7600842277067709333544) (lf 2105505) (lf 2105505)) (node (lf 67626072629275) (lf 9371927890719907987540) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445854497302812360920) (lf 134150754304026) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1360121175480778766) (lf 1117012562409111587) (lf 7748524321546269409330) (lf 1360121175480778766)) (node (lf 128107668906183) (lf 9372026945722454507560) (lf 128107668906183) (lf 128107668906183)) (node (lf 14966972575) (lf 725164211797442572) (lf 14966972575) (lf 14966972575)) (node (lf 2105585) (lf 7453124193896525578252) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 2483134469) (lf 3211535) (lf 7748371178268217606156) (lf 2483134469)) (node (lf 3288670225) (lf 7379508356586416799760) (lf 8560181070686570725444) (lf 3288670225)) (node (lf 99739700883462732043010058) (lf 9371765739143089799212) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1810641) (lf 1157560353560641548) (lf 1810641) (lf 1810641))) (node (node (lf 792721505079378060) (lf 3391803) (lf 6567788565847425204238) (lf 792721505079378060)) (node (lf 12819292327) (lf 7527172385566955733016) (lf 12819292327) (lf 12819292327)) (node (lf 7583965261) (lf 9150485879449511854132) (lf 7583965261) (lf 7583965261)) (node (lf 16980517069) (lf 1157522971909570598) (lf 16980517069) (lf 16980517069))) (node (node (lf 10478164998020239958042) (lf 3309923) (lf 9002812833374113513498) (lf 10478164998020239958042)) (node (lf 16980091037) (lf 6862963501421172195358) (lf 16980091037) (lf 16980091037)) (node (lf 14564384967) (lf 8855419042361449857082) (lf 14564384967) (lf 14564384967)) (node (lf 9298276040563618513076) (lf 1157560358258262098) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 57727112241189) (lf 878304192388087836) (lf 9224317882944665042980) (lf 57727112241189)) (node (lf 117111747322053) (lf 8855256902879259574312) (lf 117111747322053) (lf 117111747322053)) (node (lf 9224371956933029675162) (lf 9372081028500401651824) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140204713140443) (lf 135251071254566) (lf 140204713140443) (lf 140204713140443)))) (node (node (node (lf 1812045835) (lf 3244315) (lf 7453286323483111211020) (lf 1812045835)) (node (lf 1378133375302656034) (lf 6862891440528599253016) (lf 9076897070334237114436) (lf 1378133375302656034)) (node (lf 114912724082885) (lf 8043699245025388494892) (lf 114912724082885) (lf 114912724082885)) (node (lf 1892547) (lf 909815644944941070) (lf 1892547) (lf 1892547))) (node (node (lf 116560313385092) (lf 3162439) (lf 7305793436785970806798) (lf 116560313385092)) (node (lf 12416639145) (lf 7600770212876601507868) (lf 12416639145) (lf 12416639145)) (node (lf 12470404365078758056002) (lf 9371909858729212428340) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 17114734767) (lf 909824986230177825) (lf 17114734767) (lf 17114734767))) (node (node (lf 12819095695) (lf 3539313) (lf 8560235090792355086362) (lf 12819095695)) (node (lf 12819292319) (lf 9150422816960100646942) (lf 12819292319) (lf 12819292319)) (node (lf 5973401625) (lf 9150539933640156676168) (lf 5973401625) (lf 5973401625)) (node (lf 136905775538359) (lf 107761535320076) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12483674284) (lf 918828887084204067) (lf 7453367402570055188518) (lf 12483674284)) (node (lf 12027664488512367419458) (lf 9298059825442386935848) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 14832853197) (lf 11006148641) (lf 14832853197) (lf 14832853197)) (node (lf 14020102025499227619388) (lf 137452107808836) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 112710479126669) (lf 3326245) (lf 9002902897670079692812) (lf 112710479126669)) (node (lf 64325524299813) (lf 6420241640352802766872) (lf 9224471024023693590598) (lf 64325524299813)) (node (lf 44535523139655) (lf 7822230230848925761582) (lf 44535523139655) (lf 44535523139655)) (node (lf 15638257831) (lf 1157536165243994138) (lf 15638257831) (lf 15638257831))) (node (node (lf 117659959279750) (lf 3457357) (lf 8560235084195285319694) (lf 117659959279750)) (node (lf 11585104751533025091610) (lf 8043591149838238384156) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 64327135158341) (lf 9150485880549023481910) (lf 64327135158341) (lf 64327135158341)) (node (lf 1974449) (lf 1157540566109143108) (lf 1974449) (lf 1974449))) (node (node (lf 29140078370853) (lf 3277179) (lf 9002758795676143108132) (lf 29140078370853)) (node (lf 1564849) (lf 9371927861033094037534) (lf 1564849) (lf 1564849)) (node (lf 16711884953) (lf 9371900864724097204300) (lf 16711884953) (lf 16711884953)) (node (lf 9372058511608756486326) (lf 127552879132686) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1548461) (lf 981891933633462330) (lf 9076843010646034153510) (lf 1548461)) (node (lf 44535120453701) (lf 9150539916047970631720) (lf 44535120453701) (lf 44535120453701)) (node (lf 6376054815) (lf 14094180434) (lf 6376054815) (lf 6376054815)) (node (lf 17114816703) (lf 134155988795496) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 9961593105864873598986) (lf 3440943) (lf 9224470992137856385036) (lf 9961593105864873598986)) (node (lf 16443154597) (lf 9371729699350954491928) (lf 9224471042715391262824) (lf 16443154597)) (node (lf 13893198023) (lf 9372062977818008420398) (lf 13893198023) (lf 13893198023)) (node (lf 136905372803303) (lf 882795695575695396) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10404369013426366930954) (lf 3424599) (lf 9002749782979330211866) (lf 10404369013426366930954)) (node (lf 8389107771) (lf 9371846795140289593372) (lf 8389107771) (lf 8389107771)) (node (lf 14832804037) (lf 8043681238323460374586) (lf 14832804037) (lf 14832804037)) (node (lf 2007157) (lf 1157559257941311558) (lf 2007157) (lf 2007157))) (node (node (lf 1368103) (lf 702640709056036880) (lf 9076680879959936892964) (lf 1368103)) (node (lf 581699) (lf 8855220874082240544808) (lf 581699) (lf 581699)) (node (lf 121510733439131) (lf 9150566962934502342742) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445854496202495295672) (lf 97867541135396) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12819226791) (lf 1144046259834699888) (lf 9224263847445717893170) (lf 12819226791)) (node (lf 972891882211819716) (lf 6641611587432091074604) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 778321) (lf 747686058225090572) (lf 778321) (lf 778321)) (node (lf 3219847) (lf 9076437672385918910476) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 11074117765) (lf 3375377) (lf 9224110704167666089996) (lf 11074117765)) (node (lf 11879702697) (lf 8043618164838932889616) (lf 7748542345840383574084) (lf 11879702697)) (node (lf 120410416455883) (lf 7822257251347178405932) (lf 120410416455883) (lf 120410416455883)) (node (lf 2105561) (lf 1157509776159227918) (lf 2105561) (lf 2105561))) (node (node (lf 12147990681) (lf 3408193) (lf 7748380186566983991310) (lf 12147990681)) (node (lf 1515577) (lf 8043681219631762702360) (lf 1515577) (lf 1515577)) (node (lf 7583965201) (lf 7896125296833490157620) (lf 7583965201) (lf 7583965201)) (node (lf 16980418733) (lf 891803996489564198) (lf 16980418733) (lf 16980418733))) (node (node (lf 12684861581) (lf 3309929) (lf 7453367395972985421850) (lf 12684861581)) (node (lf 8523341883) (lf 8043564129339985739806) (lf 8523341883) (lf 8523341883)) (node (lf 135804116164807) (lf 9150666026733141884986) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298276040562678857908) (lf 1157559260223012968) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 101716168335525) (lf 783713199668355102) (lf 9076897052742051069988) (lf 101716168335525)) (node (lf 117111478853765) (lf 7600896320263237877800) (lf 117111478853765) (lf 117111478853765)) (node (lf 1810525) (lf 137449759055994) (lf 1810525) (lf 1810525)) (node (lf 139105067032763) (lf 111062620389426) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 5033385995) (lf 3473693) (lf 9076599801972504543244) (lf 5033385995)) (node (lf 133603213615283) (lf 6862900447727854010392) (lf 8560199086184591867974) (lf 133603213615283)) (node (lf 13758980293) (lf 9371873825534146887724) (lf 13758980293) (lf 13758980293)) (node (lf 16443580645) (lf 1098966829294845966) (lf 16443580645) (lf 16443580645))) (node (node (lf 14429708441) (lf 3293511) (lf 9076680867865308987406) (lf 14429708441)) (node (lf 12416622745) (lf 8855148809891132719132) (lf 12416622745) (lf 12416622745)) (node (lf 120410953392339) (lf 9372080995515052818484) (lf 120410953392339) (lf 120410953392339)) (node (lf 15503843503) (lf 945853783786012705) (lf 15503843503) (lf 15503843503))) (node (node (lf 270367) (lf 3211639) (lf 9003056027753991962650) (lf 270367)) (node (lf 17114325151) (lf 7600959365160463040542) (lf 17114325151) (lf 17114325151)) (node (lf 8120901705) (lf 9150548940839411433544) (lf 8120901705) (lf 8120901705)) (node (lf 136905775440087) (lf 127552744914956) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1417261) (lf 981880382318559267) (lf 9224254833649393369126) (lf 1417261)) (node (lf 118211393167559) (lf 7896125290236420390952) (lf 118211393167559) (lf 118211393167559)) (node (lf 16980353237) (lf 11141390374) (lf 16980353237) (lf 16980353237)) (node (lf 16980599029) (lf 134153707094086) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 774704907479523460) (lf 3260711) (lf 8560199054298754662412) (lf 774704907479523460)) (node (lf 101716973740197) (lf 7527046284777389129752) (lf 9076743951245441122378) (lf 101716973740197)) (node (lf 52232104534031) (lf 9150404811357684154414) (lf 52232104534031) (lf 52232104534031)) (node (lf 16577781959) (lf 1098962980131733530) (lf 16577781959) (lf 16577781959))) (node (node (lf 1261056277933719577) (lf 3457359) (lf 9076842997451894620174) (lf 1261056277933719577)) (node (lf 16845873339) (lf 9150404801462079504412) (lf 16845873339) (lf 16845873339)) (node (lf 12544308438262711230546) (lf 9371900852629469298742) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16175145137) (lf 1107993268392067105) (lf 16175145137) (lf 16175145137))) (node (node (lf 10773132748219717271556) (lf 3441021) (lf 7305712384087305895972) (lf 10773132748219717271556)) (node (lf 1548465) (lf 7379472340983537303592) (lf 1548465) (lf 1548465)) (node (lf 52232909905995) (lf 9150539936938691559502) (lf 52232909905995) (lf 52232909905995)) (node (lf 113643749955258445950943288) (lf 90170288537626) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1433647) (lf 1117002666804314179) (lf 9224480013630762303526) (lf 1433647)) (node (lf 57730333745221) (lf 9150548923247225389096) (lf 57730333745221) (lf 57730333745221)) (node (lf 14967070935) (lf 17248878696) (lf 14967070935) (lf 14967070935)) (node (lf 2105473) (lf 137455329034356) (lf 2105473) (lf 2105473)))) (node (node (node (lf 113811198697607) (lf 3195187) (lf 7231817309306648477710) (lf 113811198697607)) (node (lf 34638307680295) (lf 7527082313574408159256) (lf 34638307680295) (lf 34638307680295)) (node (lf 13893197967) (lf 9371765743541136310324) (lf 13893197967) (lf 13893197967)) (node (lf 136905372803241) (lf 909817295487451172) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 120409073885339) (lf 3318163) (lf 7231871359099246788634) (lf 120409073885339)) (node (lf 4094009373) (lf 9371900838335818137628) (lf 4094009373) (lf 4094009373)) (node (lf 1761367) (lf 9371846811632964010042) (lf 1761367) (lf 1761367)) (node (lf 68727329169461) (lf 1157540566511796298) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1324087979945549858) (lf 783705504496336912) (lf 8560181053094384680996) (lf 1324087979945549858)) (node (lf 1630403) (lf 7379508369780556333096) (lf 1630403) (lf 1630403)) (node (lf 122610245066955) (lf 9372026971011221946454) (lf 122610245066955) (lf 122610245066955)) (node (lf 69827377979451) (lf 115459727441956) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1564847) (lf 9371630615761105649680) (lf 9076707909254282559538) (lf 1564847)) (node (lf 1044953874766045380) (lf 7822203208151649861676) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 761889) (lf 1157533965281181708) (lf 761889) (lf 761889)) (node (lf 3293443) (lf 6567734521552385032204) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 548875) (lf 3449251) (lf 9002704739286475030540) (lf 548875)) (node (lf 3288719405) (lf 9371648630159615164432) (lf 9076843017243103920178) (lf 3288719405)) (node (lf 58829979623499) (lf 7822230229749414133804) (lf 58829979623499) (lf 58829979623499)) (node (lf 106390194915959185433296928) (lf 1044912088021794828) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 927837191354318991) (lf 3391797) (lf 9076491716680959082510) (lf 927837191354318991)) (node (lf 12416639155) (lf 7822239225953552613400) (lf 12416639155) (lf 12416639155)) (node (lf 8191291231262545068174) (lf 7896044232040197341236) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9150634525732254580904) (lf 1157552658589745188) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 119859250954395) (lf 3490145) (lf 9002758790178584969242) (lf 119859250954395)) (node (lf 12685107357) (lf 9372026939125384740892) (lf 12685107357) (lf 12685107357)) (node (lf 12617996333166656897094) (lf 9150512904345811009594) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 139104664576213) (lf 1107996567665557578) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1035927981531660455) (lf 981863889644052496) (lf 8560199067492894195748) (lf 1035927981531660455)) (node (lf 42336097181701) (lf 8043591156435308150824) (lf 42336097181701) (lf 42336097181701)) (node (lf 138003676356763) (lf 9298239996915272777818) (lf 138003676356763) (lf 138003676356763)) (node (lf 69827243630651) (lf 97867675353126) (lf 69827243630651) (lf 69827243630651)))) (node (node (node (lf 1171591) (lf 3522833) (lf 7748380185467472363532) (lf 1171591)) (node (lf 16174686381) (lf 9371900831738748370960) (lf 8560235113882099269700) (lf 16174686381)) (node (lf 1679437) (lf 7822320301741961707564) (lf 1679437) (lf 1679437)) (node (lf 876611) (lf 882783596853862414) (lf 876611) (lf 876611))) (node (node (lf 12147990661) (lf 3547567) (lf 7305712371992677990414) (lf 12147990661)) (node (lf 3825639465) (lf 9372080980121890029592) (lf 3825639465) (lf 3825639465)) (node (lf 14027432137) (lf 9150512901047276126260) (lf 14027432137) (lf 14027432137)) (node (lf 131956697825452) (lf 1157559255793827878) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 52231030431771) (lf 3285391) (lf 9224254827052323602458) (lf 52231030431771)) (node (lf 8523341871) (lf 9150404802561591132190) (lf 8523341871) (lf 8523341871)) (node (lf 16577716439) (lf 7600977402648716738632) (lf 16577716439) (lf 16577716439)) (node (lf 69826975031351) (lf 1157562559563251828) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8560118009301034123428) (lf 981871586225446942) (lf 7453286337776762372134) (lf 8560118009301034123428)) (node (lf 7822338331541218279556) (lf 9371783751342576058408) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6241820749) (lf 10805690382) (lf 6241820749) (lf 6241820749)) (node (lf 1144052860663513274) (lf 137450899849266) (lf 1144052860663513274) (lf 1144052860663513274)))) (node (node (node (lf 42333143965709) (lf 3440927) (lf 8560172032700990390284) (lf 42333143965709)) (node (lf 133053390684339) (lf 6715371531134182948888) (lf 9002956972751445442630) (lf 133053390684339)) (node (lf 14027432133) (lf 9371909854331165917228) (lf 14027432133) (lf 14027432133)) (node (lf 1876133) (lf 1157515274522755098) (lf 1876133) (lf 1876133))) (node (node (lf 14429708423) (lf 3162443) (lf 9002902898769591320590) (lf 14429708423)) (node (lf 1531963) (lf 8043537106642709839900) (lf 1531963) (lf 1531963)) (node (lf 1089988771796639938) (lf 8043618185729653817398) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 139654084542638) (lf 1157560356110778418) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 1319069) (lf 3408249) (lf 9224480007033692536858) (lf 1319069)) (node (lf 499761) (lf 8043708244528061857822) (lf 499761) (lf 499761)) (node (lf 16711885015) (lf 9298140907827865796680) (lf 16711885015) (lf 16711885015)) (node (lf 140204310192311) (lf 90169483231246) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 11879686309) (lf 981884780365135907) (lf 8560199068592405823526) (lf 11879686309)) (node (lf 127007486173319) (lf 7896134297435675148328) (lf 127007486173319) (lf 127007486173319)) (node (lf 1826911) (lf 17248583748) (lf 1826911) (lf 1826911)) (node (lf 14093889002893577470046) (lf 134153975529546) (lf 14093889002893577470046) (lf 14093889002893577470046)))) (node (node (node (lf 1171471) (lf 3391789) (lf 9002956940865608237068) (lf 1171471)) (node (lf 134702859460787) (lf 6641611576436974796824) (lf 9224471026222716846154) (lf 134702859460787)) (node (lf 114912858300615) (lf 8855337970971087274030) (lf 114912858300615) (lf 114912858300615)) (node (lf 66528037642281) (lf 747687706754334756) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 32437673631771) (lf 3227987) (lf 6125057707475405668378) (lf 32437673631771)) (node (lf 16845856947) (lf 8043618171436002656284) (lf 16845856947) (lf 16845856947)) (node (lf 121510330785989) (lf 9371927874227233570870) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846348531) (lf 909835985037639750) (lf 16846348531) (lf 16846348531))) (node (node (lf 125905424130181) (lf 3383707) (lf 9076599815166644076580) (lf 125905424130181)) (node (lf 2105529) (lf 6715398561528040243240) (lf 2105529) (lf 2105529)) (node (lf 67626072694859) (lf 9372062995410194464846) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905775456473) (lf 111061009776666) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1360113478899384334) (lf 981902372551442467) (lf 9002893911361545863218) (lf 1360113478899384334)) (node (lf 119310502125765) (lf 9371927866530652176424) (lf 119310502125765) (lf 119310502125765)) (node (lf 17114587351) (lf 16778535034) (lf 17114587351) (lf 17114587351)) (node (lf 2105599) (lf 6567680478356856487948) (lf 2105599) (lf 2105599))))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 7231862344203410636812) (lf 1597575)) (node (lf 3288703017) (lf 9150341744470226436112) (lf 9224480020227832070194) (lf 3288703017)) (node (lf 58829174300683) (lf 7527091331768779194412) (lf 58829174300683) (lf 58829174300683)) (node (lf 2105567) (lf 1098955283550339084) (lf 2105567) (lf 2105567))) (node (node (lf 82209907429036952849072140) (lf 3473719) (lf 7453223274187839537166) (lf 82209907429036952849072140)) (node (lf 105015642841255) (lf 7896044216647034552344) (lf 105015642841255) (lf 105015642841255)) (node (lf 7583965263) (lf 7600959377255090946100) (lf 7583965263) (lf 7583965263)) (node (lf 199019792785482) (lf 1125990077601628196) (lf 199019792785482) (lf 199019792785482))) (node (node (lf 51129237069837) (lf 3195235) (lf 7305712378589747757082) (lf 51129237069837)) (node (lf 16980091061) (lf 6862945487022662680606) (lf 16980091061) (lf 16980091061)) (node (lf 135804250415315) (lf 9150548933142830039098) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664461525) (lf 1157552661676752978) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1384489) (lf 774704900767768604) (lf 8560235096289913225252) (lf 1384489)) (node (lf 11953832472922519257092) (lf 7527091329569755938856) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 138003407790235) (lf 9372081016405773746266) (lf 138003407790235) (lf 138003407790235)) (node (lf 13946297033705294348346) (lf 115459861659686) (lf 13946297033705294348346) (lf 13946297033705294348346)))) (node (node (node (lf 1630343) (lf 3473689) (lf 9224119711366920847372) (lf 1630343)) (node (lf 32439284441139) (lf 9372080975723843518480) (lf 9003056050843736145988) (lf 32439284441139)) (node (lf 100344237589254090412032012) (lf 7600977387255553949740) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1990885) (lf 891801246435426318) (lf 1990885) (lf 1990885))) (node (node (lf 98966516727940) (lf 3260741) (lf 9002812826777043746830) (lf 98966516727940)) (node (lf 8120639529) (lf 6862900449926877265948) (lf 8120639529) (lf 8120639529)) (node (lf 16174948497) (lf 9371900851529957670964) (lf 16174948497) (lf 16174948497)) (node (lf 16175128783) (lf 891810593559330866) (lf 16175128783) (lf 16175128783))) (node (node (lf 10671579279) (lf 3457393) (lf 9076689881661633511450) (lf 10671579279)) (node (lf 12819325087) (lf 7896044219945569435678) (lf 12819325087) (lf 12819325087)) (node (lf 5973401685) (lf 8855365006862502707272) (lf 5973401685) (lf 5973401685)) (node (lf 1684415537855774774) (lf 90169349013516) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1044936280432255140) (lf 981877083783626787) (lf 9076599816266155704358) (lf 1044936280432255140)) (node (lf 1630279) (lf 7896107275837910876200) (lf 1630279) (lf 1630279)) (node (lf 6241755165) (lf 10805788698) (lf 6241755165) (lf 6241755165)) (node (lf 2072701) (lf 127556503011396) (lf 2072701) (lf 2072701)))) (node (node (node (lf 81000834017453136196747268) (lf 3195173) (lf 7453376395475658784780) (lf 81000834017453136196747268)) (node (lf 33538661834789) (lf 7822176175558769311768) (lf 9076843028238220197958) (lf 33538661834789)) (node (lf 14832738445) (lf 7379508373079091216430) (lf 14832738445) (lf 14832738445)) (node (lf 1908967) (lf 891801247240732698) (lf 1908967) (lf 1908967))) (node (node (lf 117658348617862) (lf 3293515) (lf 8560199055398266290190) (lf 117658348617862)) (node (lf 67624193450011) (lf 8043555121041219354652) (lf 67624193450011) (lf 67624193450011)) (node (lf 48933972369477) (lf 7896107283534492270646) (lf 48933972369477) (lf 48933972369477)) (node (lf 13577380161131920359472) (lf 1157533969039278148) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 319523) (lf 3187075) (lf 7453232293481722200100) (lf 319523)) (node (lf 96718788214909369626001440) (lf 8855419026968287068190) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14564368537) (lf 9298276015816687157320) (lf 14564368537) (lf 14564368537)) (node (lf 9372063017957968232630) (lf 108861181181966) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 11611185293) (lf 1144021519950659638) (lf 8560235097389424853030) (lf 11611185293)) (node (lf 8486466154191170060422) (lf 9371873823335123632168) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6376087583) (lf 13557309514) (lf 6376087583) (lf 6376087583)) (node (lf 17114816759) (lf 134154512400466) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 43433863667727) (lf 3522861) (lf 9076842996352382992396) (lf 43433863667727)) (node (lf 16443187381) (lf 7527055291976643887128) (lf 9076897078030818508882) (lf 16443187381)) (node (lf 114912858267791) (lf 9371909855430677545006) (lf 114912858267791) (lf 114912858267791)) (node (lf 1621361844068098088) (lf 801730902282879012) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 50031738740763) (lf 3391829) (lf 7453223280784909303834) (lf 50031738740763)) (node (lf 4094124085) (lf 9371783744745506291740) (lf 4094124085) (lf 4094124085)) (node (lf 16443416787) (lf 9372062982216054931510) (lf 16443416787) (lf 16443416787)) (node (lf 16846315699) (lf 1157540566243360838) (lf 16846315699) (lf 16846315699))) (node (node (lf 1026915284316102788) (lf 3506559) (lf 7748515306650433257508) (lf 1026915284316102788)) (node (lf 9445588753034933305504) (lf 7822203205952626606120) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 104576584825608357357895706) (lf 9372026969911710318676) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445854497302812360888) (lf 135250265948186) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 11879702695) (lf 1135026961187029027) (lf 8560181060790966075442) (lf 11879702695)) (node (lf 128107132035269) (lf 9298275998224501112872) (lf 128107132035269) (lf 128107132035269)) (node (lf 17114587295) (lf 1157509776025010188) (lf 17114587295) (lf 17114587295)) (node (lf 3162371) (lf 7748272099076415275020) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 4630618117) (lf 3244303) (lf 8560027917512914272268) (lf 4630618117)) (node (lf 7583703081) (lf 9150395787665754980368) (lf 9002902928456405270596) (lf 7583703081)) (node (lf 99740291179273090748661770) (lf 7379535393577343860780) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2105565) (lf 1125988426924900364) (lf 2105565) (lf 2105565))) (node (node (lf 7674638256168252850316) (lf 3473723) (lf 7231871352502177021966) (lf 7674638256168252850316)) (node (lf 16577454263) (lf 7600959361861928157208) (lf 16577454263) (lf 16577454263)) (node (lf 5436448785) (lf 9371846808334429126708) (lf 5436448785) (lf 5436448785)) (node (lf 16980517037) (lf 882796790993436705) (lf 16980517037) (lf 16980517037))) (node (node (lf 10478164998020239958028) (lf 3342691) (lf 9076599809669085937690) (lf 10478164998020239958028)) (node (lf 4228341815) (lf 8043555122140730982430) (lf 4228341815) (lf 4228341815)) (node (lf 16577667287) (lf 9150566947541339553850) (lf 16577667287) (lf 16577667287)) (node (lf 9298276040563618382004) (lf 1126015366369067090) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10920724719606218145828) (lf 918820090991108124) (lf 9003056033251550101540) (lf 10920724719606218145828)) (node (lf 125907840344261) (lf 9150404808059149271080) (lf 125907840344261) (lf 125907840344261)) (node (lf 9224371956933029609626) (lf 9372081032898448162936) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140204713140411) (lf 137450094542886) (lf 140204713140411) (lf 140204713140411)))) (node (node (node (lf 5033271307) (lf 3277083) (lf 7748434228663000907788) (lf 5033271307)) (node (lf 1378133375436873762) (lf 8043483061248158040088) (lf 9224471022924181962820) (lf 1378133375436873762)) (node (lf 14027432139) (lf 9371864818334892130348) (lf 14027432139) (lf 14027432139)) (node (lf 1990851) (lf 1157536164438687758) (lf 1990851) (lf 1990851))) (node (node (lf 116560313417860) (lf 3211591) (lf 7453367389375915655182) (lf 116560313417860)) (node (lf 12416639129) (lf 7822131141761518780444) (lf 12416639129) (lf 12416639129)) (node (lf 1522263958689046594) (lf 9371927873127721943092) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 16174932143) (lf 909824992068845618) (lf 16174932143) (lf 16174932143))) (node (node (lf 14966579343) (lf 3178869) (lf 9002956948562189631514) (lf 14966579343)) (node (lf 17114325175) (lf 9297996769550045495326) (lf 17114325175) (lf 17114325175)) (node (lf 5973385289) (lf 9371900862525073948744) (lf 5973385289) (lf 5973385289)) (node (lf 140204444672231) (lf 108861046964236) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1425580) (lf 981879282806915107) (lf 7748515307749944885286) (lf 1425580)) (node (lf 1468216364308684866) (lf 9371846801737359360040) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 16980353243) (lf 11007172644) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672658288700) (lf 111063962566726) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 112711552868493) (lf 3162407) (lf 9076689873965052117004) (lf 112711552868493)) (node (lf 11363464596172608782372) (lf 6641602569237720039448) (lf 9224480031222948347974) (lf 11363464596172608782372)) (node (lf 44535523139599) (lf 9371756733043346669614) (lf 44535523139599) (lf 44535523139599)) (node (lf 2023655) (lf 1157540563290570778) (lf 2023655) (lf 2023655))) (node (node (lf 153935386247193) (lf 3490125) (lf 9002956941965119864846) (lf 153935386247193)) (node (lf 12685107379) (lf 9150395794262824747036) (lf 12685107379) (lf 12685107379)) (node (lf 64327403610181) (lf 9371846809433940754486) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175145169) (lf 1044942872669356065) (lf 16175145169) (lf 16175145169))) (node (node (lf 29139809902597) (lf 3375485) (lf 9076545771971115532324) (lf 29139809902597)) (node (lf 1564833) (lf 9372026940224896368670) (lf 1564833) (lf 1564833)) (node (lf 1794139) (lf 9372026965513663807564) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 134149948997646) (lf 2039929) (lf 2039929))) (node (node (lf 1417357) (lf 954873085252239432) (lf 9224416963235979001894) (lf 1417357)) (node (lf 48933166964805) (lf 9371900844932887904296) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523604047) (lf 17248698450) (lf 8523604047) (lf 8523604047)) (node (lf 17114783967) (lf 135255500439656) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 113809185431687) (lf 3457327) (lf 6051225688587089690638) (lf 113809185431687)) (node (lf 9002857885867424759972) (lf 6715425574329711493144) (lf 9224480049914646020200) (lf 9002857885867424759972)) (node (lf 113813078204559) (lf 9372080992216517935150) (lf 113813078204559) (lf 113813078204559)) (node (lf 128108608430249) (lf 1157532867380150308) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10404369013426501148682) (lf 3473751) (lf 9076536759274302636058) (lf 10404369013426501148682)) (node (lf 4094074925) (lf 8043699236229295472668) (lf 4094074925) (lf 4094074925)) (node (lf 16443482325) (lf 8855337977568157040698) (lf 16443482325) (lf 16443482325)) (node (lf 68727597867093) (lf 1157560357452955718) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 30239724216359) (lf 711647908310794256) (lf 9224254832549881741348) (lf 30239724216359)) (node (lf 614467) (lf 9150368779262130241576) (lf 614467) (lf 614467)) (node (lf 138003542139083) (lf 9298140915524447191126) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056315) (lf 107763145932836) (lf 2056315) (lf 2056315))) (node (node (lf 11745419407) (lf 1144052856904466556) (lf 7748542335944778924082) (lf 11745419407)) (node (lf 1044949476249747652) (lf 7379481350381815316524) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 761945) (lf 1157516373094875148) (lf 761945) (lf 761945)) (node (lf 3227907) (lf 9224011624975863758860) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 13221601413) (lf 3408145) (lf 6567788564747913576460) (lf 13221601413)) (node (lf 11879702673) (lf 7527172381168909221904) (lf 8560199085085080240196) (lf 11879702673)) (node (lf 981897982156300482) (lf 8043618180232095678508) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1777825) (lf 747675612126429198) (lf 1777825) (lf 1777825))) (node (node (lf 14295474329) (lf 3440961) (lf 8560036925811680657422) (lf 14295474329)) (node (lf 3825655861) (lf 9371846792941266337816) (lf 3825655861) (lf 3825655861)) (node (lf 14027448525) (lf 8043699249423435006004) (lf 14027448525) (lf 14027448525)) (node (lf 15369609389) (lf 1157533967026012198) (lf 15369609389) (lf 15369609389))) (node (node (lf 8117414157133615939724) (lf 3342697) (lf 7748515301152875118618) (lf 8117414157133615939724)) (node (lf 4228309039) (lf 8043591150937750011934) (lf 4228309039) (lf 4228309039)) (node (lf 14430134471) (lf 9298239979323086733370) (lf 14430134471) (lf 14430134471)) (node (lf 2023543) (lf 1157560359734657128) (lf 2023543) (lf 2023543))) (node (node (lf 128104447402149) (lf 837756396606275614) (lf 9224471005331995918372) (lf 128104447402149)) (node (lf 125908377247941) (lf 8043618178033072422952) (lf 125908377247941) (lf 125908377247941)) (node (lf 6241869909) (lf 10805673996) (lf 6241869909) (lf 6241869909)) (node (lf 140204578857147) (lf 115460666966066) (lf 140204578857147) (lf 140204578857147)))) (node (node (node (lf 1155085) (lf 3490077) (lf 9224173754562449391628) (lf 1155085)) (node (lf 133603213631667) (lf 8043492068447412797464) (lf 9002920943954426413126) (lf 133603213631667)) (node (lf 112713566560397) (lf 7896161321232462676012) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638241477) (lf 1157559254183215118) (lf 15638241477) (lf 15638241477))) (node (node (lf 12282175623) (lf 3342663) (lf 9224254820455253835790) (lf 12282175623)) (node (lf 16711622837) (lf 9150296715071022415900) (lf 16711622837) (lf 16711622837)) (node (lf 133605361361107) (lf 7379535399074901999670) (lf 133605361361107) (lf 133605361361107)) (node (lf 17114456239) (lf 945853786940391474) (lf 17114456239) (lf 17114456239))) (node (node (lf 270365) (lf 3252619) (lf 9076843004048964386842) (lf 270365)) (node (lf 516157) (lf 7896107270340352737310) (lf 516157) (lf 516157)) (node (lf 5973286937) (lf 9298122893429356281928) (lf 5973286937) (lf 5973286937)) (node (lf 136905775440055) (lf 134149814779916) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 26941055082509) (lf 981891932828155950) (lf 7453376409769309945894) (lf 26941055082509)) (node (lf 127007486189767) (lf 8043699242826365239336) (lf 127007486189767) (lf 127007486189767)) (node (lf 14832803997) (lf 17248337958) (lf 14832803997) (lf 14832803997)) (node (lf 139105067245789) (lf 135253218738246) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 918820095555379332) (lf 3309863) (lf 9002920912068589207564) (lf 918820095555379332)) (node (lf 12416622771) (lf 7600833261072361553944) (lf 9003056054142271029322) (lf 12416622771)) (node (lf 52232104501263) (lf 8043618181331607306286) (lf 52232104501263) (lf 52232104501263)) (node (lf 16577781927) (lf 1157560354500165658) (lf 16577781927) (lf 16577781927))) (node (node (lf 1515673) (lf 3490127) (lf 9224416950041839468558) (lf 1515673)) (node (lf 12819325107) (lf 9371765730346996776988) (lf 12819325107) (lf 12819325107)) (node (lf 12544308438262711230532) (lf 8043744286519220420662) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 16577896691) (lf 1107993271278157892) (lf 16577896691) (lf 16577896691))) (node (node (lf 10773132750418740527108) (lf 3473789) (lf 7453286336677250744356) (lf 10773132750418740527108)) (node (lf 1548449) (lf 7527046293573482151976) (lf 1548449) (lf 1548449)) (node (lf 67626341195859) (lf 9298113889528636407886) (lf 67626341195859) (lf 67626341195859)) (node (lf 113643749955258445950812216) (lf 91269800181786) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 26941189316623) (lf 981896874993221667) (lf 7305793456577180106802) (lf 26941189316623)) (node (lf 12101460473106039095364) (lf 9371909852132142661672) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 14967070927) (lf 16375881844) (lf 14967070927) (lf 14967070927)) (node (lf 1056895) (lf 137455463252086) (lf 1056895) (lf 1056895)))) (node (node (node (lf 113811198828687) (lf 3227955) (lf 7305604285601620901902) (lf 113811198828687)) (node (lf 65424633258023) (lf 7600869289869380583448) (lf 65424633258023) (lf 65424633258023)) (node (lf 14966972615) (lf 7379535397975390371892) (lf 14966972615) (lf 14966972615)) (node (lf 136904835670185) (lf 1157536165915082788) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 120409073901723) (lf 3375457) (lf 7305658335394219212826) (lf 120409073901723)) (node (lf 8389107757) (lf 8855419025868775440412) (lf 8389107757) (lf 8389107757)) (node (lf 48934106587207) (lf 7896125300132025040954) (lf 48934106587207) (lf 48934106587207)) (node (lf 1675407239156768852) (lf 1044946171204288545) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1324087980348203042) (lf 837748700024881168) (lf 9002902910864219226148) (lf 1324087980348203042)) (node (lf 1663171) (lf 7527082322370501181480) (lf 1663171) (lf 1663171)) (node (lf 138003676356819) (lf 9298276023513268551766) (lf 138003676356819) (lf 138003676356819)) (node (lf 68727732002907) (lf 127554355527716) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 1433743) (lf 5829873768000938803216) (lf 8560235103986494619698) (lf 1433743)) (node (lf 1663051) (lf 9371729710346070769708) (lf 1663051) (lf 1663051)) (node (lf 729169) (lf 909804095509110796) (lf 729169) (lf 729169)) (node (lf 3318163) (lf 7231817308207136849932) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p41067 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e6426f534d8c0e4d349c788fea773051c183832b06dd4ede9d58592a7630e541fa53a586f612842ef93b1274a189420e854b07594ed60c181a4a7670e542dd8450a76316cc2da83aca75f107424353ad913a0d3a9d2c4a1274a18929d5c4c5098e1bb42cb4b3d8c8a0eaa58dcb3d00da01ac58d4b3d967a01a463153a986f60eaa9c8d391069d4e9e0b081aea74b0f9c243475386fa0f04008474f8e9e18cc3a953a38dd6091a9d0c80d12154e7e303883b12b624025b3cb99064e2d9a9cdc59f2735219e4ad8866a73717249cd5387862e4e1a9cec1470b86016c08f539b8a5e12cc30384db273324049cbc95b11dd241e40589070c0d4e56305848691af242446b5393853e1c9c1a7934d2723226c9c7c96712c94e3620e8592a71746542b4918ca70f0bbc14f822f069e4e1c12b488792b6221a9c4c34f270f221c4ad889ca6db00c49b6538581ee239c41ac93f10694e0e31f83aaa70307d40dd537f8dde09229bec67f0ee937c66f98df106dd4dee19581ba9d1f3a3c748836e9113252c44453798dce18e29bbc6e10c714dd60b0830b04ed4dce31d8638a6e30c2c111836ea6df178c2c9534386f64d0a9b6c66103194dae13480aea6d31bbc31c536788b6484a9b2c1d1036d4c5698a8858a6c74c44473536183a206e29afc07526b34d6445c535d8cb218e29adc6570c71216e03a885b26b324fc40b535783ba4d429aac37f08494d4e3e786570ea9224e4b38892a6a30b9c0dd43c986fa0f229a7c7df0bae1f329a6c7df0f994d2e4ad883aa6931f949a3c6cf268b0d3c497893111414d0e27684c8a683256c495533f91ce254e49f8952a67b075c02e533b86f60fa41e45339839e017299bc6eb0c714cd64b388f2a6674b8c0bd5331921e18aa997c56b26354cb60ba87e90fce0dac1b38153032a069c5db877917694cae310836d06d6015c04b4d258fd21f9c69287810f0e1e2c6c74ba18fda1fac5d18b9b0cca2e82969c6e925a534963f487e72656346c3bfc77f1a494cae3c287791a311fd63f487e7260a1fd2994c87f076d4c9e47e88bca55f4abc20d47f78fee0022401c8610976200c4765325a57e215a694c42d1a5135ee3f687eb1af54c8e40188b28fff00243fec7ff0ff94c864018860a63f218498ec3bb0ff3200c45f47f5829e1fb43f587e90fce185c30787f90dce195c3d287a725a61b043a5874d0aae0b1c2c9845309fa09e423a931d046e4b7443e8eef0fea0dd445b83baa63b3b04759931386f24c623fcc1750fda1fa43f386170c1e0db41b3835905361fe4316862f0d821b0c3d287a703ba0b1c0ff81391bca370c99093130b2520564a88814a62718843078589090e4b4628f802f01a91fe63f687e90fce1fe498e52c9829e4b440bf47f98fda1fa43f387f92625370e0a7827f25924b126d9c375029e1fb43f586810d060f4c0c783b7119705ec43fc8bd11fa217a3fcc4531b8605d41ac836705361fe41bf858908ea10746e58de506ea053c3f687eb0fd21f9c13f887f0fea21f411b82c70f4e18cc36181dd02fe217c3ff88bd07760edc28283d30d023c3c1ec8ed500460ea243fc375029e1fb43f58859116e05f41dd83b7031e14141e98ce90d163c3a3fcc55708a6370c0ba835906ce0a6c3f687e90fce188430b860f0b260e0437687a7058e18e432c864f090e4a046d98ef71ca23ba401e92c510fe1fe4465931e9b6736cc2ab8de5029e4b1413f887d10fe1fd43fc8859116e20d40be83bb076e13f46748f03007a009c07b812101a933a63f687eb0cd219ac674532188a6155c2c484751d823acc98dc379263535ee334866b1af54c7e95e8414a63b1b04363863325d61e9a98dc50526330eec25d9317916e4c564a888e4a6271ea43d2863325d61b0a988c93f11954c3e1c9930d91521fc43f7c7ef00114c2e00c815ea61300540af52c5829e4b12983c80310a94c16377930385ce1e9a980c7ed0fd24b7a97fc37f003e10fc1d644b986f212e297ed29d11c54b9e3f687e925cd4a46004929102bd4bee01392f9815a004297bc27f25eb141496e52f386f21be437b823525b612e2978c8fd11d5244e489862aa5df18ac25c891392264bb649388e8a5d706c435252e9804205ca973c1d10d494b961f48680a5c718ac42c8951121d4b860118010a5bf10f435152dd86f212ec11b92db91d623f444152d9832a05f296bc14f04fe4ace31592b3046d4b5600f8010a5a71fac3f385210e954b4642c87f510fa08da967c021016d4b3631687ed0fd6188430e865307ea1a2a965c02100214b260bf92c7a50a21f2962c27f046d4b0e489862aa58321ec95fc94f10994af621386a2a5774ae4959862aa573094411a4811929e204295bc7ed0fd21a8a95ac7eb0fd213bc38952b3922622064938880a5631064957c009119624fc3fb4c758e4e31d2956c01902b54aae945841a919f23f446752a99cee065476c52a7a5161062952c02b00214a2e94588caa547106c1dd92a1a51a232294fc8c7253b253c454529b8fd61f9c28e874aa5330ddc31552978146004294ac02700214a4e1368714a52321344a787eea51f243c946c951116d4a2e3fc9289922218aa943c51f09954a164a88858a5071fb43f381f90d854a061ba83771dd149fe0a7817ea4fb197c3a6423182a208c2119c151046512d61bc84b4a4f7126410b86690d9d) (ReplayFast.packedGroup 6 0xdec2d487dd189a157c26d80770c0d136ea12837b0706008c21e942b189a133432283ab089a185c1b683610bea23bc08f84da91df1fac3f387ed0c42187430788ef1b1a4fd45ac85d91ace121c008807d0d86193c1fd53f581f6004405c80b091df1fac3f386210c1e172c2e78d6716b2121c03d801089b716a43f587e70fba185c30788ef1b1a164c2cb84b10eee136c3dc93f511e123be26687eb0fce1f749cd85cf1b022d6405e80b080ef01dc008455f8b521fac3f387dd0c2e183c47f89011206203c4028807108620ec4778959105a137c26d87b90dfa12c43bb8cbb0b2236343c1856b0ace157c69181151caa2c2407c809d16b22a94094834101b131363f587e70b521f741b0833f06020bd417f8b091a4631349ce80e501fa03e40088d8d16b2173c03b860711fe203c421812880ef1f9c3f587ed1b261884307848f093a359c5168077090d50ae011837b099a19141d583830b521f74310861d0dee14e426f88ef11e22014403894712ba1eec1a287610cc60feaa12c4cd284a50a61bd9426a84b50a4a0a89e10fce188430e836b06ce4adc323863b07e6509437b8edb1e3a0e1433381af176d5096a128dc6a85350544f084cd0fda1fac3f386210c3a27d46c986f7284e3b6c1c28d4d07e618ec95b54278c8a33ba9dfc023277d50963f587e70c4218741c1838507e6354206ec0dd2826045a49ec9511279508e16892b2a8431fac3f394208ff71fec00454218a521d2a708c37b1c214fbe30e862107ea1fb43f587e90c7a1a2c3408e890c664fba6acc7eb0fd23562a0fc0a1002150763358beca837199c5db54198fd21f9c3f58d970fda3654310861d07fa503e6a986651bb94fee3f587e90fce365c3928d82a7e71fb43f5861d0c420fd434587e711863542947c7ed0fd61a2c3f38d9317da35343358ddc9d131fb43f586210c3a0dac1b381a507ea19543404e1189f24fca6adc393139a05726acc6e52525355e0fb8188904f203441343b387663556947862a9a57192c13a92e893c7243431549e1a82a3a24125940f0fd21fb435481bd0fce27844f187eb1ab2356c6ab86210c3a185c70886f71aaa506495b862d0c5e18ec32284fb26461d643328d2b07e64a6c77093fb1d194c8e7048e871db2005499154198fd21fb40e886a89c233a24a0787e90fda1aa43f389e113c61fac6ac8d571c2205a43514e89a81e1fa43f686a90fce27844f187eb1ab2356c6ab8ca1282a1be40e88e119c221fa43f686a9037a3a2495b80150c76191478e8edb0cca199ca0bc38f139a056aa0ac7ed0fd2190c35154139076256c4155411901224baa07c7e90fda075c354468b8d1618b4344540d8fda1fa435248c39b96371c1ec8ddc8e3b24c446147178e3a18bc38b540b86d60d9c0d654098fda1fac0b481610d15501e3f687eb0fd218f438986330d014fce3248cef80460eb2675c02f00212b7e0498a1b90422156403882d01b9202e01680108a7b4a7445a409fa7e6027c31d8ddc813f4fcc3f387eb19de1fb467587e919e21f7430e86170d4a1a8c42a880b0bee17fc29c853d0a82337466b8a8d072a13ec37a809f15be0c043dd8959100a4ffc4958a1b259b0864368480b90aa1fb43f486a30fce1fac6778cf10fba187430b860f10161bd437b86f919ba31f427d80a5015610f45468adf028216c418092cd100a20ec4ac81150f7203942c98ce7280b15ac9fec56d1df94b363f387eb19de0ac40a0882b01b1202e9f987e70fd633bc3f68ceb0fd233c43ee862106da0dac9fe8adf027e16c418092cd0f760d244ac8961100a202c495883f0da2045c24e803f0136286a9fec7ed0fd21a8c35293f30fce1fac6778ceb0fba4ff43b08949100e24b49ff8a1b2807086424e86d0a8030bec3dd53fd85620aac546809d18f94b3618085b10ec21eec4a38b9992b6256242ac7e70fd633bc42a8b99055e12c43f493f319e21f749fe92cd19b94ffe310836d06d64ffa966c7ed0fd6377427692cd0d054ffe02b809aa7fb1bdc29c85a90ec213749cb8946a6474c8c1c953fb871a0064991c8b3260e057a42ac855139f1b8c95a49cd90a6272e47e88b090ab1f9c3f58cef0fda063c3f486a3084e1a940de93f3139633c44e789cd06ce4fec63e937502c21bc431c93fd0dee337427693ff1d0e3b640ac801910aa4c8c1c953ff8fd21fb435283670caa4f2a9fec64f1e394fee3f387eb19de1fa467886f91bc14fe61ca83f2a7e71f9c3f68ceb0fd633bc3338b990cc60dac1b393f327ef4b9c0d753f5929625729f9c7e70fda33ac3f58cef0cca335c33186210c3a19141fe4833901a20ca9f8c161034d4fbe13a8714a7db18ac45493eb929e24329f4c5b1060204549f3c83f101625843dd53e586c20d643fa82eca7af1bb49eb42e98dde0ba412453e3897623a600488e9124e1fea9f0c6570d814f7e3f687e90fce1b0431987a6a7bb19649e353db825e040a9ecd2e302fd4f5e3f487e70f4a16343fa47f990c21fe41dc53d5899a13229e9c51f278d4f4601793c6a79f1f9c2f58624a79b19f43ba53cb844605840d24ad1a7960bd41788ad0a7972b2c17f8aeca7931f8c29985c90c0d4f1e1be83d0a763129c9d8539fa73e045a9e2c7e70d854f0e25080110ea60dec1fa53c186b2183c09c53bf8c7e0eb29dec31103714eee3038901100a234c21953998c0e)) (q (ReplayFast.packedGroup 6 0xdac1558d4d154635ac2f985331afa02f40618b57013e0c841a7812d00ce025c5158d670fda1f9c1a1808b025a02f45ab4d6b8fce1fac3f68d9305561fa46ca86f90fba251c3b08d670cc61f9c3f587ed1b26092c085805313ea18841b6836b06ce026c515804713c235ac96681ad035e00b49654d6b8c4218741fe8023072a02da6b3c0531b453536155813f0a82036265dc01b039e05ba06ec14101b931ce18087a296971fac3f484eb0dc61c4a57ec34f01b6227c56fc94b1059224644f834e80a71f9c3f6801b00a62242497c63f0d0110be3f687e70cb21b0a02ac7ed0fd61f9c1b583670c9e1a0432093b50d85014e3f387eb0fda364c4978aa30562150401f87e91b2a0d8402a834706020bfc5838c4b02324e7402989e11456125c55040558fce1fac3f68d93125e2a8c1588541007e1fa46ca842f0bf216c42d68b0713c2016c02a8c4b14560844550c14115bd2086416894b104102ae6b780ab1971289e32192b4885f1f9c3f587ed1b2624bc55182b10a82050401f87e91b2a1f74310861d0c1e0db41b58367005a009c01780d9013220ac4168a2b100a201c41d88d3113e240c3a28b0702324f045ab8a270c0e173c2ec85d51b12358c6be8487083a032c1ff89e1013e10bc1908383069e0fd41058d4d251e31cc46181a50d7a19043404a278fce1fb4310836b06da0264515861d0c1e124424d84971ac635344f08487087e0fd2497c7e70fda1fac6c9892f017e030404f874f1afa1c946f2492f80361fb43f3889193ea0042445c7e90fce1fb46ca87eb1b261bdc37c8d6f014a32e2405c80d112120264b3888a8f471f744ac87ba8ebb25341d5c909106105861ec8ee10a0a3b5203bc7ed0fd6188430e807707ea058431d868b1976074474441618c3a188403b83f50fda1fac3f388c31a9a35446b380771186187431083f50fce1fac6a883ab02c23c7437c8c970fda1fa41b58367035e36042afc6470d49058603b83ab0c3a1f9c31083f511861fac6a8836b06ce4b340d786470fd61f9c6a892cd0fda1fa40b08de080ef1fb43f587e70c4218741b5836706f6008c03b83fb0abe364c6a8875b17e2202c0d6475b8cd237722afc64500460dec310861d00ee0fec1d4843d0c1e0dac1b3855f090e4fcc3f687e70cb6080c361455f8c420dac30e807707f61fb43f383670d82196c9f941618df2058464b40778c8a1fb43f5836b06ce01dc340868b0caa4b9c0d240778c8a01dc3f587e70c3a157c3ae8d708abf198c03b87ed0fce1f74310861d06da0dac2af87a313c211349d8809b1ade35ac5138143093a0864368892b125a24bc4028807101225644168949114235b465793750eb62bf415882a51542030c04f4afd8fce1f7406c8afc8eb71f9c3ee85410eb62bf6550809d017a030c57e8b4b013e0c04190834ea6eb1f9c3ee8d6d195e4e9c3dd834506021d8457e854126e94e9e3f387dd0bee16c43b08afd05624dd604e8aa09adb1be415593f70bee1d823d1c645084e4ada3a2c301022d157e03b83ab0e8a198c322861d0abe1d769d892b68abf13f41bd87ed0fd21f9c3ee86210c2e183c1b6836b1ade509c21e844d0136289c0a1849d04321b44495892f100a202441d89050abe35b426385910b261e9c07280fd15fa16c418081148e8b198c32287ed0fd61fa43f387dd0c3a0d9c31986830d461a9498093b127fe35bc5138143093a0864368892b125a24bc4028807101225644a489050e8a35ac2af93a71ada1ddc37787a326ea342c65782ef0df21ed23a2c7e70fba18743078367280214ac38f86eb0e8a4dd404f8caf054a1be43ae54018fce1f741b384c10de235b49ba85a3195e4fde37c9400a74f1f9c3ee86170c1e0d9c299855f1ada16443789375195e1be415587608abf168c9e443ab80ee1fb43f587e90fce1f74310861d0c2e183c1b6836b282a190c2af837b004613e421e844d075635bc6b8871301360fec36f86e10dc6289c331852b0b22050c24e82190da235ac6b6892f0b46202448293c88abf1fac3f386210c3a0fd49f788c31aa24fbc321836b06ce4fdc30e862107ea4fbc9d340778fd61fa4310861d099a01dc2af86f707ea378438b93ef280e36049d354098c763a220b0c1610d49501e3f687e927eb190c35253f3835a4e9e6ee92cd8fda1f9c966866528394b363f687e7283635326b3cd67176d36061b58367274d359e3338ddc99771fb43f48cba8abf01dc2af4cbb8c761a92626c607145b20b44a589028abf1f9c3f587ed099a1fa4310861d07ea4fcc6a888c30c76501c3528e891bc250242af48ef803600422ffc809104516a637e8de08abf1bf465d4077a84a1fac3f3862106da0dac226942b00ee050c04d8a2c80ef1fac3f3942b00460dec26686450756509422680770be617fc297853b1b022a942d480e50fce1fac3f68d930fba188430e836d06d6030c05e809b07f6027c5ac8a2d0cc60c842af45a98fce50ac3f580770a5e360429d8aa50bfe17cc3f68d9300460dec266864507565094226843d0b521f74310861d0c2e183c1b6836b06c2047c584830111de165c3bb87b912b22014495809b07f628b433192cc91df1fac3f38d8d0fce1fac3f68d930fba188430e836d06d6030c05e809b07f6027c5ac8a2d0cc60c84074855f84321b44094892909b7259c4214077a856509421e80230706) (q (ReplayFast.packedGroup 6 0x2840d2863b12b102863f487e716b620943ad862106d60db441f8099145e01ac6b483bd100e04ac06a806918ee27dc0c089590c5e4a5c3ad8825107e0fa43f387e913ee131c05048078fd21f9c3f58d97154e1504158883f00a618841b5836d013228bc24e82190286198c3ee80d9100e20c241fc7e90fce1fac6cb80531bba199c5f9882d928e0dac1b381ae904b014c3f487e70fd6365c6a986651bba1fac3f6875b0ca61a0431f87e90fce27dc09583cf0a3e0282411ce3f1c761d6472140a19b8e02846f087e90fce187430b8dd709f613546b947f18dd24a6a3d1c64f0d051d6e1e080230042187431083f50fda1fac3ad94090d151d7631d8682878304ac3f487e713ee0042095c3c1025601521e0c7e70fd2014c3f58d970256503a02ac7ed0fd60154345412b8fda188430e812b08a60f041fd864f278a07660ee87ed0fd6188430e83fb07ea18fc34181831b9636cc6df412b8fce1fb4310861d005e0fec32786c08227242441240b98432127404740a1a80e1fac3f48643014202e438b871304ea18cc01787ed0fd60d9c01693cb0d061d6a05cc0a1005e13e408940a1817202843f487e713ee00440118113a7de506205cc7e90fce27dc00d80b90021030636f863d0ca218e205cd4150256014c3f387e900ae28bc24e821900b62c2c01f87eb1b2e07641ff8053093a050c3f487e70fd6365c05c8b5b0eba35a420e8d8f0b4a03a40898841114e242c9e480c11b051d76029849d0432050c03585d9011e20744b388db08c5076655382b10a822a82095c0530fce1fa4a0a8057145e127410c805b1616006c01f86f50fd6365c4fb87dd03b21fc407288ef0f46198c31e8027025635a40888b5b01721d74553412b8fda1fac310860f090e193c1e086808223050c03585d9011e207441189671262210c41e812b067e04423f8c7f10fd21f9c41f8d8f13ee0db430783590cc600444168b5b004e04e241fc6170c1e165c2c986e1144d20b6029849d0432050c3ee85a501d2044c41f8807921224cc36747f18fd21f9c4fb80110f4700bc3adc0530fd21f9c310861d06d60d9c0d783fb17e61d6c6a947458b624f9c3a246d18a3e033a26ec649169502863f880e50dea0df43f587e90fce1f74310861d06da0dac00884dd0046026c05087a307fa198c36881410eba365c9f48b088ebb0504158854101b21d743b047a380a61fac3f387a30da22a943328a9e81431fac3f480a301421c5a3d1c0530fd61fa43f387dd0282201c9f48d97145e1e8c6a9480780a61fac3f387dd16122bd450387a3856219943d19402900b242441f47a382821fac3f487e7125624b44028807105a03642fb85411b2e31cc58446d180a61fa43f387dd13fa28e4553849d043216c418086d126821e8a515c6df0c710f461be86210c3a0f441e589f58ca60ff24acc7ed0fd6194c34147f186fa0d841ac87f112b20bb437288f30c5a35624f0c7ed0fd218b435249598dc21fac3f486430e261c541be92f8921b192431c48f38c8618e23f8c61706c20db408f87e712b223cc4f0862f0c661b8c37281b9037606f4a0a8427121a14cc725815103a21fc2299c533160a2bbc0778ac2921b0df4310861706da4f0403f888b079a11441cc80108fe31fb43f58def1cc2391c72b801506f21fc472c86830d02063c1e983e9282e39323f8cd2500a61fac3f487e70c5624343f8884d02b6063c333880f1b2e1e0c6c645338a662ce40748d1a93c30df4321935c92b31fa43f386e10f4d23ce32186170c1e273c2ca488b86fa11dc212484b86fa1b8c943483b8fd21f9c3d4480d901a212a407c0530fd61f9c6918667174d14ce07580e716a902ae0bb8ea480ef3a9478f827f1d85014e05587e70fda014c58384dd13ea33ac3f687e70fd201dc6ca44dd8fd61fa405380a90e2d02ae6f087e70fda014c58387e91b2a1fac6c986f70df202aa152c7ed0fd21aa203dc80700f502b611c82ec80f723c426e40538fd21f9c3f68d95060216c409f87eb1b261f7430e8617054a201441d895913c21eec3dc86f50dee35bc44581151546150415880d91052203c479853318961a7c029930109f612c403d841d097a358c6be85d10a0e0ebc03b407b93c21fa43f387ed1b2a0c04152880512b216c43ee87b90fd6364c9fb8cb90f761bdc6b7813f1076045402980ad13ea0394008836d1b1210940748b5700f64f02029c0e50eee014c3f687e70c42185c30784510b2e13b4a028d888a671fa43f387ed1b2a16c409f82a5100a20ec3a280530c420db41b580450a6527864f082a5100a20ec3f487e70fda36542d8813f00a618841b6836b0e8a011c29949478c8e4b9a44ec3010b62211609f8116854b1f9c3f6813f0fd6364c41582a51546150415880d8854b014c3f387ed0c420db41b582a50a67026c51542a58fce1fac3f68d93113a35f42998901108a1fa46ca85b1027e014c3ee894706820a9404f80bb16ae1754303812d011a368a4a3c9470fce1fb46a68cb90fd6364c44e8d7d0a6627d43ee888b01421d7c392809f17db02fc008489d8fce1fb46a68cb9128e22743f48d95060204fc02987eb1b261f74310836d06d602f40618b57013e0a94190834f1116029404d8d6f145614e410a82110ec22fb462586631b01353644e884510561fa43f387ed1b2a0c0409f80530fd6364c3ee862106da) (ReplayFast.packedGroup 6 0x18746d1cd9107e5365e39187271a79208e32d88229b2b054411b4d9386ea0eda6c8c62d2601363e5ed8d3d0cce2eba6c6c37506e63b3a6c4c15f1b0f18ac9f5884c9b0b05346ad48238cb2208a1e8ce9502a20b1c31a86330c5a1fac3f4823504961c5475392b9259639a21cec39d07a1360e125871499cb33949fe8e5699cb15ac2b38e5480a71fac3f380531b1a199c5f34aa5954a2a8c3f4809f154a1df46724c778fda1fa40298d870efa3452411c6330fd21f9c41187a705d61fd4710865718ed34ce9808e9a98ef1f9c31987e90f4e0b9c17587f51c92193c754835906ce0a6c74a81511d3e18d43f687e71d4a502c55381ff0d8e33545ca845308fa1c9c7508027007a31da5f0cb4b0aae12ea5e6cbcd0cd234ca5b9c7eb16e5208e4118be11b5535d631687ed0fd21a8c2138d749b031fa49754d7d814218aa6bac1bd0c5a251c0eb930126452f8632b8be096e72dcc5bc8b749ae33a9472c8e09029e00d43c34d6b86ea4c7c93f4d398fd21f9c6a08d390ef634fa688c375265249fa5a5c7e90fce2d2c5518d130ef634425f0c1ff1ad606ec172860f036e187429587ed0fce193c3638aa708a611f49408be11df63a7c7778e511dd2053c2b5803d0d1a4aaa5f0d40b0c1e185c2ca8d7117c22c1c78f80271e2a3c242b38ea90c6a00440098d7d039e4b5474681611adf06545d84be1a8161fac6b78ea51d4639245ed856b1aea199c5ec4b078fd62c1c2828f0f1cae2fac2b6872117c235143348be29afb3aa47848e151e2a053c3468567006e4aba6bccea3265e39226b8cf291e3239847858569263535ae6b88d6b1aef06c44f04d6b8c6a18cc6b584c725f6091a6b9d285115535c631a86331ad6132c0dd82e5004e18b495b86170c1e165c20e81b70c6a10849ff80849ad718d4013801109fa1fb43f381ff0d8e06ec229847d05ca4a046b58efb1d3e3ba4728814f0d1a00f42b692aa9ad735ac6b78e491d421a3401e856d254535be1dd88b712a2243c0a7862b0d1a374a6b6c68d0c5535ae0098eab1cc23c2c0a7803d0f0d2d2e3f487e7169634326b4c0a501a1359e3908bb29ac73acc77783791df6508c72849139dde0de477d8e510ad6244a6acc1512565350e229935497c31fb43f58d431b0a19ac5f04b758fda1fac5ba4d53a63a22126a6c375029e4f626a5c2d11cb134763338cf8997b009c65e47fd8c5600243fe891498eb09fc637c2d12591208e1ac882306c207fc0dd82ed0c6a0db4310836b004e04bc0088c750101208e32b8e451c4a38cc1ba8e21029e1fa430e860f06ce0d6414d8e4304fe027c68e88230a5638e42828ce10efa1de495948238c9e38cc1ba814f0fda1f9c310860f1046121c71b86c70d1a07749ec4823829e38ec71986350c66188430e8cd30b1613f421184c9104605f40c793f91729208e4308899128a217c47e88bd1c76390c1ba83b90e5a0f6463788229a3b3914712836106b20bb470e81bb05a233de0ee92c897b71fb45ed4cf185220352674cec31de63c7c03b92f51e1d33565f58ba698e32fac3f687eb15861df45d08d1d0cd633da561c7ed0fd61fa45614bdb97b635ec69d4beb8fd61f9c02992cd17d619a46a84c6792a2239425d4b798cce19a46344b738fd21f9c5bd8b790ef62dca5bacc7116ea19ac6334cd38c6a18cc665c58b099532f609780d4997318cc1244c778022004c3c3c3750776002445b89510fe502863c087870141244e48984ba98eb006c04d4b958fda1fac5ca8ce919a6199c66a4803900605fa639cea500ee4b247614c6f89ba38b25cac7ed0fd62e545cb86651719317632c864f154d316e32d864f2815312e971817c97e71df46704bc997922f2c3328baa97e34be42644beb8fd61f9c9668bf0940f1fac3f38a0717d61c8c3908c5a97d71f9c3f58a07013e1c946374bdd804e04bc0444ba786ce0d6414d8077013d2d6e3328bdc96af09fc7604b4b9aee1df46bc4b0b922e18aa583c6350c6613f428284cb1df92c160088af5814e0402577c4fd07752b0e6c88beb0cd6352a553c6210c3a0fea552c7e9013e331c3bd8cca95471e243c180a0947304bc0844a2f8c6a18b400f83a89223244494c4a2d829e4cca513c06b00da2c72510c269259d1c3e58d8a208e0f1c1c38786389437179c2954a0798ba31d463643f9895e08ac04c43f787ee186c1fc49fd893e4eba4fbc4a70b6a1892367c7e50d9d25663f482bf0e161dc24a4c3010f7124be32283a8925b19141d648db8a8a1794250862490ab0e1424984329087009c04048258a6e0e141ef40d98a6a036208bc143008e16bc08b4761827e0bf402281168a731b8c1c084ef09910f0615885410257181c51680d881431fa43f387eb1b2e0db4310836b0256026c517814301422a9c158854110a90286310861d078220941fe86630142009c3f387e906d60db4095809b145e1fac6cb89f700a61f74a0f8cbd00220aac0518d730a721bec3b089491296210a42ac8550fce1fa4310836b06da04ac04d8a2f0782506433180530fba210e496940282571fa43f389f7003604aa41fc6e70f4d0f0601183c0825704ac00847f98ff205f2418c1430562150450d8090900f07dc0dd47f18fda1fac3adc653017b0fa449740bb8cba1fc2050cdab0fd21f9c3f58807014202f405d8cf10e9e4fec6f240a1928e1d6c41f836706d6)))) (q (q (ReplayFast.packedGroup 6 0x18b43f687eb0fd21f9c30786c7141e09e411c8c5d0e2a232c78e8bc909fa132c4fe86a2941f1fb43f386c7029e06dc5e68c5d11950f4632783d0909b1c8466d43d18cb20f421cec01107960e7426343d18376016441180670fda1f9c310860f06c20d643638453090e21345078e9f06ea31b417683d115de334a1e8c6350c42208c033860f0fda1f9c38f86c7090e01640dd836106b231b4176858b08463a9474f8367053606dc45b895110fa2fa45538cd5172a1c8c65c80c707a132e602c86350c661324411806726561fac63483d909da3a6a636c0590c661fa43f385890f492fa602c86350c660d841ac84cb19a616241764a0f8e3e0d641b3829b058e01649eb93e50b16334c27e8aa719aa283c7798ec306ea0eec45b8951173b21f49624a0f8fda1fac3f48b9502ee09fc3918bef17d232e43bd8ec8909b1fb43f386c708a606ec0db80591046019c31a86330c5a1fac3f4860f141e3a7c752884d04f208e438a8ea70eb22e745f9c37507761cb445d8941924e2502426c0590c42208c033860f090e114c0de86350c6618b45ce8633048a092c74f8375077622d44a7884d0c5a251c9808e691d362f6e0a6930a941f208c03381bb00b21fb43f386c7036e18d4319862d0fd61fa4307814f141e2f3413c82390e2a3c745ce8bc892ab249c4aa4bc99de60dd4411814f0c42019c307848708a618b43f687e9077622d445d88bd129e249c47e88a91282217c396817d0d46251c9808bc92552109c74386fb00320e4a5e6c633048a092c5e4cef306ea188441180670c1e121c02c86350c6618b43f687e90d4635d44fe93d4941f0db4411806703760b949e080590fda1f9c36381b70c6a18cc316860f141e2e7627e84cb16f327f495b4b778022028c0674b758e4e2e52507c8230c42019c30787ed0fce1b1c24386350c6618b43f587e916ea3174507823901961c540088b131b22230c63487591bc12c4e1b6862106d6014404b4a0f97d6208c03387eb06da18841b58b9502ee1c8c58980690132283a5bacc5d091d2d6e2c787f4961b09fc5ca40598cb2196c32b805891971fac5bb47cd8fda1fac5e440598c9e01641ac8367053618cc3f487e70fba232c69d8b07161a06ec3d386bd017e2a9ca058cd5172a31c439385d30646366c77b8ec70f9a09ec4b2896711362d6c1d88b7305921df41a7821717692dce3f58d1d17412d6e63887eb0fd22f343be8b9d0cce341a05fcefb017e3ca2586c8cb160e016458682eb27c92c1e5838ea8961b193c4658d3b19ca01641ac8367053618b43f687e90fba0d8417680e5154e502c66a8b950e4e174c1918d9b1e521f344b78909109204a497587eb16ea2dcc5bc80ff1619232e327861d0c1e14ac4658ea5154e2f6a465c61d0c1e14ac02c835906ce0a6c67288cb0d7a193c5ad93df0fd2053c553940b19aa123c6368f2300ee2fca5adc61d0c1e14ac02c86330fd21f9c1b5836719c21e94175855727ca3a7c7528ea306ea12ec4728951116e0ee41e981ad16b53386163861d0c1e14ac02c8aa719c1232e32787ed0fce281c3638ef71d523c7c22988ca99d3075c0dc4ce58c9e01641ac83670536208c03387ed0fce188430781dd0d8e06ec229848719d233946d5940b19aa34e469dcef31e3e14147874d39972a1c9c6f24ce980b218cc3f487e70f4a0bac2ab93e51d3e0abc7544ce5858e1874307852b00b236ac670d40b091e31b40a88ec298db0d641b3829b0c3a183c29587e919aa123c791807719d21dec6704c6b8c42187498083f280b3195c02c4b7796ea2de45bb866516d1232e0a783750fda1fac6358c6d0776199c465405980b2379265ccbe30cca2ec25edd40b091d2f2e1728248960f3a7c2828ea2891f1fac5ad8d8e855f4c6c7514059928e0162055c6330fd21f9c98140598c5a1fb43f480590d49029e3f587e7199e365c6a0405986d60d9c411806700b2193c0d386bd03ba1874307852b0c6a18cc3f587e90c2e06c49ef8cb904f2317412380a70aae1644210932b01560abc2478e9f1de63bec73c8beb032a1c845d088038efa2fba247c36b06ce069c3f583b10a0a3c647878ea31d0a31c40ca866517950abe1b58367034e2d6c7798ea51e1e0dd40a7880281570dac1b381a70fd602ac24785051d3e3bcc1578e78891f0dac1b381a70fd63c3c7518e85055f2fac0ca8d6681571fb43f587e90fce34b46a08d3b1a7e34f45d78cf31446123c33382af042e0c7417a81432691029e31a93550156041c08480c5014e0042055c36b06ce069c3f580ab17b62c1c74f8ef31df639e45f58ce5032a1c845f14bdb96962d6c79140ab86d60d9c0d3882301562c1c74f8ef31df639e46728d6e960f2c1c05fc5051e3102ae5a58d2d1df6116c7854059836e06ec9a882e5015608e432786330fd218b43f5871506ce0db441180672782183c30b85950c3a14ac31a87ed0fce18841b58361034e1b1c62e8453090e108c995939d017e004c02c93011ae2230c69c4b5b8fd62f6c6bd8b5a9a731fac69c8c689ae33bcc78785051ae134e65f587590e4234e479340bf8c6a004405f80ae98d32d0c6348069144902ae9a881bb05ca193c30e860f0a56281c41180670fda1f9c31086c708a6121c6d5836b06ce069c6c880ab172a371e7798f231cb24cbc78740ab91861fac3f38d9717d602ac5db4dab8c42) (q (ReplayFast.packedGroup 6 0x3c8c4268ec284770dd40a780590fce1fb436181dd0d82114c9418d6b077609fc03b88bd11fa217c0bd8195128e39c20b2c8991035029647e881880ab015437886210fce01643f686c10c1e1b0c0ff848706fe18e4052863f25061904065c0590fda1fac310861d06d60d9c0d283f50d11029602c86210fce1fb4360860f0d8607fc243837f00aa1bc431c87dd03ba4a0c30e80cb014a3a7c7528eab06ea19141f98e9b07b20a940de81b1048e092c0b2816918e22dcc73480a1029a00646c440a58c421f9c02c87ed0d82183c36181ff090e0dfc94181dd00aa1bc431c80cb08461f741b693c108a61fa40a7839f097a08ec2478d8d0736092c13480a501a2230c35481d704f234440de8dfd1de63bec73c8015265a36221cdc0590fce1fb436181ff0c421b04307848706fe4a0c0ee80550de218e4065839b048d123e02a84ed073f01643f387ed0d8607fc0a786210d82183c243837f2506077402a86f10c72032c3ee84530c3a131c27e839f07e63634247824b02ca1d747798efb1d9e0e6c0dc81bd02d239e40ca80191b1202845d0439b8fda1fa41cd475d83ba1fb43f48d6b04f20e6c124448f80b21f9c3f686c30fd20e6c123439f8046188430e83fb074d032e37886210c1e121c1bf8453084e27f426584c909fa13341cf8d8d01963a7c7528e9b07760f6445a929d0719032e6c684cd09fa053c247824504f2032c0bf8d6b0022217c767801311fa22c41c9448f829e3634266824b04d2230c24783b51de639e476781950032356a247c14f116a22f44a788fd1152217c1c692a902f50e6e0d886a882cb0dac1b38165034d08ee310861d07360fca02ac0590fd61f9c02a86eb05261d3202ac6210fce01643f686c10c1e1b0c0ff848706fe185c3ee859508460db49e092830fd618741b5836706c214ac24780550eba069432086810c720fd49d8823b087e047c967475d80b21fb43f5875c80ab01643f687eb06da188430e861706d60d9c1b080d500aa0fd49d88397087e1a0c08f8a210349123e02c92830fce1fb436084530d8607fc3ee86210c1e121c1bf86170b2a108c6f2861d0c1e14ac411848f0f9a3a7a247c2790c1e185c2ca850703ba01641b58367029e05fc6e3885f10c223f444c88bd11d6245c24780bf140e18e40d68964940f141c11f89e19a4a18aa4b2c7eb0fd20f443158beb0ef21e143908d8a9047188430e836b06ce06b41fd8dc71007281c5f547dd8fd21f9c98247cd9af23aaa283c37506f23bba247c3bb1dde3bec72884258ad612ea1e8c6210c3a0e5c1f9405998b601621cec7eb0fd2353c3bd8d4480b3196c02c40ab89fa035202cc059104618d41b08359073a1af4327865907a23a7c75280ab1d2a31743e6845b1d4231b45e48eab05da392463882d1174219a45b940ab9046019c1ce864f07a23a9432c8e9f0d7a016431a87eb0fd20db40558c5d1d562fac3e6845b1d4210845e493c11aee06e4638932b084a19a4332848e884b31c45f587eb0fd2141a1e8c82306b20e7432c86570c9e1af402c86350fba0d9c9eb84251e3e3bdc79483d105363b1c5538cd50f9a27845ca845b036209f47848c71269e2f244b28e5f12ce0b444948ba124f62dca1e8c05927ae208c033839d0cae109479486591dee193c78f814f0d7a077431a86330fd61fa41b68c5d17d61f3422d8f0908422f249e089e1037a06c49958249048e31c413c824b02fe21644a8884f07a2141e5078b730cce1df45da43d18cd20f42212c05927ae208c1ac839d0cb2195c32786bd03ba18d43f58367084a0a6c2838ef31e463b0c5d380771006116c7818bc9109b352c6394803909a35aa283c82300ce0d641ce865706ce109414d805927ae196432786bd0c6a1fac3f4836d06c2317466a87cd172a1c8c13f8ec91d66116c75d842117920bb49e081b918e24cac5078669091f200c5d14425829e0e7432781dd0c6610946bb81b90492091c0de8279049605fc42c8951109e251c0eb8e8726123822212c059029e0e7432c864f0d7a077431a8633084a0b945e48249048e09e40bf8aa710c21f3444c89170a0e123c06480cb1609141e5f5928100b24f5c0a788230e42141c77d8d6d1dd1141e3f587e908b60ec47858cf90efa353a212c0591046053c033839d0cb2193c35e81dd0c6a18cc31687eb0fd20db49e08c5d0f9a141c27e8a25037209241238279019605fc008885f162623f445e8aef084a364425e8d8d11861c4c50783b90eb23bd2577c63500b24f5c31986170c1e165c5f84a259aee0e7247bc7590e59141e4118067073a1af402c93d718ba2fac3e685d706da4f0425886350c661fac30b860f091e132c390859707fe10846bb81b92656283c1d8848d0a62118428388dd126223da507cb4300d628923e6c7ed0f9a283c33586671a5d283e3f687eb1ac219a46984a0796ea123a465c4fd04f21d3a1cec39d0cae37921e8c159128e3a321cec3d11196281c38f836706b20a6c02c851f005e06ec41180670c6a18cc1b682e52782283c1ce4a0780b2147c5034a0f80b218d431983c3078e2ddc26348cb8c9e208c50783d100ce1fb43f386210c3a183c75286c71196368c2434a0f87a21c7c1b38359141e0a6c50384fd0c9e2bba5e4c58b08492bbe3f687e7154e1b1c46584531de601dc6b54a0f8c9e016441183d1037606dc03386350c66) (ReplayFast.packedGroup 6 0x1f741728eab01421bc42c582490996032408440a19d3e0dd430e860f0a563a8c58383bb1696027e45b855718cd01de02a86210fce01643f686c10c1e1b0c0ff848703ba114c941836706b2053c04f829b017e01dc05080590c7636ca03bc6210fce01643f686c10c1e1b0c0ff848700aa02fc941835906ce027c14d814f03ba01dc050cef71df63acc13f817f10c2216444c8951122e21f4050858b154a0b1c96440a1829e141c6be92c480ef18843f380590fda1b0430786c303fe121c02a809f06fe01dc31780a109fa332c6f280770fce01643f686c10d864a0c1ac8367013e0a6c0ee845306d608ec69d81631a220f4c0b08b950c9a069a03bc6210fce01643f686c10c1e1b0c0ff848700aa02fc04f837f03ba114c053858b084650340d88109020e048402d80771c8a3b247948e1904fe00cc065c85b24fd01dea0686210fce01643f686c10c1e1b0c0ff848706fe015405f80a70b1606c41ac928306ce027c14d861d06d62a9403b80a109fa131427683f3128e069c4018de4817f1fa43f382eb16b61ea2053c09f014e503405f80cb1bca058e2828b56819701643f387ed0d8606c4941835906ce027c14d86c10c1e07fc5bc8aa4817f027c05040a7813e3ca405f823a814308ec6f2409f80b21f9c3f686c303fe053c02a86210d82183c24381dd08a64a0c3f582e5037206f404f80cb0d0636cc0c7817b10b225444278947260239e49568ece813f18843f380590fda1b0430786c303fe121c02a82e503721f740a781dd08a64a0c3f587e9013e18bc37286f10a0e029c77b8ef31df63bd43ac816304f205fc4308899122e2514315872b01421de469041639de63bdc30e860f0a560dac1b3824118d64fc440140a780b21f9c3f686c108a61b0c0ee86210c1e07fc243805505ca06e404f86f10c5e029c13c8d6b1a2234ec9808160814f187430780590fce1fb436084530d86077431081ff090e01543ee82e50372027c378852b0c5e31ac15781631dc63ca479180bf07b2029a0b1c7e700b21fb436086c303fe1884307848700aa0b940dc845303ba027c31786f118d60abc283814f02c634ec0b083b7116e22f44a888fd121e217c0bd818f18e235f45b942af8c42183c980848682c7187430780590fce1fb436084530d86077431081ff090e015417281b9013e1bc4295862f0fce01643f686c10c1e1b0c0ff805505ca2de45a5409f837a053c1bf80590c7209241238279049605a404f8ef31cf206540bf932502b1027e124827906fe35ac68884fd199634ec322816080ab18843f380590fda1b0430786c303fe121c1bf81dd08a64a0c3f587e90c2e0d841ac8055013e058c96980c107363a547248ea31d4e05441cf86e705da3aac2ca82ae873f01649b9439b8fd61fa430b860f029e1fd49f2859503b23bec7598e511dea3bbc157c2d10ad6345c9798d1883b301646d9862f0549058e04f805500b21f9c3f686c303fe1884360860f090e0dfc22992830fd6058c7108e9f1d2a39241ba81510072032c34083d3076e22dc4a887f30012004c008805903b1032e320863f0195058e04f805500b21f9c3f686c303ba1b0422981631b6618bc15741638fea058a157c059013e18843f387ed0d82183c36181ff090e0dfc9b9409f80aa18843f380590fda1b0430786c303fe121c94187eb0fd2027c96982af1d2a3a8c0a8839b0dce1d343a587a50f4e09e427e8557058e4b721cdc05925a63a540a88ea31c923a941bf87eb0fd2188430e86170c1e0d841ac82ed1d561654168856b084631dc68b8d190cca4bcc67a8ea707e60f441ca86df0e250abe02a8059013e4b4c3f587e70c2e183c0a787f527ca16541578efb1a4a244c4658d62855f1fd402c87e70fda1b0c0ff814f00aa027c31086c10c1e121c0ee84530fd60a9431786df055e13f43a7827902fe344442c8951109e0e6c7918ec318de39621cdd3e5037206f40a783d92602251c73b8ead1db64aa41b6c25102b10abe3f380590fda1b0422986c303ba027c96987f5029e141c1dd88b7117a254447e88e510be05ec1578f0f1e46109472c42af8fea0dac1b3836106b206544a38e8f1d0a109472342a580b21fac3f3874d0e9609e427e8d6a813f015431087e700b21fb4360860f0d8607fc243845325061fa41b383590536027c74f8ea91d4a0a9431782af0dda3a8c98d855725d61ea2157ce491d2a1fac3f487e706c20d641768eab05a24cbc75186e31d4e1d646918cc91a421c9c3bd8d0f0982345a152ce9f06fe01643f487e70c720a943d285570b120aba152ce491d2a3a9474f87eb0fce188430e836106b20bb4755864505a20fcc74d83d9197e33f43918cf8813f015402c87e70fda1b0c0ee87f5013e058e77b8efb1d6631d4728409f9bca058c02c92830fce1fb436181dd00aa1fd415286210d82183c0ff848727ca06e41ac836705360db49e0861d0c2e0dac1b0823b09fa027c08f81cf073e069c1cd409fa7ca1fd43f587e9091e027c3908cc9164e33b456e877d01ce3982247d3e50fd61f9c13f87270e4a392c5848d2301ce2d621cfc62f06fe185c307843f25fe108c25f859482c7379402c86210fce1fb4360860f0d8607fc243837f0c724a0c0ee80550fea0a949f281b906b20d9c14d861d047613f41cf864d02c60e6a1cfc6210c3a0dac1b381a70c8a0e6e1f98802854b))) (q (ReplayFast.packedGroup 6 0x4b040af49fd802a056a486c37b0dc224324f0c93d0e59259e26a84b692cb241c4b7495b823201924a8c453082d253e97884b69297105c1e984270751252694683b8927f12dc97e839292731bf411a493786fa33aa498c7c50e5124be2b484ba925b116c1dd49278d9a504447f49258e5e12ec3e285570f59248e1919392924304fc9cf491b86f62cf2088c49102210f060a083c08e8b04fc3a2491987024eaa48bc14f25ed2096249882481b3050406c48558b4e215248ac7e1129124263f593cc91bf0aec9b848a78fd64df21c6c37307190e4e1b98392822b04fc08a47c98fbe1f223e5c7df0f951f1e3ef87c687230dcc1c8438f86e60e3a3afc7e30ebd1ed63f087b482b705340ad43b586ea0ed21dcc3750771057e0a6815e82bb05340ae4159829a0562049c1430125023e0a1808e81af050406b40db8282036a3dbc7e10f6d1eee3f087ba8f671f843d947b98fc21ee220bc377082d10661bb8418882b0ddc20a441386ee104a20dc37708351b363f286cc90df229c4374841914e2102462c90911bd226648488c490932424424400991320022442c899110920e644c8838920724c448148dd9262237246ac93111a921de498887690d724c443548f5929623d2478c94b11e123064a588c0911b252c446490192b6240247dc95b11f5234e4ad88d2912b256c44a4913924e24e241bc927106d204e49f8812921f254448d490b929e24da482c94f12311a3e492868e9207248c347490192421a3a315c9150c55181e485860691ff241430348fd9206181a451c9010c0d228647f8606869f228c1a7480191420d3a004c80100111fce3f9800891d71fb402c87e70d8112de1bc84b689770de425d48cb86f64b52094c13d025102460a180909187054495c423582a208d20bec14f02f905e60a7817882f7053c0bd43bb86ea0eea096c13d025922f62ef89fc916f0dec49748b186f624b205cc143017122a63f29402914b0dec677489f805e4f4a44dc37b277d21c602c942090cb0aec9e54861894e4eca42dc01d267121661bd93828137052c04d40958296025204cc14b01310ea61bd83a8812f052c04b411f828e047a210c37f08410e9e1bd83a6875b0dec1d644c78702131a262c3810989130e1c084c2874b0dec1d243cf86fa0f3a1e5c37d07950f361be83cc89930e04264441f86fe107a211c37f08451dd63f587748ee71fac3b947718fd61dc23b7c7eb0edd1db63f5876c8273051409c47db8fce1f6a3e1c7e90f850fe60a583f8885f10bc02a484d86224e7241fc65b2505208e1a7889f1037252c4324819869e181c9d088a4902f0464083480391360d3a3fcc34f114e22923e6c659090600ac9e3475d829e4b621cfc3750a0a0e7a3a7c6ed26e51c5e378937289970dd4265468992ce21c2283d28d109d132e0a787f8891f18ec3404425858e06f40dc43d185ca06ea1dbc15125b90e7e2b3931887370e04265436d805a33c2157c1f700520632152c37f0c7108ee0fb80290c7208fc0c6423785d606ea0ecc02702c7004c00841618fea028617587e90fce20fa04fc3810c71015602c928300aa36fa03bc15106d901563f380590fda1b0422986c303ba01dc04f805503b2372a04fc05925a5015631087e700b21fb4360860f0d8607fc243805500ee058494180a11d4a027c75541618fd21f9c2c786e70f49027e02c92831d3e1f9c3f686c31d46058474a805500ee141c36084530fd608dc0b1862f0e9a1d2c27e80c90776027c08441638c421f9c02c87ed0d82183c36181ff090e4a0c22980770a0e058474a8e9f046e05440b18951116e0edc1ec8d32846f054402c87eb0fce0b1c0d8940d0c5e1d343a5827909fa354c11b417fa51a21f2050c0a11b95058e283890f02c5058603b8055017f0b94053c6eb05260922050c6210fce01643f686c10c1e1b0c0ff848700aa02fc6f487e700b21fb436084530d86077403b850703fe02844a8890f054a18bc0a780a702c1058e31580590fce1fb436181ff0d82183c5bc8d2482c31fb43f4860f0d4618ac4fe8d24814f016403b87e70fda1b0422986c303ba0a943178d8081431fac3f388b710b20eec465927e80ef015431087e700b21fb4360860f0d8607fc243837f08a64a0c3f580771c423a7c1ba80a1014e162c211863b0d020f4c1db88b9127e205ca0681dd03620424083812100b637dc0198074814f028402c928300ee3a7c3f387ed0d8607fc1ba80550c421b04307848706fe114c3f48ea3160e0eec45b895110fa239405384bb096e155c266816105d61ea20b0ce9502a201643f587e91d562a8c11a824b0e2e1bcc9b940a78fce01643f686c108a64a0c03b8e9f06ea2c1c1dd88b712a22394751861d0c1e14ac02a87dd05ca2f8475540a180b21f9c3f686c303fe4a0c03b8e9f00aa1884360860f090e0dfc22987e91d4a028474a8151014e162c211842702c6058475586ed0f49058e1bf837507760edc27e83d909963a6c317930082c30dd445a88b7129e2544454890f02c250340d889e082c33a941ba862f0c8a132474d84cd07b20e32053cea902a23a7c1ba87e90fce1874307852b1d462c1c1dd88b712a221f447284bb096e155c0538235058e2a8c3d48eaa814f13343f587e904961c5c75387590dfa35fa050c0590fce1fb436181ff250601dc02a86210d82183c243837f08a6) (q (ReplayFast.packedGroup 6 0x3822050d2831e061a34791883f0ef24f5c752405381764a0c1b080a11076198c41680531bd102ee1b08055085e1fb43f481b10d4a18bc43840a180aa02ec30b860f0b2202842c9438d88a635aa1b0c42f0fd21f9c1c68c7706c10e86767823486c31fa41c683c509621de41b3894706c21f7413b928100aa198c3f5836b06b220fc0d3829b005e3a3c40783a1172a33546f287231a9e32542d48d34871b0e344e78f27280e276e0de842f03ba251c41f81d71d223aac70c819513fa4c940bd49cf871a3ca421781dd0eb2251c41f8e911d560654339817b2642247a1e2c38d17ca3c641e289cf1e4d0f161c68be51e521d6478c838113b6198c94180590fda1f9c30b860f00aa2e5c37886390c8a3acc67c8ce900360b94008859707360f143604cf99dc61fac31086171c3211446944b97928e3a4479487590cc61fac1b5836706b220fc7558ec9034e0a6c0ca8b9697cb2f946eb4c778dc2501c0d887a697cb276c3f387e90dda1e942c693d707021f9c3f487a50aae016477b92810c72109c3228be5107e39225f2c0590fda1f9c01e86c1107e114c74d8e69082a00646764ba586ee4a9a4e7c643139d2a8e13c824b0489276e9418dd28ef34a0c31086170c1e4a0441d84510b260e761758ce880a70e74029438d871a198c310861d00aa1de41fe880f8c8a0e6495b47798ea623aa029c80f1546014a1cec7ed0fd61fa41ce8aa30ef6347c690866717490e763f48c77073a199c5f2877d173d0e763f587e91b161df468b438d9a8e3524941842f0fda1fac3f487e7071a3b4478483730eb2251c4ed8d4f1aa239fc3be8779003233e431581b113964a64354438d9a8e352433187eb06ee1a341c68ee1128e1d644ed9331121e19cc41f92a91d350e3634683771a921bd43bb9283085e1fb43f587e90fce185c307836706c2251c6f0875913b6353c6a8862b0efa0e744e58cf90b2e06c417286a904ee109c64a86fd071937864a383770fda1fa4746814d003218ac4e5838f084e10b435481d71c29351e02a8cfb8c8a10bc3f687e91a8e1a940d88cfa9a8f19141be8777250610bc02c87ed0fd2185c30786390d4a06c46a38591097e13049d4800b079d35266f0805506fa352267dcaa30fd21f9c67d4d498c861ddc941842f00b21fa43f386170c1e501c31c81b10dc616446a38aa319f5351e3f487e719ea35243be8d4699f733f43bd8cfaa537053400c8efaa533109c1c75283a5060152754cea90d994a5e5ab83ba97c32f849aa528f8eb21ca2943c51f0735289625b825114494a0e02c87ed0fce11d43605281885e1fb43f487e70d521a8c0d8862f0f4d20ee21787ed0fd21f9c3d2883b0c5e4baa93dc9550f213c7e01c87fe9e2b075c0db4f0b89f602ca77ec37713c53bee9f683909def191c31c4ef59732228a779c1510c553bbe6b886729dd3159c25d4ec99d563ca413f8ec89db7147c1e74ed58032056a767d2db09713b1e427928502f93b060eb84509d77243c3394eb38c4218741fe4eada50a3602754d41112d93a8e56f80da9aa700641ec8d529d4311142104e9f87b20e3c6eec53d1b2536fe6ee81951b7d3a3e1be80109d130ae43b94e85828623fc47e85ff15be02441a480da9cf3047c18680b49cef0c1c08f4e618b66165a716c339027138a67148e2d0c49397e27e84c69cb31bb42c684c89caf1d643374e5587a61a12728c02102dd39360448083043e026a725c7570e59391e97884ba9c8b14141dd4e4382fe08ca71ccb99275938de2668557099138ce03680909c4b09fc0be4e1d89fa37f626684c69bdf193c31c44c389fa13342614dcb8b1a34c26e3c5ed027136ce22983ba9b570e040084da38616086c1b74d9b8cb20f326cbc7590ce505e613f81789b2313543814d8f84fe08ca6c6c18f02f5362636586709b0309e40be4d7f8a0a0ee26bed3910f9535ee98884189af313342ab84b89aef13f425b4d75896e35c61e984fd079d35be14d80cc9adb13f41dd4d678a3e227c1e784a1079e34c41f6857e99c311b46704d63a60e056a6b0c59f0725356e15c87709aab11b41f583cc9aa70e3c4e6815a9297116c4a58d929a97077493f4d4589fa0ee26a0c63f07d20ea269fc4e9099134f632484eb075925461e989509a7713b442c4d3985861dc2699c3e30e3a23fa2bfc5730afe1892698c6ed073534be986838e9a4b116c99383ba9223105c98889109a470f4c1d24d1d88364d8c25c4d0fa64e0ee2683c6e119e318f431c4cef899a12e2676d29f071d3396158881899c30f941e64cdb8ca60fa41e64cd380460e9a665c49f0751319e3298c66999321241a74c7587a631d265cc941124931d6266885898e74a8420d4c6f8dde2f32636c27f24fd31ae01183a898cf0fa41e74c5d9aaa0ee262dc25102bd2fc621384cd07592fa62a3877097c3155c25d4bcd86f618fc31c4bb580323e225d3c25104652de61e984cd27512dde396866b02f92dd61ec83b892cb25943e54b738eb21c024a7c94f0c552d6e1e984cd16b30ee45abd317096d2d2e4418232968704bc4214b3d89560262593c555016909c6138817296271e4c31c47d38fa61b02584c37d11dd112e22583ac960f092c38c4b058f8a1b224a8c95107992bbe739881895bb063c0ad4aa789fa114c9e34aa5896e289696d82328f7f1b843df87aa94430944507c233140f) (ReplayFast.packedGroup 6 0xe6a770c3d907213a560fb80290cb63a544034ed98caa341a182c1bb060a06da768c1d50371208e0a6814f055a208c0cb4ecf8cb61b22764cf15012d27de2a289f69d874d8c25d4eb38dc623ca755c2b91d121dd439a88f29d4f0bac0844ea583aa0b7616e81b88fd7075c3f54e9b88760f9c3124e918cc200c47484e9583123a4e0db832b056a39b2748c189056a06ec1958e8d9d1a06ea710c1f90cb6388419781b7005a06340c4828b1cd93a3e0e981b89d1b06dc736c223060a0dba732c2b506dd263e0e381b692eb00a44ba47e9828a05243f44183828a05240a6814f0306263c7368e651cfe002c3f44df1828a051c1728100931f060c0a38149004202c24bcc14b028a25d20c1c18306f625e44da92cb02a2053c0168e9292f3060c011837b12f200420c1c3650296051c1af836906ae05340c1898f1be2352600d933c931f052c0a38151136a216c6fc4183830607444c749b58042051c0a4936a932f3a341c9498f829a36da4bac1f70101060e01f814d12ea060c6db49818cba35224bcc14d029e00b473241838c32188c228837f02a2053c010864702e609a40c18e9292eb052c0a38975136a25e4023898e92eb052c4ba804b008a26024bac14b028e265c02489748307008432392f9036e060c0b74e8da5fa12e2736c151029a39b2743c023016139fe0a38149016139c637884c69cd31a94353830f1c9317043e14e3f87b219c46c98e3ba64e2472714c661079938860fc81ba9c33150c70ac5e50c49382632b87cf0e9537de37782469be71a342b6841a9bd30ddc9554de5a50a4a341dc872502f9105e00c84169bc31bbc1224dd78136087c0db4dd38572356c3ba87350e7e4dca6dfc7411ab536e62a387729b47193c6834d8b8a421ba426348a78586229a6c3c867038535ae10986cc959b10f42104a039406011c0258a1094072b340248a029acf08ac04d4d638a8a154c0694d51823a353e00d80ae9a9300bc29493c69a8f504c06d4d438aaa1dd269ac589084534a6373935a9a4307e478a4d1f836e0cb40dc4cfb8c9e1b4c3624cf98b6a16ec264444f8c76113c66ac6d30d4d014e0298da2992b014c6b3457f80a615fa4fbc05313ed236e02988da98ef014c9d248df80a6237a638c05327711896029862486df014c1b74c5b8a0a0ed2625c22117d7072c0db4be580a606dc0c4818d03960ad41b74ba38aae350a5d0c427172f114c2104b95858e06ea3fac7f516a52bb60748aec967300cc3ff4b17a5e224ea4e6c019072227340ae4b1588a6364a586c3290f95231e463839295874e3c3e54aab95ee2d140738d0093b7163408149cf95562c5c0758b14928f12f42c948eb85d606e208ac8050229231e0a693ec9127053c6254871804205c241fc9530f1d20ee1e98d92905b272c1c8480f8a520a6a3facd1901ce2c0a3f6c6e50c711fae00d80608fd30a4406647e7829a1be46c3815c8fbb15a425c4621807a106a209d28b0825187631880108c2f00641c7460f89aa0e422d4c03103151376961842f910208ca20bc391139a3b521e2c1dd036d0ece00d8119016d0dae172810886cf4afc5ed43618b16108a1acc77b1671069e21f842082c313bc26340bb8e420eca050c6ed0c71016638f87c880a74a0c0298dd280ab09fc6b5405380aa23ac2418059017619143f687e90d4a06f43f5844d084e251c1b0836b06ce20fc0d380a108a6014c1e98161029a0d647108df700760054488868d13b60f143ee890d257e3a5462d8ea686b3014c1e988eb08a602844a3883f06c20dac1b381a70fd6109c05d844d085e19140b087ed0fd21a940d881bd082e2fac0ca87e717421a3417a831d13b61fd407282d5112622544ab89690f7217c43e5416186ce0d647348df3029e00dc488868d1d221f740b0829b1ce22c3474640bb928e36e405085a90fd6109c41f805511d6120c21781dd0c42187430b860f09ba00ec7148e3f1c4202ec42b848e8fd7014c050894706c20dac1b3883f034e105c1e98beb085e1fb43f587e90d524a040d889db18e21df43348665174513760a6883f11d6114c488868d078a203c05d8e9b09ba3b8a407c5a91d4e137479343c5907e02844758453085e077442b88c7082a155c41d848f1d5502ee00c80530142251c1b0836b06ce20fc0d38417257e4a741c986fd1b7e0572050c05511d6120c22983611c76251c01d8e87029a0f1405d80a112210f1602a88eb09060d8471d883f1d4a251c743803b08a610bc0ee8645256e109c1e288c9250a36fc0bd40bb86c202ec76c47f180320e4a3f3c14d06ee244458580011ac51de6011929489bb4f5c3bc448f832a05ea20bc3d30fd61fa456186690cca2fba1b0c05307a601643f687eb091d014e1b080530fe20152029c05306c2105c26e8f0f25063c0c1bb864500b2251c95b890d1d0e109c2268f23029a38243468567006e0054958441780a63c7402a88eb00a6251c74383610c8a4adc2268e09002a4a0c78180370fda1fa435281bd084e0dec02c863908a60f1446392bf02be094476180230ea61bbc67d8f22878b4a0c7818417082a1a342ab883b1e450d8694187ed0fd2188430b83610c760f1435245a9a5061fb43f486210c2e190ca0383c59d821a8a1b0c053128e3a1c76c801901760e3c94e80a1029a4a0c77e8f0281774a0c78187ed0fd2109c21686a903ae))))) (q (q (q (ReplayFast.packedGroup 6 0x3a45754aed828a051c5764b0382960514504849d09222ccc3598b2c946b05140a38149146a03a451e4b01829604ec0a3814915ce2c0c5808a05146e2bfc16582cf0fc20ac410c849d27cb1fe449a86cc96a32c040738b50a7c3039c2d88b52947f05140a38149147e039c51b53df85463326664812c966f05140a387890efa1fd23bdc145028e1dec576caed166d4f66016818a9d8b4ed445f8d92974722ac457928d25da364c5d184b88f7f16d43df4dd985ae06e24ced3b3133931761ba83d918b936ee6ec81951b7510ce00a801908653a2e76282511d154f5e07d93d58b72047a9e9cda30fb54f3629885d10c0d4f2e15f870d0ee94f26112809aa78b00e400453c1887a108a9dfc1ff03754ee69ee89f71b354ed60a78008a7670f3c25093c6a7631b7c47953af8dce1eb29d5c423093e4d529d3c43706c14e9637087bd0f554e86487884ea73f234420d4e6585ca00841348241048e18bc1e881b902e2086c19981cd1cc94e2626680b6a6f70b940dc53718bde1f6a5b9c4d516e52f261bf8bc8a68307ec0f8836e8897007c225533f848e0acc12449f58c1618349e389f507954c960af92ef884a08d2727c6472515388e1f393a89c33127c3768cf90dda34c470c84c89c370e3c2018d929c27139428884c49bf312e499f878e918f0dcc4634df5959a177c211485b8ca22f321dbc6e10f7a190c3d386bb0c710a661bc92ee80fb194c1f4863f0d09001600286190c22216c25885930b22051c0a282eb0201001642d814b028a051c0a485572712107403e8005099a4dec14c8033076e386c6f58df11c4602bc1258101058e0e821dbd3890aae216c0a3814b083a4dec0058e1b076d0a6626684531c9e05140a484fd0a0a0344709827905320a4c6fa8df909722394476928525bb22149c943b7828a051c0a48deb1be204049a082c7076d001670d80049d5f4c9493f4e1b80fa4e24229885b028a05242ab8e2f0016386a002d389083a052c0a3937b00093a760a281490016033a727c3bb262e12d2717c37f2529386e9c19312800b4e2403e845310b6155c0a28149000a09e40688ded89fa4c4a002cdeb028e051408082c71be24d040a4800525ba13f4067800b016101f642d807d1bda37ec6f58df1268238bc0188145028e05242ab8101058e386c05984cd097223b4442932b1b29386e6f58147028a04041638df126820524125823511064bc49c184ba9bf7052c0a289749bdb4e2420e937080fb01f49c4841d25e64dc46f58df1101d01f69c4841d26e23a749c4814b028a051c7178dfb006a393c6f88eaf02020b1c42181450292077403e932b2591203e1b2814506ae052401780cd101e033a6f5cdeb006600e46f64deb9bd600d470d53899ca64e229cec7cf27c14e4e93f8d95272307745ca53899d42369c0198d9ea70713f4067537d819a0344017852a876f0334067827909fa0eda9b5c277016538be6fd80331c5d4d066fc80331c453ade1e9818f0d0d394e0a5814526e93806374937290b7216c7008e53006a367a73ec14b028a00ac23b80829ca74d0442d4e35a64a056a700cdaf0b16375242dd36b029605140a3937d1c6a00cc01c8e011ca6216c73e81011be20b1c75b801b0296051c0a4805d037a281c12580ae940f00045038234a6fb4dac01d80371bd635260a581471a914dee00d805ea6eb009c041537182961faa9b5c14b028a009c0ff80808da305140a486d0a6cb1d8c38a535d801e4cf632b86e90c71104e0a3814b2679001e00280070d1a104a9a4c01b1b3d4d060a584450fd54ce631e93338ec61a1a996c6e504894cae13c80cca653133412580b2a6470f646e4531f888a1aa43ce842280f3129403c531d85760acc0c549478b6617744a353198ad612ea986c63b1bdd4c2e22d8786a61318dc31887130e320c3c15d836e9043036c4108090a60b0ad410e818103591d7e158875ea6071bc49828249065e04e428d9302a60b1bc419a80c902724c0e2f1839aa60315ac25c4a2f887e28ba97ec54b0a860f3a97dc4b725fa0e4297bc9cb12394bd69c4825aa5e711dc2104e298cc200c471493c70a8a0ff2973c21b06dd4b8e23e84209377151c3b64295805a0a540c649a3823204024cec3fd079d260e19e85ef027125ee252809a92ef25ec4d1899d12ed25ee4dd897b00de260a4ddc069133a26ea96cc11f01654b560fa836e9977073c65d52d38d6e4d92967c1d10c8e1a9a966c5b70d454ae615c836ea56f1b9c77b52b58ca24de265dc1b70372347c65d4079843e01e404b528187b20e3a784c4d5132d39463be878913dd09c678481d104e23c240c1864725024a6472852b386760cc40dd52af86664dea956c3370fb54aae2109355079a4f1c4fbc5dd13ed4aa615a816ca54f10b41c7528383a2191c3554f0f8bd238b24cec06d00d6267265dc01d039e32ec787928302e534762b38d1ca517002c0dc81b702de05cc793830325154a8e352929f8d6e06da941c30325054a660dc81b725170cb4941c21d06dd4a0678480211e4f05cc15d816e9e1f073c00e8cbb057605ca138cf09039a3c9c78782709c5300c47144f298aa21dd2101c0290cb6080c0c6416b804205aa793c6471e113c8e2dd86249e3b14a40694f19839a06e2787c0211e1305340a88f749e0722344484efd8582033271dc7591c7619ca771c5df0bca) (q (ReplayFast.packedGroup 6 0x2c8458f93f30a66043c3fa93e1166e24544b08957271e049c2e98b4d0e82507c3db8afe824f052c0a2810501ba039c506813b120e12743e48aff0e3e507a087c61f06be18644ac870b275e1f0a086c14b028a041406e80e7141a0bcc51f861f0276051c31188010ff24eb41a7941112c64d2c9fd8b41021a043c093881927c216bc2d58aab16921a541ca8aff07fa198c9a34127820a037407381450296283417985f10d9a2bfc09387f50f720d6435986b5144e2d1a093c14b028a041406e80e7141a051c34b8761139d043e09d80dd05e64eb40868801282217fc0a58145020a039c5068147011e011402389cf15561a64a038afe821b052c0a2810501ba039c50682f3028e125c24e8aab15fe1a644e780451b0d037608283650296051409d814706ae05244ea8b3115222874086860106422c843f18541024e190c9d294250a660ca42ed93fd1a2a037468286b70d5e317c9d88639041601a4372880127be21dc56c81eb02ea0a6a06ec13b020a0514598814b143a0524548832116421f8c2a08601021a051c093864313aa4e94a12853306524ff468a85db01ba1244035810f0422307c34b87f50b62241c4b087ba821f200440c85ff021e023a093c14915220c8459085410fc61804086814b143a051459881050276049c68a8219093a4ff40918830824f05145988105028e049c19483250a661ad462f47458ca21c363739372824f0c8459087e30c020374086814b143a04ec0a3870d0ff2049c4b18c1f008a383403186950fea16c43dd470d82922a441908b210a821f8c06e810d029628740a28b31020a04ec0a382110416307c62f942f0d321ad43fa8d010a6616c43dd84970bb63bd2190c0dd1bbe0414190860101ba04340a58a1d02922a440a289d50276051c32193a5284a14cc3ef870d1a2a08649fe87f90bee14ec4b18d090f761c2468c470d8c862754a11460181ba04340a58a1d02922a440a28b3113aa041409d814706960a8c15882a915b22c8464493f30a66176c300870b0e1a1fd468485b10a761eec3a28961008a011c4838c1f1556127434c8d148c03052454882b116420a8c56c89d50c3e374a06ec1491522275430f86f501ba0a8c1588ad91ba62c8206ec14b143a037460f8211021a0524548810502762a8430085f70a821d84590880506420d3a550c14b143a037460f8045042205245488cf50bf22a8267ac14b143a052454880dd183e2e7e6a3876081bb1bd4086814b143a0524548861f06ca50bc3fa85b1024e0d2410a8219173e34544848699164234042a0804701b9049ea1787f5029628740a28b31024e345434c8d01092e011c67a85ff011e01a40358c5f0d6e341267ac14b143a50bc3fa81271a2a1a64680810d107a045a093c5b10fc204340a58a1d02922a440a28b3113aa041430f83650276051c093849d16421dd41908663115224cc49a941102261fe4a1082a3173e2b6445393f319ea14cc29f85db11fd50be086814b143a1a5c3508d151a02011c2d7942f107a2112a17c14b143a127410c82f9a8221b32086c105068a0d1c17e810d05f20c0460f8c891a321a5c68a814b143a12740a48a910c3e024c55081130a7615044998d0916421b3c33193caa85b1eec24b8ef4a68f086424e9346a857051c0a58a0515ce04141088219159e1a5c57f54258c220d5ca0e87daa7df1a543bd4d17892e011c45188d308611ece0829427274a1bd40a281470292265468b853327de05140a38aaf0652173c576877b0b4650943d95427a74a1bd40828145028e03ac077898d1a2e14cc3c485cd063a2d3c56082f50f6a50965618956969f05240a393ee910f05140a38105274a266c68b853315760c6c51f86f502760b2c59b82d10e162b5415493ad110e096257fc145028e2bfc0738b4ea8475074a0f5421855a024c08687f8a83f187c1b286d30ee5507636f935a9a2f18441ab87db0e6e4ec2590c1051642345a3fac105028a051c3fa541b863a1f22963d2c702f92d460e881b4964305140a38b5095b304140a28147198e2c840748ad8a83300b40674b138d362c4a3d4c6bf0f51505e31d86d3261a503c3c986a2a82b193c5e6541388a637a23bfc78b0f0a1dfa082c145028e04146d7540f8da6193c361540d8cae4ec2a05c6e90a3a0e6aa04c47d26a9501e10c86cc924f086424e892699cb15046725405888a108aa01c6e504da091a761c63d0ec61a026a9c63d0ec61a0a5aacec30831001e0038ba48f0706546a940558a0a01521acc3590f061df45aa435986b22cc208ac115069d50060a38145131a052451885350a822ae49e98abea7ff20cc06d4f01828a0ef423a8b290cca3c02586c5db16194ff610c8afc824f08642a082b106024ff40938afca7fb16c424e83c0864327540a28b31028e0ca4190853327e6331a9fdc3ab0a7e036a588c61f028a0ab41548b11163e1c3445353f18c3e0d940a2897112c61f2438f87710dea1c249f853d38c3e18441b283570e721dcc9e98770a7f305144d48147062e0c7459293f7a7e614ca3dbc14501ce052c50682f30c3e0d944ac87731ab64f845a986630dea1edc4af941111514fce30f861106ca0d5c39d877327a6356a9f8c7b716a54fbe3858709016523d63868afa8a1323f447a8508a7d705140a380ef01d61e0c56053e982960514504821916654f9e0a28147166a) (ReplayFast.packedGroup 6 0x2ca433f87730e7e3aaa06bc059020a018c074814501d62cd40a48a3d0b4a2c3c15680ed0dea2d3c57683010f76257456f80d681db041402c806301d605240a280e9166a268430f83650ee21dd432893730e6a1ccc06840dd893a126c599867b1651018e02c8105021e1ecc03180dd146a052c0a38a01158a0ab41b2861f0eea198c3698ae9115224cc1d580d681bb0d9430f80590f661dd433180dd0e3e04140a2814701de263408b8aa901da1b4c55e40ed828a05240a3810500b203bc518814b13fe22a44948933271e03b4a0085330f12506a076c3ab01270ab406d4063820a016408783650c3e1ecc3ba8663028a051c03188a7012603bc4c681268127060c0a581450276051c51a8a0113262abc5748ae101da173c3f28219093a22a429f893302262264483809307c616842cf8017261d049e1b2861f00b21ecc3ba8663020a060c0a581450276051c0a480f101de27fc4c58a31157a2ac43f28219093a22a429f89332822044c44c809307c6005c00488b3022e23fc2d08d60822f01640828145028e17342e4853327a62ae2087c145028e4f9c0778abe81bb016430f83650f661dc2031c0590c3e0d940a3806315d61ecc484406380b2041430f8365028a051c0778abf284e242202cc1050c3e0d940a5814700c6266c5738a0500b2084410a8219159e2b1c57f869301ba2c84484867d283a1dca06ec06300b2051c1a48149146e150406d806300b250ac3fa8147029628141088acf020a2b9c10c8aff0d322bdc2d68497068e0d340a28abb027620ac56f8b9911fa1ee42ec80dd15f10436092812a80b305140a380631576052451b814b140a2b9c02c810d00d201ac5698af90d7e045c1a282ef15aa043c590854101b6051c031810d028a2aec0a58a0500d22b4c0358af90d7e2b9c082853303d6049418d8ac31051045e0a28147020a018c02c810d1576052c502806915a601ac57c86bf0a661f7c0f5812515ce0c6c0a48a370c3e0d9409d81271642045c4018891271e2b7c3e480db0e3e14ec3b8870915f507ae0a38063028a2aec082805915ce0c6c0a48a37133604ec1af86190eee0b2c3e18643284a14cc3ef88871642049e2a082b115f9043602c810d028e018c5738105028a2aec18d8149146e052c502899b02760d7c30c81270eee0b2c3e18643284a14cc3ef888703d50b3e2ed812c824f0164086814700c62b9c0a28abb0636052c502861f06ca04ec0488113024e0b3c5908771022e25649d28ad51b3a0bbc1a742cf828e052c0318a05021a05244188a36824f051c0a58063140a04340488113029228dc09388311641049e02c814700c62b9c0a28abb0636266c09d8117059e0d3c17882ef159e2b5434e810f0e62049a167c14700c62b9c4cd8105028a1f943ef8d9d15fe14cc3c98691024f1cdc31c41178292051c0318a3713360a8c1548adb15aa4fcc0874059821a051c0318ae7020a051455d831b0296281408b85f1024e0b3c29983590122207429a938f00b114d608b8127028e018c57387f505ea1f840a28abb0636052451b861f06ca04ec40f811317320d3c3da82b10dea1dc4590435980c6051c0a28abb029628140358af900d22b4c08282cf0a66045c093810d15ce1adc5868ea915fd0c8631d935a859f051c0a280631576052c50282cf15f20c8403486bf15a50c8603181470fea045c0a285f115ce0bd43f08abb0636052451b899b02764f7c56d93f316420ac466442cf828e018c3fa8117028a17c457382f50fc2043455d831b029228dc0a58a05133604ec03593df15b64fcc0f5cb21056220042ff8090824f1fd40a2814700c62aec0a58a0515ce266c082861106ae1ddc3be87b101ba14cc57c87db00d6195c9d893751c79045e0a3806315ce1fd417a87e1021a051455d831b029228dc0a58a051336041409d81170efa14cc06e8af900d617649ef8ce515b64fcc59040dd8eee18441ab8145028e04143fa806315ce1df429987db0cae266c30f836501ba4ec458087750e624c3208bc14700c62b9c17a87e1021a051455d831b029228dc4cd81050c3e0d9409d87b912ae25844b1938f0ff20a8c15882a915b62c8456a93f30a66176c3e489070e3e14ec47a8770821b051c0318ae7028a2aec18d8149146e052c502899b020a187c09d86030bf2125c24e849115562bfc57c86990d2a1fd456880dd0f72258c3fc82ad05460ac45638adb164219f43578eaa81bb04140a281470efa1acc2994063820a051406e8a3f01ce045c031810d06820b3c9fc8b210a82049c3fa93e1122a3a8c4ae4127820a037451f80e7022e018c08693f9164215040a28147063a14cc18c8b1d02962834179813b0d6a2bfc24e8127139e1a845a280470b5e07ac499811311ae241c047843108ba1afc5a341eb82960514506849d280d049e24e8045038621b4089809280c7052c0a2810501ba039c50681470fca1f8457f8b530d2a1a5c5a28063008e366208bc14b028a041406e80e7141a082c10c8b1d15fe1ad40a58145020a03740738a0d04322bfc0a38211139e1a645a2869727c21fd41798359122a25844028116821b051408280dd01ce26a41798a3f0276051c1af8619021a17cc2fb85350a76150429f8b4d16922c845a093d3162214cc3fc93f10eee2cdc38487c2821b051408280dd01ce26a451f8147021a0a8c15882a9164a))) (q (ReplayFast.packedGroup 6 0x169c21840ef8b3618242cc40ed8dd60a4c12240eb861e0afc3e186130ee903a62db87c281bb0c243cd87c281af0bbc14f8800817718b421a83a900c712842104059828a051c0828059017603ac07780dd0a6603a403185f10bea172c55a80d715820bd43dc895f2822051c0a5814513fe1acca038abc81af05140a3810501ba14cc02c80bb01de03ac07480630b962ad435c898d01ae1e4c31c869d0371035e1af861901ad03a60a2814701d603bc4c6835f0c321ddc9f580d78f86190ca124063828a051c08280dd0a66018c02c80bb01d605240778a310a82052c4ff87e3027603a419f8319155a03b406b8ac10f722584483849d0d6a2af206bc0630fc6041402c80bb01d603bc0a28149028e28c42a080e9067e03742998319155a03b406b886f0686052c4ff813b022e2acc093810f139d049e02481c2822f1a840dc40ed828a051c4c6835f0c32168c2d0859f15822acc55b86bb16261c1c3e140e9828a051c082806300b202ec075814901de28c42a0814b13fe1f8c074893501da273c178821101ae17e42d185a115822acc34a86cd1579035e4b181450276051c30387b901ae2b02076c147029605144ff813b01da181c24b849d15661a6455e40ed828a051c08b40e980c6041402c80bb01d605140a4814701de28c4158814b13fe1f8c09d80ed139e03a408bc5a30b422b043508ab281d304140a3814500b202ec077813b00c61f8c075814b13fe052451882b101da273c2a080e91582043e34b8927157903b617882110ff103a6031810500b202ec07581450292051c0778a31056215040a589ff0fc604ec17a87b90ff2258410c8211120e2af44e784970d322aca06ec063020a016405d80eb028a05240a380ef14620ac42a0814b13fe1f8c09d87890b9a0c7406e8ac10b460bd43dc896112c6241c3fc8497093a08445598abd0d32273a06ec0bb063a01642e6878900c6041407581450292051c0778a310562052c4ff87e3027603742d08ab30d2a1a8455e89cf04320bc46be40dd820a016405d80eb01de035c2e68063028a05240a38a31056215043f1813b0c0e20cc0a28149028e036c51840d7828e052c0a289ff092e12745598695157902ee03187e300b204140a581450276051c51a85410562035c32193a501da03a42d28a091342509429985cd01ba01640a28147020a035c32193a501da03a44d094250a6617344cf814b1412169437a8063146a15043f1818302762ca408784971a2e241c2b685690802101c4a68f17165a1d7c37180bb0c720efc77c410f80b2041407680e9028a051c06b8643274a2684a1285330b9a052c50485a500c628d415885410fc62cac08b81450296282409d8b33093a04aa086c0db09be4e5c41540ed828a051c08280d70c864e944ca94250a66016455785cf0296280437a8063146a0ac42a087e3027603b40938ae9021a0d1c1088acb0d321a5c571942d15d904360a3813b146a052c5008145155e173c0938ae90652043424b810f27de2b8a093c219093a0432076c10501ae4e9402c855b0ab214e478b40d7820a016406b80e9028e052c50080ed15d2127410c8063146a0ac42a080db05f220ba076c059020a035c07485cf00c628d42a087e30276049c0768607106628d4158854101b503b602c810501ae03a40a3814b1402018c51a82b10fc6051424b849115c62b9434c8acb0d660844299832901da043a093c1470b461684576869515c504360868607104e0242087c14b028e280409d85f9092e2b8c34c869515a22bb43fc89630f71035e031810500b228d41588541029605140a38a09155e169406b810f092e12745958b33022f1a645cf89ce81af051406b8b0f00c601640828b03146a05140a58a09028e2abc2d282b10a821f8c09d93ff126a181c2e58b2d022e1acc59941178cce22a206bc14502962824082814701ae4fa4108820b139e2c6434c8b2b092e1ad408740d780b205140a38aaf0b4a052c5048063020a28d415887e30276035c29980ed021e125c24e849116562ccc59686990d2a1adc4e78aed16320bf43dc83271c71043e0828059028a051c29985cd155e16940318a350fc60f02076c35f0c321ddc3e1877a81bb126c09540d780b205140a38aaf0b4a018c0828a35056215043f180d702762c0c09540d7828a041402c8a3500c617d42b185cb0b922cb459780d70d662ccc0a2814b14120ac430f86231e02501c49993fb07f62ca206bc1450bea198c06b86cf0da62cca06bc1450b962cb42b28147155e16944d08a3505620d7c30c893312564fec5cc8b29122a19dc57687c316261afca0b406380b2041430f83650296051409d81470292018c07485a501d6282451e89a1166a035c07688a70eea2424594866301ba2ccc29f87e5115224cc9fd8907054617349fb8ad881db0164082806301d205140758b35134216940a386f50c864e94a128b4f0a662bb42e6877b06021eec4ab938f01da0d0c3e540ed8dea018c082805901d603a40a28b35169e2bb418085a50f76257ca088957271e051c32193a513425094299877b0b9a035c0a58a090c3e0d9407683410f921c7c3b986630cfa03743678b3281db1bd4031810500b203ac0748145166a2d3c57683010b4a1eec4b18961028e190c9d289a1284a14cc3ef80d702761fe4076832315b103b60a289a1029228f430f836527f6) (q (ReplayFast.packedGroup 6 0xec01b8fe49c9f1b7c3b187188f6739f423b87b325e5392e24190d29c7b073c6954e398ec61d2a418c14f10612b5665d81cf15a9388638d8713057e36e2598c14f166138563d78e149c33392c38c4e1584961c6a706c1bd036538260de88ea9beb14a43e64df38c5e18b429487509bbb06f45104dd7829218641af814706ca187c27d936a8d371a6c3d24cf79e2a33dc6744dd3802e40526cec0191b391206213861688df1204237862492a3272c46789510c2d36fe2c79404881300044e592f108120e4a456c8ad07252b769838adc9b3b05346b64d998a46361623f93c69a33163c21149278d7e163c4934b2d9a322cb26bdc0351fd935d642f817c9ae7053c0a6914c9adb0dcc3fe4d6786e64c3a6b0c9cb1659355e0db8cf7858e33da6aad38509711d863b083929aa711dc73e92aa9a8f23b44598d2e9a87272c9788d2f9aea0e4268cc9cb25e21d843f845138a260f3a555c03d1555345e01e845b163a4e7a68ac2b90ee931ce22d8c731259342617181ba9a0b235447f4d01881a12ea67ac4d50da133960ff8f149993191c31d9186992b13543ee4b3586ea2cd2644c019002e404a5a9c64716a5317e99092dc983f00e48014be188a635b25d1c7cf0f592e7e0199076973319148184b97832a38d42474b57806a00225a9c645201d2d3e42f888327252d269608234968f13547704b45806a1ffa5a0c88304692cf69af8d92906320c45854b2d84a22cb2565c25115952cde2c79354966b4fb49404b339d8e0572598c0390ff92c0e2138b02965f109c5cb8d92965b214c441932496570f6445f88b31653364c5d08116964b1d5c3394b2186ea3c7a58fc19510a6217c4aec15b12ba123a41dd28d10752c4647188ed257e2c4258ec37527891b0e3e786c2963322fc476898a92f309fc26545a592f218b40fb82af0b4a3a4c4034b13a60e2c464429324961f0f647bf4b0da51a35fa0d7c189031a0ad40d74b0388a62bf2580d31709752bfe17381b88e6b15a401e873495fb0f646ee811695f707fc0db4a3f939628fa57cd3550842155c2138996915b35ec4564af783f20632576c1d31bb107260e481b895d7177c7304ae9823202c2573c62f05be092419981ba95cb0b5c18581b895c74d5421085dd0b6a1652570c05d167a019256dc277061a02c256cc2bf0ee92b560a3814b00b92b4e08580f4955b00645564ad186160c0c0dc4acf84be0dba565c233141e21f40de92851a9606da563d2db096d2b161998052958322fc4598e1a957f22fc1dc411d803604740e9805c957b0cac1b744438872110a286c62f0c5a143255dc79d1575143628692fd098d2aee18487c295734d549d58e14851700b41458efd03152ade3e787a4956b05240a380ae9567087c04c442f82ba10bc42846d78dae129c3454ab183f20c120edc1db03920dba2ecc1f90bb12abe1638ce8955b4afc94e890b02ba0e4433587008ec31d8425c4aab8ad21062554c15f084a230a550c47526aa4ee42104a918522091251fc761072528f61b9814d161600645004a3791523c5251ac5050da128c693f8a2783ba08da50ec02f07da14541e74a0d8b6616ec2114a09832a3d52502c54d0ed9280601e800893ff06546cb49d5832a433a4e7c02f11dd26a61288d8e9343144427284c6933f006c05a499b88d210e421049958a22131a4c6d32725e2262e1dd845317c1258e6ee839092c30b9c1a2453d872214f41dc495d837a0f123bdc14d0ef50c6e1ec831a92b7162469a8e1926a925662d9862492af272c3f8494fa57e21ec461494d8ab60b7495c8540929715a401e92b08813102425c493585ca091a499c529125700bc1e7492785d61eb2491d3271396386a48ac19504a20572484cd73072123d601e907a904700641b98251104523a62f98b0a918f101c20587349153077424748a787b23bea44cc5670d1a0a62443c19507b22732418d3211ab220a69c8927e9047057c0de81b9058e19f240fc4fd04f21d5c3a8481d909a20160dc87f59a3e0bb23f1c4270fe11f266748ea11e2a075c35b931e8f771f143aa47b797460e4216ec1d305b9110e22186248f6b165402c47b393ee4d523d8c8ed26011dee14c85f90ec3155c21384228e6f135439b475f85ce33a23a0c1c90e7f07cc0db4737896e2394471928d253a0e4c5d083ba8e6b23a425c47078076252a26ec15109b91b461bc894e8d9f0dcc69746b38fbe248a086c53b02191a0e0a893e28cff00ec985467d829a4aea33bc1431045180e3298c948433191c10c40d7862e035a300c48d279917fe0a893c48bf3006446345f787ca3a6a2fac3731b09049e32781268be70dd49da45f1887a37d22edd3c91bad1766748936c8b9f07bc4c740eb8e1603aa2d8c6511d8516be3288d528b4b00a46ab45a38c92008c27c93a883571bc41cd41a983560d8c0d4459b83a2393a2ccc01b12b5080e74a82028acb05147104563807a37ca2adc6e726a515063738e088a6b07e476745338cb2355224ec54d2795125e01786d087830cf49b843bf858a350a1acc5471b7d0d262578d66868f1bc412443458de2091a1a1c3d906833794339433f884e108218dc4d505f335fc2828b568563155c27e839a843307440b681b7260a09120cdc18b031a06740cd92d483d7129404b413b86fa198431c41278da61a0a08bc3d90c2d043e16b9340820b) (ReplayFast.packedGroup 6 0x23c0c1815113a604b44cc80d705e627bc3f082f510060a7404e836e81af0c440d9409d82a226f40f2822b134e053c05c898700d2078c439889513a604b44cc88770d1209c41b5814306a20a3c4e389d305e627bc3f082f501ae200c4e282a3013a2622179c5c519d2047a147c9bd03ca02e44c3822b134e01a4138814d029e0a3c5a89088845726f40f280b9130e08ac0dd42d384e205440a7829d050e1822115c1e5011e09c40c18151029e0b9416b82df06de04e414e82870bda271c4f2828100da223c43b81e283cb09c41938319064a27c44e989a705ca260a05cc9bd029e02e40f2421f811e51420e0d35104e102e63448929011e02e4764412d81ce0bcc16940b9891212bc36689ea811f09c4102835d03e6023c4c3822b044a515c05c89a7043e260c2f686c6817309c4a2b89bd029e0c940f28f15136e053443988670172266417e81c0817326dc0a6811f0b8a27bc17f81c0811f07cc4de835d040a09c40a7812d135e088c11489b728ae27ac04789a700d20c940f18879022602e401f8045009226644ef85c3023d19de1538802825b063c0f989bd040a09c40a6814f08ca19dc84481c7136e515c04789a71c3e04b233bc1f3137a09c403489a707a2023a232c02d05220612096c325025a19dc4318988811f07cc4de835504e24c0c4c1813913e2171c2f685e908ca27944f3808f133104b60a1814f00d20c940f1867710f21a244c48849100604b415085d5138e030c4f3486385ee0bf44e2809d133119de138814d02a2053c1568677032e0bdc1788863138a274c40482390c130a044e34491829a053c7b944658c120d743a0811e811f1244102814d029e01b419381e510f221dc08988c512da023c232934f008a14144db81c72121514ea299150843f0d5410f82250272515e17281b28e4302643a085da8acb182c0a785ef0aca17a44f889e70e423e52a2ac6eb26b51c864b982710e3e1c8439389ed138e356c744864f2861514e2828d72a8a312bc764544f8dc61322a26c33304420dbaa25c5510ed91f4e32c847f0fa54f8631d93e0914f00640a68373114d512631d86d3288f1a9c35183130b7a1f0aa22c5411a52156c15c863f0ee9510e3199441884613241cd85bb287f150c55c543d8b66150c2ee8624a86f50dc9d4543b806e10b420c543985660ae438a5363925e4d8c55549f793ee10ec46d9354a86f0eb44fb84c8a5f7135497d4f23a7520ea42a18f22a86b0f6470d543383ba0f42a18c63d0fd950be12583a0a85b13543b04927924e2cdaa15c47d15f1509e08c8ae08d67174c3594c73807631caa12c3750ffd28061bb8a008d070de43414ec586ea3b1233bc2150ced180e0178602a797190c9e553058c5e4c129b2c37f26f11da632987688beb00642fa4dfb8c7a4d92050c38101412bde32d8af6824f18ec0934a1d8ca62872499c65d1265080e6fd82028fd300b43f4542386fe4a92a10c1ff19f5507e089808ea83719749d8541786fe0042837c01b20dd32ee65d864b1f25504e1be92a4a82307e432d8188a80f11e49aa540183e60dba09dc6e10c8604ea9ffc7bd0f4912061e98480a7fb190c9bb53fb88ea366a9fcc0211ef13b3e0ca8ecea7ef190c8aa4ad588ea4f7200ec01d15a9169601485a4a7e706f416381b2a7e32e841c74ed986fe3b629f7c1dd08a633ea9f6c6410c712cb626a8b2ca7d70df49b9481f89aa094438084b7103e08ca3b0c8ed11661d829f4c0190466283c44181bd13961f8c35553e78c764f9a596c01916594f9e1bf92b49aa700ac6a953658dbe4d929f1c7bd0d554f863698680965f4c9c59753df8a0a4bea9e9c64f26d14f361a48084a7971ef40eb86aaa7730f6417c4e55a51a4a146c98e5502f54ed626a8b5881e303c425d4b2987b22c7c99389cb16514bee00c92fa98bf141413f8c5f16314ebe1b9862b08121ff29cfc1d111d54e4e1ec819509952b1e2828ac725894e462a187508f1b1f7c3f0878ca71f141425b482d87b220b458f5385870a0ec420a5375807a15a434144db89b604b25abc373002e2d5a982d30519d250142db80dca60b075c9824e159102255411a8e150f1d4dc6375865105494ae62b4803d06e60a6495c8ba4a6db4c844ae536b8a0a4c629afd12f00724322903c95d240d249e4938236a6a71ef4351534ba50a4afc4ae5347829e05348735335807600cc81a533383aa0b6c0dc5325831e4cca310c5690c414c7e0de8d579aae06e298bc6d30d094c2e18486a49cab063c72a5305888a1aaa3cec1d719d25014222879d0d552d161b98b449b8733a478a82c703ba370a414c82925894b7615a829aa5b7075c22286a6a5ab1ef438d52c183ba33ea95dc79b0d5534ae0e88d2a9dfb18ac9788efca5730e2c3fe4efd925e15a401e8efca56310b480b444f83ae113a955d1850d1a4652899cfc320071a347e94fed807a00e48664d998cba366278fd0830066401278bd13300764212592c24b164a1c62697c4d51a5d2c461288b1119293c0699a850a9dfb13f4a0993c69df7135414c47b586ae18641af82ed0f6915e6220857908453be62b491cc9dc313549804ecf9d8e056a761caff26a23aa60de81dd172d25760ca895c8ed30fb43b486809d3749fc117815e968b005c5a24b078eae2c1a0b2c07502ca23b265dcdbd19763cc274ac0371ff53a4e2b58fca9d23)))) (q (q (ReplayFast.packedGroup 6 0x22c0c1818504220dbc12e809d056a02e4138812305be0b5c0c1821106de022c17282e702e206140c0825d013a0adc0db81cf27aa02bc01081808423085c13881230302071c04582e705ae084210bc98f0301084610e8221040a03a42af420584d6192c0b64181830212420fac2930ea9066e6c58521052635a40764185830a03ba028c0512791066613882df03060aec0878e8c830305c4138812305be0b940c1818102720a440fb8029055e18cc0db88df15210606138812305be0b5c0c18181032f07bc1b78285005a0a2c0cc8196830309c409182df05ae060c148802d019a1194160819a82e307d4091827105be0b5c0c181b7280205c41388181050e02720fac27102e2060404e81230116177c2f082df05ae060c0d886c7044e08320c0c1230116177c2f0827105be0b5c0c081b104e2060c3638227159d0606138825f024609c416f82d703061cfc1b74171830207440c081f504e2048c12e8171048a06040c1827102460b9c172808b01de0dfc317928b259507d60918271030205c416f82d703060dbc0e3929904d2085a0b8c27105be0b5c0c1823902e20ad40cdce6d253105c63238870811f09c416f82d70306173c1b7828504e20b7c16b81830b9e0dbc12e819704e20b7c16b81830336002c047862f047a4a2c0b881b1033a3a32047c18304e20b5c16f824504ba023a0c0c2710116178c2ee836d030107b615f82448303053c0a6915104e2048c17382e5011603bc04585dd0bc6177c306827102460b7c16b8183029a053c0f38d73030208e406a80d1004e0af4390908906de07cc4bb418184e2053c0a6812305ce456417293471cce398c04585dd0bc6178430682df05ae0b1c0c1862901da455c282932f097626944f489c311ca239c194893d12a61e3c0f680d504f20a1c396836f055608140c041ed829a053c01390890e4201ac4c241e7805e2a820f1cae50689048e0dd8123029a053c0f18f7283cb014c57f41e384e203260dd81f5019106ce138825d050a074a091c2710366090419981b9038e048a0d9c26904e1066614382bd019906162ca85b508410546143825f0481048e13881831e320dbc12e8287048103260c18291005a07bc12482410c664c74091408f8b9e0dba045c08f011625cc01392ca817306c40b5408f811607fc138808f052626f4138808f030a08e44e282df05ae02e40458067030605340a79157036e05441b78225108603240d589e70f9a514a0a8c14d02a2053c14e82b9056a27b44d7820903ce21d440d888903321d6412d4185a77e022a096c2ef0ced02e61388291011f023c096409d8de20912047c0b9011e022c138818315ca4d0204ac2df0375023e047808b012a0aec138818303760b7c7464095938e26f418f806704e205340a8814f135e082415081e310ea206c4468199050600a412f827104da1c7c331814d029e1dbc8aa875913d900a60148184811f09c413489c7011e025443a809c812b271c047888d0366271c0e98151138a0a7c444827105be07940c1814d06de071c04a412d938e023c4e2829f025a223c43b809c812b02544db409d8116019c0a781ff03da26f2047c08b063e07fc4de408b84e2022c108808f04c60792047c08b04e209a410881d3011e060c13882df06de022c04e81b104ba191c974421782da18bc1224211811e0274199818304e2022c105820d850e0dba105c2d71e31079616b824083a7090413841a58b8a047a045c09d029a053c04581f92111065e3198244830305340a882fb0df24bd204ac2f704ad022e04a808a824709941b740b984be09c204ac1f90139022e04a809d011e09c40c180b9134e048c4e3808b06de06041728f0f1c5a260c4f385ed13e22794191872705a64d3c40589708303271c138814d029e092412086eb0dde0afc8ab83c113da1c8c4f8408b84e20b5c09181b904e20b5c4e9835b138e05340a78e671cc60254045809d0306014c9c389c4824702540478271030606041b782d7277a048a0c0c28704e1048e083809d04e238b414985648173025404e808f04e2060c0a6814f02420dac9a3812301720a1c1b782d713a6039c4cc830d06220c546fb824713de4564317877d13e21ad435240b984e204841b59347029a053c7338e63012a022c04e808f0306271c05c82d705ce06c41b789b7053a06cc404880305ee0bfc17e89c513de266413085c50f8502e64e3814d029e399c7318271030605444e9824126fe039c8ac899905960c341b7829d1e060a0204ac09d04e205340a7835105be0ce419981f50676274c1b589a7268e27c4073899926fe0bcc7289158811702740a6814f012a261c10889b7032e02e40fa90890116075c80540b9812a261c10a89af013a08444db81b1032e02e40478271030605340a788df06de074c12081812112022c80540b984e20aec05c4197812a261c10881d1136d025604783f913d6084c10b89b7135e065c0e78094832f02740d882710306065c0c081f511be09020cbc09d0362023c13881a510ca02e615a8240813b26f404e820d041627ac10f8986813b26f40f2808f04e2060c0a6814f0172261c11589a700d2078c43a881b111a027416b82df06de0a740d989c7056a065c4d741b3853a04b60a8814f0501035e2e28f15023d02764de814f03ca02e44c3822b134e01a40f18873112a1a24138836b0286) (q (ReplayFast.packedGroup 6 0x33c387c4bd01611b463088145028e1864081810105d616420a6c28f10a500a6014814c8d9f00a459c41a180520682366c02914691ae60148cf48d6b00a49d7468980522d5a33fc029168919de01488e88cbf00a46b6464b80523bf2315c029113118a601492b88c1300a477d45cf8052345a2e1c029278917060148b348adf00a4948456580522c822afc029163914f6014930e895f00a4a1244958052252a248c0290e6912260148a0088cb00a462e43c78052231a1b6c0290ff90d76014867e853300a414c4337805237a219ac0290da10c960148ba4862300a4488430d80521fca17dc0290fdd0bce01487f685a700a43fd42cb80522c2a160c02925850abe01489e2855700a494442a3805218aa14ac02926610a3e01487fe801300a4004428b80521e1a040c1bd03a20a2c0408005084e00a46db801906e6051c0a4929126524c3a145c3830c461864760428584962ad2141c27715690a063738ab6847b0b9c6f3408180b206c40e8869f0d4202049aa8453084e08f41e3864f1b6e376c57e8dc8847b01640a2814702060dfc1c1863905060e0c1af8357047a0bb2040d35506fe05140a3810300b20e0c0a5835f06ae020414182ed047a0a94142935b05010a161ab835f00b205140a3810305da0dfc97c826d02e20a12140c61f0c9e0d943b983830c460ff402c823d028e18640a480b30e2a13ec0d583c304c60a02142c38306ae0d7c176861f028a051c30c814909f602cc11c80cc847b187c0a3861902921b9411e86f11e150a0e02c82e705061b843768dd685074d5415286b90f4909d60108275156909760a5814504b90a0630f83650eea052c0a28da71bb6378c6ef875918d109c601486ce84d700a46b3426980624fea131d3231bb5097658d825d142601bc505425d82960514387425b81c213cc058425989e213d4312400780521a340034257805e3c7211dc90b1b2108ae2a68b26844f0f6429e4221885a22b210fc5570a71086e2a88d5a84331dcc6dc82178a9a131a0c5c18b043a0632109c5490a9e131a108c54715b1083619a80d284170a7c1178258840b11442e086a484030b646fb41f783ee492c2b6912883ef15a42b3913083df228c47d856e83cb0ec41f041d38c8e05ba0e6c62d0d45071e31b871a838315a407941b385c206ea0a6cb391ae901061ba8195029a00641ec8afd1c7e364c4b188b5251a169c95f815d05ee3b1402081b308164cc20d9c495042610c446c886f0385068e1598abc83430de43ff419d85662bfc562935083331ef49d287a70bc216cc2c94197927a4a14946850504fe2ddc6bf41878512097c122418384020a52057c0af016a16fc08f41818a0a25e2091c6e5048d03263298638812b07f4a00408b8116023e04785690ad64892047d22d0ada4872045d127223e159c88e4029819200a4045855704e20b9c37787ad0306023c04a8243066e06e497381ba812b00a40e0808f0052022c2ab827105ce1bbc3d6818306760792047c02904e20b9c377933e8053022c1388183029a023c04a81230052053c0c3809d068e0b7c0cb818104e2061c0a6808b011e0254014814f068e0b7c16b809d0246060c0f78ace832f196c091418784e20a44091414f829e43e4878856721dd053e9c5856d0ad64612014c1230cb600a41388123029e022c2ab9355012a061c6e3836c830f0dfc40385a50475032613882d71da100a61388123029e00a431980c9047e061c016818c830f022c2ab93550bca02541388123029e00a431980c9047e0abc09c82d70306065a064c2710192048a0a7c2df270100a60c182710116155c211814f26aa179409180950342067415f82b3057a09240cc8187005249f409c937c833b048c138819d03060dbc0f78e8d08c906865488270833b0b5c568824683331524138808b0aae4d542f28123012a091412482df005204e40b5402983ee066401441878fb6197c0fc8181830e237c0db416b805a03320a7c6f102d5048e04a808f0116155c1388183029a053c9a391590ada15ac8a7812322a105ae0b88cf9287d0256045855704e2060c1b5809502d6073419a818100a64dea0c0c3d104e105ae138825f012b09c4172808b0aae041c1b5818304820cd41e881b904360c44106408f84e2060c732809504e209740e8808f056a05aa047c1d1012a023c0ce827104ba022c2ab814f013a06049aa81b70d6e157a047c08f03650676138809504ba0d6c0d087c303a2191c105819d02d9068613880950dca09740e882190346081204ac271030602540e9936105ae0b7c1b781c70b9e082c3e186e504d608140d082188417022c2ab8271029e17042de842302e206020e9c271030639920e6c2710116155c1b582e5030609041e881b90672014a04ac2710306082c0e381cd06de0b7c04a833304d2074a04ac09504e1082e138820b04e2060c2af81b704420dbc16f81b8830306048e891030ada47120c0c1810ad6159c88041819df2442a0b8c6f10991048e378944081732834a1f408b84e2022c09182e505ce05c40c080b904224a0c0c0827102460b7c16b8183042e0dbc0e382e7011603a494c8204842f06040b8827102460b9c16b82e50116097410b85b701d2165432581d12552027210bc2710302022c09182e505ce05c405c9283042316d420e8596817306040b8827102460b9c16f82d705ca) (ReplayFast.packedGroup 6 0x52410a806904f24df411c825d136a36da12ec019050508e611c8145029201a413c80d109fa097211cc145029201a413c80cd004e369a041c4fd02d101a611c83af000a1fa430f81450c4605246ea83810de2020c14280d109fa36f41dc88bf264249fc0ee806907f650541fa4083800a1fa40a281491b4e36f4013938301050a1600287e9050a13f474e8e71099a36f44da8535156a36dc6e2824b110e4c346ed4285800a1fa41dc88bf26420a140058dbd24fe07740a381ba850b058c12e42838a6a371212ec3b9117e157c0028df11b5d020e0a28149004e4cac0414239800a37c46d78149028a001430f8611042a12c49be82790fd236f46f185051afe22ec45f92ed26424c6493f93571bcd08560028df1028a052438f82930dd6034412484fd05ce085445d92ed1b5e1fec98c8de6842b00140a28293029235140684005800a37020c4d27f10fe0ee209dc375027605ea0b3c56900bd051e11c8ab482774a1418640698296051450c8c5900d22c8a02fc37900bd044697682c08107009c0a5814510860e3404140e7a51a0a52040c01902b9017e0b584ba8087109c13840058276125c6e487470276125c0b3825d0506009c02f8263028a052400284fd01a209e4021887d050a08ca021d28d1b26373c22d8da6800b188c30f87470276125c0b383f300be18441418027090e00b41b28369035a098c0408005029605140a38149077205a445d8881031214840688baf144634b45798b3f04f20854021811101ce36520c4c283005a04ec12e8081045a0d940a2814706ae05240c4416986ea1ff202fc13b06ae0d7c11680810b12162c1768365028a0524141802d037205a4068829b26ba1a7c0a4814504ba05a4068814b028e017a0b4c13b04ba1fcc040405f80be04ec1168365050600b41ab829b1b16133413c816704ba125c3a3826301021624311861f07e60dd41af842108a6364c9ae88b511764a344858881052a13bc55a8ddf049609dc381823102d21e041348e16850704ec12e8081028a051c0a4872084bb04ec12e808084d3052c0a38a0315e2287c0228c2282cf04ec040816704bb05140a4800b019a3a7425e8279002600141ba81470166092c0d7c28f1695059e040813b028a051c0a48721010204ec0a281470292059c016813b045a0d941ab829b1b1619443748381045a0d941af84ef156a4fb413b41898536059e38780d0810304ec1c0822d06be0d5c02c877d05da1bb4040816704d2193c1b2835f0c72341c141416782761bb41c0865526e502061af8059045a0d5c3be813b05da34c429084fd0dda0b1c3a3849707020da4131825d26aa108c22983b5117622040b38081036e1af435f869b0c7102060408edf258a3a620b3c6ed070200b432d81f9282e18e40c48167035d097609d84970e8e098c311861f07e60d7c02c822d06ae1df41768d310a4219041c08611090e1d24016825d0296051c3118619036200449a4803f140611443f78da68e9304ec1ab835f045a01643be82ed0dda34c42908641092e184431184870e8e098c26484cd09fa051c1b48269077222d445f929d264209740ee81b115c21d241c880171b3d1d2676f8c6d1d3119061168365029605141ab8149004e25d46b7425d84c6188c30f83f304b90a0e32082828e8f14d409d46d1929221f229ac147029213b4743447589da362a13ac43d116d09a609d822d06ca05141ab814900163a740668521053504ee6ea813b045a09d4005847504d105360a6815c88eb0d941af8ab51012193413b426984ea002c29a8145028e11d40808103058e155c1344475801e08b469487b484eb04ec11682750046202213ace7f099a2ad4125847484d339fc2668285074104ee09d83af045a187c3088145029209a413a8643001e507213ac2750dbe05140a480cd019e1d2432182a50da11c4601a81a08a6b08b409d83af0c3e18440a2814904d109d6116813b075e187c3088145029209d4134c26926f909d611687b504ea003c3218d2884bb09746d342758c8605140a4822d0f6a0334067874926ca05140a4822d0f6a033406787470dc2184430c859327fd09a630f861106ca05141ab81490a56506414d413b8a6a04ec116861f028a051c31181491b9200bc40780cd019e09e427e8275099a13e425b88ed110a365416381010fee1ed476c83fd04d109d6330837d04ea08b40a281470c460da40a480b10166008c125823311064bc425d855702061ed49bb86e10c7a1c4471481af0d7e1e9229ac13b045a051c0a48809004602c455a84cd049611d40178dc888eb05140a480cd019e09e427e8aa4833f0fa442c416b801223b209dc14502923bac403813b04f205aa09dc8070fc2067c405822d0c220d5c09d87db0f6a1b4423a8534901708b4404c61f0c3213ec0a38149016200846eb419f900e1f847898661005e08b430f8365028a051c1af814900462ad406780b1049613f427c82331e221dc413b887d0c9a24f447b8f0d07d2067c34347b58c221ed2403c22d101d1ffe01c828e8ffb002455f47fb9bc614846ea47f78c2205140a3861900b204042c94787828a05243c347f3828e052438747ef8296051450f8b3b00d6349a3f0c031028a052429480ce8f0f0a4c066426384c637121c6c1dd07191df60a2814702051cfe6c98009117d1cd61be865926d11cb622d8d928e43))) (q (ReplayFast.packedGroup 6 0xdec01180b517da0912575c7591d760a52446c2b3111a06ea1a8c2b305360d4413b46618d1a15b419245a98cc216a20b9c63102e52b960e8819b02e706e40db81731e4e08744bc4ae18cb2288c9e883e715b714943124ad991d63aa411b4acf80460ea49d4849f04b12ad605a82b315692b1630980e113ed2afe017892b019e2af607083fc95733d941ec8f6a956f214c0404ab595b602d2550c19504fe3b1c0404a9189fa37f41c84a35818e0422514ce590b1a0bac0548106944700bc1e64a1f85d64efa50cc1950101284e99389cb27e2364a505c3d91f7127c6317858b13e20e6a34ec51f0d39280e2768e58940313bc72c49f79cf202c24fac68d08c927c6317858b017213224f7c549016127b69b390b88d3b18bc1cd802f0d3927ae4cf92d893d3177c00588bd074e0eb4250862f090e131c2b8870e93cf06ac05c817093cb091c99f805285d31bbc174819d126902b6181832b0159278e3ef82ef0f1235f24efc33b0fb5274e27388a50c5e34fa4e3c63f033e4b9403e800b05862fa463349c587f60e924e1c5450c4920861958746869b0c241b7434b9d0a0d2c1a688208a7b005c01b853c937b18c431a86850d0208744dbc2c306dd05863718160936b175c2468906935f14dc1c29398934f0fc442c49a580760cda4b2c5cd12c9266601388ee931f16ec4c4c4a70c49015e2558056930f190c38d4985a6e61e64074497986060cb41b749778ace0c92390c6fd0f1d07e60fc81bb0cb62bdc1958720905b1b4c36046bf959a19149e086bf04e91ea600c882c8b1f2cdc11b858f05d61ea24bac4210d7e108a073c37501ce35fa4b9c00b09c2154c109862f275125b601a8b9e92b7005c797407f826a04bc03f81bb060a0bb24acd27b05812536327863b262d252e32c889e929315442508624922324447c34929825e0332488cf9304a23dca47dcf9907b23e6a474cf79161e3dda105c2ef0415237e7cc8f9b07b23e8246dcbd10b4e2ef246cc0e71b25231e1bb8295251a19dc2028d92918b109c18848ad88da189244cc4b31da64e6a106c20d0271118e15480da8803122c200846280f71724259852f00f623f244ac54d0165001601184ed0009223e5e5893505ca0f4412f888d83720ccc029487f8bbe27d2237c5df0b66138423786250d7e332a43cc027025e033a43ac02f1db521ce17281bb00a64dea438c653005e227c943851f0c0628742ef8863276615d4312486f8dce2e8a432c49f07de0ea2431c4c715d60e6a3a7c3810e9d21262b383369037116c94b4005800a131a407c17b101721fc1dd4809801a18e2403c99b0aee1892002c005286d025600280948ffb00147914259800a09623fdc005289902e600280b88fef001455c47f3800a510a0cec00503391fbe002943c834700140d141e7800a079a3f4c00513ed176600285d888df001423747e1800a256a221c00508851ed6002894c8f4b001455041db800a076a087c005021d1e1e00293088b3700142cd477d800a4d023a9c0051d191d2600292988e8f001473645f7800a17da390c00517c9014e00280528c070014301457f800a15fa387c00511b51afe0028c768d3f00149e74625800a18921b7c00506dd1a76002862d278e177c9d984c70a1a256234dc4350841195621e864500162b343a983a88c83001421e88b100162a82311c68d0ace2d5202bc057279104ce0998e4c8c3f0dcc1c98619a53a0aba29ac3750a691846329933a8a6b002458c41d386f6074a295c6531799125e67783a68833159c20c441386f64b821f9c3d904e10f0e06e86a4877b13f414543b58de213bc136871a871b1a4c31c4369806a017a1b2c1bd06bf190c9f14357802e09aa1a3c63b26e1021e2298086868712e46c984cd1a450a160c781dd02750a0e136896084d306541a14263899a4a5a12ed307059508fe1bb8033085a14f211ec0150add08e61be86530289074e3228638833707440e9415983422c7a0a4c251085d0516377937280d71a743d340698dde0b9c124405985ce0d1a002c0051be218440a2861902920164149819b0f0e1bac12b80d1049237540138dc909fa36bc1738da70b2a379c2b5931308a6116c12e4059847200146f8806905ce01649bf827902b24d4403581dd1d5d0566308861906fe0e042c9406b800a0b9c6fb8aff037a092c11c806b1bb6052c0e88db6829706540ac406b800a1bbc9864069800a37c430881450c32052411e80cf001e00bc6f3806b00d21652035c149028a001406780271b4e00bc6e48de31be236bc0a581ab1baa15ac9978505169a01ac514423d8c3e184411f800f005e14ac034c0050de208f4034425da6aa373a11fc4fd028a052406682790c220d5c3ed8239000a08fc0be927f03ba26d46db8195281e376a11fc069000a37c442f92f11b5e379c98c8dd507021bc424b823d8a6a4c341314239800a1fa46de4215807206820a3c039047d01a66a480691b9208540028df1028a052424b802f019e13f40a382391bd608f211fc56b00bd08f60028df11b5e375402f85570ad608f402c4239828a0524002802f019a033c24b837d0296188c30c8e5310860ef41e193491cfa1fdc11f81b104d218e41d18450828f05240a28005005e033424b8df10c221864a0b8593028e016210ac013042a104c6cf80151b6d08564da800480d3001430f8611028a) (q (ReplayFast.packedGroup 6 0x29045298a4314a2175c10382f70fbe0c9c1d888fd103245ac478825309bd0a760a08a4d149e292c528838507623b2a086c9b5140a29dc52c87730eda3a2414e86f50f8218945318493021a171c09e81410bfa28ec5238a4f14a617a41c28d7714a104363ef85fb17ae294c1c2810c8b8f124c2e38a77112a171c4b28bd716de2e0c5b182f7040e236c40c4a778a6e14fc52748db8b4e278c5c885dd0d66236a531c5c712ca2eec5bf8b6b14962ee45af8b8f178614dc0a0848d040e0bdc35987df10322ef42ee89e29493154432c83fa835b08a432d81ac935f26bc34a8ba8935f195c4da8a49140a2eb429d814114b2169c35786970d5a1ac44d74a058e12281252cc2bf0e161dba4dac555058a1dca0d6c2c3035926be5ae8bab176e2da45be8a490bae122c3ef83270d23081c154869092d71f7c19385d3103125965b38323063e2dea44cc493112b169c4d7479985ee055457747938b4e14dc47f88d510a91c168a5915307b24532348c2f71031181630287050dce1a42382c60501d61a4436f83bf0e0a0d6c18a88950ee91c161df80eb0f8616f42e280b28d231a4431c46058d2218143b787050c71181634887af0eae0d6c14e82c5057e0b0c15c86950d2e18e40b6870528961db4309852d0a8e15343e180dd074a1ddc3c986ed0dde1e6452c860512ca22646458b89192e328465b8c7d195e32d41788317041e124c2d083850b9212cc7698818913326d44b58cd719b2339c66e889919c526d65e18be717ae2edc5ef889989260e1444c496b841e05544b58d0b19fa346c6898d0309660e148b7496b845e39bc9c3496582822a345428a53152605541178e6a8c0b298c4b2860512d626d43938e8b1e4926d60a08a47150e2a2c0aa84b31d0125ae17b85d30fbe25ac10786b3025a331c6608cc309260e149cd412d8fbe0c74561812c92d71f7c4b587cb12de25c43fc8207136a278e4f185a10b4e2f4a4f1cbbf0b3e2eea4dac7df120e26d42498bb90d6e2daa4b5c31d06462e2a302c5d30fbe278c3e5896f0c0a25ac5c38b7f0b42124c4834605828217f43028a7714fa2a041c28d7692d7083c2e989e30f9625c43ef87f905e225ac53c49e3863a0c8c63c496b8ba61f2c751896a92cb1f7c4b2820f13c632c464e8a83190e17342d0849302820c74178881892cb1f7c5c98bbd11b629445ec8323092605044b249e385ee083c0aa8a8f198a337c544831d0b9a05044f14a8f8fbe0c8c54c8d0d19fe2a3c2e685a10926050440c4a99845e456c8b2916109aa12dc58b86fe94c71f7c5318ccf19262a6c6798baf0282083c0aa938694c71f7c2e98a6318f631fc5be8a7b06460bc410781411af9298e5318b9b171a2eb46ba8bb094c70bdc1078155153a298c6668c0915312a766688a9d181305043594a638ba612cc8c98e810e4e32fc18e89e294b3296460a8c0b1892311c61b8c21185a310c11784b3070a478a52cca59181a309c6008c29182e35d46154a598fbe29645318c3f1866311460481410b4e124c2e68c4d08c529663ef85d3181e124c60884930fbe0e142d38d7714b2304c0a0939a9aef174c3ef83230e4e3b749a64c0f986230d46078c19180635d62598727045e480a608cc1114c231041918727028216849a64d73806e0c926b7c449088e18926b6c4350c4935a6370864325a92cce0ca8b329acf153424e8e89048906361c08541281a4d6c0c6855a96970de4157487180660a2a416c6e127fd11be4c085290cba1ba45a58d8b0d3a4a1c23788708fd3008c3f4469b86ea0a8a25ec64f10590d66233869a842f12f405c418d8c7618c4317862d06b2085c755418b8316063498e897884cb18fc002420184ca08026a7c1191a9d352625e80fd016534b63718d2c9a8b1bb4696c64900092b5631686330e3124e63d792ed11021b9c3e782810f4e155c163893909712a4631788af87b22a445ba43cd8c7e0f3c1e688650c7e22ba438c02f25fa267456a8870963718fc58d47fd89521ff2693c6f10009348e37680049a43100c14a4d17899a131267ad3a919df18bc26341c1827e04f40e04071828604f40389359077521263468848915b11fc4564cdb8d1a116c4244ccb87a635dc4954c77805e4b2a639c26d01d931b6328863d264931a6136932c98bb13543154bf38a0a2fcc1dd92970df6390a62cc37f06fa3eda5f6c55718e52fa60b980191a42256a5f2c5dd0b2d2f364bc8339020123661ec88d882e707440b9419b84561db20b9c0130b36066c0b98010974b0f646bf4ba387f2026425586a6973f0fe43534b7797ba2f8465e4b578dda0e046f748c588b600ec46283ac96ab186c9ca4b5180764c9c46784af00261c1a5a6c6ef164102ae09080aa90e7097c4394b4b80162d1632e851d167f0e6c59dc4c7278e4ecc2ef85b325fa189217ec20f05ee0d3a0d2c30701fa0692022c5ab008a0bf449041a38606068a59cc5df093e189210ec21d166b0d8c1aa8752915f17943fe472589aa006497d82510722351c4578885122608cc392870081930df40644b278a9a4e42591c6511c7114962928473079505ae1bb816a8d87195c3614b2185ce2236123888d04912c7678a92db0d6e3a8258dcc6719b60fa42f28ace961f1ba426484c70ae2143c3124b0b80161fa627693430c5e108c3f493a895e717b45e447e9872a1fa42624af18dca) (ReplayFast.packedGroup 6 0x24aa230c5e50bce1b22088c111097510062f285e70d810fe62a189ee87e745fc4079154844f135411343df88fa2cda1e6c50702b5079629881e487573bd43dc434b86f20684779432f9e02228207fc5e3065e03fc09c433d83960dba19dc58326a901ee2cf807a80bb35a402e86e10c861ef438982bf06170c2c0e5836f05c61e9c0dd833b00a50c8e3fc860080bb1b8432187bd0e260d7c35284a906460dfc006837d06f60e041a583ab079a17bc19e87ab0f7e114431285930aaa21e407d805d0daa2e8a19ec3ab06be0c8c1bf8381079a0cf432187bd0d4a1b843898d69057e0c0c36a836e879b1ef437087a7105a16d42f180ff0b250eae37086430f7a1c4c1af86a509520c8c1be83810696003c6b487bd0dc20354067855507561e9c36a81a287571cec3698e888697151c193882d0e72286a193c5b50bba1892191d3fd0c861ef435286b1036d0c762da85df27190c567bb8faf032a3e2217ec5df0aee119c31242ef9a1e1a6a162c5810c490ab600b83f2855301640ce8960854f0b941e889e503710a7601793b284ef15d427484c484570984133836e824709b4091816109de14e4059899f1a9216e473b4229887a191413a854b07590826322843d159a17c40b741c593964bc469741ad8dd20e6a0b7c8a518d6128412c416d8caa1e920a1c37307b2170459782a28283191c00e412b83fe06dc02b8084821b00ac6cd410b85ca090207ec037085a0c42075c11900b9036e32983e90c7e1a043b487670a9a271a06cc3e90799035e3de93f481370dd41b6409387024cf2036c811253a013c1c9810b271101260368049001a08ac06b830900920dec006806d0d2e0e04007809301b2026c05a82c5136a03b429380b70fea03e406a8c710ff62faa04dc7bd00920dec1c0809a81b301241bd800d0c4a17141c0809300da02da06bc6970371026e049806d001a0efc05a40938e1216f427d406d809218dc0068631061e0afc075870b14b21dd42a3869700da05bc13b809b001a18c40b7809281371cec3cb8248812709dc31b863503e901b6114836f00970a5c2ad40498c0a18b432b8a59140a06b452480d918961abc34a86970d5a1ac432c865b074a05b4036804902820ab429f804b0126026c6018c0b180e04ac602409b94b2281404d82ad0a7e05045028a59136a02cc06d882b105e2b7c41988d3272e1c7406b8c37187a310c1c285a7104a137c1d886f51376311a06bc10d05de03f406b8c191836124c2d3814281af1f7c06b8c2f0926169c42a88fd007e17340d28c3a81af0c5424681430b4e167c06b8c3481fb0c546188c39183a124c0a185a101ae3102049c04b14b2281404d81c50a7e0ab45028a59136a024c64d8caf1946124c19385d70fbe050405980db062a0eac56f834f11fa0bc42d08c8501ae32b2049c53f055a05045028a59136a024c415882f15be20cc46993970e3a02cc18a8209021a0bc414e8c99190212340a1859f193e035e07e80d6853b1f7c24985a710aa050c47e803f190617340d28ca48413328465583850b4e209426f83b10dea26ec65a40938a7e024a025ca59140a14fc15681410096071462b8c5518a2314c095c7df092604aa0e2c15511d1012e29f81410095026e29f8141041e0824025cbfd17f22fec5fa8bff053a124c2d38833028501264da8049041e082452a4049940a29644da804914e6299c53a8a6f14aa29c429b82a70fbe124c1c285a70bae1e640e2879306460c740258a6914d628cc15c8c708093281452c89b511d236ec024815514ba0aa45304049950229f424983851eee07141548155150a29fc3ef85d70f2600fc024809b13f10aa62d384930a6e295c5328a5f054e1f7c19385d71132095440c41c59ce63a5c0ca8ed680db06b4316865714b21a5c0b68a49140a1a5432c86b10d5a1abc06c89b50c661ebc3ab806c82871f7c2eb860680db01b46488a7b189e270464b8c01191e323429d8141055a082419387df0916175c2d388a30c0e206447f890711a6209c17888dd12de1f2c0a18a1506920fe401f806708621004201883f0555050e1048e3280db1b2c0a181c50552309c5088c2d17ee3094611853b00da122c2eb85a706950aa60aa8f831efe3de4336891d264e35fc1dc8e5f1ef908661ba837322d507161a4803f0432083c0e2421982820a9c6138c2d184a308c29d87df091604ae2eb85a70255071615382f702aa0714436886b0756086469b829d8a76118a10cc1410fbe20041938c6518c2318c29d85a70916175c4834143854e29b452d8a9f152e2a54104832705ee05543ef814313f60d2401f81c510ce36d49d6414389160824153814300da0124a0f82fc821b1f7c193889081b3195c4da8a05035a29244d78a7714b218cc31686af0d2a1a5c35686b10cb20e940b6810d0c26182c2a3829d01b22eec5eb8a4f16de2e0c5e28b6317a2124c3ef83270ba6081c15483b105ee1fe4359896b12e223845c889e30f96118415c877707fe08642c840d9936a281414e8a7714b20f7c5bf8b6b14962d7c5e18bbd0552081c17b87df064e224456f80d887bf124c2d385c707be2f7c5b28b71170a2f1c3ef83270bae1a421efc5a7092617a41ef83b116c22f3c5b68b8105ee081c154896a87bf0e1476683de8bd317442e98bce87bf169c1c2849311fe1c741ef45c78b4e0e142498a45149a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ffc7994301a60e4c8418044fb915622cc9429307060318bc0ca875d154602020c5c20f1e661e04180819503163cc21eec9cb25e2332c2bb43018c863cfc36888290fce191432187810cc604140a9862d09aa062c01781a91e821d646d0882b137614545ea84fb0b3a18542dd85b30b7e16f41fe8bc117c62b245f78bb3113a0c041ed83dd107a248446a855d086120ae1e7899d28964bf45ea48298fce3cea413c373055e0b2c95f9321010220960be824b04f20272410c68d05951ffe149881a8fcf1a74082470389aa4f7a082c105041e062c799440b8c5e4c9c4e5840b0771141e1078b98820b3cc43c08703041e065408290330c86191482a90410a0e41440be84d50c5e217c42b92f1155a092c12382a705ce400498090588a0f40cc283875c8f730b5c360cbeb06dd141e3229041032a18bc42b885d257e24144a08ed5010206f412582470a0e415c0c381b71bb20252283c64320aa18bc316875911ee395c39584fd0d961f14738839b09ca137c36085070d51041638187810da21d7442b8905257e217c4e5932106ea0654321801907b202042bb86710ce61f9437d8e0b020a0b2a381c7030f0318ec79e470384f21c0c811862f041e407c122824906060b9c8178645204200641ec820f203e0a9c7fd824b0f024094509885302be06f40db825f01291e0601e868d1b391c0e13c820f0c5e0654368837300321e04381884f115605740ad811704960104213824508a6108469090348f0300641b9862f2066092412282a705ce092c800905901024afc157868d209e1c047f5803902991c0e942817b03ba243c946862d07b2364c33884530d961b12380c47d09ad083e322820f0e02006479a4701841e18c4316862f1dee17345a9420f841e1b463228f348b5b0ddc01d828e820b22cc45f83d91b260ee408b8e1b0aee174424581050b4e14bc68245a9a63e3b3a205c4fd1bfa15da17ac03b08b61a02107c7ff104218ec10782510da20bd45d3887b155a13542058f3a85eb09e4368863b041e208417a8195031e3cc42d48f3685eb1b4417a840b8d3a3cda17ac8270c76083c41086d1104a0f6c128815d10a22204461891310a6272c1b987f10e021c0c17a87e70f0216b43dc895f11aa10c4205828e904f135479d48258c76190c128842f02ba214c4e5860f139a133441283731e761a742d28feb051e00ec01c904f13e24002412c279104a4144813827f103641a2412c69d1b16408c13f90568da32084128863b041e0f64412860f0aee1334368882704f220a4128862f032a409c26384fd16ea22d445d92bf11022aa2413c2510c5e2e9c217887d032a4a3441590268da3208431d820f07b220942bb84cd0c1e18bc41386d109fa131c79d46d18da22e9a413c8210c76083c1ec88250aee1334307825104f2209c414c15d109e4a3448786730eae1d64414862f0c5a1d4426390689057131c414c4fd16e9209e316818f27b120966b088218c6218b43178ef71e5d206e12b83bf1be5203e27e8160900f22fc54847ff8c863cfa2f7c26d0bdd1fee17293be8ff3141434d92f126310f5e22d839e862f141458c42a189fa2fb2107c20f07ae1f2c1288645208e21ec95f8bdb037a220c00c83730542417459681b720ca27c480287ff062d0a861eb87cb04a21914823887b257e2f6c0de888300320dcc147803b062e06da107c3d70c8a411c00c83730f96094411a82c7041e214c14781bb0542417401d831783fe3fc2150c645208e0f5c3e58b2d0ff1083e3e583d7174e094411a83170c8a411c7038e0517b6020410782f10542361c9d647f9a0ca27c43f0900505a241c226bc62d03fe06dc34986c487af18c4317862d0c763bdc80b413d89ae0f5c1c840f3827a04fc07947f5803212a23f4c4b308291f7e5a48bda8f97190c31d8fd48523006ca13418b805a0a440c542a78c5e2b9c153418b8c5e18b40c582448a9319641e4434d8a920c9a196c32d0699022601380888f7f0af402947b5856a0aec04e47a78c861c6c35584cd0fc51e9631d8cd48f470b7c0c3836e8f334eac21184410c491e5e13f8b4e8f2728342a5847b88f618923bac3d316291dce13f88288edb11e43124769802a3cca289c3e70a251cfe94283c5091d1cee128827f141e000c26e470984fe1c2239cc0151fd11c4e983936c8c970de4325470b84fe0654384d2c7174d04462b381108db315c431246d58cb20df49fe46b38e2a1c6c2a68e888d5b1d6477788f68317062c124441d8db21e8a18ec5df09d20c742da841d12310fd63b1863d0ca216bc34384ad07e91a560118d3a86ab0d545e6469189aa206a340c3750e7d06660cc805c8cef0deca224661807a1982336c68d12ed04ce30681328c0b0ddc9ba46018d1a34722fec7410f6917ee1ba82c0838300f40e041f58dd607d22f7c4f915e107e655881f88bd3160c403432986fe5072167c329059d179e2c587e881d7006c07545d78dbe2c8a292c02f0a49174e3238ae48b9b00644ad459b8b36505a2e3c63f10c9171632292de8b030dfca2a457780320e422bac65919c1155632793e08a7f18f4727453b856a2082086c4830219141e2da8b3889d3152c4c744df8b6e2aea0c1c65b03050f1e1bb83c689530dd433b449586ee1252248c37709210c3e3b186df0c7a1c4c1878e4e88cf1d442f3874c81b3194c06c44638cb2) (ReplayFast.packedGroup 6 0x18f40644687899a155c2f242bb86fe03020d1c6510e9e18ec9b286e70f7a1d8c2d881991bf61a1c36e81a306060aec3a687d106dd1cee2aa84bd0eae24c2387c3d908ca2d649da868d099a43d402e90f88d5f4ed427e854d0a820c742a889d68d53250470c454d8cae1f3c2a0854d063919960018d010545189e553805e8bf705f41ec89088bcb147c26245c58d1a159c6b940f981f202c22dac003145916963f391b488a3202c0be437980064a6a1bbc4cd092101b6125806c835b1ba426480b903590dd62f5874286e74bb42fd4359928e16cc9b780d482df1b2c353400386e6000c0b783771f550d262f08e60863b1d2c68a8754843311fc9ee40038006079c1ba8379112907ae7c781cb9f9a06547be411f8d6e1aa2001c1e7000503fe10680ce80f31ba4587857d0991018e20f84690ed9011e2518acc80070c7421084230ae20d64031831d084615c41b0842101fe0dcc1ba800300f2137c941821906921aa435181bd03aa072c0eb81b10c76410408f89b9132248540238b9712fa46cc2d281ea86930c74210929f063a01e41b0837306ea108c2b880ff03aa075c0d89041023e26e44c88047069225f203cc31d06c20dcc1ba911b08a2486c2118571084206ec0dc8ce911b601e40ea9041023e16d2031c06302c116d62f282d123bd11ee3278cf086b3008c1ac4065803e0192235c2d104690d661ac84ed0e1e0e9a074c6450b8a4f0407486a6871b11ac23d40e9862603a21b8c51f06b3008c2768cef0759085e1ac8216859f203416740ff82de03fc0ee837706e60dd4908865906f248741b8838d0a9f1a7431c438d86e60ddc1bc921d071a0dd490891e1036e06f42ec91b50c4e1ba4371922324421cec0e8916c8a1b1a7405043c98c1a0f221c6c37306ee0f441bc921d06ea484432c86f1105503fe0b7837906e6079c1ba9213063a07741b8850d01fe1bc421081b70cd60e542a5854d0cca1abc1c640ff86e60de40f383752426114418e836103ba143403192e3084606ec182839501fe0bb42a7832b01a11436031837906e6079c1ba831d24260d8422892e303ba39c4211839503760c1407f82ed06560384068416f841205ba274c01f0d7d114618e8d34872f15c44e943958842108c23486d882df0ddc0b788f086b313841f383a5074e002c286421786b21d2436c8473042d05be1ca8659072e05bc28c8d8482df19641cb831d00c64f1c34e816e872f0c7400584ed11610e560f387ee863b0ddc46a83791f86241c18e845100c61ffc162c5bb094e0e541f382c509890c7622888d506e20c7403184e910da0e5c3da849f1a4616d42cb860b0bc212f41fd486d80c61ffe22885e3804613b467a44e980c6114446a83710c2a18343da84ed276d127e3da84ed0b6a177c9db431d88a2147c017831d113e0f2c3198395098d0c7628f8463072a0c74262445186e623541bb84e9093e0de490e80630b7611441ba9211005e0dc447744e989d21ffc1bb837311aa018c1ba921106f24874017889f019e0f2c3298abc89d3018c46a837306ee0de490e8375242200bc44f886d079618cc2f184e9098d1ffe1bb837311aa018c1ba87ff2421241e46a837711e30dd47db45bb8b6a16ec26248e18c8a349a332c37306ea199246ec02b0795236e378888c895712ac55948d5887a0dcc0f383751f511ffe25385488f6b13b426243f187e22b3a345c00b18cd1996332868b24291ece31980048e930d6436c841e8cd71bc4335888c8e8f18945068b0e8cd71ed416b866985be1d1c3a44667a5661f6a275c63f1a4d139e00f864909d634f422589892751112e273844a8ccb19944f989dd0cd226ca332c667135619944d846678cd6199c4ec46db86de025436d86c4886b4bcc3d98434816f2b4c05b464187d2168a2b9c01b2825150e3298d06875310ec6b642fd88420bf42114327888210dc19387f680c7018c0f383a900c60dcc28f87fe87cb1bb42b98d3e8753018c2a183a90892111c56d43a98c8a2294031864500460ea41f2864106ee0de412c85191f851fbe1bb83791f85190632083590fde4f02031c37706ea0de4031923b112b0dcc104921280c72254031837506e63ea22f2c9d112fe011c4c940638a8610f403186d9083e179410bc9d30c49018e21e8645042e018c1d2489586e60dd41bb92110c8a150c28d84ed1ade22922a1c5450a862254011891a912b145444a48a18b3e07ba44ac37306f20dd428892128a4b4bcc2da888a886b00bc23b8525086a22541e54025804a174a44ec33516f2039a44ac5150c4922463228d228aff1bb4312857f0a360e6a436d2870a3e18cc9e846fd8ca64ecc37e83ce90d7162c3f948678066017a3a1c7432559219600c8dd28793182c2ee83fd07911b662be86d890ab110421b86248c330dcc30c838e907f3cd400a8f76907b00647be4833a032135480746fd87da18921e0c65707811be637c8ca3194e1bdc65446f98dfa1be46ae46fd8df61bf46b246f98df2357a417c223136d04de971940908fa16d45ee8089026e1652415c69d0a3e227c05082a510c520a6282892c8cf319e479447ff86f20ddc90e47e7a37a159c8db41fb8c5e3b8a0f8c1f103f6014c4bc81b88f0300e47f246d1807a00ec7f045bd832a209a108c2110e9916763d78d90841f18c4316862f1dee3cbc0c5c1050f02198c321818b041e)) (q (ReplayFast.packedGroup 6 0xff233ec19503ba3c54802453b8eba3daa1eec0591ed23d9c1ee84078d1a3dc21eecf5d070218ec31c86e30de20f72118c23127e62f6a1eec00305960a549428f6104fe22147b6927f04a207745ca823086eb1d748a04269921e444c134910e866710b4940421b87024c341ba86e30de20ccc96e821a861706f45ed423b800619f20edd27f02fa07740c7940f024e1f143ab872a833b147c3b6405980b2076c0ce9125224243ac87e81950616101c891419d83b6016413c819d047643dc884913f00320654185914309aa17ec897868512b6445a11dc19d03b601647b38f5d061608ec883910509aa14ec87d83dd277243fa29dc4d50dde0b9c1238ce904963fec5b9842d12ae24ea11dcf5d0616006413c823b0d5a14ec0ca817d10be215c99392bf174a221a356c01904f21a1401786ac89af421424184d68d5b0654767817d037a215c42e890512821ab46ab91148d0b006429dc2790dde0b9c123840984962cca11dc003003244f426a823b081225f226ec1bd250a352c0da419d83b6016413c819d21ee442489c913f00321bb40ca80a102fa217c99389cb15221d24897419d9ebe01640ed8f6709ba0c2c342819d0e1e14ec89b470f8d3a25920cec05903b63d9c26e830b0d0a0164317819c8d6b10b46b98e370bf11a160509137047614ee4bb898e86171b843de86430d6650e411d830b1a3e0a6a26ec27921ce43c487986ed055243a441590ed19ee3fe4195c42d006e0ab20edc0590a9e0cac87590fd224a076c891821b031e101e384823b22190cae7ae8f6703b600641ac84d51ed90b6626a801906b108fe26a835884771bbc0cec2e7033a091a0edc63b0e9e1b8402e87bd03320caca1c829b05b20dbc36e80d70d4614ec0ed88610d09089e266855702e101667b3823f044e44bc87b9109224a006411d913f00b2101c89c405980b2445c376838107b24ff431c9143081b102c1288853143108ee87b80190476101e1ac84cd09aa01748a143598d6a0f1c1358411132d08ee3a79138844f08fc7af8f670f3e08ec2038069044e448488d910d032a26443849122844f00641ac8505081a089c13f93931ed5089e88982272229103602e8991099a1ea48894359896244ac88781950e1244b437093fd00ba06641638358880f43ac87990ed0a0a1c3a11dc79f1eba000c7b3823b22361414034910d04fe264489189a904a22fcc44184dd081a391a11dc63b1ece01a4203823b0a0a1d4c13f8f6d09aa28923a9c505222a1c0c34883d320f64efc2aa894d03fe0b8c1618752847744b488784d50475101e2588f670dc2341c02e8199099a0b1c1ac850513222d641e984070fe222ac946893d1b661cea203c427085a4f2c7fe43598006133400784b11ece443c13f8d591b2a220c1ac89cb1392101c3f84365884e0d924c8c4b10dc201740cc84cd058e2b1a3cfc54f0f3e4484875911f070206549fe912300b21c24886479f8a9e3d9c7ae879f00d225944c7d129226a44dc888819507b2262612885b692cb00640508965131206541ec840b10be24747128d9722292626001913d222609fc1288cf7035e00dc8024965a25644b44b2910e829309fc0a44887a25644b4887825114311e7e00c93fd00ba0e042669129226a221c0ca824b0bf64cb413f91108a9f1d3c7b4423f86fa08fc2a7898921ee4424892913f00d2445c3cf895b832a00bc4ad498986fa262488290e721fa01a487d83dd27fa441a1eec4d504a22dcc1ee893a93130df44c4912121d60654034910d0e124ff489149899eba01a44c4819500320df49fe8f6104fe10bc1288f6c93130df49fe913d12fa13541ee888292fb444c4d4913c8a9f153c28691388f3f4ff48a1454f8a9e447c376882a8c070654449454f86fa180c2a791028c070df49fe86030f3e01a44bbc01912ee09fc56549778a1a44424b2c27f04a20654217479f86fa153c89b460386fa43c42a7c6ed0a9d08fe7b389770c061e7c87b91252286135400c837d26e61e6c9df8ce9210e08fc804479f9ec625dc301837d1ece4dcc4be879e8e4b1c944b2895a92ff063c4a6497d80320df49b98f6712fa441c3cd84d5277e33a483c823f1ff525f600c837d26e618ec4be84d512fe08ee13f825113524fa443d87af047525fe26a80190dde3d9c3cd93bf19d241ec11f8ffc8813220c204828e92fb000c3778f67222a09fc3cd93bf19d2421478b9007085a00a41388965831e25923cdc6d30c761e6a3cfd0f509aa1b4c31d897d0f371e7c3cd92eb281d25f69df8ce920ee3fe401d8357885a0d5a4bcc1d7257633a2301c6031ed125de1be8d0692e309fc4494375a81e0dd467d496f89f201724b5c4cd00b925961e9894c913b141444e43798fb21d32040c00305960abc1bc9307120a1334592808092bf0df4a0d495b89aa00641288d43156d05be213816e8437253410d8126928f1f5ca07493187d224ca490c37b0181242671d8d7e81b300bc06c47b983e206ea087c10f05be1ee2483d3451ad523c60178b1a91ab183c97b8d968fdf1d5c3f7489586fa31da449c003112521b6378884b87024c32406c00309b9202e0118ab48b6f365c9d0808089931b8c71084c900ba16da3ffc6e910b51fbe946928507723adc0be409f8c7a1b8c04f47d184f231a23b6c6e3005e2cec425474b8de21d2628f802f167d16de2db85968e87) (q (ReplayFast.packedGroup 6 0x3d9c133863b0dd6207c34680ed014e0c0c5a592bf06161b743d1481f8032120611f9144881b12c47b390f9029e1034876848109f641dc334c03b19b513ee9df81ff060a503c3ec82ec890343e4346860921ea099e3b1812701da029c13382610cd1103687c868d27d61b7c2404349a5da0b4a180c21100b23d9c18090eb223e449c374868d081a44840ca889304f2362c290839b06921d52206c51d223d102e3a08aed15ce0dba1e4d29d055d0c0610880591ece208418090f1227644d434683c907ba44a21e4d13506fa506c1e4913722220abc12892bf14310f2689a837d103e4cda180c21100b23d9c1c086e9276218e41e48f5d06021034346840a881b451488c9131081a4502205c25d05462ae420543019ece0c0434688a6860300648989141060213ea453c827032a3daa443c03b095d20867b4851d870238021e4c51d0dd2502c43183c9098d207e18082ca8fdb0a3c42f43c987923982185c24b061639a2108c2111ec51bfe14a934b055d135e294802f13390846410805904223d7400c86e71ece135c37f8b4d12ee065440f83d90fda10b442884d5200e0bd478a81ff210921461ec8019114e100c4b1481fa21e221c896885310a24bc44408913103d229e453825c92ef08fc89e46ff80ba133400c86fe89af1b9c1be863927620b6426b481b8a5224cc40d8541051a19e226bc019227a065426b803b061a3ab440d48218e4e0162001c0031041236600188d8829b000c0a6497180062baa29ec0030a7925660018958835f000c0d7423d800608f2014c00300511b3e00186ce9063000c41848f180062cc22e1c0030b8515be001856e8bff000c2ff430d80060c3217dc00305f50bce00182f285a7000c16942cb80060b2a160c00305810abe00182ae8557000c15542a380060a8a14ac00305290a3e001828e8013000c00448598006356242bc00325ad201e2ab82808e4f1b9c31d872390124dcc007cea5001e1b9c31d80c90f9e1b4c25e940f03fe07f45aa93c313791bfe1ac8f668a9f1d5c37f4211800601647b3854f0e46447c878913500321c9c89483d90e262c7c45f88b3051e364c202811683eb03b4149821103e91fb61ec811715fa22ac229890f1b124e723cfc4cd0aed1c9e1be9135032a006437393b10c7244dc393911104a210bc13c881a8e4f44d403482e704f210249d1436d80060db2391c059031b1b9c0c6440d87b2103212ec00304ba221a27dc4fb100d0636290818c8a7709e41e7c5210ab5016602c8f5e8337000c1f4868d058218ac97684cd079e002c0cf405980b23dba05ec4cd0531016642b80591eba02f40cd853b09621bcc0e9453b9ece14ec7b38f6b1ee226247b046418d1a25c22cbd29520f514ee320879e8337000c42b80bd096203bc7ae80591ece165c2f7819b1ee21a344108567052a4c8449e81a91eca3db429d8f6b0a0a0654391928e83373d742cb8f6700b2215c05e84b101de000c2f780231ee220842b3930703523db47b587270eb2065400a815d17c6092c0cd4597800602f442b80591ece23c47b8868d0ace0b049768f65004614141778c750969146601188590aaa25342788d38817b3d7442b8059017a1fb428c8f67080e000c14a92850b2e1d7400182cb110a444c5d3913c8b2f09fc7b0449f86e20dec28f849f113d146602c8857017a3da4288c5190de2008c27693431ce2144428d85970c2a33e41fd83a68a331bc41b884ed268633e473885190b2d1fb602c88571eba02f47b387ed12ee44ec89a911113131a340ca897092ef34b402c47ed8c920dec3f640bd817a000c7b38f710d1a208414a9321127a3d840edc27f03b502f67b380bd0d1a23c427591290c7e000c15188cf052a4a3406dc37b00461c1c94a9080817b18fc693913a80fb01f405e80db1a71256ea1090768897113422581d719d20374355485780b23d9c7ae885712ee44fc001890d2286065432281d30dde256c88b825112ae402400a814c92ef01647ae8857121a25dc0e9497d8006444c89e900504fe094400a8037035d25de3778f6b032a3db43848f6092cb0dec0118cea92af19144ab485790ae3dba4adc0372012255e226897890af016442b8f5c918f2a8c0ae485786f6341c6378f6d1ec226a413f887d250a24f40ed482b91ca3402395c97f1c4901667b180591edd0dd61ec837484370b1c70a405980b2086c3958f670f3f3dc47b2811180061a34088472b80b2086c7b38f7100061a342b382a3119e50ec39343cf8e560f3a393c37d139e3cb2391c7230e4e2f8c4dd8bd88edb0df43a9c6e511e51d2e216803712a11cae27e8ee88e1f1a342b386091ed91ab624194208223141408846858d1a1822240c60921e9086e10d8f6e87bb0f6400c8375918e170210dc21b1ebd08c60de821f929a12043d2421b843e3da402c8f5d0436006413c8f6707ba08c4346914106ea44c442f85b787b2248a1eec2310d1a45040ca874b223220ac28f86e3125645141e98988846309e43018f6a8437016410d421f80b20f747b48f5d1ece11b410f868d226245041ec81950462446413f8aa12726094427e8161228908c61c0809d0de2092c47985b72289087e001829505964a1498388850d0a09a413f860324fe077478a8231200a09442168d73043e44f2342c00305964c1c04e824b14323daa236c89f0a3e00bc23683cf1ac6) (ReplayFast.packedGroup 6 0x13cc2668a0d071a2be241dc79d11122d3441d86510f3e3eea41dc83b1e9d248e8ef87972431229e004879f0ec225ac926489983420024a168761099a01748f8879724a5222601a80391fd521a60ca882b8342053442f824b02fa1e4e13c8de0817702ec3168a2f003e20aa05dc62d145e4bfc0d380bb0f25214601c8826907700e47cd88271f7d20ae21f897488e711cc19d479d8c5a1e72413c28f0f2d208601c826a8fdb1fb40be436786ce0aba40fc0151e751ffe01a879e8f73079c3f08fb88eb300e43cf473b8cb244c2383c20b1ed11a1632b865b221119f632b8659225d114632c911a84d307e4342867d1ece07e41348f5d0e0e3d8439d87590cae11423cfc28f163d11460ca8f6f0a0a065c13f882b08a11d6614a81970cae3dba39dc20b03f209a433e8f5d1ec206543198657227209fc712885d110236545d382c7033244da383c67d03f2082c1348f5d032a18cc39d87070cae44bc384912d1c4a217444085fb25891cee32c910e8cfb09a4105852903f23d9c87991350b6e444c32b8659227e44ac13f899119ee25f2300c42718d517ee16381988b6f196c882426384c60172265c7bd00ba359c94943dd8c664bb465c42698c0207e2105c1f90cae082c34281f884171c3c7ae85b70a5207e4319862d1ece082c383800504d2451c89791250d1a0f72134c19504d2449c320910c84d30654319801904d209fc301868d22620f642fd8e1d0995082e0fc86330c5a0014383870f1eba06542db852903f218cc7b3873b0d1a451c898912707b219f46f28759115645143cf820a8e7706544138f628e0f19640fc45b783f21a140fc86570e1e07e47ae82a90b6e0654319862d0e0e1cec00291248e7718b413f817d10ba220411982511a4613bc89145b783f23d9c294870f1eba0aa432c82690e7600640ca860302fa1ee442f85b7225d1ee600c819515423894128885f264e272ca1a84ef225909a600c8195222e443c13483d9109e22ac14a838f1daa100c020473b84fe3dba387c5291ed51c1e319862d000a443236ec65b0cb243fa342c65b1ebd19f61ec8019032a209c3398923123918063198b208beb043c3dc83448b2f0ed429c81610f822f92294c64f03f113be277805c83db1dc46ad81ec8a3706f42b74425884a15ba27dd327119e1c1a26bcb4d1ec1134e282805e86f30de425d44c99c8e1a6a196c32d09031b4c35244559a4a1a6a20ec2511019103600488bf05f64a741ec8e1b06d90de697682c083f3001c016c02d03f10c3e46182c9851e220a12ec3d900323674340840304e1084601d836c8417190c263851b0991070e22983d30e75036e4f08294817b159c346866d084e008c05e88b0815b350c1514007800e3d7a02cc37b0c925072003c1c301b63d9c105825d00b202b47ae8407000d01de00a86ce800f3dac16092ed055e4afc14a9285032a3d940be817b063e3d847b8827b0c563ba429785011b6236b47b68251047601dc269815d0592081c40c80070002122c42440ad92ca02b202cc0ad04220162180d285251a1f3c0be817b04f207742ad8be10d910976056837b00b219245154249889a50a20e1c1c31ed1084637381d2838702b402c86e903a5066e946829481b7036c05680591ece08440e1819b124224c41248f70800f1a345a592bf0ace19b4003800108aa05740c88db11b5a2062124c68d049218ac26682a30c7e097411d82c719d23d945a885670d1a0dec011889b084e35cc94a8fe084bb1a3416092ed1dd20a54946862b0ace396c72e912d04ba140400388991b25099e20d931105e5097622d84fb2109095e0138412849318fc1bd9119221e1a3414a82a300464a3446787070b2d086e1478b408337036c1088f6700b202b40e190f9033643b47b390f90962053c12482570046086a12bc03b09f641da124c45308b6256a10dc68d0c02106c26688c91076246a108c0ad0c7e0dec99b805881b702b431f80591ece070c3ff913b0d1a0a54151928d119e24c406d91288417016405686eb03a5070e31f837b26f102b602c8211060202b412481c31ec63d9c1878019041625dc10d868d16960b2c12e929d0be6236420292808437065488c91452262135412888510be9082e00c82570901070e7b180590dbe0c041088249015a3d9c13383790d1a159c5a582c1257e4bb410d819514323b5477484fd05ee065434682a3119e50ec14a92850dbe1bd42478893040e09e40e1875510d21f14444820b12b1086e34685670546233ca1d82c100321bd41ac9113200a13343e5821b19d1083601785291bea135c9d98d9901c2083455f42578d1a0a541519285119e1a342b3943b130224cc2508abd04ae09e40be867d24fd0de600c86df1ece45040ca895f22620f6432180810e262b02133c4b11ece43e40a7864321d21a3414c82c1054613344678e1528760b1c6748ff8849302b41088301096201647b3826721d6022c89391210d1a0b049768295250a1bac3ae8ee904f213f43aa87c512b20b1c124426780b21bac056830104223d9c133830f103e1a342b380a703ea0b1c3e28958861f12c47b390f9029e1a1487a426798e60162056cf6304220c0402c8f67081a099c056881f0e1e3d9a056c7630dbe00641ac84cd061e14fc1378095037602b41bc82ec8617094426a83a084cf099c2064303812a0dbc59a841c84cf)))) (q (q (ReplayFast.packedGroup 6 0x160e62f879f06423dac004837f0e8a44942c191428d43163c00a84d701aa0dfc4c78b4d20f600cc004879f222618fc95a86a0931f005426b80d506fe2d34886907b08e600cc8898009285a445406086a1862e445a26bc0d509ae1a844bb8965200241fc00a803306fe209c190879f225e44b4060912a8d43135c3508977887a3462350c4d701aa259432a46778bda3a9a32acb4d221d135e06a84d70b1e3d8a26bc4d70b1e03547968f651e8a00640198b2d0f3e0dfc7b585431ed9135e06a84d70b1f346447586a10b1d10d6019800881ab1f2406a412b88fa04ac97140f184fe20c206ac20909d210d40828f2f01e2009c4bb80350be60a3c58c8b4f09fa09e406a80d3026a037c21fcea506de1df45f5443581e210d40098e2e886b03c4082843f086a3de221fc0f112ee041421f8145202245ac3448761285a17de266805d22fd10fe0828f83020a209c01a8f2e828b19746a940f181e217dc0a242fd8dce19dc2a68ac4828b03c417e8977020a195400f843f034e108c229855726364c4c27e81450096424a0a2c0390bfe051232ac2fd01e204144c885f30b9b23b445f834281e31f240784513a11a005c7f140f181e213a62e6883e874745d400b901a81e304144c882fd12ee17cc0d080f1169e2c6413c84fd0746156c8ba901b23320f641568ba10d010e8e2ad837f22ea368ca16919c85fb25dc4c784e90bee04144c88f790caa209c08294171f061b9c32e82a50a260e8c17e498f8f9204144c781e722d5263e2e6898e932300d401c8fe2931f04144c88fe30072263a4c8c10501ca25b44c7c10500121d84a1684cd00ba3e0233ac3d90cea0ab234dc69b13174bc49938505131526263298d5292ef04145a68f749247005c344942c8ceb2e8476245899f9e03047e844979d861d6485541058f920412121c923084507368f28759214902de26684b3016d051634088ed07a6125a082c243020a1f8479d4105841205140e6824306fe07642c480f11e82041479e84731e6904161d7837f020916265a68f3281e3209c18b850504fe1e5c4428d9525e203c219fc6752071090e1048589039a1f8401a80150f3e3f3401a8015048625dc41383210fc20dfc31d92b524de48ac02e84cd141a13cc135838d067d25de3f08f9e8487005437782e715fe4d440de81dd051e217c1214589828a08242c443438c8a10f49e08acd0aae114c1a14589806a005400481a110be1e7c4ad89771f420c842c48fae930313344bec05d1fa925de01a80150342217c004831712b625dc190837f0c764ad47d98761099a01747ed4977802a0dfc7cc942d1f4a03047d1495b8dde0b9c57f9351037a0774121d27f04f2090c125823c929f195c0e94931a7822b34491c55708a64c6a3c9c27f035d19d681e80c12075073610481cc8bef004c35f4425a64e4bc42614321851e220c1288425118507365a681cd06fe0c848528fe9002a00d43cf882721761d1485e4321839a0c842fb9047107e1d622fbc0150d9e2c7c7d74321839a2d341909031028a20fc1d7837f10a2412c082c10525690c8600a8b4d039a051419085f710a24f9c3f0922a8bef1f848f14321807200542f9831706421b9c7d94321807200542f9831706fe0c847d9440984f21022261d38f16f235fa0e6c145003211cc0e68f550a0e130c7e6855f285a16267ea858392d61d820e6c14500322d340e685831ea63cac01a84c28b0700641bf803909863e7c42887451fa107361bf81cd1e963cac5968689062e152e7ab852581823d620e6c47300320dfc2af942d062e07343e592b4839b00e40e68fda8a2b13549c744c38b121bb469a9355084e114c13584c30515141e01a80391fe111ce00c8b2880db01b42b743cb8cae0c020e6cd070c6618b400c805d0f7a1334410842706be07340de86751b0615ba0b6c24b0f2505163e4814502da4bcc292847708e6039442a802b0c36176c0428ea50a2a03843be83cb01a60acc2a589ea82db05b40a284730b0505b62fb8145169a05b400986bf107d05b650e816d126219749b28923006a141a498c931006a3caa498c79f215a209c86e416d8eb205b47d747b986fe4ec22fbc145169a1ee400c8a1d0bee24c401a8fe71fe21c4c596876112d63fca498c01912471e7c7aa45f780320dfc01c8759001250b42fb87cb26ca4ddc9398827240917de00c865d1fae209c7d0458390aa0bf221ac88b0b06149423b92f3005610d42fb83ca914f006400a904690771ef43d3482b90be38923ffc1950f3b00644154145828a00543e48f368097012c2fe4145828a1ee43e4879d0c8a041401a88a712611e763dc879d0f920dfc9fe8b4d0ffe00d441d895a8fff0dfc3dc81450f3a2d349fe87c926ca1ffc4918b2d1f351ffe82a87ff24992266863875924991c364a7815e828b1e740a2837f1a0e4c149b9414586fe1e74386837f0f3a1ee40a2889912b600d4491c1a10412248a44cc79d06fe051468387b9107600d444c483ba0aa2cb4819479d8f3a20ec00c801512b525d61e98d968d331a643634889a16a1d6490a483b90761e744ad80351111256e10490409113222441d820912631e7c90a4889841219445a6883b23be209c90c4349869212e241dc83b0f3a1ee45a68931006a40cc596905500ba2cb4444905492631ee44988651114f0024a1688a692631ee45a688989113) (q (ReplayFast.packedGroup 6 0x3ee410682fd01aa211c36a81af051e217c0f081cb1c4a3f420f0cb1f23fd06be17e86530da601f20b5c06f01aa211c0b5864503420b4c441891d25da06bc17e81e1063e1cd436a82d325da068448e8883092224bc2668201047226a47a04239a07240f40118195047108060d0885f04a640ea0f0c2fd0342220c32290610e6a40d44d484d8835f19141bd904f1a52415c24884cd00ba41544d4903300464f4c9d4905307a627fa0b5c06f01aa211c0d781e105fa3d442b4820d12de05ac7ab8a0904023d640d0805f123a13f46cb825587a6118a100d0ad0e1243720b5c16b063d07867a781af80de035442386cf05a6217c44192ed035e0bf41008569041a0c7c0f281e10d06124412989a904a205340ca8fd684a70b4c41b8fd5032a05f40a6824b045e008c05b41e185a64bb418f883703821b3c48e885f07b612447d08195091e05340f081df04a6095437d86730cde12643f293e487b72c7c902431f892224bc26684fd0d16067a106c6450e6905b60be816d0299080617e86cf110619143bb873504021b5410642fd8dce19740e9420d8d9e220c42f820d05fa26a4128831f24c10bf692f9265032a3892106c6cf10be002475c8eb523f647e40ca848f059605340f081df1206094c12a8800840319141bd8543256a06d67ce8fc713523f220d7c84705a64bb4367891d1106217c322837b01ca06bc2b481b50402079410684bb092213f426683db135209440a68195249e008c17e43db86f647bc6948195004647cc11cc975275108368f8924d1a52065471292528403211c367885f12b506d636788830c8a0dec95a81b50922133402e8fbd1f3626a47df41b58c8a0dec9e941af8d9e217c0c9923d032a123c0ee8d2926a2490471291ea8327220c07292b524824f4c8f589a9258a48fc163818b8dc20662079c37d0a8501be03780d5108e03cc909837d0daa48a40c591e304a205340d7819504fe489c3a2922a83171bbc11c8193244d03ce03780d501e6410c8208fe9031616b41be888303ca1cd46949049206226a482540f380de3d3403780d5108e1b3c42f8883123a3ea40798569036a0794100820c863f06540a6420d85a64bb40728175063e12ec27e820d04a20c540a6420da3ca19641068463032a25d48f4431fa45e479c0ca8659041a389491a420183ca0df431d92b51f623e644d48fb2836b211c377820105ce01a4123824b056608f40de8095036903ce367888301ca03cc8f0831f0642488218fc37d0dc20664a0d82c7258a488a079c23901e6487a14fc94d105e15520c9c2e700d21024123406f80de0c7c06a884703260a7c81b86d50642419a0c9c0d507b6211c1f084290856064c24882cd899a135402e8ff2832715a40c5837d0b5a1b54169885f110620dc97681c1192a383c39a8d29207641cc34184911c4a363c962852f0a06064c0c8824f059a20621edc84720b60a3c17d82d311064a7497683db206a00bc26784d98daa417a267c9a91a5e197483043db84721ffc82e431f80de0f6c18f406d80da0bea1edc42d01aa211c1f084cf07b6211c147826b04e2220c26683d300ba435c499854887b70354423842d07c2133c367882104e2214c42f8883123a133402e84d90b3a3f340ca848f07b6286476a81e103be094412982550df63afc75e89070cdd16763ac926a89b3017413883d306fa18ec95a84d90a933f444d48f9e89b34804395926e899f080437782e700d2091c159824b012a12de706856e87c3035442383238ad20b4c004827125da23441e984bb082a13f42298548863f035418f8fc281e70654079431f80de035442382d325da0bec94e831f0aee0f4c25b84fd08c50c7e26684d500ba3f1a17bc27f1c4a4b146c7872f032204b214fc18b0e6903ce014827900d101be06a8847051e0b4c0048853106e23442ce80f300de4144861923b1dda10b41358271082a133429b848d08ba017492384d911fa230414f824b04a247b41738df6853f28641f0406f908e0b4c976806f209e325482a81e586ee0172037c84705a620dc079800911a24bb4147885f10a61eac216853d04e2105426784d1091a19942e881e50f3a053476a817b05ee06fc037817d1c620c7c14f832280df03cc014831f053e01bc40c80f7045e3ac20f2c5d1091a0f4c0c7819503ca1c7447f894d1de11eae42382d325da12e426684d500ba48fa2cec0d51f72155c42382d325da0bec94e828f1276220c2b485610ab23b9c772859d23d6216c91f84d512ce26a430787ab0fe1216e02e93a5099a0b1c3f88577096e4b143d5c4930a620cba2cec6ef05ce091ca0187ab0496167491f4847807a00e46bd46a186fa41742a1905e81ab1f8406a4675802e19d2082c01706d9035606a81051ef9195695a9068820b163c06a81050fc23da206ac7c901a91736373885a87c704a40a2c3e31182211a06ac58f01aa05147ae4583901a055c449414584120512095c027025505162c7814489af09fc5f9414581aa3cb40a280d5169a135c7b184731ed5135e1bf84d7221a317c3a2912489af0dfc7b08c5f165a3dbc0608f6c828b135c06a8583028a3d922c1c0d509ae00542c181e70caa44ac897827f0b51160e4c48f6489af163c06a8f2d0b1e1a8400a84d701aa317c2c189930066421c373885b21061c4c2e64993802a263e00485cc8b0700542c180331e89) (ReplayFast.packedGroup 6 0x22143b9408389de4932034c06904f2258412582e7061a13742b74041832a116c1ec8041079a1cb2025c3d30105003e025800f1ea505fe95a90d8801f012c007801901aa05fc7a88f4d06463d3c19782531eb10cbe2828157125d0c8e00c8f4d06f600544e78f2a82ff012c5a68f4a8097003c00a8019009605fc7d68f3b1b860c7e1298fd086030dec31f92b505e3370c7e841b596a20a8a0bfc04b00df2d347cf404b801e005400980d500de012c0bf845b0ad24c6c1298f4100c31d0432281d7089a2e8c030417f81aa003c037804b05e205fc1298fc882ff08b40ab817f1f8a06540c0870907a6168c7e3417f8e3e0dec009863f1b46130c0bf81b485e3035413dcb4d1f39012e00a80190472116c2b49313263613f479a804b1f6508e600c8faa80df003c037821d86fa07060098cea80df01bc5a6800f01aa070410e823904a71b9c4a742399f3608e47df8fbb0e163ef211cc2391f7d08f604a8d0906dd08e62b4815712d612e210ec0191f51070600a81c1282a255c79b415791da221447292851c4a055c6c741c18032477c0e0820783b648620e0c0150032370c820406f969a003c00c801301aa3eac1bd80491f6e1964486806f10364de2037cf9d1f8a3f243858fc6809303647db400f81ca0354037800f1fda01240e090ab05a60c34440820721b2195c180819503b64352103d2c504fe2e9c163818b21ad05a637786430995012610e806f01aa003c0b48fed075e0c341ae928509fa081c32b87cf0ab6150413c927f03ba1b0c36484a30092121c2ef8280840f081c0b4423189f60a8a100c63b08b64a3410083d30e59087603780d5001e05a47f682d3061a22049428207047a08e410e86e11c4a09fc0ca8230847b1d64936423980de003c06a8fed061a4a140b4820705a62204072821d258a389413f82c7032a0664118cba724d50876037800f038203540b48207092e47fa103c2f507a60732100c64f075e25342aa86d305861dc472a8b55258107364a68555043a0b0c752836f012a1f54a0741c181aa003c7f686ef061a4a140e641699fda05a492c8195038249741e5830c838305a492c8fed032a0c340b692851c4a47da0b4cfed169a47dc169830d11024a143b9925d0ca20c8492d816918da0c020dfc6512671064e0c78230801f01bc06a800f1ea206fc0e086e7007a17cc476830d0922133402e86570602074c0ca81932175070601e82d3106e07040d0885f10a617cc476856909a64374720819510d21d74247814d02b642c413d827d040e093c117892f100603dc28084da837f076c0df41e1807a12a20dfcf51007a15a42698f58801f01bc01c85650abe0c3444188bf11a2078400781bf06ba116c41482f50ad203d427e83d3082a109c1e384cd070a08e402e8cd30402195c180855b032a09e45d3922e840308048f2423990be214c903805d19a648c448a9234837f00e418680d5037e195c180820d832a3f12100c195079506fe2b28777037e080458f9260840300e418681971dfe08020dfcb1f23f1003e06a806f03c200e42af88d1117e1594441800f08b620a417a856901ea0f4c20a8427078e13341c281bf03b7194439341bf861a18ec02e83a5246a47a41288ba70c9e1b4c0a681771ca905a61e9868102d2114c27e939d0cf615020d1c54f0a81003e0f0863b001e068c37386510e45068e31d855f11da22fc2b2888310be00e43bb8239034608340ed92651e0a3c1c8308251174e230c254823d04f609f41788903037e20020edc94310be076a106d1fd041a008c2614239a82a0834190877324c908368fe91fb0a2a4782007c63b0dc20174106865127622024007420d8abe23b4266938f1f9108062b289431106217c01c850509a6158417b41e18aca217c01c86ef039b0b9c034824704f2092c93f81dd096d03d62b485ce80df03d40378f5282db0a3c0b641af9f3e0c847e7406f81aa03d47f6806f035e07340f08ce9058e07942d68759110647fc46186d524d507963cf925883c31d7c037416d90be05b20e6c759248906be31d81e11fda1d7c8f685ff064222cc92393cb00ba109c22684cd0fe2484a092c03d06d903d607a806f01aa04943af8f51007a1e7c01e90ad064212444b590da8327325486d41258c76075c0d180c9218215a409290b5003e11345cf8060824b1d7c8538ce9058e0c2c86393cb00ba109c266899681eb01bc06a8193035e03d44ab865903a503d606a806f032606bc01c82d325da20dc0d08883040215a40e0875f19d21d6416380f501ee04940f28491125e16ac29781cd06424b149178f1b065e10a419141cd839a3254902416d832a05b2100c37d00720684441875f19d21d6416391f911864b1492f941b24c106be01c81a110be0804106801f089a06ba106c0390342217c10082d325da0bec94e88830ebe075c674875911120b1c8f78c95046a226412586e11075080651b923c8327064c31d81e18192068e3cd8ce8832718ec01c81a103460dec00f844d032606be1bb88b0834700e416992ed106e0684441803f0ebe068c2b481d719d20b1c07a80f7024a06bc3418235258a1244297824f0b56142c47c8841108906be8ef8c950da6035c8f841a38ebe00e417d929d0342220c072921123d606bc1e98ce906420b1c91f92c5034649020d7c60f0aee25ac91f416b8ca64dda037c16b00de))) (q (ReplayFast.packedGroup 6 0x3c134827f05d608dc47581dd037a288409483b721b504a60ca8e3502f101f6006806d01aa003c134807d02520ddc7a941298812430a03ec0d5020e00340368f51001e09a409481450ca60fa431f837b046e4de49bb807d0d6e288a0a2c5cd219104a63bb8073006e289c13f927f2592217c42e82c725e222044d48d8f04960f8c24c8fea80e709fc147879310be220c1278e2524fe4b140c8831905aa07a443b889680db01b4006810701aa003c134812900e60514166835d09fa372c18f414594060452039c06d001a0e0c08380d5001e09a40a2803b08b60bd42d6835d0a62217c280830d102a08dc56c81dd00e5051606a800f04d204a410640cb944e116c13f863f24fe3444065885f07a6048446782eb0212155c3008414825303540078269020e003403681290c7e0dec0a281ef06ba13f46e592b51fa107be31f837b01aa4ad45ab925c828b09fc0a285ad05f5051613f863f146209fc42f885d0d9e22045d382330496348c82d820724b504a631f8663070607bc1aa803b08b60bd42d6835d061a217c27f8501102a289c039d27f00ea01cc13e8129093605121aac63f06f64ad47e441ef8eee14141ae8053264e4bc43678d7f1c8a130c9c784bb091a117c00f85370b3e380c6ff81ee85f7217c51842cd8b5a014e42f805280db0b34036800d020e035400782690b5a217c0298ad91f760bf47eb42cd801a01b4083863f00760dec06a800f04d216b442f8053057a194c190937926ee3f6a15ec63f06f64ad47df406d81aa003c134806d041b2b647e2420789f20eca036c0d5001e09a4083800d00da00cc31f82071a46104c017923a840f18fc1bd80d5040e0e94329937920c200bc46542078cc6014c42f885d25e222046c789a9258a092c163820707c61a82103c3e3209d045656c925880db01b4106811505fa081a106cad92479081e56c9260822b0a3c42f820d1c4901b6147885f040e094431f837b256a014c920854324c9014e13f8a30801b003406a800f04d2121c08a805315b242ea029c0d5001e09a415e8359099a014c1ac84d515b23fc401b806c857b08dc475840903ba06f45cb90d4822b121c0068115001a3d3208ac0d5001e09a408a84091ea5045606a800f04d20d64266811500a7006c08c83b315d20af411b88eb06aa014a08ac107001e0354134849706b2134411b88eb037a1284127824d059a07740de84a90be60a3c17d813b117e22cc42f88110322386c93f838504fa3cac6d48da5022a013a250c3590ade0b3601b82cc892f3d3c11f849689330df42a18ff2892f0df42a18f56890f003406a8f5087d7046400d83ea801b003406a800f07db0e7413443eb9b9636ac06389da87cb006c40b89a307c6155c19c84b90f7e133457443e3876635e440b42079c1215ba006c10701aa003c134800d15b23cf479c8f3511d606f420482071e760f6e22d803b06b2002417a835d11a20e143f44207807616b4190856f10be220c1258773040e0df42a18f3e840f41541ed9056811b1aec3d6400d8066041c06a800f04d2002447683e505d608dc4758ad9064206f4006806d245e280402e93a51af2489a036c42d130209aa006c03306421f2c0ee86cf10be220c3b9830d102a0034036820708b60d7417a927f00e601d4298827d011a17541f1406d86fa150c7d8400d806610b4036800d256a368c7ed43e58d9e220c42f8853006623ac56c83210ee63eac7e281bd1daa2f6c0c7824b07ca0ebc7e48fc70a7e13cc1fa43e59f923f1c62c80c087b71ef46fd410781aa003c134810707ca0e743b44107820e0354007826907ca0f6c56c90ac87b70f6c01d83e5020e1e7c7d043db820e0354007826907ca42a48fc839d163e1b3c81a420189fa1a42083c3e507b603540078269020e076c1d786d30c760bac11b88eb073a4ccc0ee81fd053e0f4c24b8487097a3d2c369863b0076116c59e82010242232408485570f2a4af420a410781aa003c13483e50da60bac11b88eb266607f414f8f9b0fa60fac1f686250af6046c083449780ba1ef443086a2890f128424385870ced11be17583b7046d10ae28286908853066c4144409870216346e58a2905d628d400843e581aa003c174826887b70354007826905d23e721e7c44d1e2a075c4bc81d30d621a9a1d2d2b5248101060c78708801f010400786ed07ca26842bf860d169a0e9400c8015079e3d2c5048f4d1e5613b42738d8b1eae1c247ac43cf8dda09947a643a5969a003c1d2804107c20f6c01e828f061a217c50483cb079d0f6e06a80411ea10f3e7ac8f4b141238921d2c041001e3d3c050c6590a19010600786ed00d2003c020801905521bb40ba8f9907c20c542778fb10e123ecc6c585210a9901a63228004808300e400780d500d202841f0830d250a002445f82d311021bb41d2892d0e5a13f41e984c702c2178c2a683cf04fe3f5c0208fb2879f1d745d38fd4874b0c349428fc5032a1d747128279079e3f220b6c3211f8d0286034800f07b600e4169888108121964050875902da0e92204c039061a4a147dd81951c4a05f429d8fbe87b70f84007416d84fe2e9c3e540698072002445f800f01aa0f6c1f0816d125a1cb427e83d30bc60ebc03488de87c31bb442543db801e1bb41548f9b079b19643a443a59f7611bc7eb416d80723f140b68f9c86ef1bb42954323a642) (q (ReplayFast.packedGroup 6 0x12b4028406f801a3df2036c4cd05f100360368013001a05b403680190466003412b8fac80db045403680d51f8a01bc204806f01060454119806d046e07740cc8037073a41920ccc1cb027501be0cc80d504d200f4037828f1106217c08a806d0ee63f5c37685211b1605842a6419980de0354134803d051e220c42f830d01060454119806d0ee649b40e583ca81070454037806d001a03540cc8083081209a2041c6ed007a020c0158b45035209443c98fd68353020c01e828f1106217c3b986ed00562d142779272810700f4190808283330454119806d1f990456006811507020b3400681150702035410e899904d21e7c01a8f38822b08740ca823300da003406a8175004e066491d811504d2104c0f2921d006a0f6482d81a907ee09ea0ccc00d0466035410e80270ae6416c20981af243901be0378b4d0332003416a838113323cca16ac00d004e104c7cc8015035d0b362c680a91cb1045e216811680df08cc03742bd8ad209ae14c8bf1064908ce0068257001a08cc00c8ce5107d08ce036823304d608747d7426b846609ac10ec0d5043909ae119806d06b2133426a897c846703547d5877704d608cc3d483d9163e1c4c0d784d1264e272c1658d93022e122c21888d70d1d09ae006826b0ae603547db427b935a2662135c0d51e7208cc0d7c0d5163e2b640d7423381aa01b47e2421d8f3e2b6401e8268841b08dc1344207892a2fc424841ef8a0a13220f4c315079506be33f8268833301b45a68fa083270bac134417f8f365052036c06d143e0032054d29501524f6a0b2c0e110f1051622981dd1ca901b60068145002601b40b2816d87024a520b2cb4d002a00647d6837b0c7e4ad479d82f11f3d0516006825707c201b406a8269169a051490e91e3007a0a3c42f88830ee6076c9154145801a2d3403680d504d23f0c01e81af028a017412584cd0ade0d9413540db801222cc2b78193029901b600680db002601b40abc37b252901b606a826902ae036c00c806d02ca0cbc0ed8fb282cb036c00c800d0026504c7d4415781b60354006823906f6076206dc0db001a50543cd93be81b701b406a826901b600f42b48165092218140d084d310a6217c441816d099a01740ab81db246905b601e85f31166234445f856909524e1470d416b870a10520abc1571185059606d806d01aa09a400681ff277e06dc16381bd02ca05ac08386ad242d05ae58886ad1f79059606a8269001a15a437084b100ba06640a284cd058e50ba09ec0352085036e06d806d01aa09a40068fab0eee05ac01a81651e722abc0b6888310f6272c4858dcd1ba23f1c128830b0c1e04f46c88a070ac215641ea82ff075505b64618fc682d712c40d0885310be220c0ab82351186092c0a28fc682cb12c437085fb096201740a284cd049608d45038883037a272c3f1835e82af0b1c0dc81bb037a077474d41458c7a1b843de81990e2a0b8c3b5843e820f094438640db80da0354134800d01b63edc2b98f3881b700d40b6863d1f6e0df40b540cb8012351a03ec50506e624ba039c5731e8101b6006806d00322d34013807280db0354134800d004e09ec5a6806d00e7104c7cc406d8ad200f403984d300da133426a805d03b6482a039c07300f9031e2168f0880fb124426a8fa280e715a4370874300ba13344cb8427085a4f2c81940718c7e4f4a036c9970be60f1c13388ed116612d41d8857680a7006400a9044801f00ec0199042801b03540078269001a014c00a81e880a701b406a800f04d2041c006805300e2232c1f582eb046e268c6e18339018e17f47e84071802a280c79d4053820e01b4029800d00020354007826900e601c403e807105d608dc47581dd1f8a123c98a83e480e3005400087771e7201c41298f4080e7041c036800d01aa003c134807311960bac11b88eb07ca00bc0ab82531f7d01ce00a8413005e3cda036c06d001a005400c80d5001e0514134406d80da003400c800101aa003c13480731f5601f622d82eb046e23ac0ee89a307ca04840b2407188b61414414931b00e222ec45f855d1102250499082f680e7003400c883e80a7003408380d5001e09a403980db00a60054000807d08120c0203ec63f06f601f420480cb0ca901f6204905a80a70e7431f837b002a01f422d8053256a3d02029ce45264e014a03ec0150eee380c6ff8237256a077403e9060828b0e74204904481b7003400c80d5001e09a41ce883e80fb055c13f850500aa4e3c25d818908b2117c29b88a080e701cc036800d00260354007826901b210247dc407380da0034009807301b20af2039c107001a005400980d5001e09a40ab80d91e6e0bac11b83e511d501b60068015003203540078269043a0e74820400d81aa003c134806d001a2b647aa400d80fa01b4006810701aa003c13480db0c7e0dec039840902fd01ce0a2877700e600dc204839d1fdd051620490cc81b70354007826906f618fc0a280db03de00dc95a839d1fe907be31f837b256a368c19090e081b718fc3bb807302f2036a0f4c39d1e55036e282827f10ae0a5416080db058e0f743f741798822103c98d414585d608dc47592b503ba06f4869827f0a0a49fc510885d21a20f749bb4129851e20aa03ec07d00da035400782690252051456c806d001a0bf486e414595b24312094c10700fa01b4006837b01aa) (ReplayFast.packedGroup 6 0xea41e4820f0312463c8b89197124643ca0c4c18703110be62c08b1d1efe06260c483cd0ad60f8c1ec829b10660be480d43e3a01e45d401a84e909a506261f183e507b206249da85051f0506268ce90f50a0a0f440ee81fd031221cc1f4c27902150f961f090ea87c743c41f0c2e507a24ccc0a8c15101290f768c783cda02a0a6c8b743b78602035432280e9159a0edc35b83d084271bc410984e504be27aa1e4c0950d810f1e42a8394876f10f49e085f10b2a184c30a8a0d13890ed64cd844500f213941ca43a99d42111478a940503ae047e26f811e872f1bac4a741cb8ad6134a0d3c4ed0046104c58581cb13d215f40d3842113ee25cc1d443018de2279c4d086d9086e0e52178c6d90593139403c428385060bc214dc0350ce908161c6885508410716a068f9281ff18b438d4073805e104c03940f38ad2192c316826a80e700bc079831301fe071400c800d1fbe1a342b382a3119e16b4a1d80731eb10716006837d040a00dc17f81c4840b006441341c591de3d0a07fc0f3001a071491c868d01fe0df41b68037072d07160798083001a3ed434683011e9903fe00680011f6a3ecc34682c881e700bc10285d90672071407982fd0ca60c4c1ff822d06fa0a8c32592f10a5216b447780ff0e960a6c81740ff9d22428c07f8fe481e708142ec81c5062603cc3298f950e4a3e4a102c02f0bb208b419c81c50ca60c4c0188205237a1f9c34683b3212e1a3432983ff0c960a8c29492f105370a6c77443b380760eae3138266840b0ffc19c837d01e646e41288083212e14cc986863b0f3633a401d851b04090e964768ee8872f23bc8254373806e04121b8c03d034107162ec83391f223e247ca802f045a0c4c0418f49007619641b8868d1f2e1b547c9891103890dc61518951085a2c24798431380620c4c7be42058da608143d2431386e2020c018817506fa0c4c7a9868d00760db400a89cf1e750dc601885d91f1d0d4601b8d9c86273e3c0068fd2861f220c977856e860300ec164c30106d90a7636e81f8853713f410c41c5838a0a6a07fc567085a03fc6b88622853724ec5b942778c8e4fda065c4d50195089e00b92a684430c0405040c7802e031a10ec42d132d086643c8cbd056e4abc14d40318062147c3e642178032005c805419d885a005c30f82271ae503fe00b80fe83071c4c001413999f6277c25e4115802e088207fc42d19da50ea050c2d101410216367879680630bdc01880ff010a00c207fc43d042d03ee8bb80172039033e2c589e6806304540c180310bb2147c017821901f6033c07f40fb83ce469c32c819d0a3e118c14e915f001a154c18983fc8063060c0f38031211e0dc432c85d906e6426c017894b033a087472590d104fe0944217831313a900c601880fb0bb2033a07dc18303ce00bc10e918b0cb214348c6837d041600e416880fb229e058c05040fb83ce060c32c850d231a082c168803912960e5c09c92d104f20b246ca40cf8a3e00bc10c80ce8063147c017821900621764067c0cf04ee1bf2067c02f0cb208740ce851f053a118c55e899d019e034c97e83510bca03ec059403183ce19640c1820b00720e9401882d10bb200bc0ce821d07560c3c93243ab9f1a028616492c480630e940f3820b0072060c01881e701420eac8e6802f04a208743c992688063060c0188af7282209e40c7842f04a202841d5c1e70cb2067493343a583ce060c11c439783ce2fa48b6439196260b2a1c2c58b0a710dde6449043002a45b21b9d09b001a423a1b8d0b70032423a1b2d14b002a40821afcdc31f05070618a8f8883070df40e0818286ab3e6400c8f7486732ed47b9432f8a26006439c43199e8e00647a64315802e2fa4798430184fe160a17fc3230005021634e87b301090bee1e4839083070bdc05082fb03060bfc1ff810d0a210bfe0c186f107fe223c378851f005e4a1c73882331cc10bee1be81830ca61c5a0c1c1830a3e05820c1c65903061ba43a4418386260bec0c18301216242b4859908b215e065434682ff12e10c06189818305f60ffc01d8085060245a418a915a86030c6443a83d3032a0c04346920f241a365c48f93211b0211b2180c87507a60abc180890523d2365c8f34319a4120c548f2418386260bec1ff808506323d1c17d887507a6060c0ca832f04a2057442792bf121e0abc6cb868d21c90cbe17d90e30c8243820c1c2fb21ba437c0c190da86330c64108831f8d1a3e1218cc03b06320944108868d063e2ccc13c846c863f1e4c93b431990ea0f4c017837d04221a3493a923724f20654712885f11de272c95390748627227c50e851f0c760df436988ad0b761e94a2486a3062626142f2418384fe0944346880c827317b40c1813885f7176417d43158d1a0c02185c65d06fa4ada180c2a3139621d444f83d308a60e44343833685ff0f4c43a42fb81420bec17ec68d1f2d0bee1088f4885ef00842e942f18c86165a16ac6e70a9907d637581f4859b18bc22542c58b461462074c43d01d109ee16b87a28467177443f421d8dd22d1205dc01f01750796328851c839710ec1cb41af806e1b420d4c6430769061e3758186801b054c0064199885a14f2042c51f1256021424f416d87d218fc3fe8d40822b1bc41e6410d8de2223a042c51f058a0dc2041c65906fa4a94241810d03fe00ac3628085036e))))) (q (q (q (ReplayFast.packedGroup 6 0x18cc213844708920f4c3968d111172077498884150aae1ed423089c285530a4c03c41ad80f200b43228d230c8a06b4154868d1a4e45a2154c03b08b6115419b84fd0aae06ac7ba41ad8062457c27580a680f301e40c6c0311ef1028617f915c80f301e43f08079031a3ddc0d6802d00f21bb405083810812082c376930d05520c7c1af84e8863f116c1c086ed261a102410580390bfe103414588d1233213f413f8d3119ee155c28d8414855300e48a98339081906b603c81ad0552456a0d6c079035a0d543af84e8835b00b41c086ed261a00c4053848300720aa423640a1a29e15848c54085830e102a03ccf77005a0e0404286e9261a4d6c32b940d006202841ff83e5015e029c1df81ad041e15342be8017078e1b3c30d8b4f00f209e459340a181423e143468f7a820b4564346914e81433ddc1c080850dd24d6ca0680a107ca02bc10783bf0209028604286e905623dea042c5490a7214ec042915b22ea45dc346916d09420282042cf830a761524227862f0dc6160c13f80850da60f0c18f857f03ba07f493f885f09d2284c1e98555129a0b0c1e481d5261606e218fc31f0b0d02162a4858304fe14ec2ac8f7b094213a42bd8bc906c2114c2138e9f010a405a2c3c377010a404a2c1c5391ee915fe67d940f08f2199a227c5490a7214ec016803107024c34227827f0ab2158425084e90afe18e4042820e8aff1284435857b877e209a2b0c27f07024c348c38cf706ee404c21a85148abb33dc1bb455988b61a348cd83d90e5a344445a81dd253a3c542a7c2272039113e8b4868d014d028605090eb0b162f249d3857908f2384c31243c38da618bc67481d7089e0f0a050d00f006613a4050453b8a9214e47c182cb06463dd229cc02d00620e0411686f10a720c7c29d4539845a00b4018853910da029a0f6c1ed072a1b5c36c454d8a9a02bc10b8381261a454c00485148a9b0e0437180b9261a162c8a984a121ce085c2ff85148a9300b47b945438d1a0ac229ec6f1045a00c41c0853ba61a029a29ac5e70a6914e637882b08a6b00c40d34533806a41f2295c8bf128a070a28fc7531fa914760ee81bd28ad018e01180628a374ac48c345199ef610b479740438d02114c02184208a2b22cc45f88ae8a274ee48c54437886e4612031c22900c514462f4842326aa11e4221450d92820b1c217450b807200cc7ff45038012034a27fc3710545018e21e88b1099a018a148c1d7052113ee00f844d289222c2069c8bf01a513de01b8fe88563116c01d845505620cda150c161054214e20e1c5051c8a070c6bf44f38076116c273c5670d1a099a272c43528590bc617881ac89bb10f407c44db8abe50b226cc25108d5134e0de82c70fbd134622d8562899f0e0475944cba10200d47f744c987a60a7a261c037064112d641b8881096902e637180b9289d12de01c82f3106a15ac1cc80b700bd0c3e147830e896b4bb4055c2d10ad64c640558d94895b159c34683b2894b1b3c79c40ab815603da251c0331b39128658e8643015d127e030844a80c712e427a855700c512764568ae08937006400a9040893345c400b9016892f00cc01c9000892b00cc60f448784e63542241c4090fc209a223bc0311f6d11b6206916288c7006400a904c88b3006400a9030820304bc080444b802a3ce221fc0151e6d10ee3448b2a886f462c8c391890a0a23da0c4c05d09e613dc0c482048863002418b442f8a0a2492212c44d1c210af601e82bc84d7159c135413d807a04f220fc42d006e188a099c5df02650e662e187b084670c4c8c24185805611dc44592f315c6061446e82330732508a209c5b90b2103161c088ef0de20b945e580c5134510461328510881f085c8a5428786a60a1a08cc381252a0b94097811887fb069c28843f7826a0bb21f5c4a50bb50f962c581ac856f0e043718eb30fe615c42be82b704090f8e2af8316850f0d8c143822a87bb0d1c05343cd8546135451f8608877f26444b68ff8867b09e41468297067a355a1dbc505006614d21d4c023084a250a1cdc6e5111d0d16168891680c3007c030433b8646251217dc06f22a10be684480332015048e1ec82f8818731a40b080c302450be614a928d0772387417d42b789c6265214dc3930776109c229841e817302e41cd411995ea0d12081c58b0232384c0818af308860d82054c3810b1602a49ed8e13098a046c3fb422b84564cb2055c27901550a4e32281b483130e3419d40f989da50a2053c0a71ef103b63758581030e223457382d70791029e7bd8f73014e3dd2057c3a919d1029e06a837f060202bc8cd9195014e1b942f7917718d209b413c83d9281a190c8d08505174a2d6445d84cd0d51034e47684c2814f03548ca919b233e08248bb83d9276a13f428291a1014e03b414986eb0cae1d443aa849d077e034c068800b004e03e44c140af86020dfc0c486e50bde223ca068643163a0be40579171202e43cc8cc8017039502be3218b1d06fe5034372888f079a15ac634826d28064abc16b83c905720adc38c80af099a004c98083b7025623b414d855f1fc50f36321837f281a1b9444790eb21ee22341ec8c6904da141416f82d70d662d641e487c1099a0adc4f542f98c862c74372888f05f1072e01a81ca876f403c8ba803509a50be61ee90f083130c041db82f90c5e0a9c573888d05ae) (q (ReplayFast.packedGroup 6 0x12c06a8965169a00ec1be812d09d2002447688b300d609a4248892f106613f47bb8255044d01ae274803b05d623ac035815106b213547c0406b8dce1f3c0358d2882a3456c4139174825b006c49b4085805e15d4570849d08fe0f9c5674071810a5152025c04b00e23e14346803b025a13a41b6412d807e012c0388f850d1a0a8c978803b0cda212422b845d0c560db4774838b0b4e14bc73a8e73277502f617280bc81a7112427a88a480e3259403840bd82a20f42038c04b000e00ec05e91828097012c7bd800703ce45fc057916b202213a4272404b84123dea003c005000e3df200fc19b0e59001e00f845b0096001c038802d025a034c8ab412d805a001c038804b003e1f3c096845b075e017441684cd0aae4a5c25c84fd11ca175c94687050e5904b622d86e1121a01648ab80792635012e003802d22b2007c016800707ae455c03884f300b20ce200fc02d000e01c400f9157229e24c418b84a1005a103c17c8008803f453c37a82770651001e0388007035a007c02540d38a0a098a046c2e72805012e22d804b26363e0a03cc3ff0aae15a413482eb011a08da025c3ff0aae15a413482eb2749007e0388007035a116c1ff81931bda15043b2855b052e3a941e4400780e2001c06a81a301aa1b8400f918b0a0a09fc025916d00f2461c3278b4f0646355c99392f1128a3914217872f08a606c4582407984fe065c5d2887d11ca22ec28692c4809709fc06a86e1282a461c0cb887d11ca4b14163833b085d007e06a80590f9e45b400f901306ee00cc18683cb025a063c8c381bf0096175a00fc7cf0cae1b843a082dd047a1d94146874c800f01c4016801f01a60ebc03c80a70c9e07d48c6918b22be1414372888f000e4c64472928d127a070a0fac64f0c7a0dfca18915b040207d48064201a2ce00cc00b843080f301e48c6918b0a0a09fc19188ed128a12ec39787850f1221620fac6d325b5077e151932707720e2419a40d381a63dea096d0130066146415640d38cae1ee4038401f805a01c402c83af003e029ca0a86e522be24c48b3401f80e201643248079231609fc1918b4f01a6004c00f86cf202501e662f8f8280e30014016807905f601c403c802d025a45540ef914b04020f6c0fa840e840310ac8ab41f585ba1d0411e8353040217f20efd14f229645542c790e70672136a096c1f5025a077c1ee41f580e204b403c80d503be0cdc0ed87cf0cae07d422d916522b6458c26a83d906aa258a0efc071025a116c0ef82d507b6005c1af829285ab45cc26b917483bf04b422d807901aa064c98984fd0ab63a9419e41938aae15a40c9886e825b01e403880d5025a068e5a6915e825b03548c4916d09aa39ec3bb81a32316141413f8ac7271e4a5c55288e508be4a1449e8e2524fe1cbc0ef812c834703548c4916d09aa068c18f8d2905aa198c66442d58f9e195c373871f01aa46248b684d50eee461c1ec8901276a25a427e85010f8e150416a831d0aa234da18fc0d503b61f3c32b86e701aa462426a918707b21aba0d1c2c1066a244c49c84fd034501c603c8071000a00b417d407180e215220a7c645079d01c6016807901aa053c038831f07520f7603c80d50a0a20a445d92ed125e09a41748f74875301e419bcb4d22cd0c7e129807880e30dec1d780a700e2457a149d01909ae406a0a7c07901aa0dec7bd845b0c8a34a47c1827f17e63e0203cc0051efa01e40578079029e3cbc0198f8109d20024a168f76829f082403cc00500f23dec22d803b029e45bc95588d90622463c213842d0f4a075c80a40658c8a019203cc0791ef5019600f844d19d2075c1d680650d5616fc18387c280f306b403c4105895e217c0508453097a33ec39881dd1b1a049a050c30d0da6195c34083d31caa15540ee8731281d01e6016800500f2028438f8e831d024614955845b00760c4422a82a3066e16842e493270e5a124c2988508814308b437994151efa028414981050c8a0c7c8c5827f075210da18fc45b0d1a135c8d0429385460a549938293229e462c0cb91868527116c01d8829052502868cf8669231101e603c83af005a02841ff80a7068e3dd2050cf7b005a001403c80a1035b116c01d814f90923e12050c3af22c21bac44780a107fe0f72050d0f100724614955814f08b60cda03cc02d075e01e41ff80a7035a02bc2bf81dd063e114c1df818f1f060ebc002802d01421414722852b11764c84976817b07e6259c8a543bf88f21b4c31d8127129a15444a48855259a1e62050d15122de4054432803301410c7e9aa81390553178425e40a18da618ec3278e55061901e60d6800501420aa40d6800500f23dec28283d70d2245da050d16f22c2464c8c292ab08b600ec188833711b210b40a780a1202a0f0c447425984b2269c31242a9a31619a48d0407980f246220d6c02d075e06b41ff80e9014d06b600281ad22c2457c8b483d722cd06b60028f7b08b600ec0d69193052721248d041ad85264aac414850511764bb449783e11eb902868c783d7233501e68c883d7233d0016002889100f100160188005034e01e2002c07908ea0014018918322f200b48a68079230200c447080a0800b001429a8078834f179c0d340e98da603a2002c0790c8a348c7bd80790c8a024c0d6802d0552041434691a104fe00ec22d8645004613b400280f91236) (ReplayFast.packedGroup 6 0x1c217fc20f01250bee014917485f31354a15414d8fda2a8c0a6429ba61a42b20d5c37f08f63fc20b8c9cb264e162c0d5817109fa133414d42e79f86212c7e242cda61a3cf2162c019032a14549839321104a057215ec7cb01250ab600488bf0da616c42d783d3031e364c9f7813a85530e0c47440e9a82a1b9407442a7832a231c301427b8eba42ea13bc02922b509d699392f10685085e2b3821684e708142b8879884df07cc19642658a0e4012131c68d08310966097819a84ab15f4a034231807623d2114c56901ed085e2b58f6684234c348234047887a08a40748275075a0fec0239446840f4a5486e41b183624d520d9c47d027106c62c28138835f101c7b341a788b626920d0c03b006e3fd20cfc847035e3d9a0cdc08907d6210a0b6cdb315c5052e26a8398826700cc0824131885a171208dc0df125104562b3811481f328e40138101023604cc2c8401f88b60db41888387003d038601d80371fe103661ff800f09ed034628585331fd10336010859a816b317c90f40b180660ab2050c4d507b21eda034c027019900a612b8028809704c44d1402980520034012800480530094011837b252a00a40258d27054e18fc01883fc8097008c1bd9295014200a469684ed0062008c0d380690362012c07c844712360fec3058e1301c215140cd880b01a202c499993d68143095c014869507de012c12c82650c6613b444d80310da610043da88bd055100a6012802880fb008c2cd4029841200a203bc495099501962b28b1e80ab005401a84a880931b3c58f402980aa00a402485a31c22129c27c802300fa0ebc1fd855304b602d41378273012a06dc03b884c80ab0954014805500460dec94a849f163e0194042c4a51ea101f64b28fb680ab00a40248fc48053012401480550b46384425384f9075e008c1fd86130aa610944fb8077a66602d413783c9012a06ca02ac2550092015403b868d05963f3403282110e2501de7e980558092095402a807d0d1a019403b868d058225545a592bf0596159c3159321091e077438980d905cd01de011837b252a0a8c79e80771ea901f60328fa71e863f7400a84c280ab00a4024825500fa0154346802306f60b2c990808501421914118929505790156032868d00460dec0c3865728aa02fc0fc82cd099a0152042c02306f63f5c1eb92951ea901f602482550052008c0328fd9072e191403e8fdf1e8605e400a850280fb0b2c99080a11fbe01f47b84029809209541bd80850c9217bca0e89650052492c8f682ff249100a6708842700521094346866d0b8a0b2c000871320a500a62f791f524a2495c0ca827f084a416400a802904ae432a042c08512ca3ee206cc1b7037606f416387210295028645483d0810b008c322804b00ca0284346808504f63cda050c2631f810156346803d0dd61984151842725e20e9c774867909fa1d4413c828f0c06005479e404980aa3f0c02a804909f2008c0cf863f1f72085c06c40558092015449084f90046067c7db863f042e01840fa8fc91ea23ce4019850280ab01242d183d309f2008c490863f06f6028402a868d118a1a3407392951eb101562d183ef282a1b94490804b042e096408481dd1fbe3e9c7ad845b00a902860248e11084e13e4011819f1f82159c346802306f64a54192803b1e9d012602480a11f85042667d85eb281d02861bd8023252a0284024863f01b33f4c34682311ea50286024802301b23ee2024d41504aa012437981a1282a05b47db837b00464a54a0a863f009609dc36984fb04b207d43eb8947097a114c2ef85ed021214a442380a08343505412a80490de60684327863f00460dec94a82070d1a012c13b86d309f609643eb8947097a077422985df0bda395408481af06520c32103c0230c9e18fc02582770da609643eb8947097a077422985df0bda395408488c90c4214a20b6c023033e13c427a88ad0c22148c399816d0eb50686a0a825500921bcc31f802301b20be4346804b04ee1b4c27d8259087e1f5c4a38207097a14a42ef85ed02134ccc08487c325d501261bd863f28aa008c94a81a1009213ec0fa83e10a52211c2818fc88093008c02441a186f6008c94a81a10c7e515434682fb09f60b141f083d3035e0c7c194c0151e850c7e28182f521c90bee0d0868d05f3008c06c8fc085cf005479f41a183420dec01192950c7e515416283e107a60af407382311f9106861bd8023252a036415184fb087e0f84294884703410b563fc8f66857b3d4415e8f44859b0a642b48e92858b19141bd945505890a4e2c090c884b3008c12c427b806e09aa13bc44707de22da131c02f0cb215d424e92fd1c4509561bd823380464a54002421783fe012c322802319f6503c24285c707e21a7a0c2c0310309084e1ad8212822b00dc08a41eb805a07aa108c81f1ef90806453849883eb112c7bd41c3806208ca07dc46301f506fe10b836483631b8c16641ad8dd609ea039c15300e5068e0169150800f019c003419b9232164a06dc01901b505462828323074900167a38005000e3df2069c9652299001e01680071ee501ae032900a809719140694007800e3de402586d500d6079c7bd406b809601ac0a8812d09d1054602586491c22168c25383e701a61272035c06b00760df4108868d281a45a441391a080d719643b6404b800e3de402580d51ef6))) (q (ReplayFast.packedGroup 6 0x1e0c081a30142195c32d8069000e016c8dd8137212e0c5c2508d2b204206fc21a405b8cb6195c3278633026e016c8509079213e223c493909521464ee426685050c6618b44c5808d08ca220c4a187850f161ca4583823480b7195c327865b00b6155c0368421084e128405891d52052141400b886681630234058902c811b14145808ba480db155c229931b1f29016e32b864f0cb6108c9aa842708a611e435e81b700b601b418a8e9e80db47548148505002e21c202dc4230036110c02d825a800f01a403681a30142195c327865b0c5a04dc00391d521420f6401c8043002e0064121902c800f3d2428286f507c62c6434480191976001a036c0690346028432b865b237604dc84b83e3067238f40e040698cb63e2405081a300d201b4046820d044e195c327865b0c6605a4088888f2215089e319888f0d0908365a686570c9e196c10683d905264774282892f11c60a1c94e8329044e0bd2149c68d0c5102360d180a100d201b432b864f0cb618cc8e591c70a0a223c7b3808d239a4c64472928d174901a6034818b8cb63e32034c1a30cae196c03480a103160a262828f9483170a4c32b864f0cb618b4144801d05b216dc106915305d600640c542d98c5a007432d863513ea0fb48ac899900320d7485142898cae196c14482d906560bd68168111205d0b6632d863505b211bc7fd42d9802e10b44b5893e8513195c327865b0b6e083481482eb002e062e9df835d213d01a632b865b034602843278f890c6618b47c6856900d208341ec86290d1a477428284bb11ca238c946929d1a56316c0c59158841b08348ea406980d20f647c8418b8806185a034c03d0ad2039402e818b0f7a133416387dd1aaa0e84472812104964a3438a86b30e5a26d41448069213d0a269dc8f9480db195c327865b234646ac8d791a707b204448d8806d00b9083608891d68347196c8db80a10346083432d8659238246dc32791cf07b204dc84e804300661284813413783fe4efc1448136841b196c8db91c5041a196c8db80a10347005c00c90271c7a068a106c65b0cb2470432791cf07b20bd484e8afb03ae0cac81340a181420834108c65b1f1d0836050820d04220a4e32d8f888423196c32b82111f2a196c327831b1f21090e00e8f728423196c3168211002e0064815801d22a9084632b865b23b2141432791d307b22e9445a88bb253a4bb41c78427042247240888227125e476c815839d220d084632b865b23b2090c210420d8142060632d86591f15028632c80a11f52028432b8fad05ee18cc0c0923522e614140069237041a239414a93190d1a448c910888f18be479a106c18101420bdc8b9800d246e193c9178657246a3eb49468197041a35fa0c0c0a10cae18d43278fad05ee18cc149923122e21414006923305b21a3490f8c5f094247941008211111e060489042d98c9e0bdc8b8800d2466195c918863305961fe444291211352223c8f2429381420bdc7bb80a10526195c7d94293832a00340508fad0e1224247da820d81423eb40b7c5050cb218cc47d888f1ec61fe498c868d11da3eac38984a1002a3cd2050c64f05ee196432b80a102de491c937926b23220f64006819524e211cc92d868d055e0a54482834082df02840b786591f7905be17b86590cae193c32d816f05260afc002919d233e14145d280d51176462497681ff125e083215fc00d1fb90a4e17b9197001a49d20b7c2f70c6605bc93991970222006492f850518be1284902906d111e44f40c0c56b06d105be17b862d052604440b78195014e317c8c4416f974a22d4482929d257e0f6417b8181014e00640ad86170ce206f40b7429385ee467400c847303064992050c2ff062213540508019032a0a4c1ec8b47082e22ac0de873e8527065400c86590cae0b6408a82930e122cb4920429389aa196432b86330c5a0afc92091f3111e19f41cc82f905250afe46a86590c660afc4478f9a857f19647db84d50cb2193c55c839905f23d3a08ac00d1f81028617b86591ef20bdc00284d50cb2195c31a83d9276a14144cc83a32036028408a84912342287c87b40a189aa0bdc05082be86230bdc17f86590cae0c441968f7d08e63f0a196c6591f710c4617b806f062245ec924924b032a1a34505897086230bdc41e806f06224c9c1ec89cb1c360dd2188d00305450bfe3278fcd0cb2193c17f8fba822b1a3408a42ff8c9e195c7eb864f05fe0bdc7bf42ff8a0a006426a83590e6e3f1215fc51322f10a26971847d281207fc57d87a10d3109ae018831323890926011824904d600dc81140ab806a02aa122d0a1006640b20b6d0210066425a076d0230066426203bc07720f200cc7fd4077806a1e02029c0ed064a00a402982f706ee195c375888f03f2003463982a306da4bc409e803520be3b84831405380520bfc1bf807100a61bac2c0888f09361c0403b40538b021bac447800d0cae0a5494680531336102c1448245057e1d4423384fd062205b2029c5810dd6223c380805300ef0db4178807680a70bc402943118a1e1d1a178c6eb0b02223416b8ae70cae061c17884690db50bfe7db80290dd6195c17b8311111e07e425482ff0e8201c40d68381277e3fb217fc6570dd6223c0fc803505fe416a188c01906ee0c4490e432999d23c5416b8094864b1d040d68ce8863f4afc15343118702) (q (ReplayFast.packedGroup 6 0x87c7ec40638076018a094c68d05ee04a401d8037028e3d6c0a7cafb09a64efa0a3c00519ca4072094c3830d1a0bdc094800515f64efc0eb82c701f6086a094c019061d045e08b868d1f81046e3468068822f0df417b83130d1a00a408b807300f23ed4a06868d047e0afa08bc2f70177020c00240b5832a3f62059c7531f4d021e0ff8afb277e2d0c013830505c208941b7828d023501e6006801900d300a47da40638d1a2bec7ad4057832e2e72001c0030052001a023c1951f75001e0348007000618d411940078006196c00382091f19001e32d86570006011c0038181029e017c02b828906b9015e001865b0cae18d402b87792141017e00a8f3080af196c7a48007030201a402380570a0a18cc03c837880af001c0c08505000601a402383ff0c6605e403183d300f207fc9df8afb097608dc16388e704d220d498882290242015c45b801300bd015e2138057010e1052031c007030201a402385050c6601e425d8b0d11c9011e00380030cb2196c31680472386018c8df862b099a1a3412440638cb619640018007008e01a48a680bb204610f497180ed002a00244768062808f000c059843d0cb218b40118e11008d02ce0018023000e000c32b865b0c6a18b40c580b501663e5a05ad1dd0cd24a5485040b38d1a2272058c479011b16149aa4069804a000a003c2110052000e0348fad00d2195c7d98069000e1964001808d01430bdc8b5800d243502360018069000e0bdc050808d016245da050c00300d2001c040c00d1f69000e0408069000e028432c80b30006023405a822d022e14140a381291ecd051e25080b300d204dc0a381170102001c32c80a1000602347ff80d1002a12bc58f4147822e141405a822d0102001c32c80a100d202cc001808d02534c64472928d0251045e32c80a1000e01a404080b3000602349088451026e42d401c879f0942126a05ac6590142001c03480810166000c046811723be02d490841178eee045c04591e1068a3d9a08bc13718be429488683e309421162046c06905ee02348b640038d1a000c9908151032a051c712811682a31a3417b916b0ff23d720a3c68d0fa2180a08bd10d0ff2477a059c08100d2001c17b86590c66223c08b80b30d1a000c1518323264e456c8ef812982de35fa08bc4a10c66223c0348659000e020417b8137000a02d4852903108b2012205ac27f18be16a46ab81d7093502ce17b916d23c209fc2ae85a8810301a400382f70cb2195c3278633244e48c490a9171001a48cc0409121111e47940a880b48103489c28287f90d1a487c25081370402051c85d40698c9e01a47e68129000e18d432b865900d202cc05081670102003437f817d0e26045a0bed24b0d1a48ea08bc91f116606541ec81170aee19cc92e84cd1bca213c0d141678cae1964050800700d218d40598129010211cc58f81370d9e430a040c00d0102492c82887130006128491d4081832a18cc31683d9010211cc1ec81950f521c4c26688bf1166247c70d8673034649746f2884e825301a417b8f7c81670bdc00c886513320012034c2f70cae01a405980191f0502ce059806905ee195c3278129000a466409b81ff23160cac78a901a8253001c00680b300d2195c32786350252059c1ec8713163e22fc4598d9325020a3c2028fc882cf49dc93086690d1a0dcc83782068253001c05980690cae193c2398fd6816701a400382f70cb2195c32781692302493c0599241026e2c7c86484a10d9e415a059c2f7230200340c1925680d3001c17b865902ce05a4034800d01aa00148bc81ff169a08dc8ae8269007a209a034c659000e0bdc0b380a101663de432c82f702d2193c0be827f01e233dc03485a9247901a6346806920b2065401b812882fb196417b81690c9e18cc0d2817d24a247bc346888f05460dc4895417d85ee05a40be818323e905f60ca8633111e31a413c860302fa1a3442f83710e75069632c864f0c6648f48f58195111e31a47b382791d9e05340de803915f643020b4c0191ef102ce050800702ce04dc17b80050cb2193c0b48fbb016609e46348f9a8167006438988b30cae193c319862d16663b3c12581bd037206dc35e842126aa109c1c984cd15aa1c6c4da899f034a02ca0b4c01904fe16a47dd4167800e0284282816707b22e945ac88b5099a4afc4828169034728640ca824b0ce61d5c56a416982ce2e9445d92ed116a4a7445f83d90a0a001c17b86590c9e196c002813715f607fc0b481d70646029c088854e82d30bdc11b8269064624bc0534167800e0bdc327863302ce003406a8005230e4efc5a68079058e245c8b141678c9e05a417b8167000a466c09b868d230d059e319864f000e05a400c8167111e068c09b8c5f215a12841db9038834700640d1868d1f89068e9048c5f104e05e493141678c9e05a428281a32282077c931817902cd077e09b83e321bd06ae16b82df0791068e0b4868d0c9e068c7b3813709423c7c21841a382d21a34319864f0142141498c932f028e23b422986891f8a04dc2108445035505a6282800705ee1964327863308ca05a4006869b03be03c444781a283bf077c16a926283bf04443149140834747e4088920882d30aa4073405b80b60db2058c2f7000a18cc9df8079169a0b1c48b915a811b0bdc036c137000901a617b917d001a494202dc50503bd) (ReplayFast.packedGroup 6 0x2f400280491eaa3cac7a28711163d02f600986bf09d1012617b811303ce02cc25080bd000a040c79680491ed5040e05982f70962000c0898071000a0dfc1cc80390f3e263c7d784d50a3d02f617b8005087e3d3c7dd849702b102ce17b84b10006044c0f38071000a0dfc02f80bd016650c407480af09d2040c7d48fbd020a13541cc8f64820702bc17b80e909d20d1c0818f351f6604140e58f6282070d1c2bf81fd03ba02bc17b80e909d2040c057811d1eda3f6c0e58f3e823b136c7b7852b0e064c841e9897f02f504161a3857f03fa040e99982e5036221cc04a8241056a0efa059c0bd05ee079c1bf930d0da618ec96d80b301b600a42748f991e6a317c01981051f65036e0148fa881670bdc369863b25b602f408981e7000a0dfc00c80b31e6e3e6c0198b2d104e3ef4a068fbe81670bdc089800500321b4c31d92db017a12c4001807100be036c2bf81dd0166317c7a08033061a00240218e5507622c62059cf331f4a072c2958f61264202ca06dc2f70226001400c86d30c764b6c1bf930d017a017c06080db165a135426d8f6101624ccc2bc80630f8606f4351842710aa1fc43b388b315ba049a06dc63b02663cfa05ec2f70226079c038800506fe017c7a786d30c7600a496d84e91e9a02f47a58c5f165a152a05ec6d30c764b6c79581e71e9e12c4001837f28620d1c7ab8f590afe1c0c0e581fd07a6051c7a24099888a02643f540bb815e3d02059c17b017606c2038c2f70226079c02f800500523d6c03c8fc1027e02cc0388fd30276040c1da8fa7026a3dc2038c0b306fe0bdc08987411336026408e805f03ce3f0400280791eb604a47d380711fbe0f8c05e8f7081670bdc02f8113000a079c1bf8fc1005201e409f864f1eb63ed47a1803301b63f4c0948fa701660d1c7ee8fdf0afe136c38181fd1ee20f4c0a3d333053e4dea06dc37f261a193c04f86f11fba036c1288fa68253079c02f8fc105ee044c02f8005028e0e0c00c8129027d051e02f8068827f3ed45948fd88277193c04f82f10de2279c33589a103d904d64288fde8253317c5968fdf05763f72092c0bf1ecd013e198804e822707fc0958113025e0492089c1ff060a4efc095811300be0bb409a8125822e00fc0cd4113825607fc089811780be045c3468f151e85045e78a8f3882272bec0de93bf05be0b940ff8083045a00b402f803f035e00d45f581ad009e044c0538f8d03ea1e7c7e24113805a017c3468f971f0a3f047ec8069085a1e0a087c10f037607c4123405f805a017c08980d585ee0352089c05f0f92044c2c78f731e623d7c08b811b84123e2208bc035002a0dfc5a68f8703ce3e2c21d83211f22368c7c94113819a017e17b805e820f074457d405f8226017a06bc24b0435017e5a6802d1ee63e1c02f820315f607fc9df8f8d037a08dc163826903ae3cc400a81071f261b8402e84cd01ae000c7c781d30ad208747c440d784062bec0de93bf058e075c7988015020e13bc7c9405f805a3e3406b8f911e92017c36a81171f1224346a2800680bf00b47c680d71f223d247c9805f06723e2408b823f04d5045e01d825d1f15017e7c68f490076018402f832081af00b432781131f1a3dcc0ed80d70e9e2d347ca89111f1e3e1c0398f8b0a0a045c7a4835d176a00540308f30822f2d347c393bf029e05fc7c44113801a00147bd81ff009a4d447ba40d78da618ec02e935301ae07340eb886082131bc416240bb831e0efa048c63b012650242be81b280f70134050806f801a0bdc04883ff000a07fc11b8f5d017601bc2b4807a8177003417b800503fe08dc7ae81250052003417b8005277e2bec0eb82c710ae0e8a048c4b10121028617b800d1ef2015e17b800d0175013602680570d1a00a417b800d000a020c57d81ff0142075c11b90111eba04248bd838127f24a52084c42d002e15a44cb80c70bed015e02b804d012300a417b800d000a07fc11b8f5d007a2bec0eb8091021218ec0e68cfb16ae0f4c229901522de005c762410985ee463c8b8901704020d5c41384cd1b164662048c66305ee003400281ff046e3d7401e817509d2209c206830d03d245d202bc04d0122015c00682f7000a0ffc0ff93bf046e0b1c7ae8569122e00a48ba81db22e1015e048804d001a0bdc00283ff03fe4efc11b82c71eba015c2b4807b05f502460268383001a0bdc00283ff15f607fc9df81d503ae08dc16382e31eba00f42b4891700f6406c1d1832b085a4664264827080f707fc11b8afb0962000c37387cf0d86076c364869708a6121414093130b2613f430985b300ba0c72026c11b009a045a031c4811c921e92027c1090fb6503a026c68d05ee0134002814715f607fc9df8017065600dc21681d5233609c4a0783d306620a7a026c68d00c62bec0eb8f4300c62bec0de80670252093c12680190d1a0cac01b842d051e0bcc1388853169e204c1e983d502b609f4027804d031e064409f8091129a044c790834e80c704a4128801900c60cac01b842d06ae17cc14782f304e22344429881307a60f5403d81bd02aa0f1409d407b806e1a344fe804f031e04fc4a68f2121be116c1ae807b0829018e094825100321a3403181d71fee41d41ed835d101e41aa031c12904a20064346806304ba05447fb907120ea0f6c32784cf20d5054600c85f311663c540ee813b031e)))) (q (q (ReplayFast.packedGroup 6 0x882112c00914790876004834a8437002421440f5801203d2108c00904cd083e00488d8841b00243fc420b801250ea07ec00901f9039e00480e6840f00244ac42038012187a100c00926c507d6004883083db002435c41e980121e320f1c00909510786004865e83bf002430441db801223c20eac0091555074e00485c0839b00246fc41cb801217e20e2c009101906ee004823a8367002414c41b180120b020d7c009055506b6004841a835700243c741a980121e420d2c00910b1068e0048856832f18bc2a141958de210420c8c0090d35062e00484a281af0b4401c80d7096d060e004841c82ff094400c817882fb09440bcc009072105c6128811c82df0024165416b806601e20b3c03500f1056e16e87410479056600487f482a30024177414f801216d20a6c0091a99052e0048d9c8293002400c81e080b7002402d4147801218a200fc0090076007a056c0090159051600486188287002414a413f80121b3209dc12d1d2104d603b807882670024157412980120a8a093c0090ef5048e004814280ab002402a411386de50e411540c590da031401680291e91042600482f7000a0abc18f8f54818b03140168f48818b002401882f7000a031485a85bd2189031617b83190012031485d82f70dfe0012062c6f1111e0bdc00280c502120a0c00482ab12a6044c86f80c50de222344f382c70aae1e3c3d781a8818b00c40948279026a04fc86280c5024e02bc09140c5801200c414a9285025209e409d813f218a04cc06282a2826b04cc03c40c582e2031409a413f80120bdc301800482770bdc13d80048267002417b80050032180c85d412780120bdc002832f00f2180c0934129825204cc09a800905ee001414a9285146e0bdc0028031218a42ec00c809a826b002417b8005055e4afc378832f054e42ec7f886b5219d04ce004803105ee001437882af257e02bc19782a701364312094c00905ee001401886f100020abc95f82a7218a2f2c84181230942141a093c5072105048e17b820b007a0bdc00290cf021242da08fc2f70009047600483668137002404d4113805a044a08bc00908c9044e0648f48820b002409140c985ee0034002407980120db2034d1b30106425a02fc05f044a2d0a032c1ff04b1017e5ee897b1685013622983bd10c5010e16b81e2808306ac0dc81bb03aa0252004c04100860bdc0898005001201347a88f9d00be00e4032405f801201040268f9d00860bdc089800500be3d440d7806900660192034c0090082013417b8113022e3ce40f9829080cb03a441383210f3e3f247e38fc5281a0ab462c404d8086017c346804d1f4d002602182f702260014020805f001206bc447937b07361bc40eb806501921a3403c806881930f440ee937b037a010c17b8113000a01047a880e91e720214019885f0ade02d693f806184960fa2004c04305ee044c002804100be01840018065016a3d447e5803901d21e7c1cc800901923f140e993731f56316426a852b1f8e0ab47e440e9805208e2064c2f70226010405a80e91ea102d603080650006010c17b8113000a017c346803d0ad201e400483490f3e22fc46888b31fb202d437280699fba08fc03440b58c76010c17b8113000a1a3403c805f1eb6074c0648fb51f82386c22d816a80cb010402f913280c3010c17b8113000a010402f84b1070200c4378930d016a3d44173806500721e7c03081f4816b1a3401e8079016a0532032c2f7000a3d447db82e704720192074c05f00823f2c02186f10dca3f0c7e3814b017b00a47d540bb80520dda059c20b0093000c0fc4043805a010402f82fd1f190106250802d008601047c7802d008601041bf8f31041207047c481e7026e3e2c7a48033001210c4a1681c51f29010e016804104aa0f1c798812b1e9200cc0188f8b0c36017c10482c903823e2402183d307b23e444a6857f0aaa0b0c0244099823e06e2024c1fd0c760f240ea826f0371010617b81130082018c05e404180920bdc089800500822c7c04c8f53094202c63678f3a81330bdc12a8113000a010458f932709420f1c04c8b2900e22b343ba843d09c2334a04cc2f700821284089800503ce040c58f404180920bdc08981e7000a0dfc02f80411f723eec12a81e5261a3efc09c86f10dc60efc7cd8fbd031e0522020c2f702260104031c99b0e820262020c0490082018c1808fcc80c7012417b811300be04ec7a98f3b01d200cc7d6804307a625341a382850afd0106020804905ee044c02f8f9f1e963e84799825503ca18ec32786d3006604e42bf81450619010602482f70226001402f80631ea63d5431d82550126193c09c8f59013e0efc0208f5680c702c402482f7022600141bf805f007200cc79d8f3d1e5a083c166809326661b8c05d80631e7e09fc6ee40b180920bdc089800506fe0c8441387cb0162193c2c4809f057a3f6a058cfcd01263f5a024c2f70226079c002837f0166012425080bd01623eec7aa8fa11e7a317c0198fd7064250347ea40b185ee044c25080bd03ce001458f80b102073cdc3678f4e81630bdc0898005094202f458f8b2904ea01c61478f4d00663cd2024c0b305ee12c4001811303ce01c4002837f00be12843a980bd009202c4999857926f60b941e880bf13be1f0c0de81dd0efe2e5c7eb8fbb1eaa3cf4282886680930bdc08980b30942) (q (ReplayFast.packedGroup 6 0x102048c0190083007c7a480911f222bec0038f8d03a610b40204091812602447b94093803e041c7a440918c9e027c00f8f4915f606f40a9811d10da2442022c1d703a2402a020c1d71e61007e003801f1f1900d60258f30801709542218394800f001c005802d1f1d002e016800b00820e1401a80c321f500d601684dd019a002c25081bf008a407c01a803101364692022c00b01860102005c00b01221f8411681291396024c0de804503721b8c1c2880506122b443d34093812200b408e817104963e4c05c86430afa0f1c37184e30e32151c2634091819a01f6095800480830284049802d0016033426e80af037e024412a83c700fa033c0e4804080fb00c403e91a48123011401687e1001605bc98380cd01223b540c780978fc209541df8138812300c41ff80050122029a022c37f008a4c340de8097008a11040dc80dd03c1011601684dd019a02bc0df87e11f2e3e4c00581bd012e109c1018145088206e40508133120a00c407182a50de2037438286a5008a1b2c12881550df619bc8d540978132108a022c1bd01c60a9437486f1036225540dc82c703d206dc09489cb015e1f8457d8255078e07cc309861b0a5a025c06e92a30d564d545e484270aae12fc26088050c2e072c0d5835b15a20c1c37b876f0df2285c56b8cb30ba2123402240e3837206dc3f984df0d621a92050c62f01c626840504099884202640db40e38afa07ec9aa40a193e200b426e80cd015e06fc139813480ef254c0d4400b805a13747c44007805a001c5a68f97023606c44aa807705ca0b1c066800b024e133426a8f931ebe15ac0d587af0dca09b44c34007819a002c08d8019000e0dfc0504077819a002c08d8019000e0dfc03b80a183ce46941208f93032246bc060807d824646aa03bc11b111a1b947c984d5019a049c005400780ee001c213842125a64b3a03bc00700ee01f47c44077800e028418a8076814305040034077814234ac7c940078016001c10480c9096204dc7a481e706fe01dc019804b02da03b4596812303223e4c81480c1048901de00580070412032403c400b896201b2003c007096204dc7a481e7001643fc01c814a80172cb47c9801906fe048c0c8800b22120304882400b896204dc7a480190072157c169830f0ec2092c26680e300ee3e5c06b800b0969038e25881371e92006c4cf80d71f2e1444071815a800f08240f390fd000e46ca07cc04b01f1078631d84808393184c10940bb85ee02ea0e2c37f08f5070e17b8f5c8333019c002419385ee3dea0c4c02d043106061ff8192823f00e4110407382a6008608f941300423dca034c6591f1a00c48db802f025a01a48d18073112a452a034c0310302070403441819f1a46dc2b485a505d243f2034cf8d006246dc01783af046601a20a7cfdb1a5a3eca09fc20117e204fa09dc5ad025103d613f81c481e700f407940df83ba053a069c04b2041032602581be815b15a40f74007800e3e340568f4915f6075c0df8238815b452c5da80f4800f452c2588007026e3d240318039037e0c841f18f930f7246ea039c0730cba0ffc5da815300620ebc03482330326169203bc3830382015c02e8f9303c2015c03b824903123e3202ec1e100ee092417c8f8c80af034c02b863b0192037c056813b005a01741bf8b371b7e4ad422981811f260f7c0cc91bb02da14140e0828a8333090400b8f308303015c064813b005a01741bf8da2827700b406f80c900ae034c17491a30096407c00b813b06fe346421380a11b4646b209dc2e901a603248d1804b203e005c0e48f8c815b032405682e9005a3e1a06fc0c9005a060417480570c7600b40648b572351028626a820280af028402b802d05d202841d780ad1f0d028601680df01423e2a06fd39f019200b406982e9027606648d191ab03863e3406f804b203d037e00c80de83870ba406991a302762cdc5818d18833300b406481818b1e017209dc2e9000a45241ef805c8193287c06440df885a074a02ec04b273e02b406981bf00ba10248138f8d143e3d24748845b043608440c9902c80bb3e3406981bf01be01742618f9280bb04ec02e84cd0f7a02b406984ef236e04fc0d98807237504ee02e84cd03e1037e7c6803701a606fc065c1e1229502b6069825306fa00b402580ad061619749d88f930b1e3e341358f8909aa0962056c25303ce012c129802d01a60df40c093fd1f263e34039825b015a0bdc0e140ad83821354065802b0159032e26a81c10276066406f80ca84b700b406982f7229509667c481991e61094e0168f8a83e310b40e540d380520ba40168f8703e200a412980d3005a25dc7c680731f15034e01481f1004a00b406941f180521914016897703e23e32127c1b51e9107c60da82571e91072601b81e081d71bb411b8f4881bf00bc811404b8096075c6a780eb0b323c5425581f1004e0acc494404b8096037c0e482db0e820dba0e4c0df00963a3c0e4836e80970b84025424d8d8e0f043624095836e06e416d8094849300f474a400980120a9a029c00900a5091e004837280df0024037424380121bfa120c009079908fe0048350847b002441141a78012069a078c00901e106d600481b4847700241504239801213fa11bc009056107be00481ee846700241d940f3801203ca114c0090755089e0048602833b00240ce42218012) (ReplayFast.packedGroup 6 0x1c1c0238031001a3e9c09488cf09a23d2a03ec381252a004c00584b1000e0bdc1ff806f0e0e00f40f1803080e71bc40058031046e031400384b105ee0ffc0378707007a0e0494a801303c501be018800b00de1bc411b8119018901be025804d00de011c005823f1e6501be023800700523e64018800b0de2046411b8f4c80c709e45bb40478062002c1ff82f70962011c03786e9046e018c039870680c7011c0038029009a06c444084d900c501ce003802907023d346c58521252a028c43c406f809a0944037804700e3001c0148fb280df03d400340599eb226647a0404782fe0132018c0070052013402c8019006201bc003804d02664afc038825102be06f40ae818f0252272c10f804680e300c47de804d00b2006409992bf02864a14371804d000e00c41c0847b12ba3eea037c07100de001c01480311f7601cc125809d04f20134113800680e700c409992bf1f520134003803114323eea038c86d00df00c47cd406b82be147493f4069846e002a032c6f11269018e00380810099013e06290a4809b002c003806500c601bc17b8005277e07fc182804d009e114c02fcbdd07ee0222027c129119e001c03182f7000a0194005806f009e2bec0ff8381005245dc2b1899900be070a031c04f000e0bdc0268276809f002c17b8065000a07fc9df804f0706018c274812913963dfc1998f2e80cb0bdc0c6404d85ee00140ff8f15000e0bdc018804d001640440ce802922d5013600584b105ee0ffc378888f0e0e00f400281ff15f62d3402b806309d201943168693009a1b12032c06305ee015c1c084e90de237bc7bb82f70de204147bf406385ee3394002403f83fe022401393cd0499002e17b803f00fa001c014803f000e035400581e5012e15fc0c780de80170194035803f0256018c22c8007001605bc38991e500e601a2035c301007d01960358065007e01c437a8d2d0172162c0b0800701aa3ed47a68f63023e14840a74071800e00a40358065007e0bdc04684e900e204a2046c00701aa05bc4428fb51f62012c26c8f6280d70e044cc800700520194005806b00aa3cd2035c03f00ca001c01480a91ec5019601f800b003201940358073011a05fc7b6408d800e05bc9838055047a3cfa039c143251a2f241b0858b08a6109c1dd820309fa345a035c03f0172162c37180650016001c00c8b2902560714034c1290032052c13285070d9e420a032c03f00ca02e42c5857d045a001c06a800b02c2006c27e8143251a0eec22984210872110c1a683f9090e2072032c0af007d017600c805a807f00fc02e800b101e054202ec03f0dc60e04986803f1a5a002c7e283d91f5500fe0c98043007e05fc7e3403f807e3e7202dc243000d00fe00382f702ea00fc29e40578052001a022c16f260e002201fc03f008702f4003403f800e0bdc25880190086050c0b79285007e3ce402587071e2a077493f8279013a097c3be85c3018900fe00c800b0de2011412f803f0bea223c0cf809a808b04a437882f7096224d433f8706801700c47db804500ae1bc44478007006200a409580c502de002c24d805a8017236c16f82d70de2223c3a0800b03920dba02dc5c31ec9011617b8031008a001202bc47700623e6c003802900ae016c1b0858b084e04a44e580590fe213342628e13064d016e00380d50052128402b803109363f04018816f110a3d942ff84d91e9e0adc7de405980623ea202bc007094200a417b803122d6404417b8005006204a4054867f21d9011617b812b22f100d665e8a390202149c209402d9fbe03047ec40258af20e340468204804709e40a6401d80fe066a00ac2170355001e0168006802308c47b380392151001e04980150022001c7c6801d1e9200ec22d80231f2a016c1cf8f8912de3e5a011c09300220bdc0038f8d003a3d2422d803b002a016419c84e7042206047cb401d803a007e09781ff1e2a066a00ec01d02e6024c00a8011000e3e3405980130672192402c8f950a0a04fa00ec015000e3e3403c803d049238f405940158126007c00a8f93003a001c7c6800521ce2bec011914b06f6076411c4023800e3e342b480c70089007600f8f930046191c00e803521fa3fec00b8024806b001c7c685690022074457d81a71e91009602e90fc8047004432680071f1a074457d824e803f008c00a801f004a00fc03280048047001c7c6801f006e005417b80c90195007e00a8f93003e034c012805700d5007e0038f8d008a23ac62e8f96802b007c00a8035003e006400981530022001c7c680b30ad2069c7a481571f11007e0a980071f1a007c11c80b2803f015c0038f8d1f2e3e4c008801f09e63d2200fc0071f1a159c0ef82571f1100467c5802f1f16007c003807300220a740118069044a3e32011c0071f1a01cc008829d01263e2c01180f280431b94087835306c60d6c99f82610456044c16382b90f5e1c6426681cc803f00847c540118022015c7cb4011800e3e347c5809301063d2400f800306fa004400984ac8127007c7c7407380e63e2a048c24b016d007e00f80311f15013e327874f03ca013ca07404187764a840d6401f803e001c7c680411e923e240758f97032e06d2020c01f008200947c44041a77e0b1c00f80071f123dcc6968f9302de22144618f870de2223c5a68194803f007c7a48afb070602447b981cf0382))) (q (ReplayFast.packedGroup 6 0x194400f834703f1007e003801d05ee001400c86eb017e002400b816f0abe051c1a38f50801304cc95f82f7000a00240948109042a3daa00ec00b026e08b40038129003a020c010801f028e091c05f8f2c803f0e0c17b84e91e721c44092401d8ae608b417b801d00fe3dec0a38f5c803b08b400380210dd604a49788019008a00745a682f71f96051c44780b2803b0bdc025870f028e4c0426a8c731f8d004600380110072003400c801d003e04a401685ad0066005c04180419e5604c47ad40338016006400381290b5a4c9c1ff800305ee016c0a3821d02fe0d6407881f9099a05e41258033277e07fc1638063034900ce07081a10a7e3d5a016c01d003e002c01c8019000e00b401b8f3a805b0bdc189804c803f007401c801902de016c1ff82f700961224387401d803a004401c801f005a3d440c58f38805b002c01c81290032000c0f38017005a02c47a9402d8032001c02d837f02de04a4006814b06462cb4093898d02f207d425984fd04f208bc0198041005a1b7c3dd820680833d5c3678f3e80673d040198f58803f004401c812902de007400c801f03ce005c02d8a13009600640bf800b002e0dfc02085ff1ea63d547ab81910a4901060038ab91eda0c8c0608f6e803f3d442ff8040803b002c0088039000e003457d93bf026e07fc0de82c702664afc76a8fcb1f86007400f8999034a03bc10b8177137d00e600582f7000a04dc7bd800b05ee3df417b8005028e007c0e1401185ee3dd40058f9f0016004401c813700060bdc123814703f2012c79940398016004409b8f9c80233d2c03480330072019c0038051002e0064121801106fe0644120833f00963d82008c01100964cd2034c00700a2056400b4067801600648558067031640da033c00b00f200e4025911080a3006404181e71e9604ec7ce404d83c6005a022c045000d011e36f80ff0ea900960d892ed0c5619b44248ee90b4e1744245852f1146234c2198078802f001c014800b1f72009400b82f7008e012c05940479f52009403382251f6d00961bf8017133204a47d482f702d2005c0128f4f042a011c00382f7000a05bc7d4837f02d2005c0128f4f0252085406a8b2d0296001c17b80050e26012c887912b06460132012c2f71f5205a41168051000e3d940ed8f4e802f3ea479b8025002e3e6c028c05100cb001c9bd83d1037a07740b7811d264202d2028c2f7000a1fec8ae4017802e059c7b2402580ca019c00c8129020601ac034806700a23cdc0b7888502524bc40d78835003205e412582511f6e31647de81270dbe133401380ab1eca190c47980250e321cf40b2406b80d206bc988856704163cda034c067022a001a033c2f71ef10146116800705ee019c03d8051000a40448c1842d083e00dc27e82630312009c46684b521d90146003806700f600640d78129262216b40358051219601a47f5406ba4ae415c034c567041501460058007035e4c44033807b00a2068c163806920b2082c07c81f680d304a4978806700a208b477482d109fa062402440678016014400382f7209e02ec9209179001a490c09481a30d9e0b1c16890c101f23d9a028c2f702d201440958f4e80a3001c0b781290d9e0c8c82b404f800e0086005802102563e7c005804f0016014417b8f7d169a0bdc0a5803d0e0e002c037405180163f0a010c12b00ce008403482f71f6e37446e68f7b01d204a4121805080d304ac033806900d601cc17b8f75001a3e9a039c00b0a0a159c1cf84530976000c9df81ff0d92239c16387c500ed01ae05687fb0093002c17b804880d3036c010c12b00ce01ac03e80731f3601a47e0856702524bc40258f65192a26647de8631004101ce17b8505028e045c039407f8ff63dd203ec2f71f6e3dec282800d022e3f2c106807380961c3a035c00b0256019c17b806b1f6e3dec7ce8505001a045c7e5820d0e1e01be17280f880d701ac79b8069006e10b43368fc080d70bdc2828147022e1c3c3fd82f71eea00340888247207d01a617b8b4d001a3dd2033c2f70256019c7d28fc9005201a47d986350c6e051c44781f880d300a47d9824700b101960058fb880bf263409440518a0a4c9c9788d7f07764e3c25d8537091a172c2cf8d32809f00a47d6404d80960134060935e809b012c00d9255225a035c7ab40478096443a020c04b1ecd00fe02580fa8063012c274400b809e030c0038029001612c400382f707fe013c0868707007a017c06280510de2011c018804d001a0e0491b89990ada00fc229886309fa010202fc04f00161bc411b803080a3013c3788007009a006402880651796092c13c816f260e4c840354051801612c417b83ff0e0e00c4026800b0292001a027c04f001600c411d8057008e3ec425882f7001600c4023804f08b6014402b805f07fe05bc2ff870701fa012c79f405f808e013402ec0191f6101460038029008e01748f386e300a101760058031009e08dc0058031009e116c02386e3041e03f481d83c3240901460188069009f01440238031009a0e047ab8d2d0dc601740278019020a0a6a02ec051000e01740788f5880bb01440238f571a5a013402f805d1e99017e02880471eae0e040608f54803b07fc00e803e80a3001c026800d07022bec0ff93bf060a4a5402f807f08e20144421404780fa013403984b1000e0bdc00583ff00de) (q (ReplayFast.packedGroup 5 0x6ec1638025009200bc0074025800a002401682510042001c001805702f20234008400f804a00240018057009242dc0258003001e001a012c007000a0034001805702520bdc1ff804900660094334803f110d009671590bf1c4e012c06c802480670ffc0248009000a001c01681bb058e008c13c800d003a00be0058034805b008c13c800700420014006800300ae448c91b802d1eae32f427e805f2442159c989845303fe2f72016c0210006015c0168007000a003491b800909e64884046816b209100b602b805d0009008e00481f5000d008600e80230182015c32886df0c7a0a940248763004200bc999802c805f1d8c32880170dbe1d443a684fd0a2e1f641fa802f06c6088c04a402f8ec61e1c5ad8554805b0a3414b8302801f02ec007821c80470014001805705ee3ebc7b1803100b500864af801c8013015c0044005800e00a417b801d000643ac17b8087000900760038029003a002600180091f31007600380f1000601c2004c0090106079c02b8003003a007e7d5803b1e990076004802f06fa058c03c401980063eb2004c0070052006400e86e50012005c5a680030042223c0248023003e42fc10690bc803f008c010801d0dca223c0248019002e2d34001801f244a0834911401f8032007c00b40238032008400e86e5111e012400382f70012001400b8053003e0bdc11c8325065d008600382f7003a0dfc372847b001200140018c6904f2089c7d7401980160074372800705ee00240028003003248741bf847b244e1f4411340198016002400190b907fe2d3400b80190116069a00ec00b0012005c5a6800300ae00741ff8129014a233c010922d13da42e4268803b034e01242ab836b024250cc03a40218006005c02b801d003e00247a6401f80160ffc5a68003034e19a410d808b017e48e200ec01d0006010a00ec0af002e002400180570032034404d805705ee13a200cc017000e0f440ee81fd10e6008c0854009845a0022008c2f7005213a2001c0030021002602781870dd6043a001c00b000e0bdc0018f7d02de4c8409489cb0012075c78a81dd02f6063c10f81ea8013002c00180091ed20bdc41e81671e75002600582f7000601947be40038012012c00e81290006079c5a682f7000a006404282f7000a00642d680408013000c00382f7003a001400c8b4d0012076c096804103ce3d42004c2f703ce02ca001c2f7003a001409492f1264e05bc00c8b4d002e002400f80211ede002c00b82f70a0a039c5d2870f15720dfc0f6800328623db2010c00726f60f440de81dd023a01840a6401f8abe3d6c9b58f5880131bac003801d05ee001400c80bf0012) (ReplayFast.packedGroup 4 0x380290012000400182f7000a45b2004c00b05ee000403640058006001c17b80011cea39cc004800f02524bc4467816f10720664002807b007a15a40ea81ad125e1f748bb848b0b4e174429782d10c0e081c16780f68003000c02b800100223eaa000c013002e001c002800103b6015c00680e5000606147a64013801e002400381af12a604a4978816f000a00040ed8057001a000c02a801506fe05f40c881f5131a05e4389801304f213f47da824b045e02342b59301040e06ac26687c50f5e011c02c40158016003c0048001000e08740028239035e254c0b7888503b6015c00680e50006023c09e9225216e06cc00d82d109b211ac00a8027252a1334910824b0f5e18740e34013a096412406090468023001400782390003001c01480130002001c006800f001200140018fb50ad60b440b78129036620e444292f1046a024425d400f800e00a40058018800b002c02b80031f5a001c002800300ae0024010800f011a00440be8fb0801f003c001805705ee0124018801f00f1003e00e800f002e19740108007000a003400180571aa6504c0158013004648dc9108567045200dc2b990488047003c00b801d0cba354c0248009000e001400681bb03060b1c13c802e801f00240038005001a00740118279005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41067 : (runProg 6 (evenMask 217) (s41067,get4 s41067 0) p41067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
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
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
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
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 12] [63] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 57] [63] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6339 := (m.poolC false [12, 57] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6663 := (m.poolC false [51, 57] [63] 0 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6671 := (m.poolC false [51, 60] [63] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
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
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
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
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h50 h51 h57 h68 h69 h74 h75 h85 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u75 (R u74 (R u65 Z434 65) 74) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s41067 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3327,Z6937,(R u1 Z4 1)⟩,⟨(R u119 Z1192 119),Z4757,Z7715,(R u119 Z1192 119)⟩,⟨Z1873,Z5433,Z1873,Z1873⟩,⟨(R u48 Z2466 48),Z6070,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R Z347 u69 69),Z3559,Z7075,(R Z347 u69 69)⟩,⟨(R Z1381 u11 11),Z4984,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨Z2021,Z5599,Z2021,Z2021⟩,⟨Z2675,Z6373,Z2675,Z2675⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3759,Z7415,(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1535 32),Z5184,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2200,Z5720,Z2200,Z2200⟩,⟨(R (R Z2970 u50 50) u57 57),Z6606,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z967,Z4013,Z7537,Z967⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5344,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2334,Z5861,Z2334,Z2334⟩,⟨Z3114,(R (R Z6803 u4 4) u68 68),Z3114,Z3114⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3394,Z6961,(R u74 (R u65 Z69 65) 74)⟩,⟨(R u96 Z1236 96),Z4860,Z7745,(R u96 Z1236 96)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5463,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u112 Z2484 112),Z6120,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u74 Z499 74),Z3617,Z7105,(R u74 Z499 74)⟩,⟨(R u32 Z1418 32),Z5041,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2061 112),Z5624,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u118 Z2780 118),Z6420,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z724,Z3803,Z7447,Z724⟩,⟨(R u32 Z1578 32),Z5247,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u75 Z2231 75),Z5750,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3005,Z6671,Z3005,Z3005⟩⟩,⟨⟨Z1028,Z4212,Z7566,Z1028⟩,⟨Z1756,Z5369,Z1756,Z1756⟩,⟨(R u48 Z2350 48),(R (R Z5955 u4 4) u68 68),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3147,(R (R Z6833 u4 4) u68 68),Z3147,Z3147⟩⟩⟩,⟨⟨⟨Z257,Z3458,Z6992,Z257⟩,⟨(R (R Z1301 u73 73) u81 81),Z4937,Z7774,(R (R Z1301 u73 73) u81 81)⟩,⟨(R u118 Z1958 118),Z5489,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u113 Z2552 113),Z6163,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u75 Z547 75),Z3654,Z7137,(R u75 Z547 75)⟩,⟨(R u96 Z1456 96),Z5071,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2121,Z5654,Z2121,Z2121⟩,⟨(R u119 (R Z2834 u117 117) 119),Z6508,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z3855,Z7478,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1628 32),Z5272,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2261 48),Z5778,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3035,(R (R Z6729 u4 4) u68 68),Z3035,Z3035⟩⟩,⟨⟨(R (R Z1117 u21 21) u54 54),Z4431,Z7598,(R (R Z1117 u21 21) u54 54)⟩,⟨Z1798,Z5387,Z1798,Z1798⟩,⟨(R u112 Z2388 112),(R (R Z5986 u4 4) u68 68),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u118 Z3201 118),(R (R Z6855 u4 4) u68 68),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3506,Z7014,(R Z296 u69 69)⟩,⟨Z1337,Z4959,Z7806,Z1337⟩,⟨(R Z1998 u55 55),Z5542,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u113 Z2617 113),Z6348,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z3688,Z7170,(R u75 (R u74 Z595 74) 75)⟩,⟨(R u85 Z1506 85),Z5138,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2164,Z5696,Z2164,Z2164⟩,⟨(R u113 Z2924 113),Z6564,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z920,Z3878,Z7515,Z920⟩,⟨(R u96 Z1651 96),Z5319,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2308,Z5832,Z2308,Z2308⟩,⟨Z3078,(R (R Z6782 u4 4) u68 68),Z3078,Z3078⟩⟩,⟨⟨Z1165,Z4617,Z7689,Z1165⟩,⟨(R Z1843 u4 4),Z5408,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u112 Z2430 112),(R (R Z6020 u4 4) u68 68),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6886,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3335,Z6944,(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨(R u32 Z1206 32),Z4773,Z7722,(R u32 Z1206 32)⟩,⟨Z1880,Z5437,Z1880,Z1880⟩,⟨(R u112 Z2472 112),Z6080,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z352 u69 69),Z3566,Z7082,(R Z352 u69 69)⟩,⟨Z1390,Z4996,Z1390,Z1390⟩,⟨Z2030,Z5603,Z2030,Z2030⟩,⟨Z2679,Z6392,Z2679,Z2679⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3763,Z7421,(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1549 96),Z5191,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2212 u11 11),Z5733,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z2984,Z6624,Z2984,Z2984⟩⟩,⟨⟨(R Z985 u81 81),Z4101,Z7543,(R Z985 u81 81)⟩,⟨Z1727,Z5351,Z1727,Z1727⟩,⟨Z2338,Z5865,Z2338,Z2338⟩,⟨Z3121,(R (R Z6808 u4 4) u68 68),Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3432,Z6965,(R u65 Z126 65)⟩,⟨(R u96 Z1245 96),Z4889,Z7751,(R u96 Z1245 96)⟩,⟨Z1925,Z5467,Z1925,Z1925⟩,⟨(R u49 Z2501 49),Z6130,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨(R u74 Z503 74),Z3632,Z7120,(R u74 Z503 74)⟩,⟨(R u32 Z1425 32),Z5057,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2070 112),Z5630,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6444,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨(R Z747 u11 11),Z3826,Z7454,(R Z747 u11 11)⟩,⟨(R u32 Z1582 32),Z5258,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u75 Z2235 75),Z5758,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6712,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z1038 u68 68),Z4236,Z7581,(R Z1038 u68 68)⟩,⟨Z1761,Z5373,Z1761,Z1761⟩,⟨(R u48 Z2360 48),(R (R Z5959 u4 4) u68 68),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3155 u117 117),(R (R Z6839 u4 4) u68 68),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩⟩,⟨⟨⟨Z263,Z3465,Z6998,Z263⟩,⟨(R (R Z1306 u73 73) u81 81),Z4942,Z7780,(R (R Z1306 u73 73) u81 81)⟩,⟨(R u118 Z1967 118),Z5502,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u113 Z2556 113),Z6300,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u75 Z557 75),Z3663,Z7143,(R u75 Z557 75)⟩,⟨Z1473,Z5085,Z1473,Z1473⟩,⟨(R Z2134 u73 73),Z5660,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R u119 (R Z2839 u117 117) 119),Z6532,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z3860,Z7490,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1636 32),Z5293,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2275 112),Z5782,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3045,(R (R Z6735 u4 4) u68 68),Z3045,Z3045⟩⟩,⟨⟨(R u85 Z1124 85),Z4496,Z7609,(R u85 Z1124 85)⟩,⟨Z1812,Z5393,Z1812,Z1812⟩,⟨(R u48 Z2402 48),(R (R Z5994 u4 4) u68 68),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3234,(R (R Z6861 u4 4) u68 68),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z308,Z3530,Z7020,Z308⟩,⟨(R u74 Z1341 74),Z4967,Z7817,(R u74 Z1341 74)⟩,⟨(R u119 Z2006 119),Z5548,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2647,Z6352,Z2647,Z2647⟩⟩,⟨⟨Z622,Z3703,Z7400,Z622⟩,⟨Z1511,Z5144,Z1511,Z1511⟩,⟨(R u74 Z2169 74),Z5702,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u113 Z2933 113),Z6572,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z927,Z3882,Z7521,Z927⟩,⟨(R u96 Z1655 96),Z5330,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2313,Z5837,Z2313,Z2313⟩,⟨Z3092,(R (R Z6786 u4 4) u68 68),Z3092,Z3092⟩⟩,⟨⟨(R (R Z1172 u21 21) u55 55),Z4689,Z7695,(R (R Z1172 u21 21) u55 55)⟩,⟨Z1847,Z5412,Z1847,Z1847⟩,⟨(R u112 Z2434 112),(R (R Z6028 u4 4) u68 68),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6891,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3372,Z6950,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R u32 Z1215 32),Z4803,Z7733,(R u32 Z1215 32)⟩,⟨Z1891,Z5447,Z1891,Z1891⟩,⟨(R u112 Z2476 112),Z6092,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R Z378 u4 4),Z3579,Z7088,(R Z378 u4 4)⟩,⟨(R u75 Z1400 75),Z5007,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨(R u48 Z2039 48),Z5610,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u118 Z2771 118),Z6400,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R Z692 u10 10),Z3769,Z7437,(R Z692 u10 10)⟩,⟨(R u96 Z1559 96),Z5203,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u75 Z2219 75),Z5741,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z2990,Z6642,Z2990,Z2990⟩⟩,⟨⟨Z990,Z4135,Z7549,Z990⟩,⟨(R Z1736 u50 50),Z5356,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2342,Z5869,Z2342,Z2342⟩,⟨(R Z3131 u57 57),(R (R Z6812 u4 4) u68 68),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3437,Z6982,(R u65 Z130 65)⟩,⟨(R Z1275 u9 9),Z4904,Z7757,(R Z1275 u9 9)⟩,⟨(R Z1948 u54 54),Z5474,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u113 Z2509 113),Z6135,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z3639,Z7126,(R u74 (R Z507 u73 73) 74)⟩,⟨(R u32 Z1432 32),Z5063,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2083,Z5638,Z2083,Z2083⟩,⟨(R u119 Z2820 119),Z6499,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨(R u75 Z762 75),Z3830,Z7460,(R u75 Z762 75)⟩,⟨(R u96 Z1602 96),Z5263,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2247 48),Z5765,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3026,(R (R Z6718 u4 4) u68 68),Z3026,Z3026⟩⟩,⟨⟨(R u85 Z1070 85),Z4299,Z7587,(R u85 Z1070 85)⟩,⟨Z1770,Z5377,Z1770,Z1770⟩,⟨(R u48 Z2364 48),(R (R Z5971 u4 4) u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3164,(R (R Z6845 u4 4) u68 68),Z3164,Z3164⟩⟩⟩,⟨⟨⟨Z285,Z3493,Z7002,Z285⟩,⟨Z1316,Z4946,Z7786,Z1316⟩,⟨Z1972,Z5512,Z1972,Z1972⟩,⟨(R u113 Z2603 113),Z6316,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3670,Z7149,(R u75 (R Z561 u73 73) 75)⟩,⟨Z1485,Z5100,Z1485,Z1485⟩,⟨Z2141,Z5667,Z2141,Z2141⟩,⟨(R Z2866 u54 54),Z6540,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3868,Z7494,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1643 96),Z5304,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2285 112),Z5787,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3049,(R (R Z6740 u4 4) u68 68),Z3049,Z3049⟩⟩,⟨⟨(R u118 (R u85 Z1128 85) 118),Z4519,Z7617,(R u118 (R u85 Z1128 85) 118)⟩,⟨Z1817,Z5397,Z1817,Z1817⟩,⟨(R u48 Z2406 48),(R (R Z5999 u4 4) u68 68),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3250,(R (R Z6867 u4 4) u68 68),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3536,Z7026,(R Z322 u3 3)⟩,⟨(R u74 Z1350 74),Z4971,Z7831,(R u74 Z1350 74)⟩,⟨(R u119 Z2013 119),Z5581,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6360,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z638,Z3710,Z7404,Z638⟩,⟨(R u32 Z1521 32),Z5148,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u74 Z2177 74),Z5707,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u113 Z2939 113),Z6579,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z933 u81 81),Z3886,Z7525,(R Z933 u81 81)⟩,⟨Z1659,Z5334,Z1659,Z1659⟩,⟨Z2326,Z5851,Z2326,Z2326⟩,⟨Z3101,(R (R Z6792 u4 4) u68 68),Z3101,Z3101⟩⟩,⟨⟨(R u85 Z1177 85),Z4705,Z7702,(R u85 Z1177 85)⟩,⟨Z1858,Z5416,Z1858,Z1858⟩,⟨(R u48 Z2456 48),Z6046,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3318,Z6895,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3388,Z6956,(R u1 Z45 1)⟩,⟨(R u32 Z1221 32),Z4839,Z7739,(R u32 Z1221 32)⟩,⟨Z1896,Z5455,Z1896,Z1896⟩,⟨(R u112 Z2480 112),Z6100,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R Z404 u68 68),Z3613,Z7098,(R Z404 u68 68)⟩,⟨(R u75 Z1406 75),Z5014,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u48 Z2047 48),Z5617,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u118 Z2776 118),Z6410,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u74 Z702 74),Z3793,Z7443,(R u74 Z702 74)⟩,⟨(R u32 Z1574 32),Z5224,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2226,Z5745,Z2226,Z2226⟩,⟨Z2996,Z6652,Z2996,Z2996⟩⟩,⟨⟨Z1011,Z4169,Z7555,Z1011⟩,⟨Z1751,Z5362,Z1751,Z1751⟩,⟨Z2346,Z5879,Z2346,Z2346⟩,⟨Z3137,(R (R Z6829 u4 4) u68 68),Z3137,Z3137⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3449,Z6986,(R u1 Z205 1)⟩,⟨Z1281,Z4920,Z7768,Z1281⟩,⟨Z1954,Z5481,Z1954,Z1954⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z6144,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩⟩,⟨⟨(R u75 Z543 75),Z3645,Z7130,(R u75 Z543 75)⟩,⟨(R u96 Z1446 96),Z5067,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5649,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R u119 Z2830 119),Z6503,(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨Z774,Z3847,Z7472,Z774⟩,⟨(R u96 Z1606 96),Z5267,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2254 48),Z5774,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3031,(R (R Z6723 u4 4) u68 68),Z3031,Z3031⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4387,Z7594,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5382,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2378 112),(R (R Z5976 u4 4) u68 68),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R Z3182 u54 54),(R (R Z6849 u4 4) u68 68),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨Z292,Z3500,Z7008,Z292⟩,⟨(R Z1330 u10 10),Z4954,Z7797,(R Z1330 u10 10)⟩,⟨Z1984,Z5522,Z1984,Z1984⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6328,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z3679,Z7156,(R (R Z588 u10 10) u11 11)⟩,⟨Z1499,Z5127,Z1499,Z1499⟩,⟨Z2153,Z5679,Z2153,Z2153⟩,⟨(R u119 Z2873 119),Z6548,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R Z905 u50 50),Z3874,Z7500,(R Z905 u50 50)⟩,⟨(R u96 Z1647 96),Z5311,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2302,Z5815,Z2302,Z2302⟩,⟨Z3054,(R (R Z6746 u4 4) u68 68),Z3054,Z3054⟩⟩,⟨⟨(R u118 Z1140 118),Z4575,Z7630,(R u118 Z1140 118)⟩,⟨Z1821,Z5403,Z1821,Z1821⟩,⟨(R u48 Z2410 48),(R (R Z6005 u4 4) u68 68),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u119 Z3255 119),(R (R Z6873 u4 4) u68 68),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨Z336,Z3542,Z7069,Z336⟩,⟨Z1360,Z4980,Z7852,Z1360⟩,⟨(R u119 Z2017 119),Z5587,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2668,Z6368,Z2668,Z2668⟩⟩,⟨⟨Z647,Z3724,Z7410,Z647⟩,⟨(R u32 Z1531 32),Z5167,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u74 Z2182 74),Z5714,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2959,Z6598,Z2959,Z2959⟩⟩,⟨⟨(R Z958 u51 51),Z3989,Z7531,(R Z958 u51 51)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5338,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2330,Z5856,Z2330,Z2330⟩,⟨Z3107,(R (R Z6797 u4 4) u68 68),Z3107,Z3107⟩⟩,⟨⟨(R u119 (R u85 Z1187 85) 119),Z4738,Z7706,(R u119 (R u85 Z1187 85) 119)⟩,⟨(R Z1868 u68 68),Z5422,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u48 Z2462 48),Z6058,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3322,Z6932,Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3328,Z6939,(R u1 Z7 1)⟩,⟨(R u119 Z1193 119),Z4758,Z7716,(R u119 Z1193 119)⟩,⟨Z1874,Z5434,Z1874,Z1874⟩,⟨(R u48 Z2468 48),Z6071,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨(R Z348 u69 69),Z3560,Z7076,(R Z348 u69 69)⟩,⟨Z1382,Z4985,Z1382,Z1382⟩,⟨(R u119 Z2022 119),Z5600,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2676,Z6375,Z2676,Z2676⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3760,Z7416,(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1546 96),Z5185,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2201,Z5724,Z2201,Z2201⟩,⟨(R (R Z2971 u50 50) u57 57),Z6608,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z968,Z4017,Z7538,Z968⟩,⟨Z1712,Z5345,Z1712,Z1712⟩,⟨Z2335,Z5862,Z2335,Z2335⟩,⟨Z3115,(R (R Z6804 u4 4) u68 68),Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3395,Z6962,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u96 Z1238 96),Z4862,Z7746,(R u96 Z1238 96)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5464,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u112 Z2485 112),Z6126,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u74 Z500 74),Z3618,Z7106,(R u74 Z500 74)⟩,⟨(R u32 Z1419 32),Z5053,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2064 112),Z5625,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u118 (R Z2781 u117 117) 118),Z6424,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨Z738,Z3806,Z7450,Z738⟩,⟨(R u32 Z1579 32),Z5248,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2232,Z5751,Z2232,Z2232⟩,⟨Z3006,Z6672,Z3006,Z3006⟩⟩,⟨⟨Z1030,Z4221,Z7578,Z1030⟩,⟨Z1757,Z5370,Z1757,Z1757⟩,⟨(R u48 Z2351 48),(R (R Z5956 u4 4) u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3150,(R (R Z6836 u4 4) u68 68),Z3150,Z3150⟩⟩⟩,⟨⟨⟨Z258,Z3460,Z6993,Z258⟩,⟨(R Z1302 u81 81),Z4938,Z7775,(R Z1302 u81 81)⟩,⟨Z1959,Z5493,Z1959,Z1959⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6164,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨(R u75 Z548 75),Z3656,Z7138,(R u75 Z548 75)⟩,⟨(R u96 Z1457 96),Z5072,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2130,Z5656,Z2130,Z2130⟩,⟨(R u119 (R Z2835 u117 117) 119),Z6512,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z3856,Z7486,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1629 32),Z5274,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2269 112),Z5779,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3038,(R (R Z6730 u4 4) u68 68),Z3038,Z3038⟩⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z4445,Z7604,(R (R Z1119 u21 21) u54 54)⟩,⟨Z1808,Z5389,Z1808,Z1808⟩,⟨(R u112 Z2389 112),(R (R Z5988 u4 4) u68 68),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3207,(R (R Z6856 u4 4) u68 68),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3508,Z7015,(R Z297 u69 69)⟩,⟨Z1338,Z4960,Z7807,Z1338⟩,⟨(R Z2001 u55 55),Z5543,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2628,Z6349,Z2628,Z2628⟩⟩,⟨⟨(R u74 Z607 74),Z3697,Z7171,(R u74 Z607 74)⟩,⟨(R u85 Z1507 85),Z5139,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2165,Z5697,Z2165,Z2165⟩,⟨(R u113 Z2927 113),Z6568,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z922,Z3879,Z7516,Z922⟩,⟨(R u96 Z1652 96),Z5320,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2310,Z5834,Z2310,Z2310⟩,⟨Z3080,(R (R Z6783 u4 4) u68 68),Z3080,Z3080⟩⟩,⟨⟨(R Z1169 u21 21),Z4619,Z7690,(R Z1169 u21 21)⟩,⟨(R Z1844 u4 4),Z5409,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2431 112),(R (R Z6022 u4 4) u68 68),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6887,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3337,Z6946,(R u65 Z19 65)⟩,⟨(R u32 Z1209 32),Z4774,Z7730,(R u32 Z1209 32)⟩,⟨Z1881,Z5442,Z1881,Z1881⟩,⟨(R u112 Z2473 112),Z6089,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z356,Z3572,Z7084,Z356⟩,⟨(R u75 Z1394 75),Z4997,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u48 Z2032 48),Z5607,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2680,Z6393,Z2680,Z2680⟩⟩,⟨⟨Z671,Z3764,Z7422,Z671⟩,⟨(R u96 Z1556 96),Z5192,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2214 u11 11),Z5737,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z2985,Z6628,Z2985,Z2985⟩⟩,⟨⟨(R Z986 u81 81),Z4123,Z7544,(R Z986 u81 81)⟩,⟨Z1730,Z5352,Z1730,Z1730⟩,⟨Z2339,Z5866,Z2339,Z2339⟩,⟨Z3125,(R (R Z6809 u4 4) u68 68),Z3125,Z3125⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3433,Z6968,(R u65 Z127 65)⟩,⟨(R u96 Z1247 96),Z4900,Z7752,(R u96 Z1247 96)⟩,⟨Z1929,Z5468,Z1929,Z1929⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z6131,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z504 74),Z3633,Z7121,(R u74 Z504 74)⟩,⟨(R u32 Z1426 32),Z5058,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2071 112),Z5631,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z6448,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨Z748,Z3827,Z7455,Z748⟩,⟨(R u96 Z1599 96),Z5259,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2236,Z5760,Z2236,Z2236⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z6713 u4 4) u68 68),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z1039 u68 68),Z4275,Z7582,(R Z1039 u68 68)⟩,⟨Z1762,Z5374,Z1762,Z1762⟩,⟨(R u48 Z2361 48),(R (R Z5960 u4 4) u68 68),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3156 u117 117),(R (R Z6840 u4 4) u68 68),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩⟩,⟨⟨⟨Z267,Z3467,Z6999,Z267⟩,⟨Z1307,Z4943,Z7781,Z1307⟩,⟨Z1968,Z5505,Z1968,Z1968⟩,⟨(R u113 Z2557 113),Z6308,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u75 Z558 75),Z3665,Z7144,(R u75 Z558 75)⟩,⟨Z1476,Z5091,Z1476,Z1476⟩,⟨(R Z2135 u73 73),Z5661,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2840,Z6533,Z2840,Z2840⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z3861,Z7491,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1638 32),Z5297,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2279 112),Z5784,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3046,(R (R Z6737 u4 4) u68 68),Z3046,Z3046⟩⟩,⟨⟨(R u118 (R u85 Z1125 85) 118),Z4509,Z7610,(R u118 (R u85 Z1125 85) 118)⟩,⟨Z1813,Z5394,Z1813,Z1813⟩,⟨(R u48 Z2403 48),(R (R Z5996 u4 4) u68 68),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R Z3235 u55 55),(R (R Z6862 u4 4) u68 68),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨Z309,Z3531,Z7021,Z309⟩,⟨Z1342,Z4968,Z7820,Z1342⟩,⟨Z2007,Z5573,Z2007,Z2007⟩,⟨Z2648,Z6357,Z2648,Z2648⟩⟩,⟨⟨Z628,Z3704,Z7401,Z628⟩,⟨(R u85 Z1512 85),Z5145,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2170,Z5704,Z2170,Z2170⟩,⟨(R u113 Z2934 113),Z6574,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z930 u81 81),Z3883,Z7522,(R Z930 u81 81)⟩,⟨(R u96 Z1656 96),Z5331,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2314,Z5842,Z2314,Z2314⟩,⟨Z3093,(R (R Z6787 u4 4) u68 68),Z3093,Z3093⟩⟩,⟨⟨(R Z1173 u55 55),Z4693,Z7697,(R Z1173 u55 55)⟩,⟨Z1850,Z5413,Z1850,Z1850⟩,⟨(R u112 Z2435 112),Z6030,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6892,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3375,Z6951,Z35⟩,⟨(R u32 Z1216 32),Z4816,Z7734,(R u32 Z1216 32)⟩,⟨Z1892,Z5449,Z1892,Z1892⟩,⟨(R u112 Z2477 112),Z6094,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R Z379 u4 4),Z3589,Z7093,(R Z379 u4 4)⟩,⟨(R u75 Z1402 75),Z5011,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u48 Z2041 48),Z5611,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u118 Z2773 118),Z6406,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R Z693 u10 10),Z3771,Z7438,(R Z693 u10 10)⟩,⟨(R u96 Z1560 96),Z5205,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2223,Z5742,Z2223,Z2223⟩,⟨Z2993,Z6646,Z2993,Z2993⟩⟩,⟨⟨Z991,Z4147,Z7550,Z991⟩,⟨(R Z1737 u50 50),Z5357,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨Z2343,Z5870,Z2343,Z2343⟩,⟨Z3132,(R (R Z6815 u4 4) u68 68),Z3132,Z3132⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3439,Z6983,(R u1 Z195 1)⟩,⟨(R (R Z1278 u9 9) u57 57),Z4907,Z7758,(R (R Z1278 u9 9) u57 57)⟩,⟨(R Z1950 u54 54),Z5475,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u113 Z2512 113),Z6136,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3641,Z7127,(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1440 96),Z5064,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2084,Z5640,Z2084,Z2084⟩,⟨(R u119 Z2821 119),Z6500,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z765,Z3831,Z7465,Z765⟩,⟨(R u96 Z1603 96),Z5264,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2248 48),Z5766,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3028,(R (R Z6720 u4 4) u68 68),Z3028,Z3028⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4303,Z7588,(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z1786 u51 51),Z5379,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u112 Z2375 112),(R (R Z5972 u4 4) u68 68),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R Z3179 u54 54),(R (R Z6846 u4 4) u68 68),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩⟩,⟨⟨⟨Z287,Z3495,Z7003,Z287⟩,⟨Z1322,Z4951,Z7794,Z1322⟩,⟨Z1977,Z5513,Z1977,Z1977⟩,⟨(R u113 Z2604 113),Z6318,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z3672,Z7150,(R u75 (R Z562 u73 73) 75)⟩,⟨(R Z1487 u21 21),Z5110,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨Z2142,Z5668,Z2142,Z2142⟩,⟨(R u119 (R u118 Z2867 118) 119),Z6543,(R u119 (R u118 Z2867 118) 119),(R u119 (R u118 Z2867 118) 119)⟩⟩,⟨⟨Z883,Z3869,Z7495,Z883⟩,⟨(R u96 Z1644 96),Z5305,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2286 112),Z5788,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3050,(R (R Z6741 u4 4) u68 68),Z3050,Z3050⟩⟩,⟨⟨(R u85 Z1129 85),Z4533,Z7620,(R u85 Z1129 85)⟩,⟨Z1818,Z5398,Z1818,Z1818⟩,⟨(R u48 Z2407 48),(R (R Z6000 u4 4) u68 68),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u119 Z3251 119),(R (R Z6868 u4 4) u68 68),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3538,Z7034,(R Z323 u3 3)⟩,⟨(R u74 Z1352 74),Z4972,Z7840,(R u74 Z1352 74)⟩,⟨Z2014,Z5583,Z2014,Z2014⟩,⟨(R (R Z2652 u50 50) u51 51),Z6361,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R Z640 u9 9),Z3716,Z7405,(R Z640 u9 9)⟩,⟨(R u32 Z1522 32),Z5151,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u74 Z2178 74),Z5711,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2942,Z6580,Z2942,Z2942⟩⟩,⟨⟨(R Z934 u81 81),Z3954,Z7528,(R Z934 u81 81)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5335,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2327,Z5852,Z2327,Z2327⟩,⟨Z3103,(R (R Z6793 u4 4) u68 68),Z3103,Z3103⟩⟩,⟨⟨(R u119 (R u85 Z1178 85) 119),Z4711,Z7703,(R u119 (R u85 Z1178 85) 119)⟩,⟨Z1865,Z5417,Z1865,Z1865⟩,⟨(R u48 Z2457 48),Z6048,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3319,Z6898,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3390,Z6957,(R u74 (R u65 Z66 65) 74)⟩,⟨(R u96 Z1229 96),Z4848,Z7740,(R u96 Z1229 96)⟩,⟨Z1897,Z5456,Z1897,Z1897⟩,⟨(R u112 Z2481 112),Z6110,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z405 u68 68),Z3614,Z7099,(R Z405 u68 68)⟩,⟨Z1408,Z5015,Z1408,Z1408⟩,⟨(R u48 Z2048 48),Z5618,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u118 Z2777 118),Z6412,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R u74 Z704 74),Z3794,Z7444,(R u74 Z704 74)⟩,⟨(R u32 Z1575 32),Z5225,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u75 Z2228 75),Z5746,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z2997,Z6663,Z2997,Z2997⟩⟩,⟨⟨Z1016,Z4172,Z7556,Z1016⟩,⟨Z1752,Z5363,Z1752,Z1752⟩,⟨Z2347,Z5946,Z2347,Z2347⟩,⟨Z3138,(R (R Z6830 u4 4) u68 68),Z3138,Z3138⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3452,Z6989,(R u1 Z207 1)⟩,⟨Z1284,Z4921,Z7769,Z1284⟩,⟨Z1955,Z5483,Z1955,Z1955⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6148,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨(R u75 Z544 75),Z3647,Z7131,(R u75 Z544 75)⟩,⟨(R u96 Z1450 96),Z5068,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5651,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R u119 Z2831 119),Z6504,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨Z777,Z3848,Z7473,Z777⟩,⟨(R u96 Z1607 96),Z5268,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2255 48),Z5775,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3032,(R (R Z6724 u4 4) u68 68),Z3032,Z3032⟩⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4389,Z7595,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5383,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2385 112),(R (R Z5977 u4 4) u68 68),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R Z3184 u54 54),(R (R Z6850 u4 4) u68 68),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨Z293,Z3501,Z7009,Z293⟩,⟨(R Z1331 u10 10),Z4956,Z7800,(R Z1331 u10 10)⟩,⟨Z1990,Z5526,Z1990,Z1990⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6337,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z3680,Z7160,(R (R Z590 u4 4) u11 11)⟩,⟨(R u85 Z1500 85),Z5133,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R Z2158 u10 10),Z5684,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u119 Z2876 119),Z6560,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R Z906 u50 50),Z3875,Z7512,(R Z906 u50 50)⟩,⟨(R u96 Z1648 96),Z5312,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2305,Z5816,Z2305,Z2305⟩,⟨Z3068,(R (R Z6747 u4 4) u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u118 Z1141 118),Z4577,Z7631,(R u118 Z1141 118)⟩,⟨Z1830,Z5404,Z1830,Z1830⟩,⟨(R u48 Z2411 48),(R (R Z6006 u4 4) u68 68),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3260,(R (R Z6881 u4 4) u68 68),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z344,Z3553,Z7071,Z344⟩,⟨Z1362,Z4981,Z1362,Z1362⟩,⟨Z2018,Z5588,Z2018,Z2018⟩,⟨Z2671,Z6369,Z2671,Z2671⟩⟩,⟨⟨Z648,Z3735,Z7412,Z648⟩,⟨(R u32 Z1532 32),Z5173,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2183,Z5715,Z2183,Z2183⟩,⟨Z2962,Z6600,Z2962,Z2962⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z3993,Z7532,(R (R Z959 u3 3) u51 51)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5339,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2331,Z5857,Z2331,Z2331⟩,⟨Z3108,(R (R Z6798 u4 4) u68 68),Z3108,Z3108⟩⟩,⟨⟨(R u85 Z1188 85),Z4741,Z7709,(R u85 Z1188 85)⟩,⟨(R Z1869 u68 68),Z5423,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u48 Z2463 48),Z6066,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3323,Z6933,Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3331,Z6940,(R u1 Z13 1)⟩,⟨Z1201,Z4763,Z7720,Z1201⟩,⟨Z1875,Z5435,Z1875,Z1875⟩,⟨(R u48 Z2469 48),Z6077,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R Z349 u69 69),Z3561,Z7079,(R Z349 u69 69)⟩,⟨Z1388,Z4990,Z1388,Z1388⟩,⟨(R u119 Z2023 119),Z5601,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2677,Z6376,Z2677,Z2677⟩⟩,⟨⟨(R Z668 u69 69),Z3761,Z7417,(R Z668 u69 69)⟩,⟨(R u96 Z1547 96),Z5186,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2203,Z5727,Z2203,Z2203⟩,⟨Z2973,Z6621,Z2973,Z2973⟩⟩,⟨⟨(R Z983 u81 81),Z4025,Z7539,(R Z983 u81 81)⟩,⟨Z1723,Z5346,Z1723,Z1723⟩,⟨Z2336,Z5863,Z2336,Z2336⟩,⟨Z3119,(R (R Z6805 u4 4) u68 68),Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3397,Z6963,(R u65 Z71 65)⟩,⟨(R u96 Z1241 96),Z4865,Z7747,(R u96 Z1241 96)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5465,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u112 Z2487 112),Z6128,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u74 Z501 74),Z3619,Z7118,(R u74 Z501 74)⟩,⟨(R u32 Z1420 32),Z5055,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2065 112),Z5627,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u118 (R Z2782 u117 117) 118),Z6428,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨Z739,Z3808,Z7451,Z739⟩,⟨(R u32 Z1580 32),Z5253,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u75 Z2233 75),Z5752,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3009,Z6701,Z3009,Z3009⟩⟩,⟨⟨(R Z1036 u68 68),Z4229,Z7579,(R Z1036 u68 68)⟩,⟨Z1759,Z5371,Z1759,Z1759⟩,⟨(R u48 Z2352 48),(R (R Z5957 u4 4) u68 68),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3152 u117 117),(R (R Z6837 u4 4) u68 68),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩⟩,⟨⟨⟨Z261,Z3462,Z6994,Z261⟩,⟨(R (R Z1304 u73 73) u81 81),Z4939,Z7776,(R (R Z1304 u73 73) u81 81)⟩,⟨(R u118 Z1960 118),Z5494,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6168,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨(R u75 Z555 75),Z3658,Z7139,(R u75 Z555 75)⟩,⟨(R u96 Z1458 96),Z5077,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2131 u73 73),Z5657,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z6525,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z3857,Z7487,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1632 32),Z5280,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2273 112),Z5780,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3041,(R (R Z6733 u4 4) u68 68),Z3041,Z3041⟩⟩,⟨⟨(R Z1121 u54 54),Z4449,Z7605,(R Z1121 u54 54)⟩,⟨Z1809,Z5390,Z1809,Z1809⟩,⟨(R u112 Z2390 112),(R (R Z5990 u4 4) u68 68),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3211,(R (R Z6857 u4 4) u68 68),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3510,Z7016,(R Z298 u69 69)⟩,⟨(R u74 Z1339 74),Z4965,Z7815,(R u74 Z1339 74)⟩,⟨(R Z2002 u55 55),Z5544,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2645,Z6350,Z2645,Z2645⟩⟩,⟨⟨Z618,Z3699,Z7172,Z618⟩,⟨(R u85 Z1509 85),Z5140,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u74 Z2166 74),Z5700,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u113 Z2928 113),Z6569,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z924,Z3880,Z7519,Z924⟩,⟨(R u96 Z1653 96),Z5321,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2311,Z5835,Z2311,Z2311⟩,⟨Z3082,(R (R Z6784 u4 4) u68 68),Z3082,Z3082⟩⟩,⟨⟨(R (R Z1170 u21 21) u55 55),Z4629,Z7691,(R (R Z1170 u21 21) u55 55)⟩,⟨Z1845,Z5410,Z1845,Z1845⟩,⟨(R u112 Z2432 112),(R (R Z6024 u4 4) u68 68),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6888,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3339,Z6948,(R u65 Z23 65)⟩,⟨(R u32 Z1210 32),Z4779,Z7731,(R u32 Z1210 32)⟩,⟨Z1885,Z5444,Z1885,Z1885⟩,⟨(R u112 Z2474 112),Z6090,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z357,Z3575,Z7085,Z357⟩,⟨(R u75 Z1396 75),Z5001,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u48 Z2035 48),Z5608,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u49 Z2698 49),Z6396,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z679,Z3765,Z7434,Z679⟩,⟨(R u96 Z1557 96),Z5194,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2217,Z5738,Z2217,Z2217⟩,⟨Z2988,Z6630,Z2988,Z2988⟩⟩,⟨⟨(R Z988 u81 81),Z4124,Z7545,(R Z988 u81 81)⟩,⟨(R Z1733 u50 50),Z5353,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨Z2340,Z5867,Z2340,Z2340⟩,⟨(R Z3127 u57 57),(R (R Z6810 u4 4) u68 68),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3434,Z6969,(R u75 (R u65 Z128 65) 75)⟩,⟨Z1254,Z4902,Z7753,Z1254⟩,⟨Z1931,Z5472,Z1931,Z1931⟩,⟨(R u113 Z2506 113),Z6132,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u74 Z505 74),Z3635,Z7122,(R u74 Z505 74)⟩,⟨(R u32 Z1430 32),Z5059,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2073 112),Z5633,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u119 Z2818 119),Z6496,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨(R Z749 u11 11),Z3828,Z7458,(R Z749 u11 11)⟩,⟨(R u96 Z1600 96),Z5260,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2242,Z5762,Z2242,Z2242⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6716 u4 4) u68 68),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z1040 u68 68),Z4276,Z7585,(R Z1040 u68 68)⟩,⟨Z1763,Z5375,Z1763,Z1763⟩,⟨(R u48 Z2362 48),(R (R Z5969 u4 4) u68 68),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3157 u117 117),(R (R Z6841 u4 4) u68 68),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩⟩,⟨⟨⟨Z270,Z3488,Z7000,Z270⟩,⟨Z1309,Z4944,Z7784,Z1309⟩,⟨(R u118 Z1969 118),Z5507,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u113 Z2558 113),Z6312,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z3666,Z7145,(R u75 (R Z559 u73 73) 75)⟩,⟨Z1478,Z5092,Z1478,Z1478⟩,⟨Z2136,Z5665,Z2136,Z2136⟩,⟨(R (R Z2864 u54 54) u55 55),Z6535,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3863,Z7492,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1640 32),Z5298,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2280 112),Z5785,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3047,(R (R Z6738 u4 4) u68 68),Z3047,Z3047⟩⟩,⟨⟨(R u85 Z1126 85),Z4511,Z7611,(R u85 Z1126 85)⟩,⟨Z1814,Z5395,Z1814,Z1814⟩,⟨(R u48 Z2404 48),(R (R Z5997 u4 4) u68 68),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R Z3236 u55 55),(R (R Z6863 u4 4) u68 68),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨Z310,Z3533,Z7024,Z310⟩,⟨(R u74 Z1343 74),Z4969,Z7821,(R u74 Z1343 74)⟩,⟨(R u119 Z2009 119),Z5574,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6358,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z633,Z3706,Z7402,Z633⟩,⟨Z1515,Z5146,Z1515,Z1515⟩,⟨(R u74 Z2171 74),Z5705,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u113 Z2936 113),Z6575,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z931 u81 81),Z3884,Z7523,(R Z931 u81 81)⟩,⟨(R u96 Z1657 96),Z5332,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2315,Z5846,Z2315,Z2315⟩,⟨Z3099,(R (R Z6790 u4 4) u68 68),Z3099,Z3099⟩⟩,⟨⟨(R (R Z1174 u21 21) u55 55),Z4697,Z7698,(R (R Z1174 u21 21) u55 55)⟩,⟨Z1852,Z5414,Z1852,Z1852⟩,⟨(R u112 Z2436 112),Z6042,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6893,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3384,Z6952,(R u1 Z41 1)⟩,⟨(R u32 Z1218 32),Z4828,Z7735,(R u32 Z1218 32)⟩,⟨Z1893,Z5453,Z1893,Z1893⟩,⟨(R u112 Z2478 112),Z6096,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R Z400 u68 68),Z3591,Z7096,(R Z400 u68 68)⟩,⟨(R u75 Z1403 75),Z5012,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u48 Z2044 48),Z5614,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u118 Z2774 118),Z6408,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R Z694 u10 10),Z3773,Z7441,(R Z694 u10 10)⟩,⟨(R u96 Z1561 96),Z5211,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u75 Z2224 75),Z5743,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z2994,Z6648,Z2994,Z2994⟩⟩,⟨⟨Z993,Z4148,Z7551,Z993⟩,⟨Z1749,Z5359,Z1749,Z1749⟩,⟨Z2344,Z5871,Z2344,Z2344⟩,⟨Z3134,(R (R Z6816 u4 4) u68 68),Z3134,Z3134⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3445,Z6984,(R u1 Z199 1)⟩,⟨(R (R Z1279 u9 9) u57 57),Z4910,Z7766,(R (R Z1279 u9 9) u57 57)⟩,⟨Z1951,Z5476,Z1951,Z1951⟩,⟨(R u113 Z2513 113),Z6138,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z3642,Z7128,(R u74 (R Z509 u73 73) 74)⟩,⟨(R u96 Z1444 96),Z5065,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2105 u9 9),Z5642,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R u119 Z2822 119),Z6501,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R u75 Z767 75),Z3832,Z7468,(R u75 Z767 75)⟩,⟨(R u96 Z1604 96),Z5265,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2249 48),Z5771,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3029,(R (R Z6721 u4 4) u68 68),Z3029,Z3029⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4333,Z7589,(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R Z1787 u3 3),Z5380,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2376 112),(R (R Z5973 u4 4) u68 68),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3180 u54 54),(R (R Z6847 u4 4) u68 68),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨Z288,Z3496,Z7006,Z288⟩,⟨Z1325,Z4952,Z7795,Z1325⟩,⟨Z1978,Z5514,Z1978,Z1978⟩,⟨(R u113 Z2605 113),Z6320,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z3675,Z7152,(R u75 (R Z564 u73 73) 75)⟩,⟨(R Z1490 u21 21),Z5122,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2144,Z5669,Z2144,Z2144⟩,⟨(R u119 (R u118 Z2870 118) 119),Z6544,(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨Z894,Z3870,Z7498,Z894⟩,⟨(R u96 Z1645 96),Z5306,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2287 112),Z5801,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3051,(R (R Z6742 u4 4) u68 68),Z3051,Z3051⟩⟩,⟨⟨(R u118 (R u85 Z1130 85) 118),Z4536,Z7621,(R u118 (R u85 Z1130 85) 118)⟩,⟨Z1819,Z5400,Z1819,Z1819⟩,⟨(R u48 Z2408 48),(R (R Z6002 u4 4) u68 68),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u119 Z3252 119),(R (R Z6871 u4 4) u68 68),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3539,Z7035,(R Z326 u3 3)⟩,⟨(R u74 Z1353 74),Z4978,Z7841,(R u74 Z1353 74)⟩,⟨(R u119 Z2015 119),Z5585,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2659,Z6363,Z2659,Z2659⟩⟩,⟨⟨(R Z643 u9 9),Z3719,Z7408,(R Z643 u9 9)⟩,⟨(R u32 Z1523 32),Z5156,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u74 Z2180 74),Z5712,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2946,Z6592,Z2946,Z2946⟩⟩,⟨⟨Z936,Z3977,Z7529,Z936⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5336,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2328,Z5854,Z2328,Z2328⟩,⟨Z3104,(R (R Z6795 u4 4) u68 68),Z3104,Z3104⟩⟩,⟨⟨(R u85 Z1185 85),Z4720,Z7704,(R u85 Z1185 85)⟩,⟨(R Z1866 u68 68),Z5418,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u48 Z2458 48),Z6050,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3320,Z6899,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3392,Z6958,(R u65 Z67 65)⟩,⟨(R u96 Z1232 96),Z4854,Z7741,(R u96 Z1232 96)⟩,⟨Z1899,Z5457,Z1899,Z1899⟩,⟨(R u112 Z2482 112),Z6112,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u74 Z497 74),Z3615,Z7100,(R u74 Z497 74)⟩,⟨Z1413,Z5016,Z1413,Z1413⟩,⟨(R u48 Z2050 48),Z5619,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u118 Z2778 118),Z6414,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R u74 Z714 74),Z3799,Z7445,(R u74 Z714 74)⟩,⟨(R u32 Z1576 32),Z5230,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2229,Z5747,Z2229,Z2229⟩,⟨Z2998,Z6664,Z2998,Z2998⟩⟩,⟨⟨Z1017,Z4197,Z7564,Z1017⟩,⟨Z1753,Z5365,Z1753,Z1753⟩,⟨Z2348,Z5951,Z2348,Z2348⟩,⟨Z3141,(R (R Z6831 u4 4) u68 68),Z3141,Z3141⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3455,Z6990,(R u1 Z212 1)⟩,⟨Z1287,Z4926,Z7770,Z1287⟩,⟨(R u118 Z1956 118),Z5487,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u113 Z2550 113),Z6158,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u75 Z545 75),Z3649,Z7135,(R u75 Z545 75)⟩,⟨(R u96 Z1451 96),Z5069,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2110,Z5652,Z2110,Z2110⟩,⟨(R u119 Z2832 119),Z6505,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z3852,Z7476,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1608 96),Z5269,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2259 48),Z5776,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3033,(R (R Z6725 u4 4) u68 68),Z3033,Z3033⟩⟩,⟨⟨Z1095,Z4401,Z7596,Z1095⟩,⟨Z1796,Z5384,Z1796,Z1796⟩,⟨(R u112 Z2386 112),(R (R Z5978 u4 4) u68 68),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u118 Z3189 118),(R (R Z6853 u4 4) u68 68),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3503,Z7010,(R Z294 u69 69)⟩,⟨Z1335,Z4957,Z7801,Z1335⟩,⟨Z1992,Z5529,Z1992,Z1992⟩,⟨(R u113 Z2615 113),Z6339,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z3684,Z7161,(R (R Z591 u4 4) u10 10)⟩,⟨(R u85 Z1501 85),Z5135,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R Z2159 u10 10),Z5692,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u118 Z2879 118),Z6561,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R Z907 u50 50),Z3876,Z7513,(R Z907 u50 50)⟩,⟨(R u96 Z1649 96),Z5317,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2306,Z5820,Z2306,Z2306⟩,⟨Z3074,(R (R Z6779 u4 4) u68 68),Z3074,Z3074⟩⟩,⟨⟨Z1148,Z4579,Z7632,Z1148⟩,⟨Z1832,Z5405,Z1832,Z1832⟩,⟨(R u112 Z2428 112),(R (R Z6008 u4 4) u68 68),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3264,(R (R Z6882 u4 4) u68 68),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z345,Z3555,Z7072,Z345⟩,⟨Z1371,Z4982,Z1371,Z1371⟩,⟨(R u119 Z2019 119),Z5597,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2672,Z6370,Z2672,Z2672⟩⟩,⟨⟨Z654,Z3756,Z7413,Z654⟩,⟨(R u32 Z1533 32),Z5177,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2189,Z5716,Z2189,Z2189⟩,⟨Z2965,Z6604,Z2965,Z2965⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z3995,Z7533,(R (R Z960 u3 3) u51 51)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5342,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2332,Z5859,Z2332,Z2332⟩,⟨Z3109,(R (R Z6799 u4 4) u68 68),Z3109,Z3109⟩⟩,⟨⟨(R u119 (R u85 Z1189 85) 119),Z4750,Z7710,(R u119 (R u85 Z1189 85) 119)⟩,⟨(R Z1870 u68 68),Z5424,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u48 Z2464 48),Z6068,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3325,Z6935,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3333,Z6943,(R u1 Z14 1)⟩,⟨(R u32 Z1203 32),Z4767,Z7721,(R u32 Z1203 32)⟩,⟨Z1879,Z5436,Z1879,Z1879⟩,⟨(R u48 Z2471 48),Z6079,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z350 u69 69),Z3564,Z7080,(R Z350 u69 69)⟩,⟨(R u75 Z1389 75),Z4995,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2025,Z5602,Z2025,Z2025⟩,⟨Z2678,Z6380,Z2678,Z2678⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z3762,Z7420,(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1548 96),Z5189,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2211 u11 11),Z5729,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z2978,Z6623,Z2978,Z2978⟩⟩,⟨⟨(R Z984 u81 81),Z4029,Z7540,(R Z984 u81 81)⟩,⟨Z1725,Z5347,Z1725,Z1725⟩,⟨Z2337,Z5864,Z2337,Z2337⟩,⟨Z3120,(R (R Z6807 u4 4) u68 68),Z3120,Z3120⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3399,Z6964,(R u75 (R u65 Z125 65) 75)⟩,⟨(R u96 Z1242 96),Z4888,Z7748,(R u96 Z1242 96)⟩,⟨Z1924,Z5466,Z1924,Z1924⟩,⟨(R u49 Z2500 49),Z6129,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u74 Z502 74),Z3620,Z7119,(R u74 Z502 74)⟩,⟨(R u32 Z1424 32),Z5056,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2067 112),Z5629,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z6440,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨Z740,Z3823,Z7452,Z740⟩,⟨(R u32 Z1581 32),Z5255,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u75 Z2234 75),Z5753,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3018,Z6708,Z3018,Z3018⟩⟩,⟨⟨Z1037,Z4233,Z7580,Z1037⟩,⟨Z1760,Z5372,Z1760,Z1760⟩,⟨(R u48 Z2359 48),(R (R Z5958 u4 4) u68 68),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R Z3153 u117 117),(R (R Z6838 u4 4) u68 68),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩⟩,⟨⟨⟨Z262,Z3463,Z6995,Z262⟩,⟨(R (R Z1305 u73 73) u81 81),Z4940,Z7779,(R (R Z1305 u73 73) u81 81)⟩,⟨(R u118 Z1962 118),Z5498,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6296,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R u75 Z556 75),Z3661,Z7142,(R u75 Z556 75)⟩,⟨Z1466,Z5083,Z1466,Z1466⟩,⟨(R Z2133 u73 73),Z5658,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z6528,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z3859,Z7488,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1633 32),Z5287,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2274 112),Z5781,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3044,(R (R Z6734 u4 4) u68 68),Z3044,Z3044⟩⟩,⟨⟨(R u85 Z1122 85),Z4493,Z7606,(R u85 Z1122 85)⟩,⟨Z1810,Z5391,Z1810,Z1810⟩,⟨Z2401,(R (R Z5992 u4 4) u68 68),Z2401,Z2401⟩,⟨(R Z3232 u55 55),(R (R Z6860 u4 4) u68 68),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩⟩,⟨⟨⟨Z300,Z3528,Z7019,Z300⟩,⟨Z1340,Z4966,Z7816,Z1340⟩,⟨Z2004,Z5547,Z2004,Z2004⟩,⟨Z2646,Z6351,Z2646,Z2646⟩⟩,⟨⟨Z621,Z3701,Z7398,Z621⟩,⟨(R u85 Z1510 85),Z5143,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2167,Z5701,Z2167,Z2167⟩,⟨(R u113 Z2930 113),Z6571,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z925,Z3881,Z7520,Z925⟩,⟨(R u96 Z1654 96),Z5328,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2312,Z5836,Z2312,Z2312⟩,⟨Z3086,(R (R Z6785 u4 4) u68 68),Z3086,Z3086⟩⟩,⟨⟨(R (R Z1171 u21 21) u55 55),Z4673,Z7694,(R (R Z1171 u21 21) u55 55)⟩,⟨Z1846,Z5411,Z1846,Z1846⟩,⟨(R u112 Z2433 112),(R (R Z6026 u4 4) u68 68),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6890,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3341,Z6949,(R u65 Z27 65)⟩,⟨(R u32 Z1212 32),Z4796,Z7732,(R u32 Z1212 32)⟩,⟨Z1887,Z5445,Z1887,Z1887⟩,⟨(R u112 Z2475 112),Z6091,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z377,Z3577,Z7087,Z377⟩,⟨Z1397,Z5006,Z1397,Z1397⟩,⟨(R u48 Z2038 48),Z5609,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R (R Z2705 u21 21) u54 54) u55 55),Z6398,(R (R (R Z2705 u21 21) u54 54) u55 55),(R (R (R Z2705 u21 21) u54 54) u55 55)⟩⟩,⟨⟨Z680,Z3767,Z7435,Z680⟩,⟨(R u96 Z1558 96),Z5197,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2218,Z5740,Z2218,Z2218⟩,⟨Z2989,Z6632,Z2989,Z2989⟩⟩,⟨⟨Z989,Z4129,Z7546,Z989⟩,⟨(R Z1735 u50 50),Z5354,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2341,Z5868,Z2341,Z2341⟩,⟨(R Z3130 u57 57),(R (R Z6811 u4 4) u68 68),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3436,Z6970,(R u75 (R u65 Z129 65) 75)⟩,⟨Z1255,Z4903,Z7756,Z1255⟩,⟨Z1946,Z5473,Z1946,Z1946⟩,⟨(R u113 Z2508 113),Z6134,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z3637,Z7125,(R u74 (R Z506 u73 73) 74)⟩,⟨(R u32 Z1431 32),Z5062,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2076 112),Z5637,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u119 Z2819 119),Z6498,(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨(R u75 Z761 75),Z3829,Z7459,(R u75 Z761 75)⟩,⟨(R u96 Z1601 96),Z5262,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2243 48),Z5764,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z6717 u4 4) u68 68),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z1041 u68 68),Z4293,Z7586,(R Z1041 u68 68)⟩,⟨Z1765,Z5376,Z1765,Z1765⟩,⟨(R u48 Z2363 48),(R (R Z5970 u4 4) u68 68),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3158,(R (R Z6842 u4 4) u68 68),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z272,Z3489,Z7001,Z272⟩,⟨Z1312,Z4945,Z7785,Z1312⟩,⟨(R u118 Z1970 118),Z5511,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u119 (R u113 Z2602 113) 119),Z6314,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z3668,Z7146,(R u75 (R Z560 u73 73) 75)⟩,⟨Z1482,Z5097,Z1482,Z1482⟩,⟨Z2138,Z5666,Z2138,Z2138⟩,⟨(R Z2865 u55 55),Z6536,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3866,Z7493,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 Z1642 32),Z5303,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2281 112),Z5786,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3048,(R (R Z6739 u4 4) u68 68),Z3048,Z3048⟩⟩,⟨⟨(R u85 Z1127 85),Z4512,Z7612,(R u85 Z1127 85)⟩,⟨Z1815,Z5396,Z1815,Z1815⟩,⟨(R u48 Z2405 48),(R (R Z5998 u4 4) u68 68),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u119 Z3248 119),(R (R Z6866 u4 4) u68 68),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨Z320,Z3534,Z7025,Z320⟩,⟨(R u74 Z1349 74),Z4970,Z7830,(R u74 Z1349 74)⟩,⟨Z2010,Z5576,Z2010,Z2010⟩,⟨(R (R Z2650 u50 50) u51 51),Z6359,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z634,Z3708,Z7403,Z634⟩,⟨(R u32 Z1520 32),Z5147,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u74 Z2172 74),Z5706,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u113 Z2937 113),Z6576,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z932 u81 81),Z3885,Z7524,(R Z932 u81 81)⟩,⟨(R u96 Z1658 96),Z5333,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2319,Z5849,Z2319,Z2319⟩,⟨Z3100,(R (R Z6791 u4 4) u68 68),Z3100,Z3100⟩⟩,⟨⟨(R u85 Z1175 85),Z4701,Z7699,(R u85 Z1175 85)⟩,⟨Z1856,Z5415,Z1856,Z1856⟩,⟨(R u112 Z2437 112),Z6044,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3317,Z6894,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3385,Z6953,(R u1 Z42 1)⟩,⟨(R u32 Z1219 32),Z4835,Z7738,(R u32 Z1219 32)⟩,⟨Z1894,Z5454,Z1894,Z1894⟩,⟨(R u112 Z2479 112),Z6098,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z403,Z3594,Z7097,Z403⟩,⟨(R u75 Z1405 75),Z5013,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u48 Z2045 48),Z5616,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u118 Z2775 118),Z6409,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R Z697 u10 10),Z3774,Z7442,(R Z697 u10 10)⟩,⟨(R u32 Z1573 32),Z5217,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u75 Z2225 75),Z5744,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z2995,Z6650,Z2995,Z2995⟩⟩,⟨⟨(R Z1010 u4 4),Z4153,Z7554,(R Z1010 u4 4)⟩,⟨Z1750,Z5360,Z1750,Z1750⟩,⟨Z2345,Z5872,Z2345,Z2345⟩,⟨Z3135,(R (R Z6817 u4 4) u68 68),Z3135,Z3135⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3446,Z6985,(R u1 Z201 1)⟩,⟨(R (R Z1280 u9 9) u57 57),Z4916,Z7767,(R (R Z1280 u9 9) u57 57)⟩,⟨(R u118 Z1953 118),Z5480,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u113 Z2518 113),Z6140,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z3644,Z7129,(R u74 (R Z510 u73 73) 74)⟩,⟨(R u96 Z1445 96),Z5066,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5646,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R u119 Z2823 119),Z6502,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R u75 Z768 75),Z3842,Z7471,(R u75 Z768 75)⟩,⟨(R u96 Z1605 96),Z5266,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2253 48),Z5773,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3030,(R (R Z6722 u4 4) u68 68),Z3030,Z3030⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4349,Z7590,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5381,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2377 112),(R (R Z5974 u4 4) u68 68),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3181,(R (R Z6848 u4 4) u68 68),Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z289,Z3498,Z7007,Z289⟩,⟨(R Z1328 u10 10),Z4953,Z7796,(R Z1328 u10 10)⟩,⟨Z1981,Z5520,Z1981,Z1981⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6324,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨(R (R (R Z586 u4 4) u10 10) u11 11),Z3677,Z7155,(R (R (R Z586 u4 4) u10 10) u11 11)⟩,⟨(R u85 Z1497 85),Z5124,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2150,Z5671,Z2150,Z2150⟩,⟨(R u119 Z2872 119),Z6545,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z897,Z3873,Z7499,Z897⟩,⟨(R u96 Z1646 96),Z5309,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2295,Z5813,Z2295,Z2295⟩,⟨Z3052,(R (R Z6745 u4 4) u68 68),Z3052,Z3052⟩⟩,⟨⟨(R u118 (R u85 Z1131 85) 118),Z4564,Z7622,(R u118 (R u85 Z1131 85) 118)⟩,⟨Z1820,Z5402,Z1820,Z1820⟩,⟨(R u48 Z2409 48),(R (R Z6004 u4 4) u68 68),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u119 Z3254 119),(R (R Z6872 u4 4) u68 68),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩,⟨⟨⟨Z333,Z3540,Z7068,Z333⟩,⟨Z1355,Z4979,Z7842,Z1355⟩,⟨Z2016,Z5586,Z2016,Z2016⟩,⟨Z2664,Z6364,Z2664,Z2664⟩⟩,⟨⟨(R Z644 u9 9),Z3721,Z7409,(R Z644 u9 9)⟩,⟨(R u32 Z1530 32),Z5160,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u74 Z2181 74),Z5713,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z2958,Z6596,Z2958,Z2958⟩⟩,⟨⟨Z941,Z3981,Z7530,Z941⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5337,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2329,Z5855,Z2329,Z2329⟩,⟨Z3105,(R (R Z6796 u4 4) u68 68),Z3105,Z3105⟩⟩,⟨⟨(R u85 Z1186 85),Z4732,Z7705,(R u85 Z1186 85)⟩,⟨(R Z1867 u68 68),Z5421,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u48 Z2461 48),Z6052,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3321,Z6900,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3393,Z6960,(R u65 Z68 65)⟩,⟨(R u96 Z1235 96),Z4859,Z7742,(R u96 Z1235 96)⟩,⟨(R Z1919 u69 69),Z5459,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u112 Z2483 112),Z6119,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R u74 Z498 74),Z3616,Z7101,(R u74 Z498 74)⟩,⟨(R u32 Z1414 32),Z5020,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2058 112),Z5620,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u118 Z2779 118),Z6416,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z721,Z3800,Z7446,Z721⟩,⟨(R u32 Z1577 32),Z5242,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u75 Z2230 75),Z5748,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z2999,Z6668,Z2999,Z2999⟩⟩,⟨⟨Z1019,Z4211,Z7565,Z1019⟩,⟨Z1755,Z5368,Z1755,Z1755⟩,⟨(R u48 Z2349 48),(R (R Z5954 u4 4) u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3144,(R (R Z6832 u4 4) u68 68),Z3144,Z3144⟩⟩⟩,⟨⟨⟨Z247,Z3456,Z6991,Z247⟩,⟨Z1293,Z4932,Z7773,Z1293⟩,⟨Z1957,Z5488,Z1957,Z1957⟩,⟨(R u113 Z2551 113),Z6160,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u75 Z546 75),Z3651,Z7136,(R u75 Z546 75)⟩,⟨(R u96 Z1452 96),Z5070,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2115,Z5653,Z2115,Z2115⟩,⟨(R u119 Z2833 119),Z6507,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z3854,Z7477,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1627 32),Z5271,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2260 48),Z5777,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3034,(R (R Z6728 u4 4) u68 68),Z3034,Z3034⟩⟩,⟨⟨Z1107,Z4404,Z7597,Z1107⟩,⟨Z1797,Z5385,Z1797,Z1797⟩,⟨(R u112 Z2387 112),(R (R Z5980 u4 4) u68 68),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3190,(R (R Z6854 u4 4) u68 68),Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3505,Z7013,(R Z295 u69 69)⟩,⟨(R u74 Z1336 74),Z4958,Z7805,(R u74 Z1336 74)⟩,⟨Z1995,Z5537,Z1995,Z1995⟩,⟨(R u113 Z2616 113),Z6344,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z3686,Z7162,(R u75 (R u74 Z594 74) 75)⟩,⟨(R u85 Z1503 85),Z5137,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R Z2162 u10 10),Z5693,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u113 Z2921 113),Z6562,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z908 u50 50),Z3877,Z7514,(R Z908 u50 50)⟩,⟨(R u96 Z1650 96),Z5318,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2307,Z5821,Z2307,Z2307⟩,⟨Z3075,(R (R Z6780 u4 4) u68 68),Z3075,Z3075⟩⟩,⟨⟨Z1154,Z4601,Z7688,Z1154⟩,⟨(R Z1840 u4 4),Z5407,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u112 Z2429 112),(R (R Z6018 u4 4) u68 68),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6883 u4 4) u68 68),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z346,Z3557,Z7073,Z346⟩,⟨Z1375,Z4983,Z1375,Z1375⟩,⟨(R u119 Z2020 119),Z5598,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2674,Z6372,Z2674,Z2674⟩⟩,⟨⟨Z660,Z3758,Z7414,Z660⟩,⟨(R u32 Z1534 32),Z5183,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2191,Z5719,Z2191,Z2191⟩,⟨(R (R Z2967 u50 50) u57 57),Z6605,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4007,Z7536,(R (R Z962 u3 3) u51 51)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5343,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2333,Z5860,Z2333,Z2333⟩,⟨Z3113,(R (R Z6800 u4 4) u68 68),Z3113,Z3113⟩⟩,⟨⟨(R u119 (R u85 Z1190 85) 119),Z4751,Z7712,(R u119 (R u85 Z1190 85) 119)⟩,⟨Z1871,Z5430,Z1871,Z1871⟩,⟨(R u48 Z2465 48),Z6069,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3326,Z6936,Z3326,Z3326⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41067 ok41067)
