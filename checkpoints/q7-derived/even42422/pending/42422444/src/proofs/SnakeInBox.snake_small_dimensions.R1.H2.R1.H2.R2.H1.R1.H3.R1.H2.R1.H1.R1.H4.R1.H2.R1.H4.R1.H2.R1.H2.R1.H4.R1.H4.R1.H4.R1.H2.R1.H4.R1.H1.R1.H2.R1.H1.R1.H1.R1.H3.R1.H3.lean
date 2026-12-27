import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s15602 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 1157562556744679498) (lf 2113540) (lf 2113540)) (lf 12684992669) (lf 9372022478413690945710) (lf 8043492070646436053020)) (node (node (lf 10182981059645553156100) (lf 1071934784021889038) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 44535523106831) (lf 2105597) (lf 8043618180232095678508)) (node (node (lf 1324087980348211239) (lf 130849803452438) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 14564384969) (lf 3522881) (lf 141296371154952)) (node (node (lf 8781505959783715651726) (lf 909820591136653354) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 2105565) (lf 3383707) (lf 141300800765978))) (node (node (node (lf 92369178460297) (lf 9126969352) (lf 92369178460297) (lf 92369178460297)) (lf 1056829) (lf 138554908508340) (lf 7896026204447548293148)) (node (node (lf 972878685320454280) (lf 891790797048430606) (lf 972878685320454280) (lf 972878685320454280)) (lf 8781650092566125265038) (lf 3482023) (lf 9298122879135705120814)) (node (node (lf 11342766217) (lf 11408850970) (lf 11342766217) (lf 11342766217)) (lf 122060556427466) (lf 3227987) (lf 1071945231396356108)) (node (node (lf 11363464596172608667668) (lf 966738) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 16040911015) (lf 8043555114444149587984) (lf 141298384912422))) (node (node (node (lf 112161730035853) (lf 137448081276936) (lf 112161730035853) (lf 112161730035853)) (lf 9445588753034933305504) (lf 68727731871803) (lf 9372026939125384740892)) (node (node (lf 85837127663781805736230924) (lf 13556596756) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 185823505580115) (lf 3424537) (lf 9372080996614564446262)) (node (node (lf 33538124898317) (lf 7453250307880231714852) (lf 33538124898317) (lf 33538124898317)) (lf 16980353243) (lf 3211631) (lf 1098966829294845966)) (node (node (lf 8120639541) (lf 111058593923146) (lf 8120639541) (lf 8120639541)) (lf 16040943819) (lf 6198817661073102192664) (lf 141298653642794))) (node (node (node (lf 26939175854089) (lf 765688907970199564) (lf 26939175854089) (lf 26939175854089)) (lf 1053962173398221003) (lf 9445872513900345000124) (lf 9297996769550045495326)) (node (node (lf 270365) (lf 1125990074983677974) (lf 270365) (lf 270365)) (lf 65426781003847) (lf 3195179) (lf 9298140911126400680014)) (node (node (lf 34637770743847) (lf 11140743206) (lf 34637770743847) (lf 34637770743847)) (lf 14967038159) (lf 3424633) (lf 141298384551958)) (node (lf 16845889723) (lf 1957999) (lf 9371765728147973521432) (lf 2105462)))) (node (node (node (node (lf 1409392645) (lf 1099009161767583854) (lf 1409392645) (lf 1409392645)) (lf 8523341883) (lf 1974449) (lf 9371657643955939688476)) (node (node (lf 1252030385236410391) (lf 9529671694) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 61028197556239) (lf 3195139) (lf 9150404811357684154414)) (node (node (lf 100617059377319) (lf 909817289648668698) (lf 100617059377319) (lf 100617059377319)) (lf 14564270233) (lf 3260743) (lf 891801246032773128)) (node (node (lf 3288702993) (lf 13288226886) (lf 3288702993) (lf 3288702993)) (lf 1777825) (lf 6420169578360718196752) (lf 17247944730))) (node (node (node (lf 900812294652559497) (lf 9127018504) (lf 900812294652559497) (lf 900812294652559497)) (lf 1564857) (lf 69826975031351) (lf 8043618171436002656284)) (node (node (lf 50031738740763) (lf 1071934784559497230) (lf 50031738740763) (lf 50031738740763)) (lf 7583965261) (lf 3244301) (lf 9372062977818008420398)) (node (node (lf 6789194545579406164104) (lf 671770) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 137453853434058) (lf 3391829) (lf 1125988426924900364)) (node (node (lf 16443187381) (lf 137454926381166) (lf 16443187381) (lf 16443187381)) (lf 16712081609) (lf 7895990169053459496976) (lf 141298385207334))) (node (node (node (lf 43432789811215) (lf 738667307118788620) (lf 43432789811215) (lf 43432789811215)) (lf 126457663258823) (lf 1702429936633724986) (lf 8043537107742221467678)) (node (node (lf 990895282853224588) (lf 966676) (lf 990895282853224588) (lf 990895282853224588)) (lf 51132995624981) (lf 3244315) (lf 9298086856935755857978)) (node (node (lf 11879686315) (lf 130852890460196) (lf 11879686315) (lf 11879686315)) (lf 16980353229) (lf 3342703) (lf 91270269943828)) (node (lf 12416639145) (lf 15772246187) (lf 6715326495137909162008) (lf 17248600134))) (node (node (node (lf 82209907356971112272592904) (lf 9395912716) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1679437) (lf 115457138711704186097745982) (lf 7896161313535881281566)) (node (node (lf 1319069) (lf 13288128534) (lf 1319069) (lf 1319069)) (lf 122060287959238) (lf 3326251) (lf 9371909876321398472788)) (node (node (lf 34637770711055) (lf 137450094542886) (lf 34637770711055) (lf 34637770711055)) (lf 14966972575) (lf 3187075) (lf 141300532297750)) (node (lf 4094124077) (lf 69826438094895) (lf 8043708241229526974488) (lf 108862456348742)))) (node (node (node (node (lf 13745036271621) (lf 134151224082548) (lf 13745036271621) (lf 13745036271621)) (lf 12819325103) (lf 68727597867061) (lf 8043555121041219354652)) (node (node (lf 13745439023113) (lf 765690007481827342) (lf 13745439023113) (lf 13745439023113)) (lf 131405532717255) (lf 3260675) (lf 9297996778346138517550)) (node (node (lf 126456052433063) (lf 1125990074983677978) (lf 126456052433063) (lf 126456052433063)) (lf 67626341195803) (lf 3244363) (lf 88519813808136)) (node (node (lf 11879702701) (lf 137452242026566) (lf 11879702701) (lf 11879702701)) (lf 1925351) (lf 6346391609265000529936) (lf 765703206922960934))) (node (node (node (lf 42334217707533) (lf 7453250292487068925960) (lf 42334217707533) (lf 42334217707533)) (lf 1548473) (lf 2039929) (lf 9371783744745506291740)) (node (node (lf 1270064576834289691) (lf 7919026196) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 14027448525) (lf 3490065) (lf 9371909858729212428340)) (node (node (lf 163831125229611) (lf 16778215450) (lf 163831125229611) (lf 163831125229611)) (lf 8389369947) (lf 3375457) (lf 747686058359308302)) (node (node (lf 1098981675520925860) (lf 909835981883523142) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 136355549855912) (lf 7600977371862391160848) (lf 891806195512819754))) (node (node (node (lf 1216014783430770703) (lf 76971317035020) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 13490512009) (lf 1135045110511911098) (lf 6862999530218191224862)) (node (node (lf 52228882915343) (lf 130849266352148) (lf 52228882915343) (lf 52228882915343)) (lf 12544308438262509879316) (lf 3375389) (lf 9298122885732774887482)) (node (node (lf 11879686309) (lf 909817290185850916) (lf 11879686309) (lf 11879686309)) (lf 8523604059) (lf 3506545) (lf 111061479538708)) (node (lf 12416524441) (lf 16980517037) (lf 7895918115857467949080) (lf 1056850))) (node (node (node (lf 7674566190327676371080) (lf 137448349712396) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 14027432139) (lf 9445881521099197104318) (lf 9371927861033094037534)) (node (node (lf 3020234789) (lf 16375513110) (lf 3020234789) (lf 3020234789)) (lf 122060287959238) (lf 3391797) (lf 9371927891819419615318)) (node (node (lf 96218744414351) (lf 130853293113386) (lf 96218744414351) (lf 96218744414351)) (lf 106390194915959185433296928) (lf 3309947) (lf 141303216979990)) (node (lf 8389107765) (lf 131407411798191) (lf 9372080980121890029592) (lf 108862456643654)))) (node (node (node (node (lf 22541666230281) (lf 76974940848136) (lf 22541666230281) (lf 22541666230281)) (lf 12819292319) (lf 136905641074869) (lf 8855220867485170778140)) (node (node (lf 101165808427144) (lf 130851414065166) (lf 101165808427144) (lf 101165808427144)) (lf 131405532717199) (lf 3326211) (lf 9298086850338686091310)) (node (node (lf 31338833174537) (lf 1071947978161569818) (lf 31338833174537) (lf 31338833174537)) (lf 67626072629275) (lf 3391821) (lf 747686058225090572)) (node (node (lf 1532085) (lf 13556957258) (lf 1532085) (lf 1532085)) (lf 1958119) (lf 8043492064049366286352) (lf 1157533967026012198))) (node (node (node (lf 112711552966797) (lf 9127477256) (lf 112711552966797) (lf 112711552966797)) (lf 2105529) (lf 1153058410180837560) (lf 8855419025868775440412)) (node (node (lf 51129237069845) (lf 11408850964) (lf 51129237069845) (lf 51129237069845)) (lf 14027432081) (lf 3277079) (lf 7896161326730020814902)) (node (node (lf 128655344107691) (lf 134148338384922) (lf 128655344107691) (lf 128655344107691)) (lf 8389369933) (lf 3490145) (lf 891801246435426318)) (node (node (lf 65424633159703) (lf 1126008766681727046) (lf 65424633159703) (lf 65424633159703)) (lf 2056427) (lf 6420169582758764707864) (lf 141298653347882))) (node (node (node (lf 927837191354318991) (lf 9395453964) (lf 927837191354318991) (lf 927837191354318991)) (lf 181424653697099) (lf 14020102025499227619388) (lf 7822257243650597011486)) (node (node (lf 122058542678175) (lf 134148203429910) (lf 122058542678175) (lf 122058542678175)) (lf 16376332501) (lf 3227943) (lf 9298140900131284402234)) (node (node (lf 12684992653) (lf 1125990074984349732) (lf 12684992653) (lf 12684992653)) (lf 14967070935) (lf 3277175) (lf 137449758998548)) (node (lf 67624059232283) (lf 138554573144236) (lf 9371657641756916432920) (lf 16375513121))) (node (node (node (lf 46731190542357) (lf 1071933684510769164) (lf 46731190542357) (lf 46731190542357)) (lf 13758980237) (lf 1056893) (lf 7896134297435675148328)) (node (node (lf 11544101029) (lf 1071965570347876374) (lf 11544101029) (lf 11544101029)) (lf 8120901717) (lf 3408193) (lf 725156514947497992)) (node (node (lf 131403384938639) (lf 7453376411968333201450) (lf 131403384938639) (lf 131403384938639)) (lf 2105567) (lf 3416479) (lf 141298384551962)) (node (lf 12685107381) (lf 9372026984762366017710) (lf 6862900449926877265948) (lf 1071967772794011722))))) (node (node (node (node (node (lf 872488965) (lf 141303216980050) (lf 872488965) (lf 872488965)) (lf 1564735) (lf 1974385) (lf 8855148809891132719132)) (node (node (lf 30238650343447) (lf 9529638926) (lf 30238650343447) (lf 30238650343447)) (lf 52232104534087) (lf 2105593) (lf 9298140892434703007788)) (node (node (lf 161631296618535) (lf 747687700647411738) (lf 161631296618535) (lf 161631296618535)) (lf 16711885015) (lf 3547567) (lf 747686057956655112)) (node (node (lf 8781505959783715618958) (lf 1071950177185185834) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1810593) (lf 3506559) (lf 17247649818))) (node (node (node (lf 109961364504713) (lf 74772293779464) (lf 109961364504713) (lf 109961364504713)) (lf 466993) (lf 69827109511255) (lf 9371765730346996776988)) (node (node (lf 32437673631771) (lf 909805195557945358) (lf 32437673631771) (lf 32437673631771)) (lf 5436465229) (lf 3514795) (lf 9371909855430677545006)) (node (node (lf 101716168319113) (lf 93463991631898) (lf 101716168319113) (lf 101716168319113)) (lf 137453853442267) (lf 3277139) (lf 1157555955514064908)) (node (node (lf 11363716799950966136852) (lf 16778215506) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 15503777959) (lf 7527055287578597376016) (lf 1071947981584711718))) (node (node (node (lf 918828892453732493) (lf 1071931485487513608) (lf 918828892453732493) (lf 918828892453732493)) (lf 179225630408775) (lf 69827243499579) (lf 9372080982320913285148)) (node (node (lf 103364831715468) (lf 671764) (lf 103364831715468) (lf 103364831715468)) (lf 185823505596499) (lf 3490073) (lf 8043681238323460374586)) (node (node (lf 90671650296583557193433100) (lf 108862657576996) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 14832853149) (lf 3244399) (lf 88520216461326)) (node (node (lf 3825541145) (lf 130849803452498) (lf 3825541145) (lf 3825541145)) (lf 16040943787) (lf 6346391613663047041048) (lf 1157562554597195818))) (node (node (node (lf 44531361898505) (lf 765688910386118668) (lf 44531361898505) (lf 44531361898505)) (lf 128656686547147) (lf 2089087) (lf 9371783745845017919518)) (node (node (lf 270361) (lf 11140382742) (lf 270361) (lf 270361)) (lf 47834326425623) (lf 3244331) (lf 9371927887421373104206)) (node (node (lf 25841409253391) (lf 130853024677926) (lf 25841409253391) (lf 25841409253391)) (lf 17114587351) (lf 3449251) (lf 141298653020182)) (node (lf 16845856939) (lf 69826572574799) (lf 7600896311467144855576) (lf 16778535034)))) (node (node (node (node (lf 2483134469) (lf 1157559260625666158) (lf 2483134469) (lf 2483134469)) (lf 8523341879) (lf 2007157) (lf 6862945485923151052828)) (node (node (lf 1252047977422454807) (lf 90169483231246) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 52232104501263) (lf 3219847) (lf 7600896323561772761134)) (node (node (lf 127005875364007) (lf 90165456699418) (lf 127005875364007) (lf 127005875364007)) (lf 16711884953) (lf 3293511) (lf 909815644542287880)) (node (node (lf 7583703085) (lf 130855172161606) (lf 7583703085) (lf 7583703085)) (lf 2105553) (lf 6862891436130552741904) (lf 141304022384666))) (node (node (node (lf 1155085) (lf 90169080578056) (lf 1155085) (lf 1155085)) (lf 1564849) (lf 1684415537923154006) (lf 8855274910680699322396)) (node (node (lf 1270046982769180699) (lf 180244) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 5436448785) (lf 3211535) (lf 9372080992216517935150)) (node (node (lf 1400875) (lf 15972810778) (lf 1400875) (lf 1400875)) (lf 1810525) (lf 3424597) (lf 88520215658510)) (node (node (lf 12685058213) (lf 16375529588) (lf 12685058213) (lf 12685058213)) (lf 16712081577) (lf 7896026197850478526480) (lf 1157562554328760358))) (node (node (node (lf 43433863553039) (lf 747674506507747340) (lf 43433863553039) (lf 43433863553039)) (lf 126458200129735) (lf 139105067032763) (lf 6862963501421172195358)) (node (node (lf 1302559) (lf 16778215444) (lf 1302559) (lf 1302559)) (lf 64327135158293) (lf 3277083) (lf 9371873833230728282170)) (node (node (lf 95119232770189) (lf 11006820388) (lf 95119232770189) (lf 95119232770189)) (lf 14832738461) (lf 3408241) (lf 1318932)) (node (lf 12416639129) (lf 16175161549) (lf 6862900447727854010392) (lf 13557309514))) (node (node (node (lf 82209907429036952849072140) (lf 130851279847436) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12249052440094493458444) (lf 115457138711701987074490430) (lf 8855419026968287068190)) (node (node (lf 1319065) (lf 13556596758) (lf 1319065) (lf 1319065)) (lf 122060287959238) (lf 3391789) (lf 9372026969911710318676)) (node (node (lf 61027123585063) (lf 108863060230186) (lf 61027123585063) (lf 61027123585063)) (lf 17114587295) (lf 3219847) (lf 111061479538710)) (node (lf 4094124061) (lf 1648386740367253550) (lf 7896161310237346398232) (lf 141300532396102)))) (node (node (node (node (lf 22541129293829) (lf 141303619698804) (lf 22541129293829) (lf 22541129293829)) (lf 12819325087) (lf 68727329169461) (lf 9297933718055750565916)) (node (node (lf 84628054252200188107210772) (lf 108861181181966) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 113813078204559) (lf 3285391) (lf 9371783754641110941742)) (node (node (lf 1384489) (lf 11140382746) (lf 1384489) (lf 1384489)) (lf 67626072694859) (lf 3260747) (lf 1125988426656464904)) (node (node (lf 11879702697) (lf 13556662346) (lf 11879702697) (lf 11879702697)) (lf 1917158) (lf 6862900443329807499280) (lf 1157518573862993958))) (node (node (node (lf 42334217805837) (lf 765686708946944008) (lf 42334217805837) (lf 42334217805837)) (lf 1548449) (lf 13872528070710125068344) (lf 8043699236229295472668)) (node (node (lf 1286173) (lf 213012) (lf 1286173) (lf 1286173)) (lf 14027448521) (lf 3178773) (lf 9372026952319524274228)) (node (node (lf 102816082665643) (lf 1098987168514752538) (lf 102816082665643) (lf 102816082665643)) (lf 6241869853) (lf 3408225) (lf 765700456868823054)) (node (node (lf 1499191) (lf 8781560015069509140550) (lf 1499191) (lf 1499191)) (lf 131956832010408) (lf 7896134284241535614992) (lf 1157533967294447658))) (node (node (node (lf 95668115996815) (lf 76973732954124) (lf 95668115996815) (lf 95668115996815)) (lf 14564270217) (lf 1144052309766652090) (lf 8043591150937750011934)) (node (node (lf 52231030431771) (lf 90162369609750) (lf 52231030431771) (lf 52231030431771)) (lf 12544308438262711230484) (lf 3391773) (lf 9371909862027747311674)) (node (node (lf 11879686285) (lf 9224281854147646013476) (lf 11879686285) (lf 11879686285)) (lf 6376087583) (lf 3539313) (lf 141303216979988)) (node (lf 16711622825) (lf 16174915757) (lf 8043492068447412797464) (lf 2105426))) (node (node (node (lf 7674638256168252850312) (lf 909804096046317580) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 114912724082829) (lf 1153061708313116862) (lf 9372026940224896368670)) (node (node (lf 2751766533) (lf 966678) (lf 2751766533) (lf 2751766533)) (lf 14899929286) (lf 3359035) (lf 9372026971011221946454)) (node (node (lf 105015105904783) (lf 134151828045866) (lf 105015105904783) (lf 105015105904783)) (lf 1827037) (lf 3342715) (lf 141303619682326)) (node (lf 4094009373) (lf 140203773452463) (lf 6198817663272125448220) (lf 141300532691014)))) (node (node (node (node (lf 40133852274697) (lf 7453115184498247565320) (lf 40133852274697) (lf 40133852274697)) (lf 17114325175) (lf 139104664330421) (lf 9371729701549977747484)) (node (node (lf 118757994471560) (lf 134149948997646) (lf 118757994471560) (lf 118757994471560)) (lf 131405532684431) (lf 3350935) (lf 9371873826633658515502)) (node (node (lf 101716168335525) (lf 1098969576328445978) (lf 101716168335525) (lf 101716168335525)) (lf 138003542139083) (lf 3457357) (lf 765700456734605324)) (node (node (lf 1532087) (lf 137452510462026) (lf 1532087) (lf 1532087)) (lf 1892551) (lf 7895963147455695224848) (lf 909818394999078950))) (node (node (node (lf 94568470151309) (lf 130851011411976) (lf 94568470151309) (lf 94568470151309)) (lf 1450145) (lf 2056315) (lf 9150566931048665137180)) (node (node (lf 33537051025421) (lf 909820588183601172) (lf 33537051025421) (lf 33537051025421)) (lf 50033618231379) (lf 3293463) (lf 9371900852629469298742)) (node (node (lf 128655344124075) (lf 91270471270436) (lf 128655344124075) (lf 128655344124075)) (lf 8389369885) (lf 3514795) (lf 909815644944941070)) (node (node (lf 104465954168998) (lf 1071965570885075014) (lf 104465954168998) (lf 104465954168998)) (lf 1925323) (lf 6862891440528599253016) (lf 1071950180607967274))) (node (node (node (lf 113261375897743) (lf 90169349013516) (lf 113261375897743) (lf 113261375897743)) (lf 181425459003467) (lf 114852675792889672658288700) (lf 8043618172535514284062)) (node (node (lf 999903581619609742) (lf 7919058966) (lf 999903581619609742) (lf 999903581619609742)) (lf 16376365269) (lf 3260711) (lf 9371927876426256826426)) (node (node (lf 6936768500368374268044) (lf 93469628776486) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14967070927) (lf 3309943) (lf 17247191062)) (node (lf 67624193450027) (lf 131957100478636) (lf 6862972505321892069400) (lf 16375619700))) (node (node (node (lf 46732801155093) (lf 76973733462028) (lf 46732801155093) (lf 46732801155093)) (lf 990906280989769868) (lf 1056889) (lf 9372026945722454507560)) (node (node (lf 12080971941) (lf 1126008766681628694) (lf 12080971941) (lf 12080971941)) (lf 5973385241) (lf 3440961) (lf 725157614459142152)) (node (node (lf 7010555477762724118670) (lf 891806190211219498) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1826977) (lf 3441021) (lf 141298653020186)) (node (lf 12685107373) (lf 8855513644349823500462) (lf 7526983236581629083676) (lf 1157555959674814538))))) (node (node (node (node (node (lf 1409359877) (lf 10805493842) (lf 1409359877) (lf 1409359877)) (lf 4228341815) (lf 1657395039200477232) (lf 9150296715071022415900)) (node (node (lf 47830836387863) (lf 78070828679182) (lf 47830836387863) (lf 47830836387863)) (lf 61028197556295) (lf 2105585) (lf 9372026947921477763116)) (node (node (lf 161631833489447) (lf 11006148634) (lf 161631833489447) (lf 161631833489447)) (lf 16711885013) (lf 3211591) (lf 765700456466169864)) (node (node (lf 8781505959233624260750) (lf 93466407878698) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1777873) (lf 7895891089861657165840) (lf 141303216979994))) (node (node (node (lf 109962438246537) (lf 9126985736) (lf 109962438246537) (lf 109962438246537)) (lf 96718788214909369626001440) (lf 69827109511223) (lf 7527109337371195686940)) (node (node (lf 50029859676187) (lf 1071934784022396942) (lf 50029859676187) (lf 50029859676187)) (lf 7583965263) (lf 3547567) (lf 9371927869829187059758)) (node (node (lf 12416524453) (lf 13288128538) (lf 12416524453) (lf 12416524453)) (lf 1126021967399051466) (lf 3293523) (lf 1098966829160628236)) (node (node (lf 93091568025198314593222676) (lf 134156391448686) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 16712081639) (lf 7600842263873569800208) (lf 1157555957258895398))) (node (node (node (lf 1171471) (lf 74774710206472) (lf 1171471) (lf 1171471)) (lf 179226167279687) (lf 1702429936701104218) (lf 7379454321087469649950)) (node (node (lf 120958896832669) (lf 15972810772) (lf 120958896832669) (lf 120958896832669)) (lf 1744981) (lf 3522841) (lf 8043699252721969889338)) (node (node (lf 11068316686594672508940) (lf 111061680865316) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 14832804045) (lf 3285391) (lf 10804707348)) (node (node (lf 8120639529) (lf 1126030756914511954) (lf 8120639529) (lf 8120639529)) (lf 16846250187) (lf 6420178589958019465240) (lf 13288128545))) (node (node (node (lf 44531361882121) (lf 108861046964236) (lf 44531361882121) (lf 44531361882121)) (lf 128657491853515) (lf 69827243729007) (lf 7600977379558972555294)) (node (node (lf 270353) (lf 11408850966) (lf 270353) (lf 270353)) (lf 65426781003799) (lf 3260715) (lf 9298239990318203011150)) (node (node (lf 61026049810471) (lf 134151559610406) (lf 61026049810471) (lf 61026049810471)) (lf 14967038111) (lf 3473785) (lf 1318934)) (node (lf 1126004373065261226) (lf 69826572574767) (lf 8043618169236979400728) (lf 17249026170)))) (node (node (node (node (lf 2483200005) (lf 141303217045614) (lf 2483200005) (lf 2483200005)) (lf 8523341855) (lf 8389599349) (lf 8043537106642709839900)) (node (node (lf 1252047979033067543) (lf 91268994875406) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 61028197523471) (lf 3227907) (lf 8043618181331607306286)) (node (node (lf 126455515512999) (lf 1071946878649925658) (lf 126455515512999) (lf 126455515512999)) (lf 1794139) (lf 3342663) (lf 88519813513224)) (node (node (lf 7583703081) (lf 134153707094086) (lf 7583703081) (lf 7583703081)) (lf 1712289) (lf 7600761199080276983824) (lf 11007172644))) (node (node (node (lf 24740957921293) (lf 91268592222216) (lf 24740957921293) (lf 24740957921293)) (lf 1564833) (lf 1684412239320891446) (lf 9150422815860589019164)) (node (node (lf 1270064574955225115) (lf 111055640641556) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 7583965257) (lf 3244303) (lf 9371765743541136310324)) (node (node (lf 163830319906859) (lf 16375513114) (lf 163830319906859) (lf 163830319906859)) (lf 6241869909) (lf 3539285) (lf 88520215674894)) (node (node (lf 16443220149) (lf 137455329034356) (lf 16443220149) (lf 16443220149)) (lf 16711753897) (lf 8043618164838932889616) (lf 11409825834))) (node (node (node (lf 43433863667727) (lf 9395404812) (lf 43433863667727) (lf 43433863667727)) (lf 126458200178887) (lf 1144052860663447770) (lf 8043555122140730982430)) (node (node (lf 17044242358287) (lf 111056177938452) (lf 17044242358287) (lf 17044242358287)) (lf 12544200349672429731860) (lf 3293467) (lf 8043735281518988918842)) (node (node (lf 11611234469) (lf 137449960325156) (lf 11611234469) (lf 11611234469)) (lf 16980353181) (lf 3457393) (lf 2105364)) (node (lf 12416622761) (lf 16175161517) (lf 7526983234382605828120) (lf 671777))) (node (node (node (lf 82209907429036952849055752) (lf 134149814779916) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12249052440094493458444) (lf 140204578693311) (lf 9150566932148176764958)) (node (node (lf 1319057) (lf 671766) (lf 1319057) (lf 1319057)) (lf 14899937495) (lf 3457325) (lf 9372081013107238862932)) (node (node (lf 61026049777679) (lf 111062083518506) (lf 61026049777679) (lf 61026049777679)) (lf 761937) (lf 3244411) (lf 10805198870)) (node (lf 8389107771) (lf 1648379043718479918) (lf 8043735262827291246616) (lf 1071965573770756166)))) (node (node (node (node (lf 40133315338245) (lf 1126034058066739316) (lf 40133315338245) (lf 40133315338245)) (lf 17114325179) (lf 139104933028053) (lf 7527055294175667142684)) (node (node (lf 84628054252200188107210760) (lf 111060204470286) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 131406606491851) (lf 3293443) (lf 7896134300734210031662)) (node (node (lf 22542605918217) (lf 891803990382395418) (lf 22542605918217) (lf 22542605918217)) (lf 50033349713947) (lf 3293515) (lf 725157614727577612)) (node (node (lf 11879686313) (lf 130855440597066) (lf 11879686313) (lf 11879686313)) (lf 958501) (lf 7526983229984559317008) (lf 17248337958))) (node (node (node (lf 9887652997286160605188) (lf 108860778528776) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 2105533) (lf 16712114393) (lf 7896134290838605381660)) (node (node (lf 15944730714125) (lf 11006148628) (lf 15944730714125) (lf 15944730714125)) (lf 14027432137) (lf 3277077) (lf 9371846809433940754486)) (node (node (lf 102266259734699) (lf 1126008766681628698) (lf 102266259734699) (lf 102266259734699)) (lf 6241820749) (lf 3440993) (lf 10805690382)) (node (node (lf 31339772698647) (lf 9224281872839343685702) (lf 31339772698647) (lf 31339772698647)) (lf 136354878521512) (lf 9372026932528314974224) (lf 909820594022334506))) (node (node (node (lf 113260302041231) (lf 9395421196) (lf 113260302041231) (lf 113260302041231)) (lf 972891882211819656) (lf 2072701) (lf 7896026205547059920926)) (node (node (lf 104464343359630) (lf 213014) (lf 104464343359630) (lf 104464343359630)) (lf 14765719765) (lf 3473693) (lf 8855419042361449857082)) (node (node (lf 12684992677) (lf 1071946878650302500) (lf 12684992677) (lf 12684992677)) (lf 8523604055) (lf 3211639) (lf 141303619682324)) (node (lf 16711622809) (lf 16980222125) (lf 9150296712871999160344) (lf 15973228654))) (node (node (node (lf 15944596496389) (lf 9002920912068589207564) (lf 15944596496389) (lf 15944596496389)) (lf 14832738507) (lf 2105473) (lf 9371765736944066543656)) (node (node (lf 3020201989) (lf 16778215446) (lf 3020201989) (lf 3020201989)) (lf 5973401685) (lf 3350935) (lf 9372063014101892137072)) (node (node (lf 131403384971407) (lf 11409473578) (lf 131403384971407) (lf 131403384971407)) (lf 1827033) (lf 3375485) (lf 10805493782)) (node (lf 8389107757) (lf 131407143362735) (lf 6346391615862070296604) (lf 1157562556476244038)))) (node (node (node (node (lf 40134926082057) (lf 630578720125583368) (lf 40134926082057) (lf 40134926082057)) (lf 12819226783) (lf 138555110105300) (lf 6862999529118679597084)) (node (node (lf 118759605141657) (lf 9530425358) (lf 118759605141657) (lf 118759605141657)) (lf 8781650092566125297862) (lf 3416479) (lf 8855401021365870575662)) (node (node (lf 92919941079177) (lf 91267384262682) (lf 92919941079177) (lf 92919941079177)) (lf 138003676356811) (lf 3490125) (lf 10805673996)) (node (node (lf 12483739828) (lf 15972810834) (lf 12483739828) (lf 12483739828)) (lf 1892519) (lf 6420241635954756255760) (lf 1157536166049300518))) (node (node (node (lf 112160656195725) (lf 134149546344456) (lf 112160656195725) (lf 112160656195725)) (lf 2105521) (lf 69827377979483) (lf 9298140883638609985564)) (node (node (lf 51129237069837) (lf 93463991631892) (lf 51129237069837) (lf 51129237069837)) (lf 1522266157846528083) (lf 3326231) (lf 9372026953419035902006)) (node (node (lf 1417261) (lf 7453232293481722200100) (lf 1417261) (lf 1417261)) (lf 14832853205) (lf 3539297) (lf 88520216166414)) (node (node (lf 3825655861) (lf 9224444002425929318470) (lf 3825655861) (lf 3825655861)) (lf 1925291) (lf 7600761203478323494936) (lf 1157555957527330858))) (node (node (node (lf 1187857) (lf 91268860657676) (lf 1187857) (lf 1187857)) (lf 181425459019851) (lf 14020102025498824769596) (lf 8855274911780210950174)) (node (node (lf 1318945) (lf 11006148630) (lf 1318945) (lf 1318945)) (lf 134155184308437) (lf 3309863) (lf 8043744299713359953998)) (node (node (lf 1433647) (lf 108862791794726) (lf 1433647) (lf 1433647)) (lf 17114587355) (lf 3342711) (lf 90170758299670)) (node (lf 67623924883483) (lf 138554170245292) (lf 7600842268271616311320) (lf 17248977012))) (node (node (node (lf 46731190509573) (lf 738668406630416398) (lf 46731190509573) (lf 46731190509573)) (lf 1695823) (lf 1056881) (lf 7527055302971760164908)) (node (node (lf 12081004709) (lf 130849266352150) (lf 12081004709) (lf 12081004709)) (lf 5973286937) (lf 3473729) (lf 88519813005320)) (node (node (lf 8781505959783715651750) (lf 9224263843047671382058) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1810649) (lf 3473789) (lf 1318938)) (node (lf 12685058205) (lf 9372026984762365821102) (lf 7600770212876601507868) (lf 1098989370558283850))))) (node (node (node (node (node (lf 2483101701) (lf 17247944786) (lf 2483101701) (lf 2483101701)) (lf 4228341791) (lf 1974511) (lf 9297870667660967264284)) (node (node (lf 47832447000599) (lf 738668406630465550) (lf 47832447000599) (lf 47832447000599)) (lf 43435743043599) (lf 3162371) (lf 7896026214343152943150)) (node (node (lf 161631833538599) (lf 891802890870751258) (lf 161631833538599) (lf 161631833538599)) (lf 16711885001) (lf 3227975) (lf 10805641224)) (node (node (lf 3288719377) (lf 111063962566726) (lf 3288719377) (lf 3288719377)) (lf 2105561) (lf 5829873768000938803216) (lf 141303619682330))) (node (node (node (lf 109962438312073) (lf 74772293795848) (lf 109962438312073) (lf 109962438312073)) (lf 1564861) (lf 66528440148023) (lf 7822257242551085383708)) (node (node (lf 50031738724379) (lf 78073245089806) (lf 50031738724379) (lf 50031738724379)) (lf 5436465169) (lf 3383707) (lf 9372026949020989390894)) (node (node (lf 11342749833) (lf 13556596762) (lf 11342749833) (lf 11342749833)) (lf 137453719216330) (lf 3342675) (lf 1157559254048997388)) (node (node (lf 12416622757) (lf 15972876398) (lf 12416622757) (lf 12416622757)) (lf 15503794345) (lf 7822203192758487072784) (lf 1157559255793827878))) (node (node (node (lf 25840603766799) (lf 78074720927756) (lf 25840603766799) (lf 25840603766799)) (lf 179226167328839) (lf 1702428837122097210) (lf 7895963155152276619294)) (node (node (lf 990895282853224588) (lf 16375513108) (lf 990895282853224588) (lf 990895282853224588)) (lf 48933972369429) (lf 3195163) (lf 8043708259921224646714)) (node (node (lf 11068316686594672459788) (lf 11006525476) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 14832803997) (lf 3309935) (lf 90170758299668)) (node (lf 8120639513) (lf 16846250155) (lf 6641539518842936737816) (lf 13288874054))) (node (node (node (lf 82208726765350394861289480) (lf 111060070252556) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 128657491869899) (lf 115457138711704186634616894) (lf 8043699237328807100446)) (node (node (lf 1319071) (lf 93463991631894) (lf 1319071) (lf 1319071)) (lf 65426780905495) (lf 3309867) (lf 9372081009808703979598)) (node (node (lf 61026049810447) (lf 11141038118) (lf 61026049810447) (lf 61026049810447)) (lf 17114587343) (lf 3506553) (lf 108862456250390)) (node (lf 4094124085) (lf 62129856700463) (lf 7896134288639582126104) (lf 909835987185123398)))) (node (node (node (node (lf 1122313) (lf 1157562559160598638) (lf 1122313) (lf 1122313)) (lf 12819325111) (lf 68727597867093) (lf 6862963500321660567580)) (node (node (lf 1252047979033116695) (lf 93468018163726) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 114912858300559) (lf 3252619) (lf 8855274920576303972398)) (node (node (lf 126456052383911) (lf 90167872618522) (lf 126456052383911) (lf 126456052383911)) (lf 67626206978075) (lf 3195211) (lf 1071945231127920648)) (node (node (lf 7583703057) (lf 13288521798) (lf 7583703057) (lf 7583703057)) (lf 9445732885817342951584) (lf 8043483056850111528976) (lf 17248321572))) (node (node (node (lf 42333143965709) (lf 93467615510536) (lf 42333143965709) (lf 42333143965709)) (lf 2105535) (lf 1684415537855774774) (lf 9297996768450533867548)) (node (node (lf 1270064576834273307) (lf 130849265860628) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 7583965201) (lf 3440913) (lf 8043618184630142189620)) (node (node (lf 163831125213227) (lf 966682) (lf 163831125213227) (lf 163831125213227)) (lf 6241869901) (lf 3318163) (lf 141296773808142)) (node (node (lf 16443154597) (lf 16778215542) (lf 16443154597) (lf 16443154597)) (lf 136355549855944) (lf 8043681215233716191248) (lf 17248370730))) (node (node (node (lf 1216014783430656015) (lf 909804095509004300) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 1646665) (lf 1144052860663447738) (lf 7379481342685233922078)) (node (node (lf 52228882915351) (lf 1071967769371164692) (lf 52228882915351) (lf 52228882915351)) (lf 102762974726248130400632852) (lf 3326235) (lf 8043744288718243676218)) (node (node (lf 11611234445) (lf 891802891676336164) (lf 11611234445) (lf 11611234445)) (lf 6376087639) (lf 3482023) (lf 108862456250388)) (node (lf 16711622837) (lf 16980517069) (lf 7822131139562495524888) (lf 1318994))) (node (node (node (lf 79724190736521) (lf 9396207628) (lf 79724190736521) (lf 79724190736521)) (lf 1495245659191222284) (lf 1153061709118423230) (lf 9298140884738121613342)) (node (node (lf 1351717) (lf 15972810774) (lf 1351717) (lf 1351717)) (lf 14497276102) (lf 3506477) (lf 9298140915524447191126)) (node (node (lf 97318524510351) (lf 11409178666) (lf 97318524510351) (lf 97318524510351)) (lf 1056861) (lf 3277179) (lf 17247649814)) (node (lf 4094074909) (lf 1648386740299874350) (lf 9372026936926361485336) (lf 1157555959406379078)))) (node (node (node (node (lf 22541666164741) (lf 141304022384758) (lf 22541666164741) (lf 22541666164741)) (lf 12819292335) (lf 139104933028021) (lf 7600842270470639566876)) (node (node (lf 84628054252200188107194376) (lf 9530130446) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 122609439694991) (lf 3318163) (lf 8043708253324154880046)) (node (node (lf 26940786663433) (lf 91264968343578) (lf 26940786663433) (lf 26940786663433)) (lf 67626072694811) (lf 3342667) (lf 88520081440780)) (node (node (lf 1499317) (lf 134153975529546) (lf 1499317) (lf 1499317)) (lf 23891705892) (lf 7895918111459421437968) (lf 891803996489564198))) (node (node (node (lf 112711552868493) (lf 111059801817096) (lf 112711552868493) (lf 112711552868493)) (lf 1515681) (lf 16712114361) (lf 8043735265026314502172)) (node (node (lf 33537051025429) (lf 11140382740) (lf 33537051025429) (lf 33537051025429)) (lf 16174948557) (lf 3211543) (lf 9371864823832450269238)) (node (node (lf 128654538801323) (lf 1099009158747635738) (lf 128654538801323) (lf 128654538801323)) (lf 8389369941) (lf 3473761) (lf 17248141326)) (node (node (lf 34638307581975) (lf 1071965570347974726) (lf 34638307581975) (lf 34638307581975)) (lf 1958123) (lf 5829873772398985314328) (lf 1157536166317735978))) (node (node (node (lf 113261375783055) (lf 76971317051404) (lf 113261375783055) (lf 113261375783055)) (lf 1663051) (lf 14020102025499227619420) (lf 7527109338470707314718)) (node (node (lf 122056529404046) (lf 5503139862) (lf 122056529404046) (lf 122056529404046)) (lf 134155184308437) (lf 3211559) (lf 9150566947541339553850)) (node (node (lf 11611185293) (lf 1125990074984054820) (lf 11611185293) (lf 11611185293)) (lf 8523603999) (lf 3252619) (lf 17247944724)) (node (lf 1531963) (lf 138554573144268) (lf 9297870665461944008728) (lf 17248927854))) (node (node (node (lf 29139004497941) (lf 9224281840953506480140) (lf 29139004497941) (lf 29139004497941)) (lf 121509793849485) (lf 1056895) (lf 8043618178033072422952)) (node (node (lf 99517413531813) (lf 108857154650134) (lf 99517413531813) (lf 99517413531813)) (lf 5973385289) (lf 3375425) (lf 9372081028500401651824)) (node (node (lf 105015105872015) (lf 137450362978346) (lf 105015105872015) (lf 105015105872015)) (lf 1827025) (lf 3391869) (lf 17247944726)) (node (lf 8389107741) (lf 9372026984762366017742) (lf 6641539521041959993372) (lf 141300800831562)))) (node (node (node (node (lf 110512261243017) (lf 78074452492296) (lf 110512261243017) (lf 110512261243017)) (lf 17114325167) (lf 138555110105268) (lf 8043591149838238384156)) (node (node (lf 972878685320454280) (lf 137448483930126) (lf 972878685320454280) (lf 972878685320454280)) (lf 8191291231262545068174) (lf 3449251) (lf 9150548926545760272430)) (node (node (lf 11342766245) (lf 1125991174495322138) (lf 11342766245) (lf 11342766245)) (lf 1126021967399051466) (lf 3195219) (lf 891801246301208588)) (node (node (lf 1482805) (lf 16375513170) (lf 1482805) (lf 1482805)) (lf 16040911047) (lf 7600833256674315042832) (lf 91270270304294))) (node (node (node (lf 112161729937549) (lf 9127772168) (lf 112161729937549) (lf 112161729937549)) (lf 2105505) (lf 69827377979451) (lf 9371927859933582409756)) (node (node (lf 51131384569883) (lf 13288128532) (lf 51131384569883) (lf 51131384569883)) (lf 185823237144659) (lf 3408153) (lf 9372062982216054931510)) (node (node (lf 24741897609229) (lf 93469494558756) (lf 24741897609229) (lf 24741897609229)) (lf 14832853197) (lf 3424613) (lf 1071945231530573838)) (node (node (lf 3825639449) (lf 1071967769371230282) (lf 3825639449) (lf 3825639449)) (lf 16846282987) (lf 8043483061248158040088) (lf 1098971778372239402))) (node (node (node (lf 9346855575561) (lf 93467883945996) (lf 9346855575561) (lf 9346855575561)) (lf 120410416455883) (lf 16980599029) (lf 9150422816960100646942)) (node (node (lf 270367) (lf 90167872618518) (lf 270367) (lf 270367)) (lf 1761367) (lf 3326247) (lf 8855419053356566134862)) (node (node (lf 61026184060967) (lf 111061815083046) (lf 61026184060967) (lf 61026184060967)) (lf 14967070879) (lf 3408249) (lf 141298250317846)) (node (lf 11585104751533025091626) (lf 138554572898476) (lf 8043564126041450856472) (lf 1319030))) (node (node (node (lf 10182981046451145187332) (lf 9529622542) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 44535523139655) (lf 2105599) (lf 9371765739143089799212)) (node (node (lf 1368103) (lf 7919517718) (lf 1368103) (lf 1368103)) (lf 8120901657) (lf 3506497) (lf 88519813021704)) (node (node (lf 8781442908838841073806) (lf 9002920928561263624234) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1810641) (lf 3359103) (lf 141300532297754)) (node (lf 16980091061) (lf 9372026984762097385646) (lf 7822131141761518780444) (lf 141300801126474))))))
set_option maxRecDepth 524288 in
private def p15602 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x18403180e5008a001400380cd020202241148231046e176c04d85b70b8207340e481d30b8e17242ea847b013e02ac263848b096e022c062832b06860d1c2e985cf069e080a04fc2050341026e11b800f0135022608080cd0022004c0308063000a000c003800f013203542db85c101d20224113809f018a0d1c1a5834d0b9e17342eb88b501ee170c0fa81c0837b03a41a580398072031a04fc089044e0334008800f00060014072806300c2040404c80d50b6e03a42e380c506560d0c1a3834b069a174c2e785cd0bae027c23c8413037a110422d857b0afa127c250852b0a360b4418a826a84070bd415d8371059a14cc0f8c5790a5106f610185cb0156083c10a84c70b92176424581bd08ee12dc112808b09fe0bd41aa811b894614e41b8409f866a022410180d5001e000c0728063002200540668101013208840f385cb0156083c10a8211098e17242ec809f0916012c25b808b05ea0d5421483710a6214cc253849d0afe1464233826b063228aa044c0cd0022003c003800300c601840098101013203542db80e90b8202240fe80c506960d3408d85cd0bae170c0fa84ee83830cd40e0411b83fa065407b811a8113003c0038003000a03940318061002600440668101013203542e085b70b8e02240f8820101fa22d20f8c0e9018a09041a5834d032a17342eb85c303e213be19c81c1828e09bc277853b0a3906962c0857e81130014003847508fe120424185d90bae17540f8841103820694278849d09f20894104820b0156022426380d78ad612da06ac00f0022040404c804501ce035406b821d044e0dcc1b480c50b711e3e4ab831512a506860f381bd044a1e3c0d045bd8af213c22dcc5b9009616f23c7c4f10af213e2322c0b109931484184c5570991046e3c7878d0481040608080cd002a00440098045000a000c003800f12b20c2411485db0c8a1704424811b1095191611b809a8613256408080cd0022004c0028003000e003c18480990b82212408f884a8bd30ee41ee45e387720f6a04dc1d1013512e61e383928613011407380d50612029c25c45df87460e4a04cc0eb013112e6116804501ae08741ba835f06d212e42ef804b0bd1176e07380d4861308b402280d7042608741ba83690972178c02585da81371914184809a945b001445b47918f221e4c120464f873a0e4a2e2c0051181027e327809f0b892566059805d0076055c00280071169214e265854509c913ce1df83a10725027e0758309013d12e6075809e895712ac2b5850e8927096c235c5110a4111162978570836f06d42834101802600440668101036d0dbe1cf839283bf0f241c941b78006001425c8852836b155c25641698792099a080c0130022033425c836f01660184072805d020205740b68169009613cc4ac81df000a000c515825d03d6143c289848b092612dc2b7808b011206d40db8a2d094e11142bf847706aa11aa0efc01101ca097400280030a1e144c2458493096e132c0ef49598632004c00884b900ba001c01d895909ed28c612185050916143c12c495982962564517c3c7145d13de00288b889e702cc00384f683bf02c404481eb03be06dc2c084f2897306e425c4a2f83c604ea4a0c3bf072504060098011019a04040dc836f0166017401d814f12e913de01d803d029e2502268c47708d506de26884f7036d28b623c833b044a030427c857909a51b9e112854d0a9e13f20dbc6e7036d25060ab8279128128ae05884cb0926144c12e4a298a4215b62ab856c93c7052c01d44b9811212e424984db020906de0da81b70449276e4f1825a86df0dbc00984d582c6276c096436f80c203940028003000e07cc1b780c109aa1284276814686df0334008801302c604040da81b703e6001c00180e500c20dbc11284f9093a13ac0a346e786de0302080c1010112136c372c54509710f96242848108fe1b9c1f286e4944f0e041bc832289c70c5c50844df81fe1214240847f07020de411e822f09c60efc226844f03c6137c1fb83f902f60a641904a258a5e142a26fc39909c5126e26f82c30936149a511c0091443282c00089ed0991287e24d84e8943b139c24ac001092e125250dc25d13c604c250cc49b09bd285e26f82470936143250ac48509060ebc1d8824f0226090c081850b0a5e1372509c399072528461708a0f848e0b0c506c5050ad6147a288c5570a21138e240847f0772138c2264a03872a1e3a4ffc2d70d75138e27187d387720e4a271c7d30772120423f844f03c60e041bc83210fae0c342428481047a08d41eb83d904f2056c07789ff09c60e6c24787e10f92148417082c28ad312142408a02896715a42594a0b816a02ba504c52f0a49281e09983d8940b15142914a03829a0f62500c25f07ad27fe242848107b204f43c7814d0f5e27f60b2812c93f705b408349f9901a0a143f94081816a002404049f7870e0e0416e49f587360a724f9c48509020f5a4f8c25b13df000428889ed8aae12324f5c06f00ad27a609e83d88d5310a435449e7890612040d7841e93cb278412e49e389ce2786297851493bf0a144eec25d048e276428749db89c2122c26b810293b315ac28249d78aae138a4eac7850ff60c5440149d3820e123c26c46df8dc60f9436f49d189c2273e2b584d6939b0a1412349cb8ee205943b149c982ca04c24e3c28504b9) (q (ReplayFast.packedGroup 6 0xffc22dc48108fe1b1c365843d0d91104623f80c50d4a110434943e98902203c17c83e887ff0e2c1bc83a107460a721f4c68d087a1a421f3c681087e1a0a04fc9db025d021612b838106f20c9412d8259066e0214007c3e907ce003a042c485013e0f8c34786190886021219bc7850632203a17cc78503ba203a16ec5a30b6201342ca42d3874605f215ac0cd055b014400089ed09590a9e34486a90d3d07d615a833f071d057e1db8400818b120423f823f070208d40af80c50c85057e034848108fe0e1c1c082dd0dda1d3403c815e838b05c409d416b8a7612c2035c18f055e01aa0afc1c50be1052e1cd824c828f0e6c3e940d581aa18fc31880a90c11035606a8663014a1b6a09ac3bd02530e6c1c940e1890a12041de83d881b71b9c20240d5814e028c338409f88fe027c30d40c98f561de43c980c183ba04ba04fc48108fe1aac35283370d250216053878a802b0774349400f890a11fc1c0823f046a003c00a80c90c81005623f8485070e08fc11c8015013a17ba00ac47f090a08bc1bc8015047e036433983870109025624f852b05a5021604282ed0de5005600a849d013e102c242847f012a27dc375409f890a11fc00a849d0aee120437b81f7067611d422e409588fe12142bb84810dee07dc19d84830dea11d4207845c802b11fc24280e109061bd423a8387070212fc2af81c50bde0bfc0e3809300f20354375400f890211fc24286f709061bd401581c50bde038c17f81c7001e1acc04a8015070208fc11a80c4812b121423f81c50bde019c33980850de60e1c1bc82ec801f003c11c8235065606c4034c4830902051a033c379047e08bc06c40158c820cec03b80c1055a024a007c47f090a07142f7800f09021bdc24186f5070208fc11a80150d661044033875500ee03143204067838a003c23f84850bde0be400ac48508fe0de411f822f032e007c06c80830ce5003e11e822f001e01a400a806703060e7c039c3c30725019e00781c500ce01bc128802280cf003c0348129077a15a200ac00f00d204ac3b0847f0906121437a81c50bde071c071802b09021bdc23a86a700e61dc40b6816b02be1cbc033812901de052c34281f5002901ce242847f073e027a034c761090a11fc3b180690e5e01cc35389cb05360b42039c7610ec601a4397847f090a08f4117817d05360e7c2334069890a11fc11e822f008a058c0bd86a6801f1d84242847f047a08bc034872f001e05ec1ff8762801f11fc24184850dea07142f781c705fe038c24086f708ea0e1c1c08073001e025426184a30ace10cc205840f05ae1baa039c47f090a0de4117823f00d2036c339872f0ed21d841c5823d00e604d42da815d030601241cc8a1480d31d843b4845b02ba01a4094848b029605d407c87710226040c26c848f0a860faa034c04508fe120c24286f5038a17bc0e382ff01c600ac007806f012a16d401080230982044c127849f020612bc26e8069092e0a9c2858242891708bc11e817d02ba1d843b4848508fe0e6450a827d08cf0edc1fb445b8ec211fc24286a700ce04d44e58399030f0edc1fc4067808a11fc24184850dea07142f781c705fe038c015800f00de02542da84c1030e127c2578066826b04a40a580fd033204d2094c7010ec2121423f823d047204a43af81150cf50ffe0b186a687fb059c3d243df8a76130a1d3c7990f6605943f740c183ee03021b6c7a70ee608e411781bb102606e400f436787320fe21a7c56b0aa90d361b8843300c214d21a5c48509060e7409083b0868f089427d849f0ac210ca195c48509060e7408f83b085f3120c240841e855b134c2bc84be844712842a641c5870e08fc11c809c81ab10cc20582dc803f11fc24186bf070e0e0400f82f905aa1aea050c3190fed00e60c782af0809007e242848101aa0f5c1ec847f070208fc11a832b003e00e4311401f88fe120c35f84850d7a12043608475070e08fc11c833b03ee117417a8577044607140e3849d0cea17842a580a1080a007c15686b4865711fc24186bf09021b041c383810816103c4ff42f583ee0cec219845d0abe0aa62bc8576831b0e9c1c9418b894a131206ac0d5090612041de83b905ea051e20e838707020b5206ac47f09061afc24086c1081a051c06a89e70ea9051e077847f090a1af424086c108ea00ac0ab867f031607d40a384eb09da1274250854b0afa11741b6840481ab0cac1dd847f0906121435e84810d8211d41c58381047e08d40648623067607dc22e8577093a152c1a3841d01aa0f7c35b80f7055219d40c68404868f11fc11a8381047e0d1a195c47f09061afc24086c1070208fc11a86ad083e10441958755068f1c9c0648623016a1e1a19bc0a708821e2a195c3b9077a00ac23f84830d7e121435e84810d8211d41c3838105ea03bc0ab867f031607d40a384ed05ba128435d857d081e0cdc22e42f5847208d411781b103ca0672168c3ff07220ff2166c7f5050a203a15dc2c304d700042918545092108c61cf824c8443275c290420586260b02101c47f06ce0e3a0fec1fd03da07a430941fd8c1e07d431741d382ae03e20e0c37109a2069429841a183fa050e07480c48203141412240d5868a09ea04fc3c307f1026e27c822480230044044c0051165018e252853c80c3127c2b04015844a050c27c857909d5004600a80110026) (ReplayFast.packedGroup 6 0x13b21cbc563072d12262bc8518890f151426544838a8a12d223ac55709510e5e29f839686e314dc1b844738a6a0dc2238c53306e1089627f822488df13f41124001890e0002230c4990001116e244800080d70394035403988fa00e2038c0ed00e1030e07480c281b3039c06c409d81d60272222c47f08e510e62418438888311fc238442788fe11ba209c48108c106861a181a080c708941b880630a01103e11285030a010ffe1cf829b04990ff6037803e87c701bc029422b84ba11ac161418585c20c4c507417f82fe08ac0c2434b855e0dc429b854f0a9a00e212ac00f090a120c1c58387075e0d2c12a436d88ca1f8217cc17100b50ba622484450a290af61de814f02710a9e2488000854305c4088404f80be013a11cc00f142906f618b82c08333003c1c940c985ce091a063c3170585031632a80490b550286246800080cf15142ac40458a8a15ba007c39b073a003c022838b06f208f411780a10fe61ea4033817b07320a84406828d09be120400787c102c61a6423f869b046a08bc40b843f03ca1a2a033c0a10fe6003c022838b07020de411e822f00ce205c1cc82a103060c8c0b4847481430e1c1bc82e9001e01141c88485090208f411780a102f60e640cc82a7036606f406280c7019227ec26b856b09c227a409641bd854e06cc1bc838b001e01141508391090a120c240847f0d2a1a7435186a10d3e0f8c3d287ef1006041c14384dd0ff614bc1338525061a0af4162840f083a202a0ccc19902c605b43de419987fa1e4a064c79905c21e82063c7b905c21eca050c00f008a08f411780a10732060a050c239045e06ec05040c585f21fba050c379070228bc191838705d2003c15380a107c205b43cc845b0f5502861bc8381145e0c8c007804507160e64150880f0fde05a421382870ff5003e1ce839b001d005600a80a10f05005618b83130f01003e007801500cf11fc1c8848103c6113a00ac00f002a1cda01bc48108fe06f406486d3087a1b4200ac47f070e0de41748a27073200543f787f5018e1fca00ac03702ba0e6411c822f0376019c513838706f20ba424184810fca0054062816904fa0db43c4880707fe0c5c20f819903790db621382d78882091a062c0150732289c1c3837905d20e2c14e80c5101a1ffc3c48807050a0c5436e40c587320de400a87e5144e0e1c174847f018a06f44ea80c908ca1b4a062c037072212142408a06806f0e6411c822f0376019c513838706f20ba41c88483090211fc1c581370276016c0298199053a107c13283ff006e03143f787f5018f1fac3bf876908ca0c5c17286f0818b0e1c1c084810906107c16b837905d211fc3f280c7002a1194062836d0dd2104c358445b88fe116c3d24475890a11fc40687ff100e0a141898474891f0c4c1f4c9ef04b908fe18a8a10818f08e411781bb070208d411f80c70f4a20343c2877107d21d4c39181b9016a1882245c31904b911d636f8696837b120423f81bd0d9d116e3d0877908ca0b8418b86f08883141c23285570a860fba212c49509b90fa640682f985ce1dc200ac3e905f1003e00a800f073a08f41178239046a137c3c84411827e04ba007c39d001d0ffe1c3838105ae08fc11c809d06f20ba43f988070eae1ddc40982cb05c619a435c80830bd50fa617082e70edd0e9e000813113ae123200fc2e30845003e00a839b072211fc240844f089a0c341cc801f03ae137c3d487990f420b8416185230a8a1394098800f1421007e26f87a4802b0e6400a839d0f7a1f0c3e08465047a08e411a822f0f2206ec00f81b90ec50be640382e30eed0bae2248a2905850b4e1738422802b0e7400a408589d2112427a8572802b08f4117839902fa08d40f2808508fe0ffc1cd842505a60bac3d28779002a1ea2175c27d07221214240847f074e0bac0d982f90d26119450083e885f30be423283ef13a6150a1d3c48108fe1e240ee86930d2210f4513868c85a708d411781e508fe0b4c1d384410f4a1de423281dd0822097c36d83170f411106169827d02ca109e3c284e310050056232801487ff08e4117881707fe0e6c0dd82eb870e0de417582a6884b0e4451382668847091c00085050ad61222208c39113e504062b5810087ff203c0b287aa87cb11941f742a7890611fc15383e5084a108c34343e588fe120c153801f084e1a8a19bc56b0a810b4e40681650f510b3650b8106837b1bbc21f86f08193110c22080c4810b0e041bc823d046a08bc0f28325019202143e187b70ef60c641cc87bd059a0e8c0be81bd0f810b363de87b7090211fc1c583790f660a74142845b0dc610fc370408587020de41928235045e07941cc808510021fec11e822f073a05f40de87fe810b0e6c042839907020de41928235045e079423f838b047a0a74166845b073a05f44fc868d0d26119419b42cd846a08bc0f2823d05f207741ce817d0f1206f62328410810b0e6411a822f03ca0e442428481047a0f5c1ec8269037a04f409684e70a5e145412c808505a60b32064c38106f20c9411a822f03ca03243e187b70ef60c641cc87bd001e0ffc1f286c687ff0e2c1bc89f487cb003c23f83e5087e1b8a064c15d046a08bc0f28391090a12041cc83ff07ae0f6413481bd027a021428a852f09ce04bc17c8165073a03221ffc38106f20c9440087810ff607740b2800f0f3a))) (q (q (ReplayFast.packedGroup 6 0x154c0b580bb0cee0eb4361801b05fa01b405e811a817700640e1806d0176103a1f3c0ed0b5a03ac2f2840707560ea433b83cd805200641e5c7130e221194387408184660e0c040841307960f34117840d07ce12ce3be85550dad0f9e11b8389087108be3be80e701d208ba1e6c3cb04660e0c04084130efa0e2411b80e701d20f3405380a90c0e103421c8604879b0f2c11983830102104c3be8389046e0de420684390ac10f2e040881504660e0c209877d06f603b407380e9045a12cc1dd83bd076e1ff43df84410632077406a86290b5a1b640fb833b08ba15f411180390daa0f341e583e7008600b439244b3810212ca2b4c42701a912ce40a877d06f6039c074822d1426110440480d508ca2042229c285047d02061dc837b045a114c50984448003020425980008aab039c07485548aaf0b8c256453981da03a42d0802f0c210d9e1db840706cd12fe14c853887bf0dec1168426844b0edc50940f98776193a069c465085d03461dd80cf84f2099205cc12701f1024e25f824680d70a240b3825880c7033c157818f00c6089405c80bd02d60f7c03580cd0125033e0c780d301a2033c112816b07be155a2a2c0e70cb603a410680d506f608b42a24563881610ca2b0c0e701d2197c052862c86f3039c07483788ab3039c07480eb0b7602942e5455780d602d404945558c76028c336454f81460cec337454d81ce03a407585d3014616fa21fc0e701d2110c21f822e887b039c074843d06f30de4330434385c2135a0a1c3430285151621385010889150e1e4826287870f0c0ba813a86d70a240b6836a8a83031c18b86448563099415882668a7f0ee422f84508a7b0a241f4453b835e108229cc3c104cd14de1c8826307ea04ea29ac2e500d114ce17082e30ee914c607680e700a914be07680e705260152295c24f00450fee07680eb0226006401486f8877f09f402a41cb8396043a19ac15701f90bce12882488107165c041858485df0a1c211417785e60dd4177415585560cd4239415182aa05441204111874605dc029821902210b461498262843709341fd82d1077e086a294c2e3057d0f6e0a683da88d70f2410f8215027507361e48217041e04ea007c359001d064e189846a826f04e409b80f901fa07340fc8211032609020e6c0fd039a03e2091c12301f514961d081790221148e18982c286030e8c088422b862608aa0fdc13b03f604da007c301001d07261e48195874604ec0868137041e07240ca44ab85120dae12e84ab00a108f61b4836b080106560ca81fb048106ee3ae86ff023b03b4075811d0041042e07680e7021305c402940c585c6283a00bc0ed0b66039c2cb804d0b520d2404180c5012208dc11681bb0212042c11e824d002e0074230850d048a1d3a1a4c0ed01ce03ac2f38585009217420ffc3d907b607fc1a484128a3b0e8c124437f86ee0dfc190448584260d7c06c4481835e0672100c06f07fa00f40a1c20102850c2e1e2826484370d8c10d8426813b0c2c04e4429880e0e641f7821f07ed0fbe1cc840707f507d620383da801f003c0fa438f801e0e3a120c00f048105260078137021a04440a481c904810e2e21483ee87030c3413e8266845f08bc3374379814a18ba195c29304cd09562fa864d014e192a121c1dd026108f632386790092166a11cc24f048508be36c80a30c79066618c81dd14350386065815d00b501a623282ea802b0a1c518400f81c200540ae823d045e01a412a817d001e09f412a87c904721e52034c0e106f20cac50180690fb903861de8199090a12041c5838101c20f5c268c14f04f511fe13e82cc801f003c242847f08cd0e1e1db839284b3134412c4379802a003c242847f047a08bc0be817b076e0a6c1fb436d819a014218fc2930a2902160428130802b00540ccc3bb033108d60b68102802b003c00a8187877a0e4a00ac015001e0e4c1dc87e4802b061c3eb836d087608d411781e5002900de1548470802b1ebc1c0843b06f20c7c1c382ed006e11fc00a86db03ba1e243c182e50eb5146e4f284e68a33000c2304515877609e41314187801e121423f81868a170a1412c4505850a108a281ca1d025d14061df8a12898304f426044ff894e04ba056c2a7090e02b227eca1d025913ee03384da89f306bc07d406180c210ca27ac2e50372023a278c2e104891346268851689df0a1406444ed9056001445a44eb82ba041a274c00d116d137e4b08163112d136600282a688d7097423582c089af0b2c15f44ad862a12b2269c26b057d134650f812c899f001c24a44cd8372041a265c27d0196016a263c06708d113160b181068987275c09644a580121252216c3bf06dd10ae0b1812c841710b421584770416129422c44c1822603e225fca0d057d12f60488005011a1b9415344bb88c2145c12c44b7800a118225ac005092912c612e82df04fa0932257c3150492092c13e82df095b097423584a089270c5424984a08953057409644a7827a03f2252c11b0b050406080845a8947118c21544a1862a0b0a23cc287048d11a621782c308c60c3422942f588f20bd2219c47b0865116623b846881cb11e422c406d81ca01b2202c47d0809025e07180968127038c049445d88f2117222bc47908ad118627a8460893f13d4267449d89ea12f224cc52f0999125e29784ba8923153c28d448d8a9e) (ReplayFast.packedGroup 6 0x3620f4c00b001222d20f3c0091171076642a8009115507564388009119507261658528838f251c0e1c00d118506fe482800d1165062e0c58266834b0a340b682b48347139c215417582ea099a0d0c42307020aea0cac50d0a4e02fa0bac3c302ea121402d410185c6040209cc1e30271063e18a809c831701bc0aa835f00a90626003800d104105ee171824682d7059427e4159827a0ff20aac06f13d601540a4c21d01b10516170824682370b7c032402784a2009a072c0e901da00ea020c1a1008102de13980b681bb05640a9824081b706e406940d583ba2722067c33d068a099205fc24707020b0a05ec251049502ee16d837d05b102de13b838e814f003c13340a584fa1452051c0b3027a010204ec26b0581026e1de8148812f0e7c10d4095832a0c0201bc399006d02060e4830080f70edc1f74077876e10a2036c3c904c901961d1824c80c70e6c179406183aa027201cc1af0902075c27f4037880e0ec2014c28d02da0b3200ec32906e60c9a00dc19102f500663be80ed01ce037407480eb0102102c29f8019003612cc23d8029003a196c2f285ad07be0bfc06a8357006e07cc0f780bf016e07dc34086af0db2106c1ea86cd0d8a02540aa40378036039c00e865b01d21df4040853f07be03541068019096603ac2f281c705fe03b42d6847b0816037401b868103120d1a01bc01b003a03743be80e70cb603b42d6802901d6179400c84b308f6071c07480810a7e0f7c06a820d05fe018c36a835708160f441e9822f0d8a0cec22e82ab006d00760148019003612cc040840b0efa153417f81c7003a0bd4117401d8efa006c06e8019096600a40f5854d038e03b407380a30b3203a4040853f07be03541048039003a11ec1e783d10cce0954021802f03121ca423781dd091a051201cc47b031e0abc06d40298032006c259847b010214fc205877d01da039c06e80e901d618a42c785bf0c020bfc0e383df01aa0d5c01481e903da079c308863d0c3e0f5420d86330c6e01840aa40298072039c074801b0c021df4040853f07be03541ab8629040e006425980eb0b7e071c17f80ed0b1e11ec20580dd00ca06240c780290c22007411783d301ca18cc15482ab067211c2032c47b01ba0d1a01cc0e701d21df4040853f00360f7c06a86290c02081c00c84b301d616fc0e382ff08f6102c06e81d9087e0d1c014c0e901da163c314877d0312063c30883d10039006e040853f0efa0dec07380e9045a006c01484430ad100a63be801b014e039c07580e9015216dc00c8605038e0bfc23d80ed0b0e020429f840b06f6037411680290bf60aac19784330aca159c111811b00720d4430180d5080e1102014c0e701d603a42db8605038e0bfc205843301d203b407385870abe1594154822300da181c1e780390c05006e00c808108161df407680e90ab2158417f81c70036162c01480650c4a10cc2af85650552088c01c862b079e0de4036c33108ad019607380e90bf20d4c076858b0ab2071c17f847b01ba0aac197834c8053039c074801b0bf20d4c076858b0efa156400c8561038e0bfc23d80810816037418780290c4a0aac1a640298efa0c3c07380e9003617e41a980ed0b16156400c856105fe11ec040840b01ba00a42af85670552046c157862b079e0f4c1bc81fd08b900a63be8559003215840e382ff0ac6020200dc77d0ab200642b081c705fe11ec07680e701ba0294199859300360de401483190622019432b83cf06961972032c2ab005e11c4244826c8053039c0768593010214fc205877d01d210cc2b28223007219741e783d10086195c12a80310e51006e3be8559003215840e382ff0102102c17a4019810214fc3be80e701d2006400d8559005202941ef80d500ca10f4036865900f21d62036c0e70832194403b875880cb039c074877d0a7e006c01480a507be03541a8847701da164c19985590816037420a84170cb2194417d8079037e0192014c77d0036156429f840b01da039c06e80e90b1617e41ef835301aa11dc0148415082e189c30e832d05f606fc03d80658eb20c6418b8751059e0eec067852d03e21c5c0c5847100ca025a014c0e701d217e4106835301da162c2ac80eb06f210f419884570aea15f40d2822308b20f8401c862b07560ea41e6860a803714fc205877d01da039c07480eb014e02a42c385b707be035422183510412006c30381ed01ca15d42be81a5044611641f080390c060eac1d483cd0be5006e07380eb01d216dc20a84170bfe17dc03d87588033020429f877d06f603b407380e9045a006c2a68019003a11f421380d5041202ec2c7818f007200a42a9854b0552026c0f681e700da18f205dc47d0efa153420580ed01ce037405181eb0b32063c01c85530a96103c15481bf0ca6105c117854f08b9026e20580dd01d20394207863d037e01b620b861e8053039c074877d0a7e0f7c06a8601040e153420580dd03b210fc20a84170c6e187c0df807b013616f40d140198036020429f8018803b039c0748639014619aa00cc0e701d21df41bd822d084e03542a680ed01d6101c1d583a9005201b41e58019003a16ba036c0e701d2183405186488037020429f877d01ce03a41ef80d500360f9c36a401b81ce196c074877d010214fc1ef80d506ae11dc2a280ed0b5a03ac2f2862901ba063c15780390aa2)) (q (ReplayFast.packedGroup 6 0x1df439a82230ec9004e00983c701da03ac0104013802614bc0f1801a8027012c02680ed01ce0e241bd80eb05e2012426e8079012601ac04180ed01ce04240f18a2f00320574186805504fa00b421180130205024e03c80ed01ce0424517815d02fa041c25e874880f303b4073806b03c600643b6830d077e283a024c04b00921252035c53302fa1db2026c04b0ece03b407381090f2e28bc0ae804d09ba13343f8404d896a1d3a025c04b0e1a0f1c1bd83830642078c37f852f0e120b8c07680e702121c0c186813b02ba013424d8106809b1bfc0dc87108097078c00c40498006001c00280ed01d21c5c4f18746808f1094081403985120cca018ca1d048500b63cf8a0f0f2d005607680e701d2005416e80310cfa00b430a4031808e012c332402f8efa0c543e5401581da039c00a802f006200cc2c8804d0b3900c607680e701d216240268586805f039c0748031009200bc2fa4015802a00bc035401581da03a42cf80330b19004600a840b060600441ee80148023005400883a3047608b401c810d070e060201cc015023e04ba008c015025e03bc00881bb0e5a1dac3a287670eda0a1c002853308450046097801507120dec178838d053e0474074812d02fa004438586fb0e1a1bf414383490c6a01e4049401182fa00e43a8872b050e004201cc17d012212d426c84e7140a0d2425e87330e861cf40d9834300721d020bec2e305ce2012096c7090e721fc43a787e901220b941a4409f87420e1a00bc39d0fa5004600b8011084501d6134809e80370dec1c183210031005600d80ed01ce014c00a805507e20fd41c9406b81ce03a430b80470bf9006e209837b071a0a7c116801b00f60056209812f06f608dc07680e904660e3411d822d01d60a740be853102ae01ac3da87bb0f221ec4399871b031a05b430b85a500be00bc382852b002901ae097815706f60e34209829d0a6208ec116817d027a03b4074807500d604b43f687a30e7e1c841438163047104b6035823b045a05f407680e9031a04b4398871502ca08e630b802f0b4904b611d822d02fa03b407480eb07fa04b430b85dd0b4a138401789d9139e1c6438f810304720fea03ac37b071a0a7403a87f880d7096439c806b0fd901d607480eb0fce1e6c39d828d02da068c30b85dd00ea1d42209c14708170dec1198383045a102a206c39f070d102e0f2832500310ff611b8233047608b40b3816d0f21063614282890e71056e28d812c825f04bc11d823307f2056a011c289050e1f541b787c68043008c0c6802087f303b4074803c825f09a409787070f9603b40758023049e09443e3801514621cd413e8530825f1e34003813d04d21f2c3d68461092a145c273812e87df0b8c15d43e7871a0e0c26843df943a03021eec37b01da039c1c6805300aa05e414e412f84b604bc1e9c30d03ae006212cc3d30e7e1cc40b2828504b10f4e143806b04b2058c3d143d19412278425882c28757118c1fc4217880e0e641d9420f842e083c1d543cf85ca0afa1e6c00908b50f2e0b28102867b117c1dc853f089e0d7419e832087870f0c1e58315062e266a1e5c9a30632264a1e1c93112520c4c49343b5876a2444485831312110ed63c78319062e25421d6c3ad00390ec6287833707c90ebe4b08965059622da1d6c323067e150a0f5c05303d6015a1d5c3bd0275080e158820304cd0ea64b8816d12b5013e0da804e87030e6c05342bd87760af2013c39b004d043e1ce810e82730f1c09c40bd873602f2012c06f00490de617282ba86d30b8c0d0436580de0ffc14d805513d60d940a443038772177a176c45f089908c6148823082eb0e7403180bd04a204841b083b506060bb2085c3bb02e902560b8810b077a0252157c39d055d0d7e09380fa814f0a4c0534357852609321a9c45f0bd10d4620383ae869b0c5417081fc819f0f14067434b837213121a3c3bd077625e2032c3c900c90d0617080688677049c0e9415982b204b219cc4dd04690cce18a825c866303342a0404181a209e40ab8041066902160b2831703ba1194042432f835e0cd2194c15d04850bd609e8502819f117c06742bd829e0af4068827908960f72067c421083e033c17a4097880e025a193c42513f50c462648a0a842b117c10a853e861f117c210408d81220232182c34107ad02c606680b0826f0ef409b42ff88c20aec28b84b0829b0c541f44137829a04da17eca1f04950bee189853c85eb0c1416a42f382ca130a168c0cd04930b4415340a78492029c1264223819a088c15342d18dca023a13bc165092a13742738276814f14bc14980a705a10b6e0d9803885b3059413bc12d0982040a030c1dd04ed009e093825100c2009a167c31904b5043e08f810f032e03ea030c06107690b3614d8062858306e40824215889a08542224097853605e404b8524855f0f141c942ab88aa14ea154c28904e509de50e89c884e7059c15a426d851226da12fc36500a9095609e84a884970c54293851709621282117c2890569068e24a81a28447121c058405184fa014210eca090ab505d6297821c801f099c007826280cb0a640ba400f84be14740078064843b0b44149851d014e019210dc2cb0581083614383e88413002c103c00d109907f614389dc83ef09a41fe41f385c612820f8c287056907be28b850a83db07a442d41eb86d2) (ReplayFast.packedGroup 6 0x10a14fc27d02f201ea135c905124a24a4121826b124d0a761f4811b057509ae1818931125e23540ba82e51052148c003826a852309f4127823a84bb0ba412e428f801a125213dc165050a09c4079808284eb0034138c45b02d6273c07883ca84df09ac10241ef88c207ba132c2e10575097e21282c084b30a140c2424d822a091e21283ca8487249c3e98913125224c44978243124a061414282251255090e498892f11aa0b9409483bd070e2484495821588ca0852046c08d01a504860908251042d046e13e811a84830a340b68082847706340718431094508e617289d901ae273c123827d004508de09f84d484070a3c101423386560e441ab4231816a02da046c55b092e0232116c9d1079508560b282148163077412188530161087e0ee821e8447100c2f141fd85c607f210fc31705d5086618b81dd018e0bac290846313ae0ca4200403384ea09c401942158372133427d842e842706e416842118422002c001882a8423216c0038818835b0a441cd807b01c6101c10881ad021108461e081530461036e434887110aa084443582130ab621bc17280da84272164434887104262152108c85910d2215410882139412031c172886e842321a442a84dd0ab60edc437840707320b940dc84cd085e05741d541f985c211e20fac00503a30b8416584d280eb0a1c0c2407185c20652029c2b900e1011e1db81f4807b058c023403b807600f409e8074809f0ac40e88264805307b41c88905128e250c0fc83991292252c1708195093a28640298029009e216a029c27d051a222c01188dc80530b842718247129a1424502806711ba22d401481b9099a222c234808d02ba014c4154203852e00ca0fcc39d1275029605282d283db0eec09441d184ea00ca0e5c09903a2072a0f5c009054d079617e80c0839f0c5410d405380de04cc109805280ab093412f805483830f240b482f9090a07120a7c1c1029e22320e0c3a902c6059c4b140d9843203620ddc33d002106b61e2836e83530ef41ed418d87320d420afc00d03d9054e1b0836307ed053e0a7889882a323140b288b8829f0594447414b827e04c2076c00d119102061ca89a480d7087c108844e8023004422f841d0772052a008c45f083a0ee41eb843502a200442288181006609c41bf401188be0ee41eb8151044a0044138837706420852008c14f08be0ee41eb801102a2107421a8033063a0c3c0e7806b02bd004622f83b907ae107421a8151061e073c0a780330102054c13d80ed08be0ee41eb841d086a0544008418188a20d74227417d854a10120a8c225077205420afc33f06420ddc13d406b83c201aa0a8c373067e08520a7c3530772117c1ec82b7083a053c2038435042a0cfc019414f8772117c1ec841d061e073c204808106ba113c0f0802e810303b429f846d0101052e1d2839282930c5429e402f835206b40174143862e0c440de40b78182077405b413b827a02e209bc4e9127504ce03781ea82630f2c4e889fc80530b9c0dc802880ab01540a48056825f0d5423b81c081bb03744b940ed87720bb2071c39901d900fe01e8143007d037e17082be8117038c06f82e308b6035c045412d825a2084001884c825b00240028818823f20e400288c2823b0e141be827a821b0c1c21c400180120002070c3c501c1042610f842681db101c23340eb889204c4231815d02bd03a618382b30065039e17188f281cb04fc00584fc81c30c6c13240dd92de0b2c45c40b789ce126405740ad892209ba055c35b0295026e14483b104b9020e50b8102810307e401740118022080a03cc011026d003e008800e80db004405b406b8022037202cc01102a1012600880808087004404d403380220e3a017c0110481008e27a80e1099900661718504802b0a1424540138626096a008c013071a0e0c00a801104f5005600c801500921c7200cc03304fa00bc3be80190f960c6429887e30e6a0ee40114019806609f4017830d003208cc116816903ca0f14133403387060e34009804304f61c74230850d0f9e1d9401987350a5e05ec3e34043808600543e54043802609a425d402f8f9e00bc0248042806700cc3be404380da1d92017c0130e3a00bc008c0e507ce0042017c71d002b09e4009c0ed01d2004c01e871c8027004c39a806b0ef9004e00980150eca14bc298830b0f8e09f418680c50f9d004e1bd8383064203b4074801500f21cd4009801100861c7402487cb0f5a016401787ce80b3016400c40798efa0fe438e806b809200ce035803280db0aec17287de80d702d43a540338eca0a9c243803280b3075c0564033819a02ac1e9808280370c644f84015802a01e43d6806b0e3a012400d806d061a1df40248a210e95006e3be87e306f603b407383830f960c9418c80190036118405085170612097412d80af04fa00cc02c81330a7101ae00a806b0f59005600a83f90e3900560958015081502b607680e708c20e9c28b815d04ba09f402c409386260de200ac079015a1cd402483a702ba059c00a87d504fa0a443e3876508c2143404940ad8eca14bc3e380ed01ce0154029827d02ba04c427089d9012703243ef401585ea005203cc1d700f1020e06680ac80f300641bd8383064501ae07680e9029e010a027c1e908c1013602780a08097003415d404980121d2a016c4950ae100861cd84b88037)))) (q (q (ReplayFast.packedGroup 6 0x20401c81e3145e05740b9816f038e00ba038c0710102140406f88ed038e05b44ce84610a920a140b281ef02d60fb4134813d044505b622d89d9130613bc4c240df810207ea06bc3990971020603880250a02035c040806705c60c544ef80de81cf08e428f81f281bf012c462408181ae02041e3812900e200e401280670046263a06bc081078e04a4038802511d2019c280831501ae003413280e681af0c5445888af050a2842040c0d701be01c4012806703620b8c18a89df0a02020206bc0df00e2009403380d7001a118429381cf028e263206bc8bf0736092c230800702c62082011c2e5094212b428f827d01ae273c01140e788c2145c28080bf1201037e0b680df0a0201c401280e705c6060c0c2800d04f623120c2c501003e0a144d3418392e20a142ab806681cf2394477816501cd05b606f8147131d04e61cd824a81cf22ac00680e681bf00e40b681390472147c06f413982da14040a3896b131604e40b2800d030905b628088e5115609d4477407180e2140401288eb132a2304006816d12da28bc0ae8185133105b60b280e781ce0e9a0aac34505a904e60a388be80e3009403840e783ae06ea064c2e101cd02a6170823f0942124c13e852104d2275c023c07b04aa011a028c37911f100e60128067004a00e402880a90192225c006831502720554280888082ab277c17188b082730c541708a1113be128413e851f13b20d3c122824f04762202064c0a900a2118428680c90a02221445284ef114d03262308517062a099405f8501115102fe142833281532254028c50100a2003405488c3001a0c5405f81fd115d02a646788cd115a0a340c1405180a2041c14380a90a0203244c188fd145e05740f840c988b6069409c88fe80a3140447581a5132900e601280510072055400380c91125055623088930736092c44b40c9912e058c40f4039804a01442808039001a071c05f88c48073051c23085170a02032401c8154819326dc47b816d045d014644a8051019214044ca40518a02060405081b5106e261c475899500c603340b6805083630e54478419d801a21fa0c1c16d06da06dc0bd40f581ea03cc26a4181801a23020b1c251073612ba0aac147131502fe01c850f139e03cc11a40a982c60fa405f80a9074d04e60b6828713b2273c19b8479071627ea083c315041901c61ca899680db0a34211402580da251c0368025125101b603680711209038628a80d1044e24ba065c925035a24aa05fc1630559023e172894a80db0094014c3c5005101ae5048a2505c202fa014c0290725009603582bd00d6023c03881c312de125426e8025022a0f2c104402580da0dd441c815505320f140368025019620cc4218165092a13742668844819701b41be82790401009647388270316094c24a8299004a137447e8113079501b61e280cb04c6099c18e806c81970a5c101806d01c1023e03582bd00e2060c0e3850111da023c44888a5114e05940c2408f892a069426e89830696270a038c06b057a04e40358183078a06041718071001a0682038c3c511920b8c03881b9093a2864230808f020e0624065815d07c506060c188ab11e600341e2846100e104e61e28183030204e400683688273060c1e28139119106060c183c511e604e60388a19027222ac0dc887f098a22e209cc20f00e101ae09c819d10f601ac0d88139033a215c032818303720b9c1e28a2f0302057423f8542833b081c09cc06b036204e400581e3145e05740b78173005f125426e81070366067401781cc827306c40358183078a002c2308071092a13740f18a2f02ba05bc0b98107036606740178138844f0c3413e8a10836306c443481b1040f060c10383c508c201c443741b1836225bc09f88c3094a139c4fe82098a02267202bc15d00ad06c60c183c500161184038849509ce25d409f89fd0a02269a035c0ff00d606c20e6c395133d04e61ca89aa80d70f143e981e3027228bc035853707aa0fcc22741b18362225c0e6820901e107364b781b1830606c407f888f108e0394280814e836314040d8800b01e603d4435824109aa0b8443141b181e2140423089750a1a0514146897083230b9c1094183828e090c3e9406b878a078c09c8a2f0322060c1138229039a01ac0ce845f0361090e135824303f60a7c138896a81e3068c078803c853f078c517815d11d2263c041c2e5010509ae00688be84870e644c541fb8fa60e6c4c44185884a13320c0c1e3027228bc1ea8180819304542678338810706e426684db07222814263406782e20e44493839d07320e6c04180670192247448c8915124e245c12c891f03c60e540dd891a8193249c0b88391073a0e641cd808300ce032449781fb07320612107c00d08c10616498892904b224aa064c39b073206140f18395041e03240dd8938841f06ec49b40c983c6249c51780c902ba143450c84cd037623620c2c1e3072a06ec49940679206243c4858907121a061417089cd0a12281403381e311ba06e423441fb8736249206fc011058a037a0c2c911121e242c48382591219020e493817107320e6c1ce8905122624bc4958925124224a4142816505c22734041850701e20bca064c285139a032417088d6830301ac2278181088905c64948243124e09ac49787d3126201d412c818511120a7c4954043877a05c415081fb041e) (q (ReplayFast.packedGroup 6 0x225c07c89a10386264c1438050806303e40108031003f227444a816d00da22641708883003e040404a845a80db0a1411f8888807f07740384031804203e40188067019200fc0c04031804203e403683c300ce11841328517133200c44d7406d80da0e84064808b11d6041c0b8408b81160bbc4cc408b88b60d3c4ec808b07c210ec2698379028a13c417b832d05160a04127818d041501b606482ef00da2652028c2d311d90086010800d00a222fa038c2e50661014601081750311008601088930042051c44f889d112e07b444180931129008604f80b100e203e40668051137226dc4d8897b0042059c0cc806680a301c405880cd01f2031407089bb13660c4c02840e185f6261a066c071131201c4058898b132204ac1ce82fb068e0e4a062c97d137a26d447d82a9126901c60f680b1019a03144d1899d132626844b783c300e1031605881ed019a031407088eb11ea0c4c477807111c903861e18378819b0e8c0c340c5934e266417d89ae816313cc1578147130e262c4c48289040d02ae4a584e305c209f410c40a585c6031a04bc3c906d10186286855d00c102561a7829080d30c341f7406185c2051414884f080ab0e84021c3c1072500fe14384ac80630a1c245402184da228200bc31900d1005600b8014800f00340038822802b010c010896f002a008404b800f007e019c00e81c30746268c4c988ed11860f0c0ee808110d201540e580311072057404883010336179201fc10b002900c64d180311251005604f802112de0084066806100ce26240e18015138a26fc468831908c20a3c055851709ce02841678309007d00560e189a308c2145c00a4061804203340308989038624a40ee88ed092a139c20889a1014a21a200ac0151325018601089a2801f003c4aa403f84d2028a010c021012a008404b803f00b6019c030896d016222e2030c021007e025c03383c3018a016c1d180e101d6092c02a8a1f00c103ae4ca8999041a23aa070c16f053a26641bc88ea818b025c02d89af11ea232c006837880b7003c4a4403f8216008601083c3007e250c45f88e9009700341bc898e807f008404f83c3036a019c0a480c90272031c28f83ef009627640c080ed09de231201ac1f704b500860ef805b036a00d4010896b131623a449281dd062e14d44c7402180b60084070831701a214541dd8279007e09f403780c5019206140d0402182be03ac495886b12e2008446240eb81d60c5c0bc81dd06820fbc479417987de2392075c8d500af0b8c23081fa806b25dc4c888cb11ea24c4006801f04fa00d428a8870806b00340508475027e02d407280570069028e0ee80c1014602ba06cc1bd01370884060405b82f20e8429282990782016c11e80d880d3026c075406183ba0184034841110d505264c8899b1352114c4d7413991d623bc12c88f2819b00a44a740b1862a003414e40ab91a2020443c408f85ce0b4c2658248810304fc118406190de26bc09f80c0804302d409f8317016d003e4a383e1036a018401083e10102003c0478067076a02ac445836b029203340b540ab928a023e1f08061079204a40da400f87c20204007825700ce222c14484ad011e2372030c3e1036a051c0304049819a02aa007c08100c206d44a28905127605d40b783c9001e09f4024815d11ba0ad4445408180c206d40408067128a0e6c125816302de1182042c1b905ca078c0634061928e24fc0fe8061129a24ec0b28085120a0c5c05888dc810b21f44438317038101860fe81b500c224fc12b8067129a24ec06a8a1f027101860fe893f036a02141078209042a243c0768060810b06d41078085041308244a9408591a6021446f421585ca0852107c93d04130e6c05341fd83fa24fc12b83b500ce06d4104894b129a08360ee85348413095c03388e103ba01a446f41fd928a06d41d181ce83c7087406941c5862607060ee80d509ce126450480af037a01f4030408187920a4c1958081075906d6014894282f727bc00a4043873a010a014c9490052251c46e82e3120a08044a281c111160a340bd85070a1206d4502836d018e0574517894c838300a41e481c1129a078c01281c51275070601481c100520f2449d894b037201ac2ad81fc838307044a5827d09c624120efc39d03bd081e0a6806683e3000c1f44029929207c44a388dd05c6241410080291289080614284ac83e3252449f8947129a08044a581f1120900b60ee802d0891080e01289448403251c170894a811b0b9c046404d800601320fec2e101a507ee1dd819483e3119410f41ef801207420f4c3171445017618b826480af017402b411b86260bfa034c31308ca01a408d825c82a7054c084418d886206320ebc221139105f60ee8a2282670c640ee8a0a811b06e40464111881e154c0be410980f6042407140a78776029a02ac3a300de0154088827d026605740cc41cf87760e4a0e6c0270259071e4628005107506de4358009118906ce4378009119103b6076894a836324ec005885c834700344654089811220a20cec841000a232a0c2c825000a22aa0c1c4f7105d05ce516882c82df0624276416d833a222a0afc1e902be21320b5c8dd001a22aa06fc4dd09ce0b6201ec1a3098200f2055c1670955026e13e848a809f0eec027408186b202aa017c0ef005d01c60b3809a80730e7c125402f80e2) (ReplayFast.packedGroup 6 0x24ac4ca81f31315008607581d9036603240dc80830c421ae403e8150803b03a40154005800600e400280dd0306051c00e40058072009c0018147007a0014010403992de047c01c401d803a063c490403d892a037c02288c48073009c015c2771339009e28080028043171441b401d917620c44bf897903ea2602009c975124201b411f4005838e00e404480df0a4e145c18a80bf000a0e6c1e840058026001445f400380f2000a009c01d1041000e010802b0006004c1dd8027025225aa013c003002620bc45c8977039e0e644b88975011a2392010c021000622e4009800300e600f405d80dd00860134013896a809b00f400180548087038c45c807b077603fc42f897312d620bc1c0817f111e053c02f804d0086169c13e830d00a6098203dc97303a225d203bc2df04662394171896a80e7004c020807280ab25cc02a885e80e7000c01e8013035a25cc4b5885f117201560f78974807b25bc001c0130082000a01cc04f038d007641e8835068620fa001c01303da0074465801d0072000c0d780fd117e22ac09e88b30136029200ec01d007300e4013800300aa00f445f88ab1166232c46280a51412037a02ac003007a036c0048461092a149c06f898b11de07244d2403d807200de0938107006d00e60968013007212540d680df007a0eec1c08898807304b401c8055000604b401c846100260f044c880718192065202ac49501be26a201cc003002600e407d80fd022604f4096813108c20f7c29388d51166032c0e4892c807300e4096805504ee231202ac003007204b413b8045907626944c581f5134d00e600983c1034e101c01b80f703fd00ae0d7835e8007000c010c0410025000e4d1800301d2038449440039186268c001801301fe20e43e687d110d224a44d081dd00f6288c1d3899d061a12fc26f40038006002440e4013802625dc010832f12da25bc18980e311ca0de44ba402192da25bc1898973004222e44b781d3024e010c4174021917225b44b980c50a4e038c2304013802600840d789931182266c07e802b0786249c09e8100805706bc07e8073124d0086009802b035e230c465831301fa22cc09e81dd0182036427282c5008a0082015c013065e0072010c2ab088d007627c80db0226040a009c0130042042c05d899711820b2c0138107106e23ac00e83c301320242009c0130042042c01588cb06260e6c03888c507a2037a015c02b135a0c4c01c84950576037c02a403980560014013883c805700ac082810c805700ac013819c805700140628a0901be009c03b40138042009c00988c10216266c066892680270084085802b119607344268013004e2082009c3130a3207c424a851704fa139c0098269008e037c462402b805621b44d6892d0266071424f80391349015616f89a507fe00f444d402b839a04140158027108100ae1e180428043042c02a802111820cec41b800503a6044c03882471329008601588bf119601c401088c4805700ac07c898d0fb61f644d6811705920b1c08c848f08c20a0c13f851706e202b40094119800a0cec41e411783260814137827d050e1484002889b13ae144441e89eb00260574134815881f303e44c8831300860cec41a40f9859603e4137810d892a037c03889a881f3001407c833b033903e61658193050a0cec03bc071107501560858055130e219c460899703de266202ac077117e232c189805507de22aa04fc269002501560968107024e02e409e8055006e231203bc0ef00ee263407c87db0fb2027c4d640778596041c086835f0172067c03b826f10e200044984077827a03ac0ea80090626064c02c805504fa01dc435410d825a04144c8887103de26ba048c0910bd9042608489a28217042c08689928223069c091410d8676268c08f892904ee02844ce8399002d042e4d188c310d2042649483c302f9041e0d3812501f5040606c807d016d03360668100820b0b2c137410380120f3424a89cf09ce0b6c082401783ba275c288856d002d0406439887710ea206c4278317008503860ee80e081f321b400488c681d7219400488be81d3230c004886881c7079c42f40e18276140a066c1dd03d1000e002800310a10316189821a816326a408d8994813f0e5c2308527040a123c16382c9050609fc2394095823a0552049c3ff0536022e1db840702a501ee24a854709ce13740b283cb13fa11941d383e5022e04640a083eb03b6044203ac127006d01ce09e83de80e3055c19a83b7080e07fa036c96d050a25c201bc217021a00da030c4dd09d501560b2828502b5014606482c2809f286450f82d88043037c4f08313138d005600a80208053222c0148943081a016a021c4b70a4e086a019c399008500c61cc80728053251c01880290066252a014c203005100ce014802505c207e42848a050942019a014c0330042252c014894700c2286449d893f06962372019c055005201440ae806d0066044c4a580290042251c0308a19020624ea019c295080e0f0401b8217060e03a40198305009d01b60b4810906ba038a02ac94700da252a028c07b06ce0a542358426806324ec010c021128e00844458021129600c41d0802100a201540b8834d128901b64a68075128901560288031004201544a6894512860c4c090816f053901560188021085a250a028c0550063016c010c0210062))) (q (q (ReplayFast.packedGroup 5 0x624017801d003f00bc13880b0803b0e6c049400b800e006c001801d0042007c0058063017a0b7c017802501e2227a012c1ed04fa03c41158894803f211c07a801e8043000c00d8007003a00bc0008063052600844cd816300cd0086001801b000e007405e82df00c60a4c13e82cd004a000c00d8007003a00bc010806304fa09441cd813f02ca27f4270833707da100c1d98113029500961158994804321c403180bd03da09f416f822b10cd00760008211003a007c0108115046e052c2068898804303c440f401f81e2211a00ec001042200bc00e8115081a007c09f814b13520f7c495401f80020844138886a803b00bc4208819027e0e6c053883703ca20a2003c01b005e000c206800713462674494816500c609f40f681991325001e001801b081a2674003824d1071006e00d800100b5006e000802900060e7c1ff829b1282022a001c003003a0004014801b000200a4017812b01fe227c4498897113a0b84019814f11320b5c13e851501ca211a00ec001000600a401780250036007c4494011800200a4017889f04e2004444c401b81ea03c2001c01d005e006c0158003132222fc49288e9062e012a001c02f0042000c24a846109ce149c016803504e226a201ac0d5014a23ba016c3c100e1000e0178001001a05bc0af816b1196000c05281dd03ae2312010c001037e23540028271004224aa015c989038623b4013c0051341006e00e802f0786009401389910f8a22fc49288e9130e077400681c50036008c0a6826f057600b41d382a305920b1c0b0812e804f0004013802b08c2149c028402b800206040b580e701d9009e46a81bf07dd00961e189a31326230c0e181091252006c24a80a110d209a427383090145008625f806911b5007600081b51286251c482801d128a00941e083990156253200ec001128e237448280e71295004e01d80b3015e02dc243813d0a2600d2008c48f08c2125413e851709ce027c023400583721254030808e80070f0414c818a8003000c0028079000100160d780cf035e117c20f8011065e06ec0f0809506a610dc02c4001800a0104002801d0002004c06e80e311ca25cc49088b910be25c40f580b5013a120c502830d00fe135c03b8087064e223a009c003004206dc0278147002603aa010c277134a231447784610596149c1e789a6800303a401080dd10c2248c45e88e70002067c07d811304be2612010c0e900560076019800480270ee403840058006001400e814712de25b4009896a800b00dc002401d800a044405d80030772051c1af8127017206ac0e9805903c201d40bb80c3032e0e4c00e8021092a118406f852711de) (ReplayFast.packedGroup 4 0x1c00d80031226238c4ae801305c600241dd801712bd0026001801b11c6244c003895d07260e644b18013116e00644af804110ba002402b40078006008400d8003122622dc003885d016a256c18b81dd0102050c49d83af035e129c05b4007803a006c001895b1226238c00389630a020d944b48967007e2232003c01b0006244c4ad88e3003e257c18a801d0022001c010c14712d1007e0208515063e06b409b801e803b000c4ad81731226238c00e895f0a2a0c7c0d6801f84fa22341398962803b006c001891302e6238c18a837912cd006e00a800312c1005608780148007000c000893f000624844b788e5005e25dc1128971010a25d200cc2e30401005e1008963062a0b0c20384ad0926148413e826913ae06a4023895a802725740098017026e0344186826512cd005e0d8805711c5004e4af895d002625a400b895b01ae04dc4b1801911c5005e4af895d002e258c142823f12cd005e05489668027004c1cc803112b6005c29080c705c2259a009c96304b2259a008c0491119002e0008943005e2642003c06f0632077400940038036000c003800b0022000407a816c8017000c00d8007001600741b280210736029c00f4021805e000400681bf1196231406a80f30459007600e8189002307b40788011112900761cd80a70736)) (q (ReplayFast.packedGroup 3 0x3600a800c800b000c03c8015000a00360048960800b0024112800f0022005c4d889bf1382002400988cd001a069400288a2802f00244c48009005e004c00b8019038605ea00cc0091345005e004899c802724a4004c009002600544894013801200540058013002304d4001400b80f2000a004c001044a000c0038009005e24bc495893105ca06e403380d30792156c094806b1249002600183bd025200241128001000e002c04288c51316003402e400b862e03b41f7898e800f001c00140098002000c004805b01ae2532004c003005e068c4d782e50426227c01183bd133604a404b800a800f00c402d4003802a) (ReplayFast.packedGroup 2 0x2000c0778005005e001c00888d511d205ac47a805d11e5001e00088ec800b000400a88e28007002c003400180060024002800d0002004c00780650051004e00980090385004e00280030792004c1c08009131200340048026802700340098009112e26840c880111311)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15602 : (runProg 6 (evenMask 217) (s15602,get4 s15602 0) p15602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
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
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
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
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h73 h74 h89 h98 h116 h118 h121 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u75 := (R u89 (R u73 (R u65 Z446 65) 73) 89)
  have u77 := (R u89 (R u73 (R u65 Z449 65) 73) 89)
  have u105 := (R u89 (R u73 (R u65 Z452 65) 73) 89)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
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
  have good : Claims4 f s15602 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z6628,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,(R u96 Z1559 96),Z2839,Z5068⟩,⟨⟨(R Z484 u9 9),(R Z7049 u74 74),(R Z484 u9 9),(R Z484 u9 9)⟩,Z1984,(R u112 (R u96 Z3306 96) 112),Z5459⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R (R Z7393 u75 75) u123 123),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,(R u112 Z2273 112),Z3619,(R Z5968 u75 75)⟩,⟨⟨Z1198,(R Z7665 u123 123),Z1198,Z1198⟩,(R u112 Z2479 112),Z3881,(R Z6320 u77 77)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R (R Z6754 u34 34) u74 74) u98 98),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u32 Z1635 32),(R (R Z2997 u114 114) u121 121),Z5132⟩,⟨⟨(R Z617 u74 74),(R Z7138 u105 105),(R Z617 u74 74),(R Z617 u74 74)⟩,Z2028,Z3335,Z5575⟩,⟨⟨(R u116 Z1025 116),(R (R (R Z7424 u34 34) u77 77) u98 98),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R (R Z2343 u77 77) u105 105),Z3701,Z6086⟩,⟨⟨(R Z1328 u25 25),(R (R (R (R Z7752 u34 34) u98 98) u105 105) u123 123),(R Z1328 u25 25),(R Z1328 u25 25)⟩,(R u113 Z2614 113),Z4808,(R Z6424 u105 105)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z6847 u34 34) u98 98),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u96 Z1658 96),Z3115,Z5189⟩,⟨⟨Z697,(R (R (R Z7249 u34 34) u74 74) u98 98),Z697,Z697⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3434,Z5707⟩,⟨⟨Z1103,Z7504,Z1103,Z1103⟩,(R u112 Z2377 112),Z3820,Z6158⟩,⟨⟨(R u32 Z1426 32),(R (R Z7801 u105 105) u123 123),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u113 Z2719 113),Z4921,(R Z6488 u123 123)⟩⟩,⟨⟨⟨Z359,(R Z6975 u105 105),Z359,Z359⟩,(R Z1918 u97 97),Z3207,Z5266⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7319 u75 75),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2203,Z3519,Z5830⟩,⟨⟨Z1159,(R (R (R Z7590 u34 34) u98 98) u105 105),Z1159,Z1159⟩,(R u112 Z2432 112),Z3860,(R Z6244 u75 75)⟩,⟨(R u89 Z1505 89),Z2787,Z5001,(R (R (R Z6564 u34 34) u98 98) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6690,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u32 Z1576 32),(R u118 (R u116 Z2879 116) 118),Z5072⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R (R (R Z7072 u34 34) u77 77) u98 98),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,Z1993,Z3319,Z5529⟩,⟨⟨Z967,(R Z7403 u77 77),Z967,Z967⟩,(R u112 Z2286 112),Z3647,Z5994⟩,⟨⟨(R u32 Z1215 32),(R (R (R Z7734 u34 34) u98 98) u105 105),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2483 112),Z4754,(R (R Z6344 u77 77) u123 123)⟩⟩,⟨⟨⟨(R Z193 u66 66),(R (R (R Z6783 u34 34) u77 77) u98 98),(R Z193 u66 66),(R Z193 u66 66)⟩,(R u96 Z1644 96),Z3018,Z5143⟩,⟨⟨Z634,(R Z7168 u123 123),Z634,Z634⟩,(R u48 Z2044 48),Z3375,Z5585⟩,⟨⟨Z1036,(R (R (R (R Z7446 u34 34) u77 77) u98 98) u105 105),Z1036,Z1036⟩,(R (R Z2347 u77 77) u105 105),Z3708,Z6098⟩,⟨⟨(R u89 Z1337 89),(R (R Z7765 u34 34) u98 98),(R u89 Z1337 89),(R u89 Z1337 89)⟩,(R u116 Z2671 116),Z4820,(R Z6444 u123 123)⟩⟩,⟨⟨⟨Z309,(R Z6903 u74 74),Z309,Z309⟩,(R (R Z1814 u67 67) u97 97),(R (R Z3131 u53 53) u57 57),Z5203⟩,⟨⟨(R Z723 u74 74),(R (R (R (R Z7255 u34 34) u74 74) u98 98) u123 123),(R Z723 u74 74),(R Z723 u74 74)⟩,Z2143,Z3445,Z5730⟩,⟨⟨(R u118 Z1125 118),(R (R Z7527 u34 34) u98 98),(R u118 Z1125 118),(R u118 Z1125 118)⟩,(R u112 Z2388 112),Z3825,(R Z6182 u74 74)⟩,⟨(R u96 Z1444 96),(R u113 Z2726 113),Z4925,(R (R Z6536 u34 34) u98 98)⟩⟩,⟨⟨⟨Z375,(R (R (R Z6994 u34 34) u98 98) u105 105),Z375,Z375⟩,Z1924,Z3235,Z5292⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R (R Z7353 u34 34) u75 75) u98 98),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R (R Z2236 u105 105) u123 123),Z3525,Z5842⟩,⟨⟨Z1165,(R (R Z7596 u34 34) u98 98),Z1165,Z1165⟩,(R u112 Z2436 112),Z3866,(R Z6260 u75 75)⟩,⟨(R u32 Z1521 32),Z2807,Z5031,(R Z6574 u105 105)⟩⟩⟩,⟨⟨⟨⟨Z152,(R Z6702 u123 123),Z152,Z152⟩,(R u96 Z1600 96),Z2959,Z5097⟩,⟨⟨Z567,(R Z7111 u105 105),Z567,Z567⟩,Z2015,Z3323,Z5540⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R Z7410 u77 77),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,Z2311,Z3665,(R Z6022 u123 123)⟩,⟨⟨(R u96 Z1229 96),(R (R Z7740 u34 34) u98 98),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u113 Z2511 113),Z4769,Z6402⟩⟩,⟨⟨⟨Z263,Z6821,Z263,Z263⟩,(R u96 Z1648 96),Z3052,Z5147⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R (R Z7186 u74 74) u75 75) u123 123),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,(R u112 Z2058 112),Z3397,Z5642⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z7452 u34 34) u77 77) u98 98),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,(R u48 Z2351 48),Z3758,Z6118⟩,⟨⟨(R Z1359 u74 74),(R Z7769 u105 105),(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R u116 (R Z2676 u114 114) 116),Z4868,Z6458⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R (R Z6910 u74 74) u105 105),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R u116 Z1854 116),(R Z3156 u121 121),Z5236⟩,⟨⟨Z739,(R (R Z7274 u74 74) u105 105),Z739,Z739⟩,(R Z2161 u34 34),Z3451,Z5741⟩,⟨⟨(R u118 Z1134 118),(R Z7539 u105 105),(R u118 Z1134 118),(R u118 Z1134 118)⟩,(R u48 Z2404 48),Z3831,(R Z6202 u74 74)⟩,⟨(R u96 Z1456 96),(R u118 Z2775 118),Z4931,(R (R (R Z6543 u34 34) u98 98) u105 105)⟩⟩,⟨⟨⟨Z401,(R (R Z7000 u34 34) u98 98),Z401,Z401⟩,(R u118 Z1953 118),Z3261,Z5306⟩,⟨⟨(R u50 Z896 50),(R (R (R Z7359 u34 34) u75 75) u98 98),(R u50 Z896 50),(R u50 Z896 50)⟩,(R (R Z2240 u75 75) u123 123),Z3564,Z5856⟩,⟨⟨Z1186,(R (R Z7648 u34 34) u98 98),Z1186,Z1186⟩,(R u48 Z2471 48),Z3871,(R Z6280 u75 75)⟩,⟨(R u32 Z1532 32),Z2829,Z5056,(R Z6594 u123 123)⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R Z6721 u34 34) u98 98),Z158,Z158⟩,(R u96 Z1604 96),Z2988,Z5111⟩,⟨⟨(R (R Z612 u74 74) u75 75),(R (R Z7133 u34 34) u98 98),(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,Z2019,Z3327,Z5564⟩,⟨⟨Z997,(R Z7419 u77 77),Z997,Z997⟩,Z2315,Z3672,Z6050⟩,⟨⟨(R u89 (R u73 Z1286 73) 89),(R (R (R Z7746 u34 34) u98 98) u123 123),(R u89 (R u73 Z1286 73) 89),(R u89 (R u73 Z1286 73) 89)⟩,(R u116 (R u113 Z2602 113) 116),Z4779,Z6416⟩⟩,⟨⟨⟨Z293,(R (R (R Z6841 u34 34) u98 98) u105 105),Z293,Z293⟩,(R u96 Z1654 96),(R Z3101 u123 123),Z5183⟩,⟨⟨Z678,(R (R (R Z7228 u34 34) u74 74) u98 98),Z678,Z678⟩,(R u112 Z2071 112),Z3427,Z5687⟩,⟨⟨(R (R Z1093 u69 69) u81 81),(R (R Z7486 u77 77) u123 123),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,(R u48 Z2362 48),Z3762,Z6134⟩,⟨⟨Z1380,(R Z7781 u105 105),Z1380,Z1380⟩,(R u118 (R u113 Z2712 113) 118),Z4907,(R Z6468 u105 105)⟩⟩,⟨⟨⟨(R Z350 u69 69),(R (R (R Z6936 u34 34) u77 77) u98 98),(R Z350 u69 69),(R Z350 u69 69)⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z3180 u54 54),Z5261⟩,⟨⟨(R (R Z773 u75 75) u77 77),(R (R Z7304 u75 75) u77 77),(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,(R (R (R Z2186 u74 74) u98 98) u105 105),Z3501,Z5745⟩,⟨⟨(R u118 Z1141 118),(R Z7566 u123 123),(R u118 Z1141 118),(R u118 Z1141 118)⟩,(R u112 Z2428 112),Z3855,(R Z6230 u74 74)⟩,⟨Z1476,(R u118 (R Z2782 u114 114) 118),Z4936,(R (R Z6557 u34 34) u98 98)⟩⟩,⟨⟨⟨Z472,(R Z7018 u105 105),Z472,Z472⟩,(R u118 Z1960 118),(R u48 (R u32 Z3280 32) 48),Z5391⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z7366 u75 75),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,(R u48 Z2254 48),Z3615,Z5954⟩,⟨⟨Z1193,Z7652,Z1193,Z1193⟩,(R u112 Z2475 112),Z3875,(R Z6300 u77 77)⟩,⟨(R u96 Z1546 96),Z2835,Z5062,Z6614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),(R Z6640 u105 105),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1572,Z2840,Z5069⟩,⟨⟨Z518,(R (R (R Z7058 u34 34) u75 75) u98 98),Z518,Z518⟩,Z1988,(R u112 (R u96 Z3309 96) 112),Z5501⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z7398 u77 77),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R u112 Z2274 112),Z3620,Z5978⟩,⟨⟨Z1199,(R Z7669 u105 105),Z1199,Z1199⟩,(R u112 Z2480 112),Z3885,(R (R Z6324 u77 77) u105 105)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z6757 u74 74) u105 105),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u32 Z1636 32),Z3005,Z5137⟩,⟨⟨Z621,(R Z7145 u105 105),Z621,Z621⟩,(R u48 Z2032 48),Z3337,Z5576⟩,⟨⟨Z1029,(R (R Z7427 u77 77) u105 105),Z1029,Z1029⟩,(R (R Z2344 u77 77) u105 105),Z3703,Z6088⟩,⟨⟨(R Z1330 u25 25),(R (R (R Z7753 u34 34) u98 98) u105 105),(R Z1330 u25 25),(R Z1330 u25 25)⟩,(R u113 Z2617 113),Z4817,Z6434⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z6865 u105 105),(R Z299 u66 66),(R Z299 u66 66)⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),Z3121,Z5192⟩,⟨⟨(R (R Z718 u74 74) u77 77),(R (R (R (R Z7250 u34 34) u74 74) u98 98) u105 105),(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3437,Z5712⟩,⟨⟨Z1116,(R (R Z7522 u34 34) u98 98),Z1116,Z1116⟩,(R u112 Z2378 112),Z3821,(R Z6162 u123 123)⟩,⟨⟨(R u32 Z1430 32),(R (R Z7828 u105 105) u123 123),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u113 Z2720 113),Z4922,Z6492⟩⟩,⟨⟨⟨Z360,(R Z6980 u123 123),Z360,Z360⟩,(R (R Z1920 u69 69) u97 97),Z3211,Z5267⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z7322 u34 34) u75 75) u98 98),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2204,Z3521,Z5831⟩,⟨⟨Z1160,(R (R Z7593 u34 34) u98 98),Z1160,Z1160⟩,(R u112 Z2433 112),Z3861,(R Z6248 u75 75)⟩,⟨(R u89 Z1510 89),Z2795,Z5004,(R (R Z6566 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6692,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u32 Z1579 32),Z2946,Z5077⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R (R Z7085 u34 34) u98 98),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,Z1995,Z3320,Z5534⟩,⟨⟨Z980,(R (R Z7404 u77 77) u105 105),Z980,Z980⟩,(R u112 Z2287 112),Z3649,Z5998⟩,⟨⟨(R u32 Z1216 32),(R (R Z7737 u34 34) u98 98),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u112 Z2484 112),Z4757,(R Z6348 u77 77)⟩⟩,⟨⟨⟨Z247,(R (R Z6796 u34 34) u98 98),Z247,Z247⟩,(R u96 Z1645 96),(R (R Z3020 u51 51) u57 57),Z5144⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R (R (R (R Z7178 u34 34) u74 74) u75 75) u98 98),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,(R u48 Z2045 48),Z3384,Z5586⟩,⟨⟨Z1042,(R (R (R Z7449 u34 34) u77 77) u98 98),Z1042,Z1042⟩,Z2348,Z3710,(R Z6102 u74 74)⟩,⟨⟨(R u89 Z1338 89),(R (R (R Z7766 u34 34) u98 98) u123 123),(R u89 Z1338 89),(R u89 Z1338 89)⟩,(R u116 Z2672 116),Z4843,Z6448⟩⟩,⟨⟨⟨Z310,(R Z6904 u74 74),Z310,Z310⟩,(R (R Z1815 u67 67) u97 97),Z3141,Z5211⟩,⟨⟨Z724,(R (R (R Z7256 u34 34) u74 74) u98 98),Z724,Z724⟩,Z2146,Z3446,Z5731⟩,⟨⟨Z1127,(R (R (R Z7529 u34 34) u98 98) u123 123),Z1127,Z1127⟩,(R u112 Z2389 112),Z3827,(R (R (R Z6194 u34 34) u74 74) u98 98)⟩,⟨(R u96 Z1445 96),(R u118 Z2763 118),Z4926,(R (R Z6538 u34 34) u98 98)⟩⟩,⟨⟨⟨Z377,(R (R Z6997 u34 34) u98 98),Z377,Z377⟩,(R Z1946 u34 34),Z3236,Z5303⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R (R Z7354 u34 34) u75 75) u98 98),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R (R Z2237 u75 75) u105 105),Z3528,Z5849⟩,⟨⟨Z1166,(R (R Z7643 u34 34) u98 98),Z1166,Z1166⟩,(R u112 Z2437 112),Z3868,(R Z6262 u75 75)⟩,⟨(R u32 Z1522 32),(R (R Z2809 u51 51) u53 53),Z5036,(R Z6576 u105 105)⟩⟩⟩,⟨⟨⟨⟨Z153,(R Z6704 u123 123),Z153,Z153⟩,(R u96 Z1601 96),Z2965,Z5100⟩,⟨⟨Z588,(R (R Z7128 u34 34) u98 98),Z588,Z588⟩,Z2016,Z3324,Z5541⟩,⟨⟨Z989,(R (R (R Z7413 u34 34) u77 77) u98 98),Z989,Z989⟩,Z2312,Z3666,Z6026⟩,⟨⟨(R u96 Z1232 96),(R (R (R Z7741 u34 34) u98 98) u105 105),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),Z4773,Z6404⟩⟩,⟨⟨⟨Z267,(R Z6822 u105 105),Z267,Z267⟩,(R u96 Z1650 96),(R Z3078 u52 52),Z5160⟩,⟨⟨Z671,(R (R (R (R Z7192 u34 34) u74 74) u77 77) u98 98),Z671,Z671⟩,(R u112 Z2061 112),Z3412,Z5649⟩,⟨⟨Z1070,(R Z7458 u77 77),Z1070,Z1070⟩,(R u48 Z2352 48),Z3759,Z6122⟩,⟨⟨Z1360,Z7772,Z1360,Z1360⟩,(R u116 (R Z2677 u114 114) 116),Z4877,Z6460⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z6915 u74 74) u123 123),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R u116 Z1864 116),(R Z3157 u121 121),Z5242⟩,⟨⟨Z740,(R (R Z7293 u75 75) u77 77),Z740,Z740⟩,(R Z2162 u34 34),Z3452,Z5742⟩,⟨⟨(R u118 Z1137 118),Z7545,(R u118 Z1137 118),(R u118 Z1137 118)⟩,(R u48 Z2405 48),Z3832,(R Z6220 u74 74)⟩,⟨(R u96 Z1457 96),(R u118 Z2776 118),Z4932,(R (R (R Z6544 u34 34) u98 98) u105 105)⟩⟩,⟨⟨⟨Z404,(R Z7009 u105 105),Z404,Z404⟩,Z1954,(R Z3262 u123 123),Z5309⟩,⟨⟨(R u50 Z899 50),(R (R (R (R Z7360 u34 34) u75 75) u98 98) u123 123),(R u50 Z899 50),(R u50 Z899 50)⟩,(R (R (R Z2241 u75 75) u105 105) u123 123),Z3589,Z5859⟩,⟨⟨Z1188,(R (R Z7649 u34 34) u98 98),Z1188,Z1188⟩,(R u112 Z2472 112),Z3872,(R Z6284 u75 75)⟩,⟨(R u32 Z1533 32),Z2831,Z5057,(R Z6596 u123 123)⟩⟩⟩,⟨⟨⟨⟨Z159,Z6723,Z159,Z159⟩,(R u96 Z1605 96),Z2991,Z5114⟩,⟨⟨(R (R Z613 u74 74) u75 75),(R (R Z7134 u34 34) u98 98),(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,Z2022,Z3328,Z5565⟩,⟨⟨Z1017,(R Z7420 u77 77),Z1017,Z1017⟩,Z2329,Z3675,Z6054⟩,⟨⟨(R u89 (R u73 Z1292 73) 89),(R (R Z7747 u34 34) u98 98),(R u89 (R u73 Z1292 73) 89),(R u89 (R u73 Z1292 73) 89)⟩,(R u116 (R u113 Z2604 113) 116),Z4793,Z6418⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z6844 u34 34) u98 98),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u96 Z1655 96),Z3105,Z5184⟩,⟨⟨Z679,(R Z7230 u74 74),Z679,Z679⟩,Z2084,Z3428,Z5692⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R (R Z7491 u34 34) u98 98),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,(R u48 Z2364 48),Z3763,Z6138⟩,⟨⟨(R (R Z1411 u75 75) u123 123),(R Z7792 u123 123),(R (R Z1411 u75 75) u123 123),(R (R Z1411 u75 75) u123 123)⟩,(R u118 (R u113 Z2713 113) 118),Z4910,Z6478⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R (R Z6949 u34 34) u98 98),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3181,Z5263⟩,⟨⟨(R Z775 u75 75),(R (R (R Z7305 u75 75) u77 77) u123 123),(R Z775 u75 75),(R Z775 u75 75)⟩,(R (R (R Z2187 u74 74) u98 98) u105 105),Z3503,Z5746⟩,⟨⟨Z1142,(R (R Z7568 u34 34) u98 98),Z1142,Z1142⟩,(R u112 Z2429 112),Z3856,(R (R Z6236 u75 75) u77 77)⟩,⟨Z1481,(R u118 (R Z2783 u114 114) 118),Z4968,(R (R Z6559 u34 34) u98 98)⟩⟩,⟨⟨⟨Z475,(R (R Z7020 u105 105) u123 123),Z475,Z475⟩,(R Z1972 u98 98),(R u48 (R u32 Z3283 32) 48),Z5414⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z7369 u75 75),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,(R u48 Z2255 48),Z3616,Z5958⟩,⟨⟨Z1195,(R Z7653 u105 105),Z1195,Z1195⟩,(R u112 Z2476 112),Z3876,(R Z6304 u77 77)⟩,⟨(R u96 Z1547 96),Z2836,Z5064,Z6616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),(R (R Z6646 u105 105) u123 123),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u32 Z1573 32),(R (R Z2866 u52 52) u54 54),Z5070⟩,⟨⟨Z519,(R (R Z7061 u75 75) u105 105),Z519,Z519⟩,Z1989,(R u112 (R u96 Z3310 96) 112),Z5505⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z7401 u34 34) u77 77) u98 98),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R u112 Z2280 112),Z3644,Z5982⟩,⟨⟨Z1200,(R (R Z7671 u105 105) u123 123),Z1200,Z1200⟩,(R u112 Z2481 112),Z4745,(R Z6336 u77 77)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R (R Z6769 u34 34) u75 75) u98 98),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u32 Z1642 32),Z3006,Z5139⟩,⟨⟨Z622,(R Z7154 u105 105),Z622,Z622⟩,(R u48 Z2038 48),Z3339,Z5580⟩,⟨⟨(R u116 Z1030 116),(R (R (R Z7444 u34 34) u77 77) u98 98),(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R Z2345 u77 77),Z3704,Z6090⟩,⟨⟨Z1333,(R (R Z7763 u34 34) u98 98),Z1333,Z1333⟩,(R u116 Z2659 116),Z4818,Z6436⟩⟩,⟨⟨⟨Z300,(R (R Z6867 u105 105) u123 123),Z300,Z300⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z3126 u53 53) u57 57),Z5198⟩,⟨⟨(R (R Z720 u74 74) u77 77),(R (R (R Z7253 u34 34) u74 74) u98 98),(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,Z2136,Z3439,Z5720⟩,⟨⟨(R Z1119 u54 54),(R (R Z7523 u34 34) u98 98),(R Z1119 u54 54),(R Z1119 u54 54)⟩,(R u112 Z2385 112),Z3823,(R (R Z6170 u74 74) u75 75)⟩,⟨⟨(R u32 Z1431 32),(R Z7829 u105 105),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u113 Z2724 113),Z4923,(R (R Z6533 u34 34) u98 98)⟩⟩,⟨⟨⟨Z366,(R (R Z6992 u34 34) u98 98),Z366,Z366⟩,(R (R Z1922 u69 69) u97 97),Z3222,Z5277⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R (R Z7333 u34 34) u75 75) u98 98),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2205,Z3522,Z5833⟩,⟨⟨Z1161,(R (R Z7594 u34 34) u98 98),Z1161,Z1161⟩,(R u112 Z2434 112),Z3862,(R (R (R Z6254 u34 34) u75 75) u98 98)⟩,⟨(R Z1516 u77 77),Z2796,Z5007,(R (R Z6568 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z6696 u123 123),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u32 Z1582 32),(R u50 Z2957 50),Z5083⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z7097 u34 34) u98 98),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,Z1996,Z3321,Z5537⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R Z7407 u77 77),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,Z2295,Z3651,(R Z6002 u105 105)⟩,⟨⟨(R u32 Z1219 32),(R (R Z7738 u34 34) u98 98),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2485 112),Z4760,(R (R Z6362 u34 34) u98 98)⟩⟩,⟨⟨⟨Z261,(R (R Z6808 u34 34) u98 98),Z261,Z261⟩,(R u96 Z1646 96),(R (R Z3023 u51 51) u57 57),Z5145⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R (R Z7180 u74 74) u75 75),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,(R u48 Z2047 48),Z3385,Z5597⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z7450 u34 34) u77 77) u98 98),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,(R u48 Z2349 48),Z3715,(R Z6106 u75 75)⟩,⟨⟨(R u89 Z1340 89),(R (R Z7767 u34 34) u98 98),(R u89 Z1340 89),(R u89 Z1340 89)⟩,(R u116 Z2674 116),Z4854,(R (R Z6454 u34 34) u98 98)⟩⟩,⟨⟨⟨Z320,(R (R (R Z6907 u34 34) u74 74) u98 98),Z320,Z320⟩,(R (R Z1817 u67 67) u97 97),(R Z3152 u121 121),Z5217⟩,⟨⟨Z735,(R (R Z7265 u74 74) u105 105),Z735,Z735⟩,(R Z2158 u34 34),Z3447,Z5733⟩,⟨⟨(R u118 Z1128 118),(R (R Z7530 u34 34) u98 98),(R u118 Z1128 118),(R u118 Z1128 118)⟩,(R u112 Z2390 112),Z3829,(R (R (R Z6196 u34 34) u74 74) u98 98)⟩,⟨(R u96 Z1450 96),(R u118 Z2764 118),Z4928,(R (R (R Z6541 u34 34) u98 98) u105 105)⟩⟩,⟨⟨⟨Z379,(R (R Z6998 u34 34) u98 98),Z379,Z379⟩,(R Z1948 u54 54),Z3253,Z5304⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R (R (R Z7355 u34 34) u75 75) u98 98) u105 105),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R (R (R Z2238 u75 75) u105 105) u123 123),Z3531,Z5852⟩,⟨⟨Z1167,(R (R Z7644 u34 34) u98 98),Z1167,Z1167⟩,(R u48 Z2462 48),Z3869,(R (R Z6266 u75 75) u105 105)⟩,⟨(R u32 Z1523 32),(R (R Z2810 u51 51) u53 53),Z5037,Z6586⟩⟩⟩,⟨⟨⟨⟨Z154,Z6706,Z154,Z154⟩,(R u96 Z1602 96),Z2984,Z5106⟩,⟨⟨Z590,(R (R Z7129 u34 34) u98 98),Z590,Z590⟩,Z2017,Z3325,Z5560⟩,⟨⟨Z992,(R Z7414 u77 77),Z992,Z992⟩,Z2313,Z3668,Z6030⟩,⟨⟨(R u96 Z1238 96),(R (R Z7744 u34 34) u98 98),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u50 (R u49 Z2531 49) 50),Z4775,(R (R Z6412 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z6839 u34 34) u98 98),(R Z268 u5 5),(R Z268 u5 5)⟩,(R u96 Z1651 96),(R u116 Z3092 116),Z5166⟩,⟨⟨Z676,(R (R (R Z7205 u34 34) u74 74) u98 98),Z676,Z676⟩,(R u112 Z2067 112),Z3417,Z5671⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R Z7460 u77 77),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,(R u48 Z2359 48),Z3760,(R (R Z6130 u34 34) u98 98)⟩,⟨⟨Z1368,Z7775,Z1368,Z1368⟩,(R u116 (R Z2678 u114 114) 116),Z4900,Z6462⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R (R (R Z6922 u34 34) u75 75) u98 98),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R Z1866 u98 98),Z3158,Z5252⟩,⟨⟨(R (R Z771 u75 75) u77 77),(R (R (R (R Z7297 u34 34) u75 75) u77 77) u98 98),(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,(R (R (R Z2184 u74 74) u98 98) u105 105),Z3455,Z5743⟩,⟨⟨(R u118 Z1139 118),(R Z7548 u105 105),(R u118 Z1139 118),(R u118 Z1139 118)⟩,(R u48 Z2407 48),Z3852,(R Z6224 u74 74)⟩,⟨(R u96 Z1458 96),(R u118 Z2780 118),Z4934,(R (R Z6554 u34 34) u98 98)⟩⟩,⟨⟨⟨Z470,Z7013,Z470,Z470⟩,(R u118 Z1958 118),Z3264,Z5362⟩,⟨⟨(R u50 Z902 50),(R (R (R Z7361 u34 34) u75 75) u98 98),(R u50 Z902 50),(R u50 Z902 50)⟩,(R u48 Z2243 48),Z3613,Z5870⟩,⟨⟨Z1190,(R (R (R Z7650 u34 34) u98 98) u123 123),Z1190,Z1190⟩,(R u112 Z2473 112),Z3873,(R (R Z6286 u75 75) u123 123)⟩,⟨(R u32 Z1534 32),Z2832,Z5058,Z6600⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z6724 u105 105),Z161,Z161⟩,(R u96 Z1606 96),(R (R Z2993 u114 114) u121 121),Z5116⟩,⟨⟨(R (R Z614 u74 74) u75 75),(R (R (R Z7135 u34 34) u98 98) u123 123),(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,Z2024,Z3331,Z5573⟩,⟨⟨Z1018,(R (R Z7421 u77 77) u123 123),Z1018,Z1018⟩,Z2335,Z3677,(R (R Z6062 u34 34) u98 98)⟩,⟨⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R (R Z7750 u34 34) u98 98) u105 105),(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,(R u116 (R u113 Z2605 113) 116),Z4799,Z6420⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z6845 u34 34) u98 98),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u96 Z1656 96),Z3108,Z5185⟩,⟨⟨Z680,(R (R Z7231 u74 74) u105 105),Z680,Z680⟩,(R (R Z2104 u33 33) u57 57),Z3430,Z5704⟩,⟨⟨Z1095,Z7493,Z1095,Z1095⟩,(R u112 Z2375 112),Z3764,(R Z6142 u105 105)⟩,⟨⟨(R u32 Z1414 32),Z7793,(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u118 (R u113 Z2714 113) 118),Z4913,Z6480⟩⟩,⟨⟨⟨Z353,(R (R Z6961 u34 34) u98 98),Z353,Z353⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z3184 u54 54),Z5264⟩,⟨⟨Z777,(R (R (R Z7310 u34 34) u75 75) u98 98),Z777,Z777⟩,(R (R Z2188 u74 74) u98 98),Z3505,Z5823⟩,⟨⟨Z1148,(R (R Z7588 u34 34) u98 98),Z1148,Z1148⟩,(R u112 Z2430 112),Z3857,(R Z6238 u75 75)⟩,⟨Z1486,(R u118 (R Z2785 u114 114) 118),Z4971,(R (R Z6560 u34 34) u98 98)⟩⟩,⟨⟨⟨Z477,(R Z7039 u74 74),Z477,Z477⟩,Z1977,(R u48 (R u32 Z3284 32) 48),Z5422⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R Z7379 u75 75) u105 105),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,(R u48 Z2260 48),Z3617,(R Z5962 u74 74)⟩,⟨⟨Z1196,Z7659,Z1196,Z1196⟩,(R u112 Z2477 112),Z3877,(R (R (R Z6310 u34 34) u77 77) u98 98)⟩,⟨(R u96 Z1557 96),Z2837,Z5065,Z6618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),(R (R Z6648 u105 105) u123 123),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u32 Z1575 32),(R u118 (R u116 Z2867 116) 118),Z5071⟩,⟨⟨Z522,(R Z7068 u77 77),Z522,Z522⟩,Z1990,Z3317,Z5526⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z7402 u77 77),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R u112 Z2285 112),Z3645,(R (R Z5990 u34 34) u98 98)⟩,⟨⟨(R u32 Z1209 32),(R (R Z7733 u34 34) u98 98),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u112 Z2482 112),Z4751,(R Z6340 u77 77)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z6772 u75 75) u105 105),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u96 Z1643 96),Z3009,Z5141⟩,⟨⟨Z628,(R (R Z7156 u105 105) u123 123),Z628,Z628⟩,(R u48 Z2039 48),Z3341,Z5583⟩,⟨⟨(R u116 Z1031 116),(R (R (R Z7445 u34 34) u77 77) u98 98),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R (R Z2346 u77 77) u105 105),Z3706,Z6092⟩,⟨⟨(R u89 Z1335 89),(R (R (R Z7764 u34 34) u98 98) u123 123),(R u89 Z1335 89),(R u89 Z1335 89)⟩,(R u116 Z2664 116),Z4819,Z6440⟩⟩,⟨⟨⟨Z308,(R (R Z6891 u34 34) u98 98),Z308,Z308⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z3130 u53 53) u57 57),Z5202⟩,⟨⟨(R Z721 u77 77),(R (R (R Z7254 u34 34) u74 74) u98 98),(R Z721 u77 77),(R Z721 u77 77)⟩,Z2140,Z3443,Z5727⟩,⟨⟨(R Z1121 u54 54),(R (R (R Z7524 u34 34) u98 98) u105 105),(R Z1121 u54 54),(R Z1121 u54 54)⟩,(R u112 Z2387 112),Z3824,(R Z6178 u74 74)⟩,⟨(R u32 Z1432 32),(R u113 Z2725 113),Z4924,(R (R Z6534 u34 34) u98 98)⟩⟩,⟨⟨⟨Z374,(R (R Z6993 u34 34) u98 98),Z374,Z374⟩,(R (R Z1923 u69 69) u97 97),Z3234,Z5280⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z7336 u75 75) u105 105),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2209,Z3524,Z5837⟩,⟨⟨Z1164,(R (R (R Z7595 u34 34) u98 98) u123 123),Z1164,Z1164⟩,(R u112 Z2435 112),Z3863,(R Z6258 u75 75)⟩,⟨(R u32 Z1520 32),Z2797,Z5030,Z6570⟩⟩⟩,⟨⟨⟨⟨Z141,Z6700,Z141,Z141⟩,(R u96 Z1599 96),Z2958,Z5091⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z7108 u34 34) u98 98),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,Z2007,Z3322,Z5538⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R (R Z7409 u77 77) u123 123),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,Z2305,Z3663,Z6014⟩,⟨⟨(R u32 Z1221 32),(R (R (R Z7739 u34 34) u98 98) u123 123),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2487 112),Z4763,(R (R Z6364 u34 34) u98 98)⟩⟩,⟨⟨⟨Z262,(R (R Z6819 u34 34) u98 98),Z262,Z262⟩,(R u96 Z1647 96),(R (R Z3025 u51 51) u57 57),Z5146⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R Z7184 u74 74) u75 75),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,(R u48 Z2050 48),Z3394,Z5603⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R (R Z7451 u34 34) u77 77) u98 98) u123 123),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,(R u48 Z2350 48),Z3756,(R Z6108 u75 75)⟩,⟨⟨(R u89 Z1342 89),(R (R (R Z7768 u34 34) u98 98) u123 123),(R u89 Z1342 89),(R u89 Z1342 89)⟩,(R u116 (R Z2675 u114 114) 116),Z4863,(R (R Z6456 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R Z6909 u74 74),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,Z1818,(R Z3153 u121 121),Z5225⟩,⟨⟨Z737,(R Z7268 u74 74),Z737,Z737⟩,Z2159,Z3449,Z5738⟩,⟨⟨(R u118 Z1131 118),(R Z7532 u105 105),(R u118 Z1131 118),(R u118 Z1131 118)⟩,(R u48 Z2402 48),Z3830,(R Z6198 u74 74)⟩,⟨(R u96 Z1452 96),(R u118 Z2774 118),Z4930,(R (R (R Z6542 u34 34) u98 98) u105 105)⟩⟩,⟨⟨⟨Z380,(R (R (R Z6999 u34 34) u98 98) u123 123),Z380,Z380⟩,(R (R Z1950 u34 34) u54 54),(R Z3260 u123 123),Z5305⟩,⟨⟨Z883,(R (R (R Z7358 u34 34) u75 75) u98 98),Z883,Z883⟩,(R (R (R Z2239 u75 75) u105 105) u123 123),Z3533,Z5855⟩,⟨⟨Z1177,(R (R (R Z7645 u34 34) u98 98) u105 105),Z1177,Z1177⟩,(R u48 Z2463 48),Z3870,(R (R Z6268 u75 75) u105 105)⟩,⟨(R u32 Z1531 32),(R (R Z2813 u51 51) u53 53),Z5053,Z6588⟩⟩⟩,⟨⟨⟨⟨Z155,(R Z6712 u123 123),Z155,Z155⟩,(R u96 Z1603 96),Z2985,Z5107⟩,⟨⟨Z591,(R (R (R Z7130 u34 34) u98 98) u105 105),Z591,Z591⟩,Z2018,Z3326,Z5561⟩,⟨⟨Z995,(R (R Z7416 u77 77) u105 105),Z995,Z995⟩,Z2314,Z3670,(R Z6034 u74 74)⟩,⟨⟨(R u89 (R u73 Z1283 73) 89),(R (R Z7745 u34 34) u98 98),(R u89 (R u73 Z1283 73) 89),(R u89 (R u73 Z1283 73) 89)⟩,(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54),Z4778,Z6414⟩⟩,⟨⟨⟨Z289,(R (R Z6840 u34 34) u98 98),Z289,Z289⟩,(R u96 Z1653 96),(R u116 Z3093 116),Z5173⟩,⟨⟨Z677,(R (R (R Z7217 u34 34) u74 74) u98 98),Z677,Z677⟩,(R u112 Z2070 112),Z3424,Z5679⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R Z7483 u77 77),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,(R u48 Z2360 48),Z3761,(R (R Z6132 u34 34) u98 98)⟩,⟨⟨Z1377,(R Z7778 u105 105),Z1377,Z1377⟩,(R u118 (R u113 Z2708 113) 118),Z4904,Z6464⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z6925 u75 75) u105 105),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1871,(R Z3179 u54 54),Z5259⟩,⟨⟨(R (R Z772 u75 75) u77 77),(R (R (R Z7300 u75 75) u77 77) u105 105),(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,(R (R Z2185 u74 74) u105 105),Z3500,Z5744⟩,⟨⟨(R u118 Z1140 118),(R Z7551 u105 105),(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R u48 Z2411 48),Z3854,(R (R Z6228 u74 74) u123 123)⟩,⟨Z1466,(R u118 (R Z2781 u114 114) 118),Z4935,(R (R Z6556 u34 34) u98 98)⟩⟩,⟨⟨⟨Z471,Z7015,Z471,Z471⟩,Z1959,(R u48 (R u32 Z3274 32) 48),Z5368⟩,⟨⟨Z920,(R (R Z7363 u75 75) u105 105),Z920,Z920⟩,(R u48 Z2253 48),Z3614,Z5871⟩,⟨⟨Z1191,(R (R Z7651 u34 34) u98 98),Z1191,Z1191⟩,(R u112 Z2474 112),Z3874,(R (R Z6288 u75 75) u123 123)⟩,⟨(R u32 Z1535 32),Z2834,Z5060,(R Z6604 u105 105)⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R Z6738 u34 34) u98 98),Z187,Z187⟩,(R u96 Z1607 96),(R (R Z2994 u114 114) u121 121),Z5122⟩,⟨⟨(R Z616 u75 75),(R (R Z7136 u34 34) u98 98),(R Z616 u75 75),(R Z616 u75 75)⟩,Z2025,Z3333,Z5574⟩,⟨⟨(R u116 Z1019 116),(R Z7422 u77 77),(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R Z2342 u105 105),Z3699,Z6066⟩,⟨⟨Z1307,(R (R (R Z7751 u34 34) u98 98) u105 105),Z1307,Z1307⟩,(R u113 Z2613 113),Z4805,(R Z6422 u105 105)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R (R Z6846 u34 34) u98 98) u123 123),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u96 Z1657 96),Z3109,Z5186⟩,⟨⟨Z681,(R (R (R Z7248 u34 34) u74 74) u98 98),Z681,Z681⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3433,Z5706⟩,⟨⟨Z1101,(R (R Z7502 u34 34) u98 98),Z1101,Z1101⟩,(R u112 Z2376 112),Z3778,Z6154⟩,⟨⟨(R u32 Z1425 32),(R Z7799 u105 105),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u113 Z2718 113),Z4916,Z6482⟩⟩,⟨⟨⟨Z354,(R (R Z6972 u34 34) u98 98),Z354,Z354⟩,Z1899,(R u118 Z3189 118),Z5265⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7318 u75 75) u123 123),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2189,Z3506,Z5828⟩,⟨⟨Z1155,(R (R Z7589 u34 34) u98 98),Z1155,Z1155⟩,(R u112 Z2431 112),Z3859,(R Z6240 u75 75)⟩,⟨(R Z1488 u25 25),(R u118 (R Z2786 u114 114) 118),Z4974,(R (R (R Z6562 u34 34) u98 98) u123 123)⟩⟩,⟨⟨⟨(R Z481 u9 9),(R (R (R Z7043 u34 34) u74 74) u98 98),(R Z481 u9 9),(R Z481 u9 9)⟩,Z1978,(R u112 (R u96 Z3300 96) 112),Z5453⟩,⟨⟨Z936,(R (R (R Z7381 u75 75) u105 105) u123 123),Z936,Z936⟩,(R u48 Z2261 48),Z3618,(R Z5966 u75 75)⟩,⟨⟨Z1197,Z7664,Z1197,Z1197⟩,(R u112 Z2478 112),Z3880,(R Z6316 u77 77)⟩,⟨(R u96 Z1558 96),Z2838,Z5066,(R Z6624 u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15602 ok15602)
